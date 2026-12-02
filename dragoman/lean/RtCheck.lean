/-
rtcheck: compare candidates' declarations with the original module's.

  rtcheck <Original.Module> <targets.json> <list.json>
          [--heartbeats N] [--defeq-heartbeats N] [--tstack KB]
          [--equiv-timeout S] [--equiv-attempts N] [--equiv-memory MIB]

The list is a JSON array with one object per candidate:
- "export": the candidate's own constants, in lean4export's NDJSON format;
- "report": rtelab's report, for the names and annotations of each type's
  leading binders, which the export can get wrong (see `restoreBinders`);
- "equiv_dir" (optional): a folder for the proven-equal tier's modules and
  proofs; without it the tier does not run;
- "allowed_roots": the modules the candidate may draw on (the context file's
  imports and the candidate's own Mathlib imports), set by the grader;
- "out": where to write the result.
The export and the report were written inside the sandbox by the process
that elaborated the candidate, so they are untrusted. Nothing in them is
believed without a check: every constant goes through the kernel, and every
status, the elaboration status included, is computed here from the terms
themselves. The binder names and annotations taken from the report change no
term the kernel checks; they decide only the binder match (S2c) and the
field-name check of structures, and they must fit the exported types. The
report's marks of which constants are instances are not used: they would
have to be trusted, and they miss scoped and local instances.

The original module, and the modules every candidate may draw on, are loaded
once from the trusted build. For each candidate:
1. Its constants are renamed under the prefix `RoundTripCandidate` and added
   to that environment by the kernel, one declaration (or one block of
   inductive types) at a time, in the export's order, each within the
   heartbeat budget `--heartbeats` (in thousands, like `maxHeartbeats`). A
   declaration that refers to a constant outside the candidate's own and
   those of the modules it may draw on is rejected before the kernel sees it.
   Unsafe and partial constants are not added.
2. Targets are compared in the original module's order, except that a target
   the candidate's terms refer to is compared first. Before a target is
   compared, references in the candidate's terms to targets that passed are
   replaced by the original constants. So are references to compiler-made
   helpers, to private declarations, and to the constants that an inductive
   type or structure brings with it, when each is identical to the original's
   constant of the corresponding name; and, for an inductive type that passed
   by definitional equality, references to its constructors and recursor. A
   remaining reference to a target that did not pass makes the target
   blocked.
3. Checks per target:
   - kind: a theorem, or any constant whose type is a proposition, may be
     answered by any constant with a value or by an axiom; a definition only
     by a definition; an inductive type or structure only by one;
   - S2a identical: types equal up to bound-variable names, binder annotations
     and metadata; definitions' values too; inductive types by parameters,
     indices, the whole block of types declared together, and every
     constructor in order by name and type, and for a structure its field
     names too;
   - S2b definitionally equal: the kernel accepts `Eq.refl a : a = b` within
     `--defeq-heartbeats`, on types, on definitions' values, and on an
     inductive type's own type and its constructors' types;
   - S2b′ proven equal: a definition whose value is pure data, proved equal
     to the original's by Lean (docs/equivalence.md). All strategies for an
     equality share one process with an inactivity limit (`--equiv-timeout`) and
     `--equiv-memory`, with independent command environments and heartbeats;
   - S2b″ written the same way: statements, types, constructors' types and
     values that are not pure data that pass S2b must also be written alike
     (see `alike`); definitions of pure data whose values differ as written
     pass S2b or S2b′ only if the truth values inside them that mention no
     input (claims) match that way, in order, and the values are equal as
     functions of their claims (see `claimsDiffer`); a partial def's
     implementation, which the kernel never sees, must be identical (see
     `partialDiff`);
   - S2c binder match: binder annotations of the leading binders agree;
   - S3 axioms: the axioms the candidate constant depends on, from Lean's
     `collectAxioms`, beside the original's;
   - S5b: the Mathlib modules that the terms refer to directly;
   - elaboration status: dropped (sorry in the type, or in a constructor's
     type), proof stubbed (a sorry inserted by error recovery in the value or
     in one of the declaration's compiler-made helpers), sorry (one the model
     wrote), or clean.
Kernel work runs on a fresh thread each time: Lean counts heartbeats per
thread, so only on a fresh thread is a budget the same for every call.
-/
import Lean
import Export.Parse
open Lean

@[extern "lean_internal_set_thread_stack_size"]
opaque setThreadStackSize (sz : USize) : BaseIO Unit

def prefixName : Name := `RoundTripCandidate

/-- The module name rtelab gives the candidate. -/
def candModule : Name := `RoundTrip.Candidate

def isPrefixed (n : Name) : Bool := n != prefixName && prefixName.isPrefixOf n

def stripPrefix (n : Name) : Name := n.replacePrefix prefixName .anonymous

def renameName (local_ : NameSet) (n : Name) : Name :=
  if local_.contains n then prefixName ++ n else n

/-! Expression maps with a cache keyed by pointer, so that terms with much
sharing (a forged export can make them) are walked once per node. -/

abbrev Memo := StateM (Std.HashMap USize Expr)

unsafe def children (go : Expr → Memo Expr) (e : Expr) : Memo Expr :=
  match e with
  | .app f a => return e.updateApp! (← go f) (← go a)
  | .lam _ t b _ => return e.updateLambdaE! (← go t) (← go b)
  | .forallE _ t b _ => return e.updateForallE! (← go t) (← go b)
  | .letE _ t v b _ => return e.updateLetE! (← go t) (← go v) (← go b)
  | .mdata _ b => return e.updateMData! (← go b)
  | .proj _ _ b => return e.updateProj! (← go b)
  | _ => return e

unsafe def memoGo (node : (Expr → Memo Expr) → Expr → Option (Memo Expr)) (e : Expr) : Memo Expr := do
  let k := ptrAddrUnsafe e
  if let some r := (← get)[k]? then return r
  let go := memoGo node
  let r ← match node go e with
    | some m => m
    | none => children go e
  modify (·.insert k r)
  return r

unsafe def mapExpr (node : (Expr → Memo Expr) → Expr → Option (Memo Expr)) (e : Expr) : Expr :=
  (memoGo node e).run' {}

/-- Rename local constants, including the structure named in a projection. -/
unsafe def renameExpr (local_ : NameSet) (e : Expr) : Expr :=
  mapExpr (fun go e => match e with
    | .const n ls => if local_.contains n then some (pure (.const (prefixName ++ n) ls)) else none
    | .proj s i b => if local_.contains s then some (do return .proj (prefixName ++ s) i (← go b)) else none
    | _ => none) e

/-- lean4export drops metadata and writes every `let` as dependent; terms read
from the compiled build keep both. Strip both from every term compared. -/
unsafe def canon (e : Expr) : Expr :=
  mapExpr (fun go e => match e with
    | .mdata _ b => some (go b)
    | .letE n t v b _ => some (do return .letE n (← go t) (← go v) (← go b) false)
    | _ => none) e

/-- Replace prefixed references for which `f` has an original constant. -/
unsafe def substExpr (f : Name → Option Name) (e : Expr) : Expr :=
  mapExpr (fun go e => match e with
    | .const n ls => if isPrefixed n then (f (stripPrefix n)).map fun t => pure (.const t ls) else none
    | .proj s i b => if isPrefixed s then (f (stripPrefix s)).map fun t => do return .proj t i (← go b) else none
    | _ => none) e

unsafe def renameCI (local_ : NameSet) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type }
  | .defnInfo v => .defnInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type, value := renameExpr local_ v.value, all := v.all.map (renameName local_) }
  | .thmInfo v => .thmInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type, value := renameExpr local_ v.value, all := v.all.map (renameName local_) }
  | .opaqueInfo v => .opaqueInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type, value := renameExpr local_ v.value, all := v.all.map (renameName local_) }
  | .quotInfo v => .quotInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type }
  | .inductInfo v => .inductInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type, all := v.all.map (renameName local_), ctors := v.ctors.map (renameName local_) }
  | .ctorInfo v => .ctorInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type, induct := renameName local_ v.induct }
  | .recInfo v => .recInfo { v with name := renameName local_ v.name, type := renameExpr local_ v.type, all := v.all.map (renameName local_), rules := v.rules.map fun r => { r with ctor := renameName local_ r.ctor, rhs := renameExpr local_ r.rhs } }

/-- Look a constant up: `Environment.find?` for imported constants, and the
kernel's view of the environment for constants added since. -/
def findK (env : Environment) (n : Name) : Option ConstantInfo :=
  match env.find? n with
  | some c => some c
  | none => env.toKernelEnv.find? n

def instLevels (ci : ConstantInfo) (params : List Name) (e : Expr) : Expr :=
  e.instantiateLevelParams ci.levelParams (params.map Level.param)

def kindName : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque constant"
  | .quotInfo _ => "quotient constant"
  | .inductInfo _ => "inductive type"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def withArticle (s : String) : String :=
  if s.startsWith "a" || s.startsWith "i" || s.startsWith "o" then s!"an {s}" else s!"a {s}"

/-- Constants and projected structures that `e` mentions. -/
def refsOf (e : Expr) : IO NameSet := do
  let r ← IO.mkRef ({} : NameSet)
  e.forEachWhere (fun x => x.isConst || x.isProj) fun
    | .const n _ => r.modify (·.insert n)
    | .proj s _ _ => r.modify (·.insert s)
    | _ => pure ()
  r.get

/-- A constant's own terms: type, value (theorem proofs included), and for a
recursor its rules. -/
def ownTerms (ci : ConstantInfo) : Array Expr :=
  let base := #[ci.type] ++ ((ci.value? (allowOpaque := true)).map (#[·]) |>.getD #[])
  match ci with
  | .recInfo v => base ++ v.rules.toArray.map (·.rhs)
  | _ => base

/-- Its terms with, for an inductive type, its constructors' types. -/
def termsOf (find : Name → Option ConstantInfo) (ci : ConstantInfo) : Array Expr :=
  match ci with
  | .inductInfo v => v.ctors.foldl (init := ownTerms ci) fun acc c =>
      match find c with
      | some cc => acc.push cc.type
      | none => acc
  | _ => ownTerms ci

/-- The terms a comparison reads: the type, a definition's value, and an
inductive type's constructors' types. -/
def comparedTerms (find : Name → Option ConstantInfo) (ci : ConstantInfo) : Array Expr :=
  match ci with
  | .defnInfo v => #[v.type, v.value]
  | .inductInfo _ => termsOf find ci
  | _ => #[ci.type]

def numbered (s pre : String) : Bool :=
  s.length > pre.length && s.startsWith pre && (s.toList.drop pre.length).all Char.isDigit

/-- Names the compiler makes for a declaration's parts: internal names such as
`f._proof_1` or `f._unary`, and `f.match_1`, `f.proof_1`, `f.eq_1`. -/
def isCompilerHelper (n : Name) : Bool :=
  n.isInternal || match n with
    | .str _ s => numbered s "match_" || numbered s "proof_" || numbered s "eq_"
    | _ => false

/-- The original's name for a candidate constant: private names carry the
module's name, so a candidate's private `x` corresponds to the original
module's private `x`. -/
def origNameOf (origMod o : Name) : Name :=
  match privateToUserName? o with
  | some u => if o == mkPrivateNameCore candModule u then mkPrivateNameCore origMod u else o
  | none => o

/-- Whether some proper prefix of `n` is a target that passed, as for the
constructor, recursor or projections of a structure that passed. -/
def underPassed (subst : Std.HashMap Name Name) : Name → Bool
  | .str p _ => subst.contains p || underPassed subst p
  | .num p _ => subst.contains p || underPassed subst p
  | .anonymous => false

/-! Kernel calls, each on a fresh thread, and Lean >= 4.32 compatibility. -/

local elab "rt_is_inst_reducible_fn" : term => do
  let env ← getEnv
  let ctor := if env.contains `Lean.ReducibilityStatus.instanceReducible
    then mkIdent `Lean.ReducibilityStatus.instanceReducible
    else mkIdent `Lean.ReducibilityStatus.implicitReducible
  Elab.Term.elabTerm (← `(fun (s : ReducibilityStatus) => match s with | $ctor => true | _ => false)) none

def isInstanceReducible (env : Environment) (n : Name) : Bool :=
  rt_is_inst_reducible_fn (getReducibilityStatusCore env n)

local elab "rt_kernel_add_fn" : term => do
  let env ← getEnv
  let n := (env.find? `Lean.Environment.addDeclCore).map (·.type.getNumHeadForalls) |>.getD 6
  if n >= 6 then
    Elab.Term.elabTerm (← `(fun (kenv : Kernel.Environment) (hb : USize) (d : Declaration) =>
      kenv.addDeclCore hb 0 d none)) none
  else
    Elab.Term.elabTerm (← `(fun (kenv : Kernel.Environment) (hb : USize) (d : Declaration) =>
      kenv.addDeclCore hb d none)) none

local elab "rt_meta_add_unchecked_fn" : term => do
  let env ← getEnv
  let n := (env.find? `Lean.Environment.addDeclCore).map (·.type.getNumHeadForalls) |>.getD 6
  if n >= 6 then
    Elab.Term.elabTerm (← `(fun (e : Environment) (d : Declaration) =>
      e.addDeclCore 0 0 d none (doCheck := false))) none
  else
    Elab.Term.elabTerm (← `(fun (e : Environment) (d : Declaration) =>
      e.addDeclCore 0 d none (doCheck := false))) none

def kernelAddHere (env : Kernel.Environment) (hb : Nat) (d : Declaration) :
    IO (Except Kernel.Exception Kernel.Environment) := do
  return rt_kernel_add_fn env (hb * 1000).toUSize d

def kernelAdd (env : Kernel.Environment) (hb : Nat) (d : Declaration) :
    IO (Except Kernel.Exception Kernel.Environment) := do
  let t ← IO.asTask (prio := .dedicated) (kernelAddHere env hb d)
  IO.ofExcept (← IO.wait t)

def isBudget : Kernel.Exception → Bool
  | .deterministicTimeout | .deepRecursion | .excessiveMemory | .interrupted => true
  | _ => false

def kernelMessage (ex : Kernel.Exception) : IO String := do
  if isBudget ex then return "the kernel's heartbeat budget ran out"
  (ex.toMessageData {}).toString

/-- Whether a rejection is the grader's: the budget ran out, or the
declaration needs a constant that was itself rejected that way (`budgeted`). -/
def budgetCaused (budgeted : NameSet) : Kernel.Exception → Bool
  | .unknownConstant _ n => budgeted.contains n
  | ex => isBudget ex

/-- What the proven-equal tier found for one target: the strategy that proved
the values equal, with its proof file, or why none did; and how many
strategies were stopped by the time limit. -/
structure EquivResult where
  proved : Option String := none
  reason : String := ""
  timeouts : Nat := 0

/-- The proven-equal tier: where equality proofs are written and how many may
be tried for one candidate. -/
structure EquivCfg where
  dir : System.FilePath
  leanPath : String
  timeoutMs : Nat
  remainingWallMs : IO.Ref Nat
  maxAttempts : Nat
  memoryMiB : Nat
  imports : Array Name
  counter : IO.Ref Nat
  proofs : IO.Ref (Std.HashMap (Name × Name × Expr × Expr × Expr) EquivResult)
  workDir : String

structure Ctx where
  env : Environment
  env0 : Environment
  /-- `env` for Lean's meta-level code. -/
  envMeta : Environment
  origMod : Name
  targets : NameSet
  defeqHeartbeats : Nat
  kernelOnly : Bool := false
  equiv : Option EquivCfg := none
  /-- The candidate's constants as exported, under the candidate's names,
  unsafe ones included. -/
  exported : Std.HashMap Name ConstantInfo := {}
  /-- The candidate's own constant names. -/
  local_ : NameSet := {}

mutual
/-- Normalize a candidate term. `extra` holds substitutions assumed while a
helper is being compared; it is returned with the helpers this call
resolved, all of which hold if those assumptions hold. -/
unsafe def normalizeWith (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name))
    (extra : Std.HashMap Name Name) (e : Expr) : IO (Expr × Std.HashMap Name Name) := do
  let mut ex := extra
  for r in (← refsOf e) do
    if !isPrefixed r then continue
    let o := stripPrefix r
    let s ← sref.get
    if s.contains o || ex.contains o || c.targets.contains o then continue
    if isCompilerHelper o || isPrivateName o || underPassed s o then
      if let some ex' ← resolveHelper c sref ex o then ex := ex'
  let s ← sref.get
  return (canon (substExpr (fun o => ex[o]? <|> s[o]?) e), ex)

/-- Whether the candidate's constant `o` (named as in the candidate) is the
same as the original's constant of the corresponding name: same kind and
universe count, identical type, and for constants other than theorems,
constructors and recursors, identical value; for a partial def, whose value
the kernel sees is only a placeholder, its `_unsafe_rec` (what Lean runs)
identical too. Inductive types are never resolved this way. On success,
returns `extra` with `o` and any helpers it needed. -/
unsafe def resolveHelper (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name))
    (extra : Std.HashMap Name Name) (o : Name) : IO (Option (Std.HashMap Name Name)) := do
  let on := origNameOf c.origMod o
  let some oc := findK c.env0 on | return none
  -- An `_unsafe_rec` is not in the kernel's environment: it is taken from
  -- the export, so that mutual partial helpers can be compared.
  let cc? := (findK c.env (prefixName ++ o)) <|> (match o with
    | .str _ "_unsafe_rec" => c.exported[o]?.map (renameCI c.local_)
    | _ => none)
  let some cc := cc? | return none
  if kindName oc != kindName cc || oc.levelParams.length != cc.levelParams.length then return none
  if oc matches .inductInfo _ then return none
  let (ct, ex1) ← normalizeWith c sref (extra.insert o on) (instLevels cc oc.levelParams cc.type)
  if canon oc.type != ct then return none
  match oc with
  | .thmInfo _ | .ctorInfo _ | .recInfo _ => return some ex1
  | _ =>
    match oc.value? (allowOpaque := true), cc.value? (allowOpaque := true) with
    | some ov, some cv =>
      let (cv', ex2) ← normalizeWith c sref ex1 (instLevels cc oc.levelParams cv)
      if canon ov != cv' then return none
      if !(oc matches .opaqueInfo _) then return some ex2
      let oImpl := Name.str on "_unsafe_rec"
      let cImpl := Name.str o "_unsafe_rec"
      match findK c.env0 oImpl, c.exported[cImpl]? with
      | none, none => return some ex2
      | some (.defnInfo oi), some ci@(.defnInfo _) =>
        if oi.levelParams.length != ci.levelParams.length then return none
        let rn := renameCI c.local_ ci
        let (it, ex3) ← normalizeWith c sref (ex2.insert cImpl oImpl) (instLevels rn oi.levelParams rn.type)
        if canon oi.type != it then return none
        let (iv, ex4) ← normalizeWith c sref ex3 (instLevels rn oi.levelParams rn.value!)
        return if canon oi.value == iv then some ex4 else none
      | _, _ => return none
    | none, none => return some ex1
    | _, _ => return none
end

/-- Normalize, and keep the helpers resolved on the way. -/
unsafe def normalize (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name)) (e : Expr) : IO Expr := do
  let (e', ex) ← normalizeWith c sref {} e
  sref.modify fun s => ex.fold (init := s) fun s k v => s.insert k v
  return e'

/-- The targets (original names) that the candidate's terms `es` refer to
through the prefix: directly, or through the candidate's own constants that
stand for nothing of the original's, whose types and values are looked
through, so that a helper such as `private def chosen := suit` does not hide
a target that failed. With `failedOnly`, only targets that have not passed
(that are not in `sref`) are listed. -/
unsafe def targetsReached (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name)) (es : Array Expr)
    (failedOnly : Bool) : IO (Array Name) := do
  let s ← sref.get
  let mut acc : Array Name := #[]
  let mut seen : NameSet := {}
  let mut todo := es
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    for n in (← refsOf x) do
      if !isPrefixed n || seen.contains n then continue
      seen := seen.insert n
      let o := stripPrefix n
      if c.targets.contains o then
        if !(failedOnly && s.contains o) && !acc.contains o then acc := acc.push o
      else if s.contains o then
        -- A helper taken for the original's: the original's terms are used.
        continue
      else
        match findK c.env n with
        | some ci => todo := todo ++ termsOf (findK c.env) ci
        | none =>
          if let some ci := c.exported[o]? then todo := todo ++ ownTerms (renameCI c.local_ ci)
  return acc

/-- The targets that did not pass that the normalized candidate term `e`
needs (see `targetsReached`). -/
unsafe def blockingRefs (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name)) (e : Expr) : IO (Array Name) :=
  targetsReached c sref #[e] true

def binderInfos : Expr → List BinderInfo
  | .forallE _ _ b bi => bi :: binderInfos b
  | _ => []

/-- Binder names of a constructor's fields, after its parameters. -/
def fieldNames (np : Nat) : Expr → List Name
  | .forallE n _ b _ => if np > 0 then fieldNames (np - 1) b else n :: fieldNames 0 b
  | _ => []

/-- The name whose components, strings and numbers, are listed. -/
def nameOfParts (parts : Array Json) : Except String Name :=
  parts.foldlM (init := Name.anonymous) fun n j =>
    match j with
    | .str s => pure (.str n s)
    | .num k => if k.exponent == 0 && k.mantissa ≥ 0 then pure (.num n k.mantissa.toNat)
                else throw "a name component that is not a natural number"
    | _ => throw "a name component that is neither a string nor a number"

def binderInfoOf : String → Except String BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strict_implicit" => pure .strictImplicit
  | "inst_implicit" => pure .instImplicit
  | s => throw s!"unknown binder annotation {s}"

/-- `e` with the names and annotations of its leading binders replaced, if it
has exactly as many leading binders as are given. -/
def setBinders : Expr → List (Name × BinderInfo) → Option Expr
  | .mdata d e, bs => (setBinders e bs).map (.mdata d ·)
  | .forallE _ t b _, (n, bi) :: rest => (setBinders b rest).map fun b' => .forallE n t b' bi
  | .forallE .., [] => none
  | e, [] => some e
  | _, _ :: _ => none

def withType (ci : ConstantInfo) (t : Expr) : ConstantInfo :=
  match ci with
  | .axiomInfo v => .axiomInfo { v with type := t }
  | .defnInfo v => .defnInfo { v with type := t }
  | .thmInfo v => .thmInfo { v with type := t }
  | .opaqueInfo v => .opaqueInfo { v with type := t }
  | .quotInfo v => .quotInfo { v with type := t }
  | .inductInfo v => .inductInfo { v with type := t }
  | .ctorInfo v => .ctorInfo { v with type := t }
  | .recInfo v => .recInfo { v with type := t }

/-- lean4export writes an expression once for every expression equal to it up
to binder names and annotations (it keys its table on `Expr.eqv`), so a
constant's exported type can carry the binder names and annotations of
another expression. rtelab's report lists the leading binders of each type as
elaborated; they are put back here, before anything is compared. Only names
and annotations change, so each type stays `==` to the exported one and the
kernel sees the same terms. -/
def restoreBinders (exported : Export.ExportedEnv) (report : Json) : Except String Export.ExportedEnv := do
  let consts ← report.getObjValAs? (Array Json) "constants"
  let mut recorded : Std.HashMap Name (List (Name × BinderInfo)) := {}
  for c in consts do
    let n ← nameOfParts (← c.getObjValAs? (Array Json) "name_parts")
    let mut bs : Array (Name × BinderInfo) := #[]
    for b in (← c.getObjValAs? (Array Json) "binders") do
      let #[np, bi] := (← b.getArr?) | throw s!"a binder entry of {n} is not a pair"
      bs := bs.push ((← nameOfParts (← np.getArr?)), (← binderInfoOf (← bi.getStr?)))
    recorded := recorded.insert n bs.toList
  let mut cm := exported.constMap
  for n in exported.constOrder do
    let some ci := cm[n]? | continue
    let some bs := recorded[n]? | throw s!"the report does not list {n}"
    let some t := setBinders ci.type bs
      | throw s!"the report and the export disagree on the binders of {n}"
    cm := cm.insert n (withType ci t)
  return { exported with constMap := cm }

def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<rtcheck>", fileMap := default, maxHeartbeats := 0 }
  (x.run' {} {}).toIO' ctx { env }

/-- The universe of the type `t`, as in `t : Sort u`. -/
def sortOf (env : Environment) (t : Expr) : IO (Option Level) := runMeta env do
  match ← Meta.whnf (← Meta.inferType t) with
  | .sort u => pure (some u)
  | _ => pure none

inductive DefEq where
  | yes | no | budget
  deriving BEq

/-- Definitional equality of `a` and `b`, both of type `ty : Sort u`, decided
by the kernel within the budget: the kernel is asked to accept `Eq.refl a`
as a proof of `a = b`. -/
def defeq (c : Ctx) (lps : List Name) (u : Level) (ty a b : Expr) : IO DefEq := do
  let decl := Declaration.thmDecl {
    name := `_rtcheck_defeq, levelParams := lps,
    type := mkApp3 (.const ``Eq [u]) ty a b,
    value := mkApp2 (.const ``Eq.refl [u]) ty a }
  match ← kernelAdd c.env.toKernelEnv c.defeqHeartbeats decl with
  | .ok _ => return .yes
  | .error ex => return if isBudget ex then .budget else .no

/-- Axioms that `n` depends on, from Lean's own `collectAxioms`. The checker
imports without loading environment extensions, so this walks every body
in the closure rather than reading the per-module axiom lists. -/
def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<rtcheck>", fileMap := default, maxHeartbeats := 0 }
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env }
  return axs.qsort Name.lt

/-- Modules reachable from `roots` through imports, with the roots. -/
def importClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let mut idx : Std.HashMap Name Nat := {}
  for i in [0:names.size] do
    idx := idx.insert names[i]! i
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := idx[m]? then
      for imp in data[i]!.imports do
        todo := todo.push imp.module
  return seen

def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- References from these (renamed) constants to constants that are neither
the candidate's own nor defined in an allowed module. A constant missing from
the checker's environment counts as outside too, so the verdict does not
depend on which other candidates share the checker's process. -/
def foreignRefs (env0 : Environment) (allowed : NameSet) (cis : Array ConstantInfo) : IO (Array Name) := do
  let mut out : Array Name := #[]
  for ci in cis do
    for e in ownTerms ci do
      for r in (← refsOf e) do
        if isPrefixed r || out.contains r then continue
        match moduleOf? env0 r with
        | some m => if !allowed.contains m then out := out.push r
        | none => out := out.push r
  return out

/-- Mathlib modules that define the imported constants that `terms` mention. -/
def mathlibModules (env : Environment) (terms : Array Expr) : IO (Array String) := do
  let mut out : Array String := #[]
  for e in terms do
    for c in (← refsOf e) do
      if let some m := moduleOf? env c then
        let s := m.toString
        if (s == "Mathlib" || s.startsWith "Mathlib.") && !out.contains s then out := out.push s
  return out.qsort (· < ·)

/-- Add one declaration, or one block of inductive types with its
constructors and recursors, to the kernel environment. The export's
constructors and recursors must equal the ones the kernel makes. -/
def addGroup (kenv : Kernel.Environment) (hb : Nat) (budgeted : NameSet) (group : Array ConstantInfo) :
    IO (Except (String × Bool) (Kernel.Environment × Declaration)) := do
  let fail (m : String) : Except (String × Bool) (Kernel.Environment × Declaration) := .error (m, false)
  let some first := group[0]? | return fail "empty group"
  let decl? : Option Declaration := match first with
    | .defnInfo v => some (.defnDecl v)
    | .thmInfo v => some (.thmDecl v)
    | .axiomInfo v => some (.axiomDecl v)
    | .opaqueInfo v => some (.opaqueDecl v)
    | .quotInfo _ => some .quotDecl
    | _ => none
  if let some d := decl? then
    match ← kernelAdd kenv hb d with
    | .ok k => return .ok (k, d)
    | .error ex => return .error (← kernelMessage ex, budgetCaused budgeted ex)
  let .inductInfo iv := first | return fail "a constructor or recursor outside its inductive type"
  let find (n : Name) : Option ConstantInfo := group.find? (·.name == n)
  let mut types : List InductiveType := []
  for m in iv.all do
    let some (.inductInfo mv) := find m | return fail s!"the block lacks {m}"
    if mv.numParams != iv.numParams || mv.levelParams != iv.levelParams then
      return fail "the block's types disagree on parameters"
    let mut ctors : List Constructor := []
    for cn in mv.ctors do
      let some (.ctorInfo cv) := find cn | return fail s!"the export lacks the constructor {cn}"
      ctors := ctors ++ [{ name := cv.name, type := cv.type }]
    types := types ++ [{ name := mv.name, type := mv.type, ctors }]
  let d := Declaration.inductDecl iv.levelParams iv.numParams types false
  match ← kernelAdd kenv hb d with
  | .error ex => return .error (← kernelMessage ex, budgetCaused budgeted ex)
  | .ok k =>
    for ci in group do
      match ci, k.find? ci.name with
      | .ctorInfo v, some (.ctorInfo v') => if !(v == v') then return fail s!"constructor {ci.name} differs from the kernel's"
      | .recInfo v, some (.recInfo v') => if !(v == v') then return fail s!"recursor {ci.name} differs from the kernel's"
      | .inductInfo v, some (.inductInfo v') =>
        let same := v.name == v'.name && v.levelParams == v'.levelParams && v.type == v'.type &&
          v.numParams == v'.numParams && v.numIndices == v'.numIndices && v.all == v'.all &&
          v.ctors == v'.ctors && v.numNested == v'.numNested && v.isRec == v'.isRec &&
          v.isUnsafe == v'.isUnsafe && v.isReflexive == v'.isReflexive
        if !same then return fail s!"inductive type {ci.name} differs from the kernel's"
      | _, _ => return fail s!"the kernel made no constant {ci.name} of that kind"
    return .ok (k, d)

structure Verdict where
  status : String
  binderMatch : Option Bool := none
  levelsMatch : Option Bool := none
  blockedBy : Array Name := #[]
  note : String := ""
  /-- A kernel rejection caused by the grader's budget, not by the candidate. -/
  budget : Bool := false
  /-- Strategies of the proven-equal tier stopped by the time limit. -/
  equivTimeouts : Nat := 0
  /-- The verdict stands, but the outcome is not decided: for an instance,
  which constant the rebuild registers is not seen for sure. -/
  ambiguous : Bool := false

def jsonOfNames (ns : Array Name) : Json := toJson (ns.map Name.toString)

def sorryOf (e : Expr) : Option Bool :=
  if e.hasSorry then some e.hasSyntheticSorry else none

def orSorry : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a || b)
  | some a, none | none, some a => some a
  | none, none => none

/-- Elaboration status of the candidate constant `cn`, from the export. -/
def elabStatus (exported : Std.HashMap Name ConstantInfo) (order : Array Name) (cn : Name) : String := Id.run do
  let some ci := exported[cn]? | return "missing"
  let mut ty := sorryOf ci.type
  if let .inductInfo v := ci then
    for c in v.ctors do
      if let some cc := exported[c]? then ty := orSorry ty (sorryOf cc.type)
  if ty.isSome then return "dropped"
  let mut val := (ci.value? (allowOpaque := true)).bind sorryOf
  for m in order do
    if m != cn && cn.isPrefixOf m && isCompilerHelper m then
      if let some cm := exported[m]? then
        val := orSorry val (orSorry (sorryOf cm.type) ((cm.value? (allowOpaque := true)).bind sorryOf))
  return match val with
    | none => "clean"
    | some true => "proof stubbed"
    | some false => "sorry"

/-! The proven-equal tier (docs/equivalence.md).

A definition whose type matches the original's but whose value is neither
identical nor definitionally equal passes if Lean proves the two values equal:
`@lhs = @rhs`, where `lhs` is the original's value and `rhs` the candidate's,
both as constants of the original's type. Equal values are the same object,
so every statement about one is the same statement about the other; the
targets that depend on it are then compared with the original put back in its
place. The proof is found by a fixed list of strategies, tried in order, each
by Lean in a process of its own on a module that holds the two values, and
checked by Lean's kernel there; it may use only the three standard axioms.

Only values that are pure data are compared this way: their type must be built
from inductive types, quotients and type variables, and no part of it may hold
a type or a proposition as a value (a proof is fine). A value that is or holds
a statement is compared as written only, since any two true statements can be
proven equal; so is one that holds a type or a statement as data, or one
made by choice at a type that lets a caller pick the type of what is chosen
or is not pure data (`abstractTruths`). -/

/-- Run `x` in `env` within `hb` thousand heartbeats, counted from now. -/
def runMetaWithin (env : Environment) (hb : Nat) (x : MetaM α) : IO α := do
  let ctx : Core.Context := { fileName := "<rtcheck>", fileMap := default, maxHeartbeats := hb * 1000,
                              initHeartbeats := ← IO.getNumHeartbeats }
  (x.run' {} {}).toIO' ctx { env }

mutual
/-- Whether the binders `xs` are free of propositions and types used as data:
each is a type variable (or a family of types, or a proposition variable,
such as `α : Type` or `p : α → Prop`), or its type mentions no universe, even
after unfolding at its head, and offers no way to make data from a
proposition or a type (`inletFree`). A binder such as `h : α = Prop` or
`f : Prop → α` ties a type variable to propositions, and is refused, and so
is `put : Receiver α` for a structure `Receiver α` with a field
`encode : Prop → α`. -/
partial def bindersPure (cache : IO.Ref (Std.HashMap Expr Bool)) (xs : Array Expr) (depth : Nat) : MetaM Bool := do
  for x in xs do
    let bt ← Meta.inferType x
    if (← Meta.isTypeFormerType bt) then continue
    let hasSort (e : Expr) : Bool := (e.find? (·.isSort)).isSome
    if hasSort bt || hasSort (← Meta.whnfD bt) then return false
    if !(← inletFree cache bt [] (depth + 1)) then return false
  return true

/-- Whether a value of type `t`, given to a definition as an argument, offers
no way to make data from a proposition or a type: no function in it, or in
its fields, takes such an argument and returns data. A proof, a type, a
family of types and a predicate offer none. -/
partial def inletFree (cache : IO.Ref (Std.HashMap Expr Bool)) (t : Expr) (seen : List Expr) (depth : Nat) :
    MetaM Bool := do
  if depth ≥ 64 then return false
  let t ← Meta.withTransparency .all (Meta.whnf t)
  -- A proof offers none, unless it ties a type to a universe (`α = Prop`),
  -- along which `cast` makes data of a proposition, or holds a proof that
  -- does: a structure whose fields are proofs is itself a proposition.
  if (← Meta.isProp t) then return ← proofInletFree cache t seen depth
  if (← Meta.isTypeFormerType t) then return true
  if t.isFVar then return true
  if t.isForall then
    return ← Meta.forallTelescopeReducing t fun xs b => do
      for x in xs do
        if !(← pureType cache (← Meta.inferType x) [] (depth + 1)) then return false
      inletFree cache b seen (depth + 1)
  let .const n us := t.getAppFn | return false
  let args := t.getAppArgs
  match (← getEnv).find? n with
  | some (.quotInfo _) =>
    -- `Quot r` offers what its carrier offers, through `Quot.lift`.
    if n != ``Quot then return false
    match args[0]? with
    | some a => inletFree cache a seen (depth + 1)
    | none => return false
  | some (.inductInfo iv) =>
    if args.size < iv.numParams then return false
    let params := args.extract 0 iv.numParams
    let key := mkAppN (.const n us) params
    if seen.any (· == key) then return true
    for c in iv.ctors do
      let some (.ctorInfo cv) := (← getEnv).find? c | return false
      let cty ← Meta.instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
      let ok ← Meta.forallTelescopeReducing cty fun fields res => do
        -- A constructor that fixes an index to a universe (`only : Tag Prop`):
        -- matching on it tells the definition that a type is `Prop`.
        for i in (res.getAppArgs.extract iv.numParams res.getAppNumArgs) do
          if (i.find? (·.isSort)).isSome || ((← Meta.whnfD i).find? (·.isSort)).isSome then return false
        for f in fields do
          let ft ← Meta.inferType f
          if (← Meta.isProp ft) then
            -- A proof field that ties a type to a universe (`h : α = Prop`).
            if !(← proofInletFree cache ft (key :: seen) (depth + 1)) then return false
            continue
          if !(← inletFree cache ft (key :: seen) (depth + 1)) then return false
        return true
      if !ok then return false
    return true
  | _ => return false

/-- Whether a proof of the proposition `p` offers no way to make data from a
proposition or a type. A proof carries data only through elimination into a
type, which only an inductive proposition allows: so, after unfolding at its
head and through its `∀`s, `p` is not an inductive proposition, or it is one
whose arguments name no universe (`@Eq Type α Prop` names two), whose
constructors fix no index to a universe, and whose constructors' fields are
proofs of the same kind or data whose types name no universe. A proposition
stuck elsewhere, such as `Multiset.Nodup s` at `Quot.lift`, offers none. -/
partial def proofInletFree (cache : IO.Ref (Std.HashMap Expr Bool)) (p : Expr) (seen : List Expr) (depth : Nat) :
    MetaM Bool := do
  if depth ≥ 64 then return false
  let hasSort (e : Expr) : Bool := (e.find? (·.isSort)).isSome
  Meta.forallTelescopeReducing p fun _ body => do
  let p ← Meta.whnfD body
  let .const n us := p.getAppFn | return true
  let some (.inductInfo iv) := (← getEnv).find? n | return true
  let args := p.getAppArgs
  for a in args do
    if hasSort a || hasSort (← Meta.whnfD a) then return false
  if args.size < iv.numParams then return false
  let params := args.extract 0 iv.numParams
  let key := mkAppN (.const n us) params
  if seen.any (· == key) then return true
  for c in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | return false
    let cty ← Meta.instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
    let ok ← Meta.forallTelescopeReducing cty fun fields res => do
      -- A constructor that fixes an index to a universe (`intro : IsProp Prop`).
      for i in (res.getAppArgs.extract iv.numParams res.getAppNumArgs) do
        if hasSort i || hasSort (← Meta.whnfD i) then return false
      for f in fields do
        let ft ← Meta.inferType f
        if (← Meta.isProp ft) then
          if !(← proofInletFree cache ft (key :: seen) (depth + 1)) then return false
        else if hasSort ft || hasSort (← Meta.whnfD ft) then return false
      return true
    if !ok then return false
  return true

/-- Whether a value of type `t` (a type) is pure data. `seen` holds the
inductive types (with their parameters) being looked into, which are assumed
pure while their fields are checked; their indices do not matter, since every
constructor's fields are checked with the indices it gives them. Results are
kept in `cache` for one query: one that rested on an assumption that fails
does not matter, since the whole query then fails. -/
partial def pureType (cache : IO.Ref (Std.HashMap Expr Bool)) (t : Expr) (seen : List Expr) (depth : Nat) :
    MetaM Bool := do
  if depth ≥ 64 then return false
  let t ← Meta.withTransparency .all (Meta.whnf t)
  if let some r := (← cache.get)[t]? then return r
  let r ← pureTypeGo cache t seen depth
  cache.modify (·.insert t r)
  return r

partial def pureTypeGo (cache : IO.Ref (Std.HashMap Expr Bool)) (t : Expr) (seen : List Expr) (depth : Nat) :
    MetaM Bool := do
  if t.isFVar then return true
  if t.isSort then return false
  if t.isForall then
    return ← Meta.forallTelescopeReducing t fun xs b => do
      if !(← bindersPure cache xs (depth + 1)) then return false
      pureType cache b seen (depth + 1)
  let .const n us := t.getAppFn | return false
  let args := t.getAppArgs
  match (← getEnv).find? n with
  | some (.quotInfo _) =>
    -- `Quot r` holds values of its carrier, the first explicit argument.
    -- Other quotient constants (`Quot.lift` and the rest) stuck at a type
    -- are not known to give data.
    if n != ``Quot then return false
    match args[0]? with
    | some a => pureType cache a seen (depth + 1)
    | none => return false
  | some (.inductInfo iv) =>
    if (← Meta.isProp t) then return true
    if args.size < iv.numParams then return false
    let params := args.extract 0 iv.numParams
    let key := mkAppN (.const n us) params
    if seen.any (· == key) then return true
    for c in iv.ctors do
      let some (.ctorInfo cv) := (← getEnv).find? c | return false
      let cty ← Meta.instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
      let ok ← Meta.forallTelescopeReducing cty fun fields _ => do
        for f in fields do
          let ft ← Meta.inferType f
          if (← Meta.isProp ft) then
            -- A proof field that ties a type to a universe (`h : α = Prop`).
            if !(← proofInletFree cache ft (key :: seen) (depth + 1)) then return false
            continue
          if !(← pureType cache ft (key :: seen) (depth + 1)) then return false
        return true
      if !ok then return false
    return true
  | _ => return false
end

/-- Whether a definition of type `ty` may be compared by a proof of equality:
its arguments hold no proposition or type as data, and its values, after its
arguments, are pure data. Decided within `hb` thousand heartbeats; a check
that runs out says no. -/
def valueComparable (env : Environment) (hb : Nat) (ty : Expr) : IO Bool := do
  try
    runMetaWithin env hb do
      let cache ← IO.mkRef {}
      Meta.forallTelescopeReducing ty fun xs b => do
        if !(← bindersPure cache xs 0) then return false
        pureType cache b [] 0
  catch _ => return false

/-! Statements and claims are compared as written (docs/equivalence.md, §3).

The kernel computes: `1 + 1 = 2` and `3 - 1 = 2` are definitionally equal,
and they are different statements. So two statements (or types, or claims,
or values that are or hold statements or types) that differ as written count
as the same only if, besides being definitionally equal, they are written
alike: the same term up to
- a fixed list of notations, unfolded on both sides (`>`, `≥`, `≠`, `¬`,
  `id`, `∘`, coercions from ℕ, `outParam`, `optParam`, `autoParam`,
  `inferInstance`, `inferInstanceAs`), and the projections of structures
  that are not classes;
- `let`s, beta-redexes and eta-redexes, reduced;
- definitions written out. The candidate's own definitions, and the helpers
  the compiler makes, are always replaced by their values. A definition of
  the original module named on the original's side may be replaced by its
  value where the candidate has something else at that place; on the
  candidate's side it is not, or `carColour` would match `7` and `7` would
  match `suitColour`. Two different definitions of the module are different
  things even when their values are equal (`carColour` is not `suitColour`
  because both are 7), unless one is defined as the other.
Proofs and the names of bound variables do not count. Universe levels count,
up to the laws of `max` and `imax`. Instance arguments count by what they
are: with the candidate's definitions and the compiler's helpers written
out, each must be definitionally equal to the other side's with only
instances and reducible definitions unfolded, so an instance written in
place (such as `letI : Add ℕ := ⟨Nat.mul⟩`) does not pass for the usual
one; and the truth values inside the two, with the module's instances and
reducible definitions written out to find them, must be written alike, in
order. -/

/-- The notations unfolded before statements are compared. -/
def notationNames : List Name :=
  [``GT.gt, ``GE.ge, ``Ne, ``Not, ``id, ``Function.comp, ``Nat.cast, ``outParam, ``optParam, ``autoParam,
   ``inferInstance, Name.mkSimple "inferInstanceAs"]

/-- Whether `n` is unfolded as notation: one of `notationNames`, or the
projection of a structure that is not a class (`Prod.fst`, `Subtype.val`). -/
def unfoldsAsNotation (env : Environment) (n : Name) : Bool :=
  notationNames.contains n || (match env.getProjectionFnInfo? n with
    | some p => !p.fromClass
    | none => false)

/-- The value of the definition `n` at the levels `us`, if it is one. -/
def defValue (env : Environment) (n : Name) (us : List Level) : Option Expr :=
  match findK env n with
  | some (.defnInfo v) =>
    if v.levelParams.length == us.length then some (v.value.instantiateLevelParams v.levelParams us) else none
  | _ => none

/-- Unfold everywhere in `e` the notations of `unfoldsAsNotation`, then the
`let`s, then the beta-redexes that leaves, then the eta-redexes. -/
def unfoldNotation (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let e ← Meta.transform e (pre := fun e => do
    if let .const n us := e.getAppFn then
      if unfoldsAsNotation env n then
        if let some v := defValue env n us then
          return .visit (v.beta e.getAppArgs)
    return .continue)
  let e ← Meta.zetaReduce e
  let e ← Core.betaReduce e
  Meta.transform e (pre := fun e => return match e with | .mdata _ b => .visit b | _ => .continue)
    (post := fun e => return .done e.eta)

/-- How a definition at the head of a term is written out: always (the
candidate's own definitions and helpers), as a definition of the original
module (its helpers included), or never (any other constant). -/
inductive Unfold where
  | always | module | never

def unfoldKind (origMod : Name) (env : Environment) (n : Name) : Unfold :=
  if isPrefixed n then .always
  -- Every constant of the original module, the compiler's helpers included:
  -- a name such as `Car.match_1` can be written by the module's author.
  else if moduleOf? env n == some origMod then .module
  else .never

def headKind (origMod : Name) (env : Environment) (e : Expr) : Unfold :=
  match e.getAppFn with
  | .const n _ => unfoldKind origMod env n
  | _ => .never

/-- `e` with the definition at its head replaced by its value, then its
redexes reduced (and with `withNotation` its notations unfolded); none if no
definition is at its head. -/
def unfoldHead (withNotation : Bool) (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let some v := defValue (← getEnv) n us | return none
  let e' := v.beta e.getAppArgs
  if withNotation then return some (← unfoldNotation e')
  return some (← Core.betaReduce (← Meta.zetaReduce e'))

/-- `e` with the candidate's own definitions, and the helpers the compiler
makes, written out everywhere in it (then its notations unfolded). Instance
arguments are compared after this, since comparing them with only instances
unfolded would not open the candidate's definitions. -/
def unfoldAlways (origMod : Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let e ← Meta.transform e (pre := fun e => do
    if headKind origMod env e matches .always then
      if let .const n us := e.getAppFn then
        if let some v := defValue env n us then
          return .visit (v.beta e.getAppArgs)
    return .continue)
  unfoldNotation e

/-- `e` written out, one definition at its head at a time, until its head is
`m`; none if it does not get there. -/
partial def unfoldTo (origMod : Name) (e : Expr) (m : Name) (fuel : Nat := 64) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let some e' ← unfoldHead true e | return none
  match e'.getAppFn with
  | .const n _ =>
    if n == m then return some e'
    if unfoldKind origMod (← getEnv) n matches .never then return none
    unfoldTo origMod e' m (fuel - 1)
  | _ => return none

/-- `e` closed over the binders of `inner` that it needs, with those that
their types need; and those binders. -/
def closeOverUsed (inner : Array Expr) (e : Expr) : MetaM (Expr × Array Expr) := do
  let mut keep : Array Bool := inner.map fun x => e.containsFVar x.fvarId!
  for k in [:inner.size] do
    let i := inner.size - 1 - k
    if keep[i]! then
      let t ← Meta.inferType inner[i]!
      for j in [:i] do
        if t.containsFVar inner[j]!.fvarId! then keep := keep.set! j true
  let used := (inner.zip keep).filterMap fun (x, b) => if b then some x else none
  return (← Meta.mkLambdaFVars used e, used)

def closeOver (inner : Array Expr) (e : Expr) : MetaM Expr := do
  return (← closeOverUsed inner e).1

/-- Whether `e` is a truth value: a proposition, or a `Bool` computed by an
application or named by a definition (not `true` or `false` themselves). -/
def isTruth (e : Expr) : MetaM Bool := do
  if (← Meta.isProp e) then return true
  if !(e.isApp || e.isConst) then return false
  if !(← Meta.whnfR (← Meta.inferType e)).isConstOf ``Bool then return false
  if let .const n _ := e then
    return !((← getEnv).find? n matches some (.ctorInfo _))
  return true

/-- Whether `n` is one of the constructions Lean makes for an inductive type.
Lean makes `casesOn`, `recOn`, `noConfusionType` and `noConfusion` for every
inductive type, and `below`, `ibelow`, `brecOn` and `binductionOn` for a
recursive one only, so a definition of that name is Lean's (a user's
`Car.below` for a type that is not recursive is not). -/
def isOwnConstruction (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s => match env.find? p with
    | some (.inductInfo iv) =>
      ["casesOn", "recOn", "noConfusionType", "noConfusion"].contains s ||
      (iv.isRec && ["below", "ibelow", "brecOn", "binductionOn"].contains s)
    | _ => false
  | _ => false

/-- The constant that stands for the truth value numbered `i` in a term whose
truth values are made variables. No environment has it. -/
def claimBase : Name := Name.mkSimple "_rtcheck_claim"

/-- Whether the variable `x` is a type variable: its type is a universe other
than `Prop`, or a family of types (`F : ℕ → Type`). A family of propositions
(`p : α → Prop`) is not one. -/
def isTypeVar (x : Expr) : MetaM Bool := do
  let xt ← Meta.inferType x
  if !(← Meta.isTypeFormerType xt) then return false
  Meta.forallTelescopeReducing xt fun _ s => return !(← Meta.whnfD s).isProp

/-- Whether `a` and `b` are, after unfolding, two different constructors (or
two different literals), so that no value lies at both. Proofs are never
distinct: `Mark.left` and `Mark.right` are equal, both proofs of `Mark`. -/
def distinctHeads (a b : Expr) : MetaM Bool := do
  -- Two proofs of one proposition are equal, whatever their constructors.
  if (← Meta.isProof a) || (← Meta.isProof b) then return false
  let a ← Meta.whnfD a
  let b ← Meta.whnfD b
  if let (.lit x, .lit y) := (a, b) then return x != y
  let env ← getEnv
  match a.getAppFn, b.getAppFn with
  | .const x _, .const y _ =>
    return x != y && (env.find? x matches some (.ctorInfo _)) && (env.find? y matches some (.ctorInfo _))
  | _, _ => return false

/-- Whether a value of type `t` may hold a value at a type that a caller
picks: `t` is or mentions a type variable, or binds one
(`∀ α : Type, … → α`), or an inductive type it names has a field that is a
type or whose type does, or so does a quotient's carrier. A parameter of an
inductive type counts only through its fields, so `CountAt α`, whose only
field is a `ℕ`, holds nothing at `α`, and only through the constructors that
can build a value at the type's indices (`Row α false` is built only by a
constructor whose field is a `ℕ`), for the type asked about; a type reached
through a field is looked at whole. An index counts whenever it mentions a
type variable. Proofs do not count. Within 64 types deep; deeper counts as
yes. -/
partial def typeVarsIn (t : Expr) (seen : List Expr) (depth : Nat) : MetaM Bool := do
  if depth ≥ 64 then return true
  let t ← Meta.withTransparency .all (Meta.whnf t)
  if (← Meta.isProp t) then return false
  let mentions (e : Expr) : MetaM Bool := do
    for f in (Lean.collectFVars {} e).fvarIds do
      if ← isTypeVar (.fvar f) then return true
    return false
  if t.isForall then
    return ← Meta.forallTelescopeReducing t fun xs b => do
      for x in xs do
        if ← isTypeVar x then return true
        if ← typeVarsIn (← Meta.inferType x) seen (depth + 1) then return true
      typeVarsIn b seen (depth + 1)
  let .const n us := t.getAppFn | mentions t
  let args := t.getAppArgs
  match (← getEnv).find? n with
  | some (.quotInfo _) =>
    match args[0]? with
    | some a => typeVarsIn a seen (depth + 1)
    | none => return true
  | some (.inductInfo iv) =>
    if args.size < iv.numParams then return true
    let indices := args.extract iv.numParams args.size
    for a in indices do
      if ← mentions a then return true
    let params := args.extract 0 iv.numParams
    let key := mkAppN (.const n us) params
    if seen.any (· == key) then return false
    -- Only the type asked about is pruned by its indices. A field may hold
    -- the same family at another index (`Chain α false` holds `Chain α
    -- true`), so a pruned family is not marked seen, and is looked at whole
    -- when a field reaches it.
    let prune := depth == 0 && !indices.isEmpty
    let seen' := if prune then seen else key :: seen
    for c in iv.ctors do
      let some (.ctorInfo cv) := (← getEnv).find? c | return true
      let cty ← Meta.instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
      let hit ← Meta.forallTelescopeReducing cty fun fields r => do
        -- A constructor whose result indices differ from the type's builds
        -- no value of it.
        if prune then
          let ris := r.getAppArgs.extract iv.numParams r.getAppArgs.size
          for (ri, ti) in ris.zip indices do
            if ← distinctHeads ri ti then return false
        for f in fields do
          let ft ← Meta.inferType f
          if (← Meta.isProp ft) then continue
          if ← isTypeVar f then return true
          if ← typeVarsIn ft seen' (depth + 1) then return true
        return false
      if hit then return true
    return false
  | _ => mentions t

/-- Whether a value of type `t` holds a type or a proposition as data: `t`
is, after unfolding, a universe or a function into one (as the type of a
field: `p : Prop`, `T : Type`, `s : α → Prop`), or an inductive type one of
whose constructors has a field, other than a proof, whose type does, or a
function into such a type (`encode : ℕ → Holder`), or a quotient whose
carrier does; or a function given an argument that takes a type or a
proposition, which it may hand one it holds (`run : (Type → ℕ) → ℕ` holds
`T` as `fun o => o T`, and so does `Wrap → ℕ` for a structure `Wrap` with
a field `f : Type → ℕ`, or `[Observe] → ℕ` for a class with that field).
With `give` false, it is whether a value of type `t` takes one: a function
given an argument whose type holds one (`Type → ℕ`), or into a type that
takes one, or a structure with a field that does. A type it takes as a type
parameter, shown in the types of the arguments after it or in the result,
does not count (`pure : {α : Type u} → α → m α`), so `[Monad m] → ℕ` takes
none, and an instance of `MonadFunctor`, whose `monadMap` is given a
function `{β : Type u} → m β → m β`, holds none. Proofs do not count, whatever they could prove, and neither
does a type that unfolds to none of these: a type variable, or a type stuck
at a variable (`Tree.below t`), holds what a caller or the recursion puts
there; with `stuck`, a type stuck at a variable (not a type variable
itself) counts as holding one, since it may. Within
64 types deep; deeper counts as yes. Without `families`, a
family of propositions (a relation, a predicate) does not count, while a
type, a family of types and a proposition do: `HAdd ℕ ℕ ℕ` and `LE ℕ` hold
none, `Inhabited Type` and `Inhabited (Prop × ℕ)` do. -/
partial def holdsStatement (t : Expr) (seen : List Expr) (depth : Nat) (families : Bool := true)
    (underForall : Bool := false) (stuck : Bool := false) (give : Bool := true) : MetaM Bool := do
  if depth ≥ 64 then return true
  let t ← Meta.withTransparency .all (Meta.whnf t)
  if t.isSort then return give && (!t.isProp || families || !underForall)
  if t.isForall then
    return ← Meta.forallTelescopeReducing t fun xs b => do
      -- A function given an argument that takes a type or a proposition may
      -- hand it one it holds (`fun o => o T : (Type → ℕ) → ℕ`), and one given
      -- an argument that holds one takes it (`Type → ℕ` takes a type).
      for i in [:xs.size] do
        let x := xs[i]!
        if (← Meta.isProof x) then continue
        let d ← Meta.inferType x
        -- A type taken as a type parameter, shown in the types of the
        -- arguments after it or in the result (`pure : {α : Type u} → α → m α`),
        -- is not taken as data.
        if !give && (← Meta.isTypeFormerType d) then
          let later ← (xs.extract (i + 1) xs.size).anyM fun y => return (← Meta.inferType y).containsFVar x.fvarId!
          if later || b.containsFVar x.fvarId! then continue
        if ← holdsStatement d seen (depth + 1) families false stuck (!give) then return true
      holdsStatement b seen (depth + 1) families true stuck give
  -- A type variable, or a variable applied, holds what a caller puts there;
  -- a definition or recursor stuck at a variable (`Slot b`) may hold either.
  let .const n us := t.getAppFn | return false
  let args := t.getAppArgs
  match (← getEnv).find? n with
  | some (.quotInfo _) =>
    if n != ``Quot then return false
    match args[0]? with
    | some a => holdsStatement a seen (depth + 1) families false stuck give
    | none => return stuck
  | some (.inductInfo iv) =>
    if (← Meta.isProp t) then return false
    if args.size < iv.numParams then return false
    let params := args.extract 0 iv.numParams
    let key := mkAppN (.const n us) params
    let key := if give then key else mkApp (.const `_rtcheck_takes []) key
    if seen.any (· == key) then return false
    for c in iv.ctors do
      let some (.ctorInfo cv) := (← getEnv).find? c | return true
      let cty ← Meta.instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
      let hit ← Meta.forallTelescopeReducing cty fun fields _ => do
        for f in fields do
          let ft ← Meta.inferType f
          if (← Meta.isProp ft) then continue
          if ← holdsStatement ft (key :: seen) (depth + 1) families false stuck give then return true
        return false
      if hit then return true
    return false
  | _ => return stuck

/-- Whether the library definition `n` makes data by choice: its value, or
the value of a definition it names, names `Classical.choice`. A definition
whose values are proofs, types or decision procedures (`Decidable`) is not
looked into: a decision procedure made by choice is equal to every other one
for the same proposition. Results are kept in `memo`. -/
def usesChoice (memo : IO.Ref (Std.HashMap Name Bool)) (n : Name) : MetaM Bool := do
  if let some r := (← memo.get)[n]? then return r
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut work : Array Name := #[n]
  let mut found := false
  while !work.isEmpty do
    let m := work.back!
    work := work.pop
    if seen.contains m then continue
    seen := seen.insert m
    if m == ``Classical.choice then
      found := true
      break
    match (← memo.get)[m]? with
    | some true => found := true; break
    | some false => continue
    | none => pure ()
    let some ci := env.find? m | continue
    let some v := (match ci with
      | .defnInfo d => some d.value
      | .opaqueInfo o => some o.value
      | _ => none) | continue
    let stop ← try
        Meta.forallTelescopeReducing ci.type fun _ r => do
          if r.isSort then return true
          if (← Meta.isProp r) then return true
          return (← Meta.whnfR r).isAppOf ``Decidable
      catch _ => pure false
    if stop then continue
    for k in v.getUsedConstants do
      if !seen.contains k then work := work.push k
  memo.modify (·.insert n found)
  return found

/-- Whether a value of type `t` holds, in a field or deeper in a field's
fields, a proof that ties a type to a universe (`PLift (β = Type)`). -/
partial def tiesInData (cache : IO.Ref (Std.HashMap Expr Bool)) (t : Expr) (seen : List Expr) (depth : Nat) :
    MetaM Bool := do
  if depth ≥ 16 then return true
  let t ← Meta.withTransparency .all (Meta.whnf t)
  if (← Meta.isProp t) then return !(← proofInletFree cache t [] 0)
  let .const n us := t.getAppFn | return false
  let some (.inductInfo iv) := (← getEnv).find? n | return false
  let args := t.getAppArgs
  if args.size < iv.numParams then return false
  let params := args.extract 0 iv.numParams
  let key := mkAppN (.const n us) params
  if seen.any (· == key) then return false
  for c in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | return true
    let cty ← Meta.instantiateForall (cv.type.instantiateLevelParams cv.levelParams us) params
    let hit ← Meta.forallTelescopeReducing cty fun fields _ => do
      for f in fields do
        if ← tiesInData cache (← Meta.inferType f) (key :: seen) (depth + 1) then return true
      return false
    if hit then return true
  return false

/-- Whether a constant of type `ty` takes an argument through which it may
store, as data, a type or a proposition it is given, though its result type
does not show one: an argument that takes one as data (`encode : Type → β`,
`holdsStatement` with `give` false), or a proof that ties a type to a
universe (`h : β = Type`, along which `cast` makes data of a type), held
in a proposition (`h : Tie β` for a structure `Tie β : Prop` with a field
`eq : β = Type`) or in data (`h : PLift (β = Type)`, `{_u : Unit // β = Type}`)
included (`proofInletFree`, `tiesInData`). Families of propositions do not
count, so `[TopologicalSpace α]`, whose `IsOpen` is one, takes none. -/
def takesInlet (ty : Expr) : MetaM Bool := do
  let cache ← IO.mkRef {}
  Meta.forallTelescopeReducing ty fun xs _ => do
    for x in xs do
      let d ← Meta.inferType x
      if (← Meta.isTypeFormerType d) then continue
      if (← Meta.isProp d) then
        if !(← proofInletFree cache d [] 0) then return true
        continue
      if ← holdsStatement d [] 0 (families := false) (give := false) then return true
      if ← tiesInData cache d [] 0 then return true
    return false

/-- Whether a parameter of type `d` (as written in a function's type) takes a
universe or a family of types or propositions. -/
partial def formerDomain (d : Expr) : Bool :=
  match d.consumeMData with
  | .sort _ => true
  | .forallE _ _ b _ => formerDomain b
  | d => if d.isAppOfArity ``outParam 1 then formerDomain d.appArg!
    else if d.isAppOfArity ``optParam 2 || d.isAppOfArity ``autoParam 2 then formerDomain d.appFn!.appArg!
    else false

/-- Whether the parameters of `f`, for its first `n` arguments, are places
for data. Every field of a constructor is one, a type included
(`PostShape.arg (σ : Type u)` stores `σ`), and its parameters are not. Of a
function named by a constant, a parameter whose type is a type variable
(`default : α`) or anything else but a universe or a family of types or
propositions is one, and so is any argument beyond the parameters written
in its type. A parameter that is a universe or such a family is one only
for a function that is not a projection, and not a definition that can be
written out (`writtenOutHere`, which writes out the ones whose value could
hold what they are given): an instance or an opaque constant, say. For such
a function it is one when it does not occur in the result type, or when the
result type at these arguments holds a type or a proposition
(`holdsStatement`, families of propositions left out): an instance such as
`asDefaultInst (T : Type) : Inhabited Type := ⟨T⟩` can store it, while
`@instHAdd ℕ _ : HAdd ℕ ℕ ℕ` takes it as a type parameter, and so does
`@OfNat.ofNat ℕ 2 _`; a type constructor (`List ℕ`) takes it as a type
parameter too. The arguments of a projection after its structure are given
to the field, a function that may store them, and are places for data. Of
any other function (a variable, say), every parameter is one. -/
def dataPlaces (f : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  let n := args.size
  let .const c us := f | return Array.replicate n true
  let some ci := (← getEnv).find? c | return Array.replicate n true
  if let .ctorInfo cv := ci then
    return (Array.range n).map (· ≥ cv.numParams)
  let ty := ci.type.instantiateLevelParams ci.levelParams us
  let projInfo := (← getEnv).getProjectionFnInfo? c
  let projection := projInfo.isSome
  -- The arguments of a projection after its structure go to the field, a
  -- function that may store them (`@Maker.make m (Fin 2)`).
  let afterStructure : Nat := match projInfo with
    | some pi => pi.numParams + 1
    | none => n
  -- A type built by a type constructor takes its arguments as type
  -- parameters (the `ℕ` of `List ℕ`).
  let isType ← try
      Meta.forallTelescopeReducing (← Meta.inferType (mkAppN f args)) fun _ r => return (← Meta.whnfD r).isSort
    catch _ => pure false
  let definition := ci matches .defnInfo _ &&
    !(isInstanceReducible (← getEnv) c)
  -- The parameters that occur in the result type, when the result type at
  -- these arguments holds no type or proposition.
  let holds ← try
      Meta.forallTelescopeReducing (← Meta.inferType (mkAppN f args)) fun _ r =>
        holdsStatement r [] 0 (families := false) (stuck := true)
    catch _ => pure true
  -- So are they, too, when the function takes an argument through which it
  -- may store one (`forwardTagged (β : Type 1) (encode : Type → β) (T : Type) :
  -- Inhabited (β × Option T) := ⟨(encode T, none)⟩`, `takesInlet`).
  let inlet ← try takesInlet ty catch _ => pure true
  let inResult ← Meta.forallTelescope ty fun xs r => do
    if holds || inlet then return xs.map fun _ => false
    return xs.map fun x => r.containsFVar x.fvarId!
  let inResult := if definition || isType then inResult.map fun _ => true else inResult
  let mut t := ty
  let mut out : Array Bool := #[]
  for i in [:n] do
    match t with
    | .forallE _ d b _ =>
      out := out.push (!formerDomain d || (!projection && !(inResult[i]?.getD true)) || i ≥ afterStructure)
      t := b
    | _ => out := out.push true
  return out

/-- The truth values inside `body`, in the order they are found, each with
its type, and `body` with each replaced, at its place, by the constant
`claimBase.i` applied to the binders inside `body` that it was closed over;
and whether a universe (`Prop`, `Type`, a `Sort`) is written in `body`
outside proofs and truth values. A truth value (`isTruth`), or a part for
which `isSlot` holds, is taken when it mentions no input (`isInput`), whole
and as written: its parts are not looked into. One that mentions an
input is a test on the inputs, and the truth values inside it are taken.
Anywhere else, a constant at the head for which `opens` holds is written out,
to find the truth values inside it. A decision procedure for a truth value
just taken (the instance of an `if` on it, say) is replaced by the classical
one for its placeholder, so that the result stays well typed once the
placeholders are variables; all decision procedures for one proposition are
equal. Proofs are not looked into.

With `valueMode` (the value of a definition, `claimsOf`), three more rules
hold. Data that holds a type or a statement (`holdsStatement`), outside
propositions and functions, instances included, counts as a universe written out
(`Holder.mk (n + 0 = n)`, `Box.mk α` for a structure with a field
`T : Type`): `Eq.ndrec` with the motive `fun b => b.T` can turn it into data
of a type variable, writing no universe. A value made by choice (a
library definition that `usesChoice`, such as `Classical.choose`, applied or
not) whose type may hold a value at a type a caller picks (`typeVarsIn`), or
is not pure data, counts too: at a type variable `α`, a choice can return a
value that holds a statement named in the definition
(`Classical.choose (h : ∃ y : α, HEq y (Holder.mk (n + 0 = n)))`, with `α`
set to `Holder`), and `@Classical.choose` stored unapplied in a structure is
the same choice. And a part that mentions no input, is data and not a
function, and in which one of these is found outside the truth values and
such parts inside it, is taken whole like a truth value and compared as
written: in `([Nat, Bool] : List Type).length + (n + n)` the list's length
is one, and the rest of the value is pure data. A choice whose type lets a
caller pick the type of what is chosen is never taken into such a part:
`Chooser.mk @Classical.choose` mentions no input, but the choice it stores is
made outside it, at whatever type the value gives it.

With `typeSlots` (an instance argument, `truthsIn`), a type, or a family of
types or propositions, given as data (at a parameter that is a place for
data, `dataPlaces`) is taken whole like a truth value: `⟨Fin (1 + 1)⟩ :
Inhabited Type` stores the type `Fin (1 + 1)`. -/
partial def abstractTruths (isInput : FVarId → Bool) (opens : Name → MetaM Bool) (body : Expr)
    (isSlot : Expr → MetaM Bool := fun _ => pure false) (valueMode : Bool := false) (typeSlots : Bool := false)
    (opensTerm : Expr → MetaM Bool := fun _ => pure false) :
    MetaM (Array (Expr × Expr) × Expr × Bool) := do
  let acc ← IO.mkRef (#[] : Array (Expr × Expr))
  let unfolded ← IO.mkRef (0 : Nat)
  let flags ← IO.mkRef (0 : Nat)
  let hard ← IO.mkRef (0 : Nat)
  -- `pureType` keeps, for one query, results that rest on assumptions; so
  -- each query here gets a cache of its own, and only its answer is kept.
  let pureMemo ← IO.mkRef ({} : Std.HashMap Expr Bool)
  let pure? (t : Expr) : MetaM Bool := do
    if let some r := (← pureMemo.get)[t]? then return r
    let r ← pureType (← IO.mkRef {}) t [] 0
    pureMemo.modify (·.insert t r)
    return r
  let holdsMemo ← IO.mkRef ({} : Std.HashMap Expr Bool)
  let holds? (t : Expr) : MetaM Bool := do
    if let some r := (← holdsMemo.get)[t]? then return r
    let r ← holdsStatement t [] 0
    holdsMemo.modify (·.insert t r)
    return r
  let varsMemo ← IO.mkRef ({} : Std.HashMap Expr Bool)
  let typeVars? (t : Expr) : MetaM Bool := do
    if let some r := (← varsMemo.get)[t]? then return r
    let r ← typeVarsIn t [] 0
    varsMemo.modify (·.insert t r)
    return r
  let choiceMemo ← IO.mkRef ({} : Std.HashMap Name Bool)
  let take (inner : Array Expr) (e : Expr) : MetaM (Option Expr) := do
    let (claim, used) ← closeOverUsed inner e
    -- The types of the binders it needs may mention an input.
    if claim.hasAnyFVar isInput then return none
    let i := (← acc.get).size
    acc.modify (·.push (claim, ← Meta.inferType claim))
    return some (mkAppN (.const (.num claimBase i) []) used)
  -- `head`: `e` is the function of an application being looked at, so its
  -- type is not that of a value. `inProp`: `e` lies in a proposition (a
  -- test), where data counts only through what the proposition says.
  let rec go (inner : Array Expr) (e : Expr) (trial : Bool := true) (head : Bool := false)
      (inProp : Bool := false) : MetaM Expr := do
    Core.checkSystem "rtcheck"
    if let .mdata _ b := e then return ← go inner b trial head inProp
    if e.isSort then flags.modify (· + 1)
    if e matches .bvar .. | .sort .. | .lit .. | .mvar .. | .fvar .. then return e
    if (← Meta.isProof e) then return e
    if ((← isTruth e) || (← isSlot e)) && !e.hasAnyFVar isInput then
      if let some x ← take inner e then return x
    let inProp := inProp || (← Meta.isProp e)
    -- A part that mentions no input and holds a type or a statement is
    -- taken whole.
    if valueMode && trial && !head && (e.isApp || e.isConst || e.isProj) && !e.hasAnyFVar isInput then
      let ety ← Meta.inferType e
      if !(← Meta.isTypeFormerType ety) && !(← Meta.whnfD ety).isForall then
        let (claim, _) ← closeOverUsed inner e
        if !claim.hasAnyFVar isInput then
          let saved := (← acc.get).size
          let f0 ← flags.get
          let r ← go inner e false head inProp
          if (← flags.get) == f0 then return r
          acc.modify (·.shrink saved)
          flags.set f0
          if let some x ← take inner e then return x
          flags.modify (· + 1)
          return r
    -- A value whose type shows only data can hold a proposition only by
    -- converting it along an equality of types. The eliminators that do so
    -- write a universe in their motives; `cast`, `Eq.mp` and `Eq.mpr` do not,
    -- so a conversion by them between types that are not both pure data
    -- (`pureType`) counts as a universe written out: a universe under another
    -- name (`Lean.Order.ImplicationOrder` is `Prop`), a family of
    -- propositions (`Set α`), or a structure that holds one.
    if let .const n _ := e.getAppFn then
      if [``cast, ``Eq.mp, ``Eq.mpr].contains n && e.getAppNumArgs ≥ 2 then
        let args := e.getAppArgs
        if !(← pure? args[0]!) || !(← pure? args[1]!) then
          flags.modify (· + 1)
      -- A choice, applied or not: its type, arguments still to come
      -- included, must not let a caller pick the type of what is chosen.
      if valueMode && !head && !(← opens n) && (← usesChoice choiceMemo n) then
        let ety ← Meta.inferType e
        let decision ← Meta.forallTelescopeReducing ety fun _ r => return (← Meta.whnfR r).isAppOf ``Decidable
        if !decision then
          if (← typeVars? ety) then hard.modify (· + 1)
          else if !(← pure? ety) then flags.modify (· + 1)
    -- Data that holds a type or a statement, outside propositions and
    -- functions. An instance counts like any other data: `FormulaSlot.mk p`
    -- for a class `FormulaSlot` with a field `p : Prop` holds `p`.
    if valueMode && !head && !inProp && (e.isApp || e.isConst || e.isProj) then
      let ety ← Meta.inferType e
      if !(← Meta.isTypeFormerType ety) && !(← Meta.whnfD ety).isForall then
        if (← holds? ety) then flags.modify (· + 1)
    if e.isApp || e.isConst then
      let ety ← Meta.whnfR (← Meta.inferType e)
      if ety.isAppOfArity ``Decidable 1 then
        let (cp, used) ← closeOverUsed inner ety.appArg!
        if !cp.hasAnyFVar isInput then
          let cs ← acc.get
          let mut found : Option Nat := none
          for k in [:cs.size] do
            if cs[cs.size - 1 - k]!.1 == cp then
              found := some (cs.size - 1 - k)
              break
          if let some i := found then
            return mkApp (.const ``Classical.propDecidable []) (mkAppN (.const (.num claimBase i) []) used)
    if let .const n _ := e.getAppFn then
      if (← opens n) || (!head && (← opensTerm e)) then
        if let some e' ← unfoldHead false e then
          unfolded.modify (· + 1)
          if (← unfolded.get) > 10000 then throwError "more than 10000 definitions to write out"
          return ← go inner e' false head inProp
    match e with
    | .lam n t b bi =>
      let t' ← go inner t (inProp := inProp)
      Meta.withLocalDecl n bi t fun x => do
        return .lam n t' ((← go (inner.push x) (b.instantiate1 x) (inProp := inProp)).abstract #[x]) bi
    | .forallE n t b bi =>
      let t' ← go inner t (inProp := inProp)
      Meta.withLocalDecl n bi t fun x => do
        return .forallE n t' ((← go (inner.push x) (b.instantiate1 x) (inProp := inProp)).abstract #[x]) bi
    | .letE n t v b nd =>
      let t' ← go inner t (inProp := inProp)
      let v' ← go inner v (inProp := inProp)
      Meta.withLetDecl n t v fun x => do
        return .letE n t' v' ((← go (inner.push x) (b.instantiate1 x) (inProp := inProp)).abstract #[x]) nd
    | .app f a =>
      if !typeSlots then return .app (← go inner f (head := true) (inProp := inProp)) (← go inner a (inProp := inProp))
      let fn := e.getAppFn
      let args := e.getAppArgs
      let places ← dataPlaces fn args
      let mut out ← go inner fn (head := true) (inProp := inProp)
      for i in [:args.size] do
        let x := args[i]!
        if places[i]! && !(← Meta.isProof x) && (← Meta.isTypeFormer x) then
          if let some p ← take inner x then
            out := mkApp out p
            continue
        out := mkApp out (← go inner x (inProp := inProp))
      return out
    | .proj s i x => return .proj s i (← go inner x (inProp := inProp))
    | _ => return e
  let body' ← go #[] body
  return (← acc.get, body', (← flags.get) > 0 || (← hard.get) > 0)

/-- For each truth value of `xs`, the first place where the same one is
written, with its notations unfolded (`unfoldNotation`): one truth value
written at two places is one variable, and so is `decide p` written again as
`id (decide p)`. -/
def firstPlaces (xs : Array Expr) : MetaM (Array Nat) := do
  let ys ← xs.mapM unfoldNotation
  return ys.mapIdx fun i y => (ys.findIdx? (· == y)).getD i

/-- `e` with each placeholder `claimBase.i` replaced by `cs[rep[i]]`. -/
def fillClaims (cs : Array Expr) (rep : Array Nat) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const (.num p i) [] => if p == claimBase then cs[rep[i]?.getD i]? else none
    | _ => none

/-- Whether, inside an instance argument, the application `e` of a library
definition is written out: the definition is not an instance or a
projection, and `e`'s type holds a type or a proposition
(`holdsStatement`), so its value may hold what it was given. Written out,
`Shared.keepFact (Fin (1 + 1)) : Inhabited (Prop × Option (Fin (1 + 1)))`
shows the proposition `Nonempty (Fin (1 + 1))` it stores, and
`Shared.packWith Type (fun T => T) (Fin (1 + 1))` the type. So is one whose
type is stuck at a variable (`mkDep b T : Inhabited (Slot b)`), which may
hold either, and one that takes a type or a family of them that its result
type does not show, which it may keep inside
(`capture (T : Type) : Reader := ⟨fun o => o T⟩`, whose result `Reader` has
a field `run : (Type → ℕ) → ℕ`), or that takes an argument through which it
may store one (`takesInlet`). Others are left as they are. -/
def writtenOutHere (origMod : Name) (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let .const n us := e.getAppFn | return false
  unless unfoldKind origMod env n matches .never do return false
  let some ci := env.find? n | return false
  unless ci matches .defnInfo _ do return false
  if isInstanceReducible env n then return false
  if (env.getProjectionFnInfo? n).isSome then return false
  -- A type or a family taken and not shown in the result type may be kept
  -- inside (`capture (T : Type) : Reader := ⟨fun o => o T⟩`, or
  -- `inject (encode : Type → β) (T : Type) : Inhabited β := ⟨encode T⟩`).
  let hidden ← try
      Meta.forallTelescope (ci.type.instantiateLevelParams ci.levelParams us) fun xs r => do
        for x in xs do
          if (← Meta.isTypeFormerType (← Meta.inferType x)) && !r.containsFVar x.fvarId! then return true
        return false
    catch _ => pure true
  if hidden then return true
  -- One that takes an argument through which it may store a type or a
  -- proposition (`carry (β : Type 1) (T : Type) (h : β = Type) :
  -- Inhabited (β × Option T) := ⟨(cast h.symm T, none)⟩`, `takesInlet`).
  if (← try takesInlet (ci.type.instantiateLevelParams ci.levelParams us) catch _ => pure true) then
    return true
  try holdsStatement (← Meta.inferType e) [] 0 (stuck := true) catch _ => return true

/-- The arguments of `e` that the definition at its head does not use
(`Shared.isCar` in `Shared.k Shared.isCar`, for `k (_ : Bool) : Inhabited ℕ :=
⟨0⟩`): once it is written out, they are no longer there to compare. -/
def droppedArgs (e : Expr) : MetaM (Array Expr) := do
  let .const n us := e.getAppFn | return #[]
  let some v := defValue (← getEnv) n us | return #[]
  let mut out : Array Expr := #[]
  let mut v := v.consumeMData
  for a in e.getAppArgs do
    match v with
    | .lam _ _ b _ =>
      if !b.hasLooseBVar 0 then out := out.push a
      v := b.consumeMData
    | _ => break
  return out

/-- `e` with every library definition that `writtenOutHere` writes out
written out, wherever it occurs outside proofs, truth values (`isTruth`) and
types, which are left as written: they are compared as written, a library
definition by its name, so `⟨Shared.Inhab (Fin 2)⟩` does not pass for
`⟨Shared.Pointed (Fin 2)⟩` when both are `Nonempty (Fin 2)`, nor
`⟨Shared.car.claim⟩` for `⟨Shared.suit.claim⟩`, a proposition reached by a
projection, when both are `True`. Also the arguments the definitions written
out do not use (`droppedArgs`), in the order they are met. -/
def writeOutLibrary (origMod : Name) (e : Expr) : MetaM (Expr × Array Expr) := do
  let count ← IO.mkRef (0 : Nat)
  let dropped ← IO.mkRef (#[] : Array Expr)
  let e ← Meta.transform e (pre := fun x => do
    if x.isApp || x.isConst || x.isProj then
      if (← Meta.isProof x) || (← isTruth x) || (← Meta.isTypeFormer x) then return .done x
    if (← writtenOutHere origMod x) then
      if let some x' ← unfoldHead false x then
        count.modify (· + 1)
        if (← count.get) > 10000 then throwError "more than 10000 definitions to write out"
        let d ← droppedArgs x
        dropped.modify (· ++ d)
        return .visit x'
    return .continue)
  return (e, ← dropped.get)

/-- `e` with the library definitions at its head written out, one at a
time, while what each gives holds no type or proposition (`holdsStatement`)
and it is neither an instance nor a projection (`Shared.emptyAt ℕ :
Inhabited (Option ℕ)` gives `⟨none⟩`); and the arguments they do not use. -/
partial def openPureHead (origMod : Name) (e : Expr) (fuel : Nat := 16) : MetaM (Expr × Array Expr) := do
  if fuel == 0 then return (e, #[])
  let env ← getEnv
  let .const n _ := e.getAppFn | return (e, #[])
  unless unfoldKind origMod env n matches .never do return (e, #[])
  let some ci := env.find? n | return (e, #[])
  unless ci matches .defnInfo _ do return (e, #[])
  if isInstanceReducible env n then return (e, #[])
  if (env.getProjectionFnInfo? n).isSome then return (e, #[])
  if (← try holdsStatement (← Meta.inferType e) [] 0 (stuck := true) catch _ => pure true) then return (e, #[])
  let some e' ← unfoldHead false e | return (e, #[])
  let d ← droppedArgs e
  let (e'', d') ← openPureHead origMod e' (fuel - 1)
  return (e'', d ++ d')

/-- The truth values and the module's named objects inside the instance
argument `e`, with their types, and `e` with them made placeholders
(`abstractTruths`). They may mention the variables `e` lies under. Outside
them, the candidate's definitions and helpers, and the instances of the
original module and its compiler's helpers (`instanceReducible`), are
written out, so the truth values inside a named instance of the module are
found. Any other definition of the module, an `abbrev` included, is a named
object, taken whole and compared as written, so that `⟨SuitType⟩` does not
pass for `⟨CarType⟩` when both are `Fin 7`; and so is a type stored in the
instance as data, so that `⟨Fin (3 - 1)⟩` does not pass for `⟨Fin (1 + 1)⟩`.
A library definition whose value may hold what it was given is written out
too (`writtenOutHere`). -/
def truthsIn (origMod : Name) (e : Expr) (writeOut : Bool := true) : MetaM (Array (Expr × Expr) × Expr) := do
  let env ← getEnv
  let instanceLike (n : Name) : Bool := isInstanceReducible env n
  let (found, e', _) ← abstractTruths (fun _ => false) (fun n => match unfoldKind origMod env n with
      | .always => pure true
      | .module => pure (instanceLike n)
      | .never => pure false) e
      (isSlot := fun x => match x.getAppFn with
        | .const n _ => pure (unfoldKind origMod env n matches .module && !instanceLike n)
        | _ => pure false)
      (typeSlots := writeOut)
      (opensTerm := fun x => if writeOut then writtenOutHere origMod x else pure false)
  return (found, e')

/-- Whether the original's `a` and the candidate's `b`, with their notations
unfolded (`unfoldNotation`), are written alike (see above). Returns the first
place where they are not, as the two parts printed, or none. Both are
compared in the candidate's environment, which holds the original's. -/
partial def alike (origMod : Name) (a b : Expr) : MetaM (Option (String × String)) := do
  Core.checkSystem "rtcheck"
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return none
  let pp (e : Expr) : MetaM String := do
    let s := toString (← Meta.ppExpr e)
    return if s.length > 150 then (s.take 150).toString ++ " …" else s
  let differ : MetaM (Option (String × String)) := do return some (← pp a, ← pp b)
  if (← Meta.isProof a) && (← Meta.isProof b) then return none
  let env ← getEnv
  if headKind origMod env a matches .always then
    if let some a' ← unfoldHead true a then return ← alike origMod a' b
  if headKind origMod env b matches .always then
    if let some b' ← unfoldHead true b then return ← alike origMod a b'
  let headName (e : Expr) : Option Name := match e.getAppFn with | .const n _ => some n | _ => none
  let (na, nb) := (headName a, headName b)
  if na.isNone || na != nb then
    match headKind origMod env a, headKind origMod env b with
    | .module, .module =>
      -- Two different definitions of the module: alike only if one is
      -- defined as the other.
      if let some m := nb then
        if let some a' ← unfoldTo origMod a m then return ← alike origMod a' b
      if let some n := na then
        if let some b' ← unfoldTo origMod b n then return ← alike origMod a b'
      return ← differ
    | .module, _ =>
      -- Only the original's side: were the candidate's written out too,
      -- `carColour` would match `7` and `7` would match `suitColour`.
      if let some a' ← unfoldHead true a then return ← alike origMod a' b
    | _, _ => pure ()
  match a, b with
  | .lit x, .lit y => if x == y then return none else differ
  | .sort u, .sort v => if u.isEquiv v then return none else differ
  | .const n us, .const m vs =>
    if n == m && us.length == vs.length && (us.zip vs).all (fun (u, v) => u.isEquiv v) then return none
    else differ
  | .fvar x, .fvar y => if x == y then return none else differ
  | .proj s i x, .proj s' i' y => if s == s' && i == i' then alike origMod x y else differ
  | .forallE n t body bi, .forallE _ t' body' _ | .lam n t body bi, .lam _ t' body' _ =>
    if let some d ← alike origMod t t' then return some d
    Meta.withLocalDecl n bi t fun x => alike origMod (body.instantiate1 x) (body'.instantiate1 x)
  | .app .., .app .. =>
    let fa := a.getAppFn
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    if xs.size != ys.size then return ← differ
    if let some d ← alike origMod fa b.getAppFn then return some d
    let info ← Meta.getFunInfoNArgs fa xs.size
    for i in [:xs.size] do
      if (info.paramInfo[i]?.map (·.isInstImplicit)).getD false then
        -- Equal with only instances unfolded, and holding the same truth
        -- values: unfolding instances also computes, so `⟨decide (3 - 1 = 2)⟩`
        -- would otherwise pass for `⟨decide (1 + 1 = 2)⟩`.
        let slot : MetaM (Option (String × String)) := do
          return some (s!"the instance {← pp xs[i]!}", s!"the instance {← pp ys[i]!}")
        -- The library definitions that `truthsIn` writes out are written out
        -- first here too, so `Shared.store (Fin 2)` passes for its body
        -- `⟨Fin 2⟩`, and what it stores is then compared as written.
        let x ← unfoldAlways origMod xs[i]!
        let y ← unfoldAlways origMod ys[i]!
        -- Written alike already.
        if x == y then continue
        let (x1, dx1) ← writeOutLibrary origMod x
        let (y1, dy1) ← writeOutLibrary origMod y
        let mut x := x1
        let mut y := y1
        let mut dx := dx1
        let mut dy := dy1
        if !(← Meta.withTransparency .instances (Meta.isDefEq x y)) then
          -- With a library definition at the head written out when what it
          -- gives holds no type or proposition, against a constructor
          -- written out (`Shared.emptyAt ℕ` for `⟨none⟩`), not against
          -- another library definition.
          let ctorHead (e : Expr) : Bool :=
            e.getAppFn.constName?.any fun n => (env.find? n).any (· matches .ctorInfo _)
          let (x2, dx2) ← if ctorHead y then openPureHead origMod x else pure (x, #[])
          let (y2, dy2) ← if ctorHead x then openPureHead origMod y else pure (y, #[])
          let (x3, dx3) ← writeOutLibrary origMod x2
          let (y3, dy3) ← writeOutLibrary origMod y2
          -- Then written alike, not only equal with instances unfolded, which
          -- also unfolds library abbreviations (`⟨numA⟩` for `⟨numB⟩`).
          if (x3 == x && y3 == y) || (← alike origMod x3 y3).isSome then
            return ← slot
          x := x3
          y := y3
          dx := dx ++ dx2 ++ dx3
          dy := dy ++ dy2 ++ dy3
        -- What the definitions written out did not use is compared too: its
        -- truth values and the module's named objects, as written
        -- (`Shared.k Shared.isCar` does not pass for `Shared.k Shared.isSuit`).
        if !dx.isEmpty || !dy.isEmpty then
          let unused (ds : Array Expr) : MetaM (Option (Array Expr)) := do
            try
              let mut acc : Array Expr := #[]
              for d in ds do
                if (← Meta.isProof d) then continue
                let (t, _) ← truthsIn origMod d (writeOut := false)
                acc := acc ++ t.map (·.1)
              return some acc
            catch _ => return none
          let some ux ← unused dx | return ← slot
          let some uy ← unused dy | return ← slot
          if ux.size != uy.size then return ← slot
          for (p, q) in ux.zip uy do
            if let some d ← alike origMod p q then return some d
        let (tx, sx) ← truthsIn origMod x
        let (ty, sy) ← truthsIn origMod y
        if tx.size != ty.size then return ← slot
        for ((p, _), (q, _)) in tx.zip ty do
          if let some d ← alike origMod p q then return some d
        -- The two as functions of their truth values: `(i₁, i₂).2` is not
        -- `(i₁, i₂).1`, though the truth values are found in the same order.
        if !tx.isEmpty then
          let decls := tx.mapIdx fun k (_, ty) => (Name.mkSimple s!"t{k}", fun (_ : Array Expr) => pure ty)
          let places ← firstPlaces (tx.map (·.1))
          let same ← Meta.withLocalDeclsD decls fun cs => do
            try Meta.withTransparency .instances (Meta.isDefEq (fillClaims cs places sx) (fillClaims cs places sy))
            catch _ => pure false
          if !same then return ← slot
      else if let some d ← alike origMod xs[i]! ys[i]! then return some d
    return none
  | _, _ => differ

/-- A claim found in a value: the claim (closed over the binders inside the
value it lies under), its type and that type's universe. -/
structure Claim where
  expr : Expr
  type : Expr
  level : Level
  deriving Inhabited

/-- The claims inside the value `e` of a definition, in the order they are
found, and the value with each claim replaced, at its place, by the
constant `claimBase.i` applied to the binders the claim was closed over.
The inputs are the definition's arguments. A claim is the largest part of
the value that mentions no input and is a truth value (`isTruth`):
`decide (1 + 1 = 2)`, `1 + 1 == 2`, `[1, 2].contains 2`, a proposition or a
`Bool` named by a definition, or `decide (k + 2 = 4)` in
`fun k => decide (k + 2 = 4)` inside a value, which is kept as the claim
`fun k => decide (k + 2 = 4)`. One that mentions an input, such as
`decide (n = 0)` in `fun n => decide (n = 0)`, is a test on the inputs and
not a claim, but the claims inside it are listed. A claim is kept as written,
and its parts are not looked into; any other part of the value that is a
definition of the two modules, or of the candidate, is written out to find
the claims inside it. Proofs are not looked into. A part that mentions no
input, is data and not a function, and names a universe (outside the claims
and such parts inside it) is a claim too, such as
`([Nat, Bool] : List Type).length` (`abstractTruths`, `valueMode`). The last
result says whether a universe is named, or a value made by choice at a type
that may hold a statement, anywhere else. -/
def claimsOf (origMod : Name) (e : Expr) : MetaM (Array Claim × Expr × Bool) := do
  let ty ← Meta.inferType e
  let env ← getEnv
  -- The constructions Lean makes for an inductive type (`Tree.below`,
  -- `Tree.brecOn`, `Tree.casesOn` and the rest) are not written out: their
  -- values name universes for every recursive function over the type, and
  -- the arguments given to them are still looked into.
  let ownConstruction := isOwnConstruction env
  Meta.forallTelescopeReducing ty fun inputs _ => do
    let body ← Core.betaReduce (← Meta.zetaReduce (mkAppN e inputs).headBeta)
    let isInput (f : FVarId) : Bool := inputs.any (·.fvarId! == f)
    let (found, body', sorts) ← abstractTruths isInput
      (fun n => pure (!(unfoldKind origMod env n matches .never) && !ownConstruction n)) body
      (valueMode := true)
    let claims ← found.mapM fun (x, t) => do
      return ({ expr := x, type := t, level := ← Meta.getLevel t } : Claim)
    return (claims, ← Meta.mkLambdaFVars inputs body', sorts)

/-- The strategies, run in this order after both values are unfolded and every
argument is introduced: a label, the tactic, and whether it needs Mathlib
(imported when the search path has it). -/
def equivStrategies : List (String × String × Bool) := [
  ("rfl", "rfl", false),
  ("simp", "simp", false),
  ("omega", "omega", false),
  ("ring", "ring", true),
  ("grind", "grind", false),
  ("exact?", "exact?", false),
  ("congr 1, then rfl or exact? on each part", "congr 1 <;> first | rfl | exact?", false),
  ("congr!, then rfl or exact? on each part", "congr! <;> first | rfl | exact?", true),
  ("simp, then exact?", "simp <;> exact?", false)]

def standardAxioms : List String := ["propext", "Quot.sound", "Classical.choice"]

/-- The axioms listed in Lean's answer `data` to `#print axioms thm`, or none if
it is not that answer. Every listed name must stand alone between commas. -/
def axiomsAnswer (data thm : String) : Option (List String) :=
  let d := data.trimAscii.toString
  if d == s!"'{thm}' does not depend on any axioms" then some []
  else
    let pre := s!"'{thm}' depends on axioms: ["
    if d.startsWith pre && d.endsWith "]" then
      let inner := ((d.drop pre.length).dropEnd 1).toString
      some ((inner.splitOn ",").map (·.trimAscii.toString))
    else none

/-- A file-name-safe tag for a target and the candidate constant tried for it. -/
def equivTag (target cand : Name) : String :=
  let h := hash (target.toString ++ "\x00" ++ cand.toString)
  let hex := String.ofList (Nat.toDigits 16 h.toNat)
  s!"{hex}"

/-- A strategy can renew the inactivity deadline only by finishing. All
proofs for a score draw from the same hard wall budget. The progress counter
has no role in checking proofs or counting successful axiom reports. -/
def runLean (cfg : EquivCfg) (file : System.FilePath) (strategyCount : Nat) : IO (String × String × Bool) := do
  let remaining ← cfg.remainingWallMs.get
  if remaining == 0 || cfg.timeoutMs == 0 then return ("", "", true)
  let progress := cfg.dir / "strategy-progress"
  IO.FS.writeFile progress "0"
  let start ← IO.monoMsNow
  let child ← IO.Process.spawn {
    cmd := "lean", args := #["--json", "-j", "1", "-M", toString cfg.memoryMiB, file.toString], cwd := cfg.dir,
    env := #[("LEAN_PATH", some (cfg.dir.toString ++ ":" ++ cfg.leanPath)),
             ("RTCHECK_PROGRESS", some progress.toString)],
    stdin := .null, stdout := .piped, stderr := .piped }
  let stopped ← IO.mkRef false
  let finished ← IO.mkRef false
  let timer ← IO.asTask (prio := .dedicated) do
    let mut doneCount := 0
    let mut lastProgress := start
    repeat
      if ← finished.get then return
      let now ← IO.monoMsNow
      -- An empty read can coincide with the worker updating the counter.
      let n ← try pure ((← IO.FS.readFile progress).toNat?.getD 0) catch _ => pure 0
      if doneCount < n && n ≤ strategyCount then
        doneCount := n
        lastProgress := now
      if now - start ≥ remaining || now - lastProgress ≥ cfg.timeoutMs then break
      IO.sleep 100
    if ← finished.get then return
    stopped.set true
    try child.kill catch _ => pure ()
  let errTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let out ← child.stdout.readToEnd
  let _ ← child.wait
  let elapsed := (← IO.monoMsNow) - start
  finished.set true
  let _ ← IO.wait timer
  cfg.remainingWallMs.modify (· - elapsed)
  let err := match ← IO.wait errTask with | .ok e => e | .error _ => ""
  return (out, err, ← stopped.get)

/-- Try to prove the original's value `lhs` equal to the candidate's `rhs`
(both of the original's type). Strategies share one import and run in independent command environments. -/
unsafe def runProof (c : Ctx) (cfg : EquivCfg) (oci : ConstantInfo) (cand : Name) (ty lhs rhs : Expr) :
    IO EquivResult := do
  let mkDef (n : Name) (v : Expr) : Declaration :=
    .defnDecl { name := n, levelParams := oci.levelParams, type := ty, value := v,
                hints := .abbrev, safety := .safe }
  let .ok k1 ← kernelAdd c.env.toKernelEnv c.defeqHeartbeats (mkDef `RoundTripEquiv.lhs lhs)
    | return { reason := "the original's value was not accepted as a definition" }
  let .ok k2 ← kernelAdd k1 c.defeqHeartbeats (mkDef `RoundTripEquiv.rhs rhs)
    | return { reason := "the candidate's value is not accepted at the original's type" }
  let k ← cfg.counter.modifyGet fun n => (n, n + 1)
  if k ≥ cfg.maxAttempts then
    return { reason := s!"the limit of {cfg.maxAttempts} equality proofs for one candidate was reached" }
  let tag := equivTag oci.name cand ++ (if c.kernelOnly then "b" else "")
  let modName := Name.mkSimple s!"RoundTripEquiv{tag}"
  -- The module imports what this candidate may use, and nothing that only
  -- another candidate in the same run imports.
  let data ← mkModuleData ((Environment.ofKernelEnv k2).setMainModule modName)
  let imports := cfg.imports.map fun m => ({ module := m } : Import)
  saveModuleData (cfg.dir / s!"{modName}.olean") modName { data with imports }
  -- Each file shows what is proved: the values as the checker prints them,
  -- then as Lean prints them with the notation it has loaded (in the output).
  let pp (e : Expr) : IO String := do
    let f ← runMeta c.env (Meta.ppExpr e)
    let s := toString f
    return if s.length > 4000 then (s.take 4000).toString ++ " …" else s
  let comment (s : String) : Array String := ((s.splitOn "\n").map ("-- " ++ ·)).toArray
  let mathlib ← try let _ ← findOLean `Mathlib.Tactic; pure true catch _ => pure false
  let strategies := equivStrategies.filter fun (_, _, m) => mathlib || !m
  let lvls := if oci.levelParams.isEmpty then "" else ".{" ++ ", ".intercalate (oci.levelParams.map toString) ++ "}"
  let mut header : Array String := #[s!"import {modName}", "import Lean.Elab.Command"]
  if mathlib then header := header.push "import Mathlib.Tactic"
  header := header ++ #["", s!"-- Is the candidate's {oci.name} equal to the original's?", "-- The original's value:"]
    ++ comment (← pp lhs) ++ #["-- The candidate's value:"] ++ comment (← pp rhs)
    ++ #["", "#print RoundTripEquiv.lhs", "#print RoundTripEquiv.rhs",
         "", "set_option Elab.async false", "open Lean Elab Command in",
         "elab \"rt_attempt\" i:num a:command b:command : command => withoutModifyingEnv do",
         "  try", "    elabCommand a", "    elabCommand b", "  finally",
         "    if let some path ← IO.getEnv \"RTCHECK_PROGRESS\" then",
         "      IO.FS.writeFile path (toString (i.getNat + 1))"]
  let mut lines := header
  let mut spans : Array (String × Nat × Nat × Nat) := #[]
  for (label, tac, _) in strategies do
    let i := spans.size
    let first := lines.size + 1
    lines := lines ++ #[s!"rt_attempt {i}", "set_option maxHeartbeats 400000 in",
      s!"theorem RoundTripEquiv.p{i}{lvls} : @RoundTripEquiv.lhs{lvls} = @RoundTripEquiv.rhs{lvls} := by",
      "  delta RoundTripEquiv.lhs RoundTripEquiv.rhs", "  repeat (apply funext; intro)", "  try dsimp only",
      s!"  {tac}", s!"#print axioms RoundTripEquiv.p{i}"]
    spans := spans.push (label, i, first, lines.size)
  let file := s!"Proof{tag}-0"
  IO.FS.writeFile (cfg.dir / s!"{file}.lean") ("\n".intercalate lines.toList ++ "\n")
  let (out, err, stopped) ← runLean cfg (cfg.dir / s!"{file}.lean") spans.size
  let mut log := (out ++ err).replace (cfg.dir.toString ++ "/") "<check>/"
  if !cfg.workDir.isEmpty then log := log.replace (cfg.workDir ++ "/") "<work>/"
  for path in cfg.leanPath.splitOn ":" do
    if !path.isEmpty then log := log.replace (path ++ "/") "<lib>/"
  IO.FS.writeFile (cfg.dir / s!"{file}.out") ((log.take (4 * 1024 * 1024)).toString)
  let mut timeouts := 0
  for (label, i, first, last) in spans do
    -- Lean's messages, one JSON object per line, each with the line it is
    -- about: no error anywhere in the theorem, and Lean's answer to its
    -- #print axioms, listing only standard axioms.
    let mut clean := true
    let mut answer : Option (List String) := none
    for l in out.splitOn "\n" do
      if let .ok j := Json.parse l then
        if let (.ok sev, .ok ln, .ok d) := (j.getObjValAs? String "severity",
            (j.getObjVal? "pos" >>= (·.getObjValAs? Nat "line")), j.getObjValAs? String "data") then
          if sev == "error" && first ≤ ln && ln ≤ last then clean := false
          if ln == last && sev == "information" && answer.isNone then
            answer := axiomsAnswer d s!"RoundTripEquiv.p{i}"
    -- Lean prints the answer only after the theorem, and its messages in
    -- order, so an answer read before the process was stopped still counts.
    if clean then
      if let some axs := answer then
        if axs.all standardAxioms.contains then
          return { proved := some s!"{label} (equiv/{file}.lean)", timeouts }
    if stopped && answer.isNone then timeouts := timeouts + 1
  let files := s!"equiv/Proof{tag}-*.lean"
  if timeouts > 0 then
    return { reason := s!"no strategy proved them equal; the time limit stopped {timeouts} of them, so a faster machine might decide this ({files})", timeouts }
  return { reason := s!"no strategy proved them equal ({files})", timeouts }

/-- The two scores often ask exactly the same question. Share evidence only
for the same target, candidate, type and terms in this replay environment. -/
unsafe def proveEqual (c : Ctx) (cfg : EquivCfg) (oci : ConstantInfo) (cand : Name) (ty lhs rhs : Expr) :
    IO EquivResult := do
  let key := (oci.name, cand, canon ty, canon lhs, canon rhs)
  if let some r := (← cfg.proofs.get)[key]? then return r
  let r ← runProof c cfg oci cand ty lhs rhs
  if r.proved.isSome || r.reason.startsWith "no strategy" then
    cfg.proofs.modify (·.insert key r)
  return r

/-- Whether the original's statement, type or value `a` and the candidate's
`b`, already definitionally equal, are written differently (see above).
Returns how, or none. -/
def writtenDiff (c : Ctx) (a b : Expr) : IO (Option String) := do
  try
    let d ← runMetaWithin c.envMeta c.defeqHeartbeats do
      alike c.origMod (← unfoldNotation a) (← unfoldNotation b)
    return d.map fun (x, y) => s!"the original has `{x}` where the candidate has `{y}`"
  catch e =>
    return some s!"they could not be compared as written ({(toString e).take 200})"

/-- What the claim check found: how the claims differ, or that they match,
with, when there are any, the two values as functions of their claims (see
`claimsDiffer`). -/
inductive ClaimCheck where
  | differ (why : String)
  | same (abstracted : Option (Expr × Expr × Expr × Level))
  /-- The claims match, but a value is not well typed with its claims made
  variables: another part of it depends on one (a proof of it, say). -/
  | tangled
  /-- A value, written out, names a universe outside proofs and claims: it
  can test or build types (`if h : α = Prop then cast h.symm p else …`),
  so it is not pure data, whatever its type says. Or it holds a type or a
  statement as data, or makes a value by choice at a type that lets a caller
  pick the type of what is chosen or is not pure data, which can hold a
  statement the value names. -/
  | typesInside

/-- Compare the claims inside the original's value `ovc` (of type `otype`)
and the candidate's `cv`: the two must have as many claims, and each claim
of one must be written alike with the claim of the other at the same place,
in the order `claimsOf` finds them (see above), and definitionally equal to
it. When they match and there are any, the two values are also given as
functions of their claims, `fun c₀ … cₙ => …` with each claim made a
variable, one variable for each claim however many times it is written (see
`firstPlaces`), of type `∀ c₀ … cₙ, otype` in the universe given:
those must be equal too, so that a value that moves a claim to another place,
such as `Prod.swap (c₀, c₁)` for `(c₀, c₁)`, does not pass. -/
def claimsDiffer (c : Ctx) (lps : List Name) (otype ovc cv : Expr) : IO ClaimCheck := do
  let listed ← try
      pure (Except.ok (← runMetaWithin c.envMeta c.defeqHeartbeats do
        let (oc, ob, os) ← claimsOf c.origMod ovc
        let (cc, cb, cs') ← claimsOf c.origMod cv
        if os || cs' then return (oc, cc, some (none, true))
        if oc.size != cc.size || oc.isEmpty then return (oc, cc, none)
        let decls := oc.mapIdx fun i cl => (Name.mkSimple s!"c{i}", fun (_ : Array Expr) => pure cl.type)
        let ab ← Meta.withLocalDeclsD decls fun cs => do
          let places ← firstPlaces (oc.map (·.expr))
          let so ← Meta.mkLambdaFVars cs (fillClaims cs places ob)
          let sc ← Meta.mkLambdaFVars cs (fillClaims cs places cb)
          let sty ← Meta.mkForallFVars cs otype
          let typed ← try Meta.check so; Meta.check sc; pure true catch _ => pure false
          if !typed then return none
          return some (so, sc, sty, ← Meta.getLevel sty)
        return (oc, cc, some (ab, false))))
    catch e => pure (Except.error (toString e))
  let (oc, cc, ab?) ← match listed with
    | .ok r => pure r
    | .error e => return .differ s!"the claims inside the values could not be listed ({(e.take 200).toString})"
  if let some (_, true) := ab? then return .typesInside
  let same (a b : Claim) : IO Bool := do
    if a.expr == b.expr then return true
    let written ← try
        runMetaWithin c.envMeta c.defeqHeartbeats do
          pure (← alike c.origMod (← unfoldNotation a.expr) (← unfoldNotation b.expr)).isNone
      catch _ => pure false
    if !written then return false
    -- `a.type : Sort a.level`.
    return (← defeq c lps a.level a.type a.expr b.expr) == .yes
  let display (e : Expr) : IO String := do
    let s := toString (← runMeta c.env (Meta.ppExpr e))
    return if s.length > 200 then (s.take 200).toString ++ " …" else s
  for i in [:max oc.size cc.size] do
    match oc[i]?, cc[i]? with
    | some a, some b =>
      if !(← same a b) then
        return .differ s!"the claims inside the values do not match: the original has `{← display a.expr}` where the candidate has `{← display b.expr}`"
    | some a, none =>
      return .differ s!"the claims inside the values do not match: the candidate has nothing for the original's `{← display a.expr}`"
    | none, some b =>
      return .differ s!"the claims inside the values do not match: the original has nothing for the candidate's `{← display b.expr}`"
    | none, none => pure ()
  return match ab? with
    | some (none, _) => .tangled
    | some (some ab, _) => .same (some ab)
    | none => .same none

/-- Whether the implementation of the candidate's partial def `p0` (named
as in the candidate) differs from the original's. Lean runs a partial def's
`_unsafe_rec`, which the kernel never sees, so the two are compared as
written: type and value identical, once each partial def of the candidate is
taken for the original's of the same name; every other partial def that
`p0`'s implementation names, directly or through a helper taken for the
original's on the way, is compared the same way. Returns how they differ, or
none. -/
unsafe def partialDiff (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name)) (p0 : Name) : IO (Option String) := do
  let impl (n : Name) : Name := .str n "_unsafe_rec"
  let mut ex : Std.HashMap Name Name := {}
  let mut partials : NameSet := {}
  for (n, _) in c.exported.toList do
    if let .str q "_unsafe_rec" := n then
      let oq := origNameOf c.origMod q
      -- Structural and well-founded recursion leave an `_unsafe_rec` too,
      -- but the kernel sees their values, which are compared as such: only
      -- a partial def is opaque to the kernel.
      if (findK c.env0 (impl oq)).isSome && (findK c.env0 oq matches some (.opaqueInfo _)) then
        ex := (ex.insert n (impl oq)).insert q oq
        partials := partials.insert q
  -- The partial defs that a renamed constant names, directly or through
  -- the candidate's own constants that are not targets (helpers, whether
  -- or not an earlier comparison took them for the original's), whose
  -- terms are looked through.
  let names (ci : ConstantInfo) : IO (Array Name) := do
    let mut out : Array Name := #[]
    let mut seenRefs : NameSet := {}
    let mut terms := ownTerms ci
    while !terms.isEmpty do
      let e := terms.back!
      terms := terms.pop
      for r in (← refsOf e) do
        if !isPrefixed r || seenRefs.contains r then continue
        seenRefs := seenRefs.insert r
        let q := stripPrefix r
        if let .str q' "_unsafe_rec" := q then
          if partials.contains q' then out := out.push q'
        else if partials.contains q then out := out.push q
        else if !c.targets.contains q then
          match findK c.env r with
          | some h => terms := terms ++ ownTerms h
          | none => if let some h := c.exported[q]? then terms := terms ++ ownTerms (renameCI c.local_ h)
    return out
  let mut todo : Array Name := #[p0]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let p := todo.back!
    todo := todo.pop
    if seen.contains p then continue
    seen := seen.insert p
    let op := origNameOf c.origMod p
    let some (.defnInfo ov) := findK c.env0 (impl op)
      | return some s!"the original's {op} has no implementation to compare"
    let some cu := c.exported[impl p]?
      | return some s!"the candidate's {p} is not a partial def, or its implementation is missing"
    let .defnInfo _ := cu | return some s!"the candidate's {impl p} is not a definition"
    if ov.levelParams.length != cu.levelParams.length then
      return some s!"the implementations of {p} differ in universe parameters"
    let rn := renameCI c.local_ cu
    let (ct, ex1) ← normalizeWith c sref ex (instLevels rn ov.levelParams rn.type)
    let (cval, ex2) ← normalizeWith c sref ex1 (instLevels rn ov.levelParams rn.value!)
    ex := ex2
    if canon ov.type != ct || canon ov.value != cval then
      return some s!"the implementation of {p}, its `_unsafe_rec` (what Lean runs), differs as written from the original's"
    todo := todo ++ (← names rn)
  return none

def stripLambdas : Expr → Expr
  | .lam _ _ b _ => stripLambdas b
  | .mdata _ e => stripLambdas e
  | e => e

def typeVerdict (base : Verdict) (typeIdent : Bool) (typeEq : DefEq) (written : Option String) : Verdict :=
  if typeIdent then { base with status := "identical" }
  else match typeEq with
    | .yes =>
      match written with
      | none => { base with status := "defeq" }
      | some d => { base with note := s!"the types are definitionally equal but written differently: {d}; statements and types are compared as written, up to unfolding definitions" }
    | .budget => { base with note := "definitional equality was not decided within the budget" }
    | .no => { base with note := "the types differ" }

/-- Match the original universe binders in order and specialize extra candidate
binders to zero. Strict comparison checks arity before calling this. -/
def levelsFor (candidate original : ConstantInfo) (e : Expr) : Expr :=
  let levels := original.levelParams.map Level.param ++
    List.replicate (candidate.levelParams.length - original.levelParams.length) Level.zero
  e.instantiateLevelParams candidate.levelParams levels

def sameType (c : Ctx) (params : List Name) (a b : Expr) : IO Bool := do
  if !c.kernelOnly then return false
  let some u ← sortOf c.env0 a | return false
  return (← defeq c params (.succ u) (.sort u) a b) == .yes

/-- Compare an inductive type or structure, together with every type of its
block: all of them pass or none does. Its own type, and each constructor's,
must be identical, or definitionally equal and written alike (`n > 0` for
`0 < n`); then the type is definitionally equal, and its constructors and
recursor stand for the original's. -/
unsafe def compareInductive (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name)) (oci : ConstantInfo)
    (ov cv : InductiveVal) (typeIdent typeDefeq : Bool) (base : Verdict) : IO Verdict := do
  -- The block's types correspond by name, in any order.
  let mut pairs : Array (Name × Name) := #[]
  for o in ov.all do
    match cv.all.find? (stripPrefix · == o) with
    | some k => pairs := pairs.push (o, k)
    | none => return { base with note := "the block of types declared together differs" }
  if ov.all.length != cv.all.length then
    return { base with note := "the block of types declared together differs" }
  let mut ex : Std.HashMap Name Name := {}
  for (o, _) in pairs do
    ex := ex.insert o o
  let mut ok := typeIdent || typeDefeq
  let mut ident := typeIdent
  let mut note := if ok then "" else "the types differ"
  let mut ctorMap : Array (Name × Name) := #[]
  for (o, k) in pairs do
    match findK c.env0 o, findK c.env k with
    | some (.inductInfo ov'), some (.inductInfo cv') =>
      if ov'.numParams != cv'.numParams || ov'.numIndices != cv'.numIndices || ov'.ctors.length != cv'.ctors.length then
        ok := false; note := s!"parameters, indices or constructors of {o} differ"
        continue
      if o != oci.name then
        let (ty, ex') ← normalizeWith c sref ex (levelsFor (.inductInfo cv') oci cv'.type)
        ex := ex'
        if canon ov'.type != ty && !(← sameType c oci.levelParams ov'.type ty) then
          ok := false; note := s!"the type of {o} differs"
      -- A structure's field names are its projections; a constructor's
      -- binder names in another inductive type are bound names only.
      let checkFields := isStructure c.env0 o
      for (oc, cc) in ov'.ctors.zip cv'.ctors do
        match findK c.env0 oc, findK c.env cc with
        | some occi, some ccci =>
          if stripPrefix cc != oc then
            ok := false; note := "constructor names differ"
          let (cty, ex') ← normalizeWith c sref ex (levelsFor ccci oci ccci.type)
          ex := ex'
          let blocked ← blockingRefs c sref cty
          if !blocked.isEmpty && !blocked.all ov.all.contains then
            return { base with status := "blocked", blockedBy := blocked.filter (!ov.all.contains ·) }
          let octy := canon occi.type
          let same ← if octy == cty then pure true else do
            match ← sortOf c.env0 octy with
            | some u =>
              if (← defeq c oci.levelParams (.succ u) (.sort u) octy cty) == .yes then
                if c.kernelOnly then pure true else pure (← writtenDiff c octy cty).isNone
              else pure false
            | none => pure false
          if !same then
            ok := false; note := s!"constructor {oc} differs"
          else if !c.kernelOnly && checkFields && fieldNames ov'.numParams octy != fieldNames cv'.numParams cty then
            ok := false; note := "field names differ"
          else
            if octy != cty then ident := false
            ctorMap := ctorMap.push (stripPrefix cc, oc)
        | _, _ =>
          ok := false; note := "a constructor is missing"
    | _, _ =>
      ok := false; note := s!"{o} is not an inductive type in both"
  if !ok then return { base with note }
  if !ident then
    -- The candidate's constructors and recursors stand for the original's:
    -- their types are definitionally equal, so every term stays well typed.
    -- Other helpers stand for the original's only if identical.
    for (k, o) in ctorMap do
      ex := ex.insert k o
    -- The recursor takes its arguments in the order of the block's types,
    -- so it stands for the original's only when that order is the same.
    if ov.all == cv.all.map stripPrefix then
      for (o, _) in pairs do
        let r := Name.str o "rec"
        if (findK c.env (prefixName ++ r)).isSome && (findK c.env0 r).isSome then ex := ex.insert r r
  -- The helpers resolved above assumed only that the block's types match,
  -- which now holds.
  if ov.levelParams.length == cv.levelParams.length then
    sref.modify fun s => ex.fold (init := s) fun s k v => s.insert k v
  return { base with status := if ident then "identical" else "defeq" }

/-- Compare one target with the candidate constant that answers it. -/
unsafe def compareTarget (c : Ctx) (sref : IO.Ref (Std.HashMap Name Name)) (oci cci : ConstantInfo) :
    IO Verdict := do
  if cci.levelParams.length < oci.levelParams.length ||
      (!c.kernelOnly && cci.levelParams.length != oci.levelParams.length) then
    return { status := "mismatch", levelsMatch := some false, note := "universe parameter count" }
  let otype := canon oci.type
  let ctype ← normalize c sref (levelsFor cci oci cci.type)
  let base : Verdict := { status := "mismatch", binderMatch := some (binderInfos otype == binderInfos ctype),
                          levelsMatch := some true }
  let blocked ← blockingRefs c sref ctype
  if !c.kernelOnly && !blocked.isEmpty then return { base with status := "blocked", blockedBy := blocked }
  let some u ← sortOf c.env0 otype | return { base with note := "the original's type has no universe" }
  let typeIdent := otype == ctype
  let typeEq : DefEq ← if typeIdent then pure .yes else defeq c oci.levelParams (.succ u) (.sort u) otype ctype
  let written ← if c.kernelOnly || typeIdent || typeEq != .yes then pure none else writtenDiff c otype ctype
  let tv := typeVerdict base typeIdent typeEq written
  let wrongKind : Verdict := { base with note := s!"{withArticle (kindName cci)} in place of {withArticle (kindName oci)}" }
  match oci, cci with
  | .inductInfo ov, .inductInfo cv => compareInductive c sref oci ov cv typeIdent (tv.status == "defeq") base
  | .inductInfo _, _ => return wrongKind
  | _, .inductInfo _ | _, .ctorInfo _ | _, .recInfo _ | _, .quotInfo _ => return wrongKind
  | _, _ =>
    let isProp ← match oci with
      | .thmInfo _ => pure true
      | _ => runMeta c.env0 (Meta.isProp otype)
    -- A proposition's proofs are all equal, so its value is not compared and
    -- any constant may answer it; axioms are caught by S3.
    if isProp then return tv
    match oci, cci with
    | .defnInfo ov, .defnInfo cv =>
      -- A value that is `sorry` was not delivered, whatever the type.
      if (stripLambdas cv.value).isAppOf ``sorryAx then
        return { base with status := "dropped", note := "the value is sorry" }
      if tv.status == "mismatch" then return tv
      let cv' ← normalize c sref (levelsFor cci oci cv.value)
      let blockedV ← blockingRefs c sref cv'
      if !c.kernelOnly && !blockedV.isEmpty then return { base with status := "blocked", blockedBy := blockedV }
      let ovc := canon ov.value
      let valIdent := ovc == cv'
      if typeIdent && valIdent then return { base with status := "identical" }
      if valIdent then return { base with status := "defeq" }
      -- A value that is not pure data (`valueComparable`) is or holds a
      -- statement or a type, and is compared as written, like a theorem's
      -- statement. Values of pure data that differ as written must use the
      -- same claims (truth values that mention no input), up to definitional
      -- equality: inside a value a claim counts only by whether it is true,
      -- so two different true claims would otherwise pass.
      if c.kernelOnly then
        if (← defeq c oci.levelParams u otype ovc cv') == .yes then return { base with status := "defeq" }
        let some cfg := c.equiv | return base
        let r ← proveEqual c cfg oci cci.name otype ovc cv'
        if let some how := r.proved then return { base with status := "proven_equal", note := how }
        return { base with note := r.reason }
      let comparable ← valueComparable c.env0 c.defeqHeartbeats otype
      let claimNote (why : String) : Verdict :=
        { base with note := why ++ "; a claim inside a value is compared as written only" }
      let valEq : DefEq ← defeq c oci.levelParams u otype ovc cv'
      let why := if valEq == .budget then "definitional equality of the values was not decided within the budget"
        else "the values are not definitionally equal"
      let asWritten : IO Verdict := do
        if valEq == .yes then
          if let some d ← writtenDiff c ovc cv' then
            return { base with note := s!"the values are definitionally equal but written differently: {d}; a value that is or holds a statement or a type is compared as written, up to unfolding definitions" }
          return { base with status := "defeq" }
        return { base with note := why ++ "; a value that is or holds a statement or a type is compared as written only" }
      if !comparable then return ← asWritten
      match ← claimsDiffer c oci.levelParams otype ovc cv' with
      | .typesInside => asWritten
      | .differ w =>
        return claimNote (if valEq == .yes then "the values are definitionally equal but " ++ w else why ++ ", and " ++ w)
      | .tangled =>
        -- Compared as written instead, the strictest comparison there is.
        let w ← asWritten
        if w.status == "defeq" then return w
        return { base with note := (if valEq == .yes then "the values are definitionally equal" else why) ++ " and use the same claims, but other parts of the values depend on the claims (a proof of one, say), so the values could not be compared as functions of the claims inside them" }
      | .same ab =>
        -- With claims, the values must be equal as functions of them:
        -- definitionally, or by a proof.
        let (ty, lhs, rhs) := match ab with
          | some (so, sc, sty, _) => (sty, so, sc)
          | none => (otype, ovc, cv')
        let asFunctions := if ab.isSome then " as functions of the claims inside them" else ""
        if valEq == .yes then
          match ab with
          | none => return { base with status := "defeq" }
          | some (so, sc, sty, lvl) =>
            if (← defeq c oci.levelParams lvl sty so sc) == .yes then return { base with status := "defeq" }
        let why' := if valEq == .yes then "the values are definitionally equal and use the same claims, but are not shown equal" ++ asFunctions
          else if ab.isSome then why ++ "; compared" ++ asFunctions
          else why
        let some cfg := c.equiv | return { base with note := why' }
        let r ← proveEqual c cfg oci cci.name ty lhs rhs
        match r.proved with
        | some how =>
          let what := if ab.isSome then "for every input and every value of the claims inside it" else "for every input"
          return { base with status := "proven_equal", equivTimeouts := r.timeouts,
                             note := s!"proved equal to the original {what}, by {how}" }
        | none => return { base with note := why' ++ "; " ++ r.reason, equivTimeouts := r.timeouts }
    | .defnInfo _, .opaqueInfo _ =>
      return { base with note := "an opaque constant in place of a definition (a partial def, or a def whose termination proof failed): it has no value to compare" }
    | .opaqueInfo _, .opaqueInfo _ =>
      if tv.status == "mismatch" then return tv
      if c.kernelOnly then
        let lhs := mkConst oci.name (oci.levelParams.map Level.param)
        let rhs := levelsFor cci oci (mkConst cci.name (cci.levelParams.map Level.param))
        if (← defeq c oci.levelParams u otype lhs rhs) == .yes then return tv
        return { base with note := "opaque values are not definitionally equal" }
      -- A partial def is an opaque constant to the kernel, and Lean runs its
      -- `_unsafe_rec`: compared as written.
      let origPartial := (findK c.env0 (.str oci.name "_unsafe_rec")).isSome
      let candPartial := (c.exported[Name.str (stripPrefix cci.name) "_unsafe_rec"]?).isSome
      if !origPartial && !candPartial then return tv
      if !origPartial then
        return { base with note := "a partial def in place of an opaque constant that is not one" }
      match ← partialDiff c sref (stripPrefix cci.name) with
      | none => return tv
      | some d => return { base with note := s!"{d}; a partial def's implementation is compared as written only" }
    | .axiomInfo _, .axiomInfo _ => return tv
    | _, _ => return wrongKind

/-- Whether `t` is a universe, or a function type into one. -/
def endsInSort : Expr → Bool
  | .sort _ => true
  | .forallE _ _ b _ => endsInSort b
  | .mdata _ b => endsInSort b
  | _ => false

/-- Whether an instance's name is one Lean made (`instInhabitedNat`), not one
the module gave it. Only such an instance is matched by type. -/
def autoNamedInstance (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "inst"
  | _ => false

structure St where
  sref : IO.Ref (Std.HashMap Name Name)
  done : IO.Ref (Std.HashMap Name (Option Name × Verdict))
  inProgress : IO.Ref NameSet
  used : IO.Ref NameSet
  local_ : NameSet
  accepted : NameSet
  pool : Array Name
  /-- The rebuild's private and other internal constants the kernel accepted,
  which the search does not take but which may be the instance. -/
  hidden : Array Name := #[]
  kinds : Std.HashMap Name String
  rejected : Array (Name × String × Bool)

/-- Compare target `name`, after the targets its candidate's terms refer to. -/
unsafe def visit (c : Ctx) (st : St) (name : Name) : IO Unit := do
  if (← st.done.get).contains name || (← st.inProgress.get).contains name then return
  st.inProgress.modify (·.insert name)
  let some oci := findK c.env0 name | throw <| IO.userError s!"original constant missing: {name}"
  let kind := st.kinds[name]?.getD ""
  let passes (v : Verdict) : Bool := v.status == "identical" || v.status == "defeq" || v.status == "proven_equal"
  -- Shown not delivered: missing, its statement replaced by sorry, or
  -- rejected by the kernel for a reason other than the grader's budget.
  let undelivered (v : Verdict) : Bool := !v.ambiguous &&
    (v.status == "missing" || v.status == "dropped" || (v.status == "kernel_rejected" && !v.budget))
  let visitDeps (cn : Name) : IO Unit := do
    if let some cci := findK c.env (prefixName ++ cn) then
      let mut terms := comparedTerms (findK c.env) cci
      if cci matches .opaqueInfo _ then
        if let some u := c.exported[Name.str cn "_unsafe_rec"]? then
          terms := terms ++ ownTerms (renameCI c.local_ u)
      for o in (← targetsReached c st.sref terms false) do
        if o != name then visit c st o
  let judge (cn : Name) : IO Verdict := do
    if !st.accepted.contains cn then
      let (why, budget) := (st.rejected.find? (·.1 == cn)).map (·.2) |>.getD ("", false)
      return { status := "kernel_rejected", note := (why.take 300).toString, budget }
    match findK c.env (prefixName ++ cn) with
    | none => return { status := "kernel_rejected" }
    | some cci =>
      let dropped := cci.type.hasSorry || (match cci with
        | .inductInfo v => v.ctors.any fun k => (findK c.env k).any (·.type.hasSorry)
        | _ => false)
      if dropped then return { status := "dropped", note := "sorry in the statement" }
      if c.kernelOnly then
        let axs ← axiomsOf c.env cci.name
        if !axs.all (fun a => standardAxioms.contains a.toString) then
          return { status := "mismatch", note := "nonstandard axioms" }
      compareTarget c st.sref oci cci
  -- Whether the candidate constant `ci` has the original's type.
  let typeMatches (ci : Name) : IO Bool := do
    let some cc := findK c.env (prefixName ++ ci) | return false
    if cc.levelParams.length < oci.levelParams.length ||
        (!c.kernelOnly && cc.levelParams.length != oci.levelParams.length) then return false
    let cty := levelsFor cc oci cc.type
    let ct ← normalize c st.sref cty
    let otype := canon oci.type
    if ct == otype then return true
    let some u ← sortOf c.env0 otype | return false
    if (← defeq c oci.levelParams (.succ u) (.sort u) otype ct) == .yes then return true
    -- With the candidate's own definitions written out, so that a type named
    -- through one (`def LocalBox := Box ℕ`) is matched to the original's
    -- (`Box ℕ`) once its parts are.
    let some cty' ← (try some <$> runMetaWithin c.envMeta c.defeqHeartbeats (unfoldAlways c.origMod cty)
      catch _ => pure none) | return false
    if cty' == cty then return false
    let ct' ← normalize c st.sref cty'
    if ct' == otype then return true
    return (← defeq c oci.levelParams (.succ u) (.sort u) otype ct') == .yes
  let unnamed := kind == "instance" && autoNamedInstance name
  -- The targets the instance's type names, directly or through the
  -- original module's other constants, are compared first, so that the
  -- candidate's types can be matched to them whatever the order of the
  -- targets (`RT.Box` before `instInhabitedBoxNat`).
  if unnamed then
    let mut todo := oci.type.getUsedConstants
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let o := todo.back!
      todo := todo.pop
      if seen.contains o then continue
      seen := seen.insert o
      if o == name then continue
      if c.targets.contains o then
        visit c st o
      else if moduleOf? c.env0 o == some c.origMod then
        if let some k := findK c.env0 o then
          todo := todo ++ k.type.getUsedConstants
          -- The value of a type the module defines (`def LocalBox := Box ℕ`).
          if endsInSort k.type then
            if let some v := k.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
  let mut cname? : Option Name := if st.local_.contains name then some name else none
  -- A constant of another type under an unnamed instance's generated name is
  -- not the instance (`def instInhabitedBoxNat : ℕ := sorry` beside the
  -- instance under a name of its own): the instance is looked for by type,
  -- and the constant under the name is judged only if none is found.
  let mut misnamed : Option Name := none
  if unnamed then
    if let some cn := cname? then
      if !(← typeMatches cn) then
        misnamed := some cn
        cname? := none
  let undecide (v : Verdict) (why : String) : Verdict :=
    { v with ambiguous := true, note := v.note ++ (if v.note.isEmpty then "" else "; ") ++ why }
  let mut verdict : Verdict := { status := "missing" }
  if let some cn := cname? then
    visitDeps cn
    verdict ← judge cn
    -- Under a name Lean made, a constant of the instance's type is taken for
    -- it. When it fails and another of its type passes, which of the two the
    -- rebuild registers is not seen for sure, so the result is not decided
    -- either way: `def instInhabitedBoxNat : Inhabited (Box ℕ) := sorry` may
    -- sit beside the instance under a name of its own, and a changed
    -- instance under the name beside a definition that keeps the
    -- original's value.
    if unnamed && !passes verdict then
      let mut others := 0
      let mut delivered := false
      for ci in st.pool do
        if ci == cn || (← st.used.get).contains ci then continue
        if !(← typeMatches ci) then continue
        visitDeps ci
        others := others + 1
        let v ← judge ci
        if passes v then
          verdict := undecide verdict
            s!"another constant of its type, {ci}, passes, and which one the rebuild registers is not seen"
          break
        if !undelivered v then delivered := true
      -- Others of its type that fail too: the one Lean registers may be any
      -- of them (`def instRule : Rule := sorry` beside a faithful instance
      -- under a name of its own that is only not decided). When every one
      -- of them is shown not delivered, so is the instance.
      if delivered && !verdict.ambiguous then
        verdict := undecide verdict
          s!"{others + 1} constants have its type and none passes, and which one the rebuild registers is not seen"
  else if unnamed then
    -- An unnamed instance is matched by type to an unused candidate
    -- constant. Every constant whose type matches is tried, and the first
    -- that passes is taken. When none passes, the result is that of the
    -- only one, and is not decided when there are several and one of them is
    -- delivered, since which one the rebuild registers is not seen for sure.
    -- An instance the module
    -- named is matched by its name, like any other declaration.
    let mut fallback : Option (Name × Verdict) := none
    let mut tried := 0
    let mut delivered := false
    for ci in st.pool do
      if (← st.used.get).contains ci then continue
      if !(← typeMatches ci) then continue
      visitDeps ci
      tried := tried + 1
      let v ← judge ci
      if passes v then
        cname? := some ci
        verdict := v
        fallback := none
        break
      if !undelivered v then delivered := true
      if fallback.isNone then fallback := some (ci, v)
    if let some (ci, v) := fallback then
      cname? := some ci
      -- When every one is shown not delivered, so is the instance.
      verdict := if tried > 1 && delivered then undecide v s!"{tried} constants have its type and none passes" else v
    if cname?.isNone then
      if let some cn := misnamed then
        visitDeps cn
        cname? := some cn
        verdict ← judge cn
  -- Shown not delivered by every constant the search takes: still not
  -- decided when the rebuild has another constant that may be the instance,
  -- one the kernel rejected for the grader's budget (the search takes only
  -- accepted ones) or a private one of its type.
  if unnamed && undelivered verdict then
    if st.rejected.any (fun (n, _, b) => b && !c.targets.contains n) then
      verdict := undecide verdict "a constant the kernel rejected for the grader's budget may be the instance"
    else
      for ci in st.hidden do
        if some ci == cname? then continue
        if ← typeMatches ci then
          verdict := undecide verdict s!"the constant {ci}, which the search does not take, has its type"
          break
  if passes verdict && !verdict.ambiguous then
    if let some cn := cname? then
      if st.accepted.contains cn &&
          (findK c.env (prefixName ++ cn)).any (·.levelParams.length == oci.levelParams.length) then
        st.sref.modify (·.insert cn name)
      st.used.modify (·.insert cn)
  st.done.modify (·.insert name (cname?, verdict))
  st.inProgress.modify (·.erase name)

/-- Check one candidate. -/
unsafe def checkOne (env0 : Environment) (origMod : Name) (tlist : Array Json) (heartbeats defeqHb : Nat)
    (equivTimeoutS equivAttempts equivMemory : Nat) (job : Json) : IO Json := do
  let exportPath ← IO.ofExcept (job.getObjValAs? String "export")
  let roots ← IO.ofExcept (job.getObjValAs? (Array String) "allowed_roots")
  let allowed := importClosure env0 ((roots.map String.toName).push `Init)
  let reportPath ← IO.ofExcept (job.getObjValAs? String "report")
  let h ← IO.FS.Handle.mk exportPath .read
  let exported ← Export.parseStream (IO.FS.Stream.ofHandle h)
  let report ← IO.ofExcept (Json.parse (← IO.FS.readFile reportPath))
  let exported ← IO.ofExcept <| restoreBinders exported report

  let local_ : NameSet := exported.constOrder.foldl (init := {}) fun s n => s.insert n

  -- Add, renamed, one declaration or block at a time, so that one rejected
  -- constant does not hide the rest.
  let mut kenv := env0.toKernelEnv
  let mut rejected : Array (Name × String × Bool) := #[]
  let mut budgeted : NameSet := {}
  let mut decls : Array Declaration := #[]
  let mut skipped : Array Name := #[]
  let mut done : NameSet := {}
  for n in exported.constOrder do
    if done.contains n then continue
    let some ci := exported.constMap[n]? | continue
    match ci with
    | .ctorInfo _ | .recInfo _ => continue
    | _ => pure ()
    let mut members : Array Name := #[n]
    -- The names a rejection is recorded under: every type of a block.
    let mut heads : Array Name := #[n]
    if let .inductInfo iv := ci then
      if !iv.all.contains n || !iv.all.all (fun m => exported.constMap[m]?.any (· matches .inductInfo _)) then
        rejected := rejected.push (n, "an inductive type whose block does not list it, or lists a constant that is not an inductive type", false)
        done := done.insert n
        continue
      members := iv.all.toArray
      heads := iv.all.toArray
      for m in exported.constOrder do
        if let some cm := exported.constMap[m]? then
          match cm with
          | .ctorInfo cv => if iv.all.contains cv.induct then members := members.push m
          | .recInfo rv => if rv.all.any iv.all.contains then members := members.push m
          | _ => pure ()
    let mut group : Array ConstantInfo := #[]
    let mut lacking := false
    let mut unsafeOrPartial := false
    for m in members do
      done := done.insert m
      match exported.constMap[m]? with
      | some cm =>
        if cm.isUnsafe || cm.isPartial then unsafeOrPartial := true
        group := group.push (renameCI local_ cm)
      | none => lacking := true
    if unsafeOrPartial then
      skipped := skipped ++ members
      continue
    if lacking then
      rejected := rejected ++ heads.map (·, "the export lacks part of the block", false)
      continue
    let foreign ← foreignRefs env0 allowed group
    if !foreign.isEmpty then
      let what := ", ".intercalate (foreign.toList.take 5 |>.map toString)
      rejected := rejected ++ heads.map (·, s!"refers to constants outside the modules the candidate may use: {what}", false)
      continue
    match ← addGroup kenv heartbeats budgeted group with
    | .ok (k, d) =>
      kenv := k
      decls := decls.push d
    | .error (msg, b) =>
      rejected := rejected ++ heads.map (·, s!"while adding {n}: {msg}", b)
      if b then budgeted := group.foldl (init := budgeted) fun s ci => s.insert ci.name
  let env := Environment.ofKernelEnv kenv
  -- The same declarations, already checked, added again so that Lean's
  -- meta-level code can find them (it does not look at constants added to a
  -- kernel environment), for the claim check of S2b″.
  let envMeta := decls.foldl (init := env0) fun e d =>
    match rt_meta_add_unchecked_fn e d with
    | .ok e' => e'
    | .error _ => e
  let accepted : NameSet := exported.constOrder.foldl (init := {}) fun s n =>
    if (findK env (prefixName ++ n)).isSome then s.insert n else s

  let targetNames : NameSet := tlist.foldl (init := {}) fun s t =>
    match t.getObjValAs? String "name" with | .ok n => s.insert n.toName | .error _ => s
  let kinds : Std.HashMap Name String := tlist.foldl (init := {}) fun m t =>
    match t.getObjValAs? String "name", t.getObjValAs? String "kind" with
    | .ok n, .ok k => m.insert n.toName k
    | _, _ => m
  -- Candidate constants that may answer an unnamed instance by type.
  -- A name is not enough to set a constant aside: an author may name an
  -- instance `Restored.match_1`. The search matches by type, which a
  -- compiler's helper does not have.
  let pool := exported.constOrder.filter fun n =>
    !targetNames.contains n && !n.isInternal && accepted.contains n &&
    !(exported.constMap[n]?.any fun ci => ci matches .ctorInfo _ | .recInfo _)
  let hidden := exported.constOrder.filter fun n =>
    !targetNames.contains n && n.isInternal && accepted.contains n &&
    !(exported.constMap[n]?.any fun ci => ci matches .ctorInfo _ | .recInfo _)
  -- The proven-equal tier runs when the job names a folder for its proofs.
  let equiv ← match job.getObjValAs? String "equiv_dir" with
    | .ok d =>
      IO.FS.createDirAll d
      pure (some { dir := d, leanPath := (← IO.getEnv "LEAN_PATH").getD "", timeoutMs := equivTimeoutS * 1000,
                   remainingWallMs := ← IO.mkRef (equivTimeoutS * 1000 * equivAttempts),
                   maxAttempts := equivAttempts, memoryMiB := equivMemory,
                   proofs := ← IO.mkRef {}, workDir := (job.getObjValAs? String "work_dir").toOption.getD "",
                   imports := #[`Init, origMod] ++ roots.map String.toName, counter := ← IO.mkRef 0 : EquivCfg })
    | .error _ => pure none
  let ctx : Ctx := { env, env0, envMeta, origMod, targets := targetNames, defeqHeartbeats := defeqHb, equiv,
                     exported := exported.constMap, local_ }
  let st : St := { sref := ← IO.mkRef {}, done := ← IO.mkRef {}, inProgress := ← IO.mkRef {},
                   used := ← IO.mkRef {}, local_, accepted, pool, hidden, kinds, rejected }
  for t in tlist do
    visit ctx st (← IO.ofExcept (t.getObjValAs? String "name")).toName

  let ks := { st with sref := ← IO.mkRef {}, done := ← IO.mkRef {}, inProgress := ← IO.mkRef {},
                       used := ← IO.mkRef {} }
  let ke ← equiv.mapM fun cfg => do
    return { cfg with counter := ← IO.mkRef 0, remainingWallMs := ← IO.mkRef (cfg.timeoutMs * cfg.maxAttempts) }
  for t in tlist do
    visit { ctx with kernelOnly := true, equiv := ke } ks (← IO.ofExcept (t.getObjValAs? String "name")).toName
  let kernelRows ← ks.done.get
  let standard : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let doneMap ← st.done.get
  let mut rows : Array Json := #[]
  for t in tlist do
    let name := (← IO.ofExcept (t.getObjValAs? String "name")).toName
    let kind ← IO.ofExcept (t.getObjValAs? String "kind")
    let some oci := findK env0 name | throw <| IO.userError s!"original constant missing: {name}"
    let (cname?, verdict) := doneMap[name]?.getD (none, { status := "missing" })
    -- A verdict marked ambiguous stands, but does not pass (`Verdict`).
    let statementPass := (verdict.status == "identical" || verdict.status == "defeq" || verdict.status == "proven_equal")
      && !verdict.ambiguous
    -- Correct: shown to be the same. Wrong: not delivered (missing, its
    -- statement replaced by sorry, or rejected by the kernel). Anything else
    -- was delivered but not shown to be the same: not decided.
    -- Two exceptions keep "wrong" for what was shown not delivered: a kernel
    -- rejection caused by the grader's own budget, and an instance with a
    -- name Lean made (`inst…`) for which no constant of its type was found
    -- (one of another type may have been meant), are not decided. An
    -- instance the module names is missing like any other declaration.
    let budget := verdict.status == "kernel_rejected" && verdict.budget
    let outcome := if statementPass then "correct"
      else if budget || verdict.ambiguous || (verdict.status == "missing" && kind == "instance" && autoNamedInstance name) then "not_decided"
      else if ["missing", "dropped", "kernel_rejected"].contains verdict.status then "wrong"
      else "not_decided"
    let mut candAxioms : Array Name := #[]
    let mut candMods : Array String := #[]
    if let some cn := cname? then
      if accepted.contains cn then
        candAxioms ← axiomsOf env (prefixName ++ cn)
        if let some cci := findK env (prefixName ++ cn) then
          candMods ← mathlibModules env (termsOf (findK env) cci)
    let origAxioms ← axiomsOf env0 name
    let origMods ← mathlibModules env0 (termsOf (findK env0) oci)
    let (_, kv) := kernelRows[name]?.getD (none, { status := "missing" })
    let kernelPass := !kv.ambiguous && ["identical", "defeq", "proven_equal"].contains kv.status
    let fullPass := statementPass && candAxioms.all standard.contains && rejected.isEmpty
    let elabSt := match cname? with
      | some cn => elabStatus exported.constMap exported.constOrder cn
      | none => "missing"
    rows := rows.push <| Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson kind),
      ("candidate", toJson (cname?.map Name.toString)),
      ("status", toJson verdict.status),
      ("outcome", toJson outcome),
      ("elaboration_status", toJson elabSt),
      ("binder_match", toJson verdict.binderMatch),
      ("levels_match", toJson verdict.levelsMatch),
      ("blocked_by", jsonOfNames verdict.blockedBy),
      ("note", toJson verdict.note),
      ("equiv_timeouts", toJson verdict.equivTimeouts),
      ("axioms", jsonOfNames candAxioms),
      ("original_axioms", jsonOfNames origAxioms),
      ("mathlib_modules", toJson candMods),
      ("original_mathlib_modules", toJson origMods),
      ("statement_pass", toJson statementPass),
      ("kernel_pass", toJson kernelPass), ("kernel_note", toJson kv.note),
      ("full_pass", toJson fullPass)]

  return Json.mkObj [
    ("original_module", toJson origMod.toString),
    ("candidate_constants", toJson exported.constOrder.size),
    ("kernel_accepted", toJson accepted.size),
    ("not_added_unsafe_or_partial", jsonOfNames skipped),
    ("kernel_rejected", Json.arr (rejected.map fun (n, e, b) => Json.mkObj [("name", toJson n.toString),
      ("error", toJson (e.take 500).toString), ("budget", toJson b)])),
    ("targets", Json.arr rows)]

def parseFlags : List String → Std.HashMap String String × List String
  | k :: v :: rest =>
    if k.startsWith "--" then
      let (m, r) := parseFlags rest
      (m.insert k v, r)
    else
      let (m, r) := parseFlags (v :: rest)
      (m, k :: r)
  | [x] => ({}, [x])
  | [] => ({}, [])

/-- `rtcheck <Original.Module> <targets.json> <list.json> [--heartbeats N]
[--defeq-heartbeats N] [--equiv-timeout S] [--equiv-attempts N] [--equiv-memory MIB] [--tstack KB]`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let (flags, pos) := parseFlags args
  let [origStr, targetsPath, listPath] := pos | do
    IO.eprintln "usage: rtcheck <Original.Module> <targets.json> <list.json> [--heartbeats N] [--defeq-heartbeats N] [--tstack KB] [--equiv-timeout S] [--equiv-attempts N] [--equiv-memory MIB]"
    return 2
  let heartbeats := (flags["--heartbeats"]?.bind String.toNat?).getD 200000
  let defeqHb := (flags["--defeq-heartbeats"]?.bind String.toNat?).getD 200000
  let equivTimeout := (flags["--equiv-timeout"]?.bind String.toNat?).getD 360
  let equivAttempts := (flags["--equiv-attempts"]?.bind String.toNat?).getD 10
  let equivMemory := (flags["--equiv-memory"]?.bind String.toNat?).getD 3072
  if let some kb := flags["--tstack"]?.bind String.toNat? then
    setThreadStackSize (kb / 4 * 4 * 1024).toUSize
  let targetsJ ← IO.ofExcept <| Json.parse (← IO.FS.readFile targetsPath)
  let tlist ← IO.ofExcept <| targetsJ.getObjValAs? (Array Json) "targets"
  let jobs ← IO.ofExcept <| (← IO.ofExcept <| Json.parse (← IO.FS.readFile listPath)).getArr?
  let mut roots : Array Name := #[origStr.toName]
  for j in jobs do
    for r in (j.getObjValAs? (Array String) "allowed_roots").toOption.getD #[] do
      if !roots.contains r.toName then roots := roots.push r.toName
  initSearchPath (← findSysroot)
  let env0? ← try
      pure (Except.ok (← importModules (roots.map fun m => { module := m : Import }) {} (trustLevel := 1024)))
    catch e => pure (Except.error (toString e))
  for j in jobs do
    let out ← IO.ofExcept (j.getObjValAs? String "out")
    let env0? := env0?.bind fun env0 =>
      -- The candidate's constants are renamed under `prefixName`; a module
      -- that already declares names there would collide with them.
      match env0.constants.fold (init := none) fun acc n _ =>
          if acc.isSome then acc else if prefixName.isPrefixOf n then some n else none with
      | some n => .error s!"the modules already declare {n} under {prefixName}, the prefix the candidate is renamed under"
      | none => .ok env0
    let res ← match env0? with
      | .error e => pure (Json.mkObj [("error", toJson s!"the checker could not load the modules: {e}")])
      | .ok env0 =>
        try checkOne env0 origStr.toName tlist heartbeats defeqHb equivTimeout equivAttempts equivMemory j
        catch err => pure (Json.mkObj [("error", toJson (toString err))])
    IO.FS.writeFile out res.pretty
  return 0
