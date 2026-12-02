/-
rtelab: elaborate one candidate file, keep Lean's error-recovered
environment, and export what the file declares.

Run inside the grader's sandbox, one process per candidate, with LEAN_PATH
set to the archive's build environment plus the compiled context file:
  rtelab <file.lean> <Module.Name> <out-dir> [-Dkey=value ...] [--tstack=KB]
         [--allow-attrs=a,b,...] [--no-lint]

Each command is checked at Lean's own parser before it is elaborated (see
`forbiddenIn`); a command that fails stops the elaboration, and the report
then names the reason. `--no-lint` switches the check off, for the sandbox
test only.

Writes to <out-dir>:
- report.json: every message (severity, position, text); for every constant
  the file adds, its name's components, the name and annotation of each
  leading binder of its type, its kind, declaration range, whether its type
  or value contains sorryAx (and whether that sorry was inserted by error
  recovery), and whether it is an instance. A constant's value counts as containing
  sorry when one of its compiler-made helpers does (`f._proof_1`,
  `f.match_1`), and an inductive type's type counts as containing sorry when
  one of its constructors' types does;
- Candidate.olean (with its other parts, if the file is a `module`), when
  the file compiles without errors: the compiled module, for the grader's
  Comparator strict check;
- candidate.ndjson: the file's own constants in lean4export's NDJSON format,
  dependencies first; imported constants appear only by name.

When a proof fails, Lean's elaborator replaces the failing tactic block or
term with a synthetic sorry and still adds the declaration; when a statement
fails, the declaration is either not added or carries sorry in its type. The
grader reads both cases from this report, so no source rewriting is needed.
The code in the file runs in this process, so the report is untrusted. The
checker computes every status from the exported terms and takes from the
report only what the export cannot carry reliably: the names and annotations
of each type's leading binders, which the kernel does not check, and which a
forged export could set just as well.
-/
import Lean
import Export
open Lean Elab

@[extern "lean_internal_set_thread_stack_size"]
opaque setThreadStackSize (sz : USize) : BaseIO Unit

def sevName : MessageSeverity → String
  | .error => "error"
  | .warning => "warning"
  | .information => "information"

/-- `some synthetic?` if `e` contains `sorryAx`, where `synthetic?` says
whether some occurrence was inserted by error recovery. -/
def sorryIn (e : Expr) : Option Bool :=
  if e.hasSorry then some e.hasSyntheticSorry else none

def numbered (s pre : String) : Bool :=
  s.length > pre.length && s.startsWith pre && (s.toList.drop pre.length).all Char.isDigit

/-- Names the compiler makes for a declaration's parts (as in rtcheck). -/
def isCompilerHelper (n : Name) : Bool :=
  n.isInternal || match n with
    | .str _ s => numbered s "match_" || numbered s "proof_" || numbered s "eq_"
    | _ => false

def orSorry : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a || b)
  | some a, none | none, some a => some a
  | none, none => none

def kindName : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- A name as the list of its components, strings and numbers. -/
def nameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameParts p).push (toJson s)
  | .num p k => (nameParts p).push (toJson k)

def binderInfoName : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "inst_implicit"

/-- The leading binders of a type as elaborated, each with its name and
annotation. lean4export writes an expression once for every expression equal
to it up to binder names and annotations (it keys its table on `Expr.eqv`),
so the export can carry another expression's names and annotations; the
checker restores these. -/
def leadingBinders : Expr → Array Json
  | .forallE n _ b bi => #[Json.arr #[Json.arr (nameParts n), toJson (binderInfoName bi)]] ++ leadingBinders b
  | .mdata _ e => leadingBinders e
  | _ => #[]

def stamp (what : String) : IO Unit := do
  if (← IO.getEnv "RTELAB_TIMING").isSome then
    IO.eprintln s!"{(← IO.monoMsNow)} {what}"

/-! The lint at Lean's own parser. Each command is parsed with the
environment as it stands (notation the file declared earlier included) and
checked before it is elaborated, so a command that fails the check never
runs; after it is elaborated, the types of the constants it added are
checked too (a definition of a meta-programming type has an inferred type
that need not name it). The grader's text lint runs first; this one reads
what Lean reads. Like any deny list it cannot rule out every way of running
code during elaboration: the sandbox and the checker are the guards. -/

/-- Keywords of constructs a candidate may not use. -/
def forbiddenAtoms : List String :=
  ["axiom", "opaque", "unsafe", "native_decide", "implemented_by", "extern", "initialize",
   "builtin_initialize", "macro", "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat",
   "simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "cbv_simproc", "cbv_simproc_decl",
   "#eval", "#eval!", "#guard", "run_cmd", "run_elab", "run_meta", "run_tac", "eval%", "by_elab",
   "binder_predicate", "test_extern", "plausible", "slim_check", "add_aesop_rules", "#leansearch",
   "#loogle", "#moogle", "polyrith", "register_simp_attr", "register_option"]

/-- Names a candidate may not use: Lean's meta-programming and IO, native
evaluation, and debug options. -/
def bannedName (n : Name) : Bool :=
  let s := n.toString
  let last := match n with | .str _ l => l | _ => s
  ["IO", "EIO", "BaseIO", "TacticM", "MetaM", "CoreM", "TermElabM", "CommandElabM", "MacroM",
   "RuleTac", "SingleRuleTac", "TacGen", "native", "ofReduceBool", "ofReduceNat", "reduceBool",
   "reduceNat", "unsafeBaseIO", "unsafeIO", "unsafeEIO", "loadDynlib", "Simproc", "DSimproc"].contains last ||
  ["IO.", "EIO.", "BaseIO.", "Lean.Elab.", "Lean.Meta.", "Lean.Parser.", "Lean.Compiler.",
   "Lean.Environment.", "System.", "debug.", "trace.debug"].any (s.startsWith ·)

partial def tokensOf (stx : Syntax) (atoms : Array String) (idents : Array Name) : Array String × Array Name :=
  match stx with
  | .atom _ v => (atoms.push v, idents)
  | .ident _ _ n _ => (atoms, idents.push n)
  | .node _ _ args => args.foldl (fun (a, i) c => tokensOf c a i) (atoms, idents)
  | .missing => (atoms, idents)

partial def firstToken : Syntax → Option String
  | .atom _ v => some v
  | .ident _ _ n _ => some n.toString
  | .node _ _ args => args.findSome? firstToken
  | .missing => none

/-- Names of the attributes a command applies, nested ones included. -/
partial def attrNamesIn (stx : Syntax) (acc : Array String) : Array String :=
  match stx with
  | .node _ k args =>
    let acc := if k == ``Lean.Parser.Term.attrInstance then
        match args[1]? >>= firstToken with
        | some n => acc.push n
        | none => acc
      else acc
    args.foldl (fun a c => attrNamesIn c a) acc
  | _ => acc

def stripMarks (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile ("!?↓←*".toList.contains ·)).reverse

/-- Names of attributes erased with `attribute [-x] f`. -/
partial def erasedAttrsIn (stx : Syntax) (acc : Array String) : Array String :=
  match stx with
  | .node _ k args =>
    let acc := if k == ``Lean.Parser.Command.eraseAttr then
        match args.findSome? fun a => if a.isIdent then some a.getId.toString else none with
        | some n => acc.push n
        | none => acc
      else acc
    args.foldl (fun a c => erasedAttrsIn c a) acc
  | _ => acc

/-- Check a command before it is elaborated. Names are checked as written
and as they resolve in the current scope, so `open Lean Elab` does not hide
`TacticM`. -/
def forbiddenIn (env : Environment) (opts : Options) (ns : Name) (openDecls : List OpenDecl)
    (allowed : List String) (cmd : Syntax) : Option String := Id.run do
  let (atoms, idents) := tokensOf cmd #[] #[]
  if let some a := atoms.find? fun a => forbiddenAtoms.contains a || a.startsWith "builtin_" then
    return some s!"forbidden construct: {a}"
  -- Aesop's `(add ...)` clause can add a tactic as a rule.
  if (atoms.contains "aesop" || atoms.contains "aesop?") && atoms.contains "add" then
    return some "forbidden construct: aesop (add ...)"
  for n in idents do
    if bannedName n then return some s!"forbidden name: {n}"
    for (r, _) in ResolveName.resolveGlobalName env opts ns openDecls n do
      if bannedName r then return some s!"forbidden name: {n} ({r})"
  for a in attrNamesIn cmd #[] ++ erasedAttrsIn cmd #[] do
    if !allowed.contains (stripMarks a) then return some s!"attribute outside the allowlist: {a}"
  return none

/-- A constant whose type mentions a meta-programming or IO type. -/
def metaTyped (ci : ConstantInfo) : Option Name :=
  ci.type.getUsedConstants.find? bannedName

/-- Parse, check and elaborate one command at a time, as Lean's own command
processor does (`Language.Lean.process.doElab`): per-command messages, with
the command's standard output captured as a message, and the messages of its
snapshot tasks. Returns the messages, the final state, and the reason and
line if a command fails the check; elaboration stops there. -/
partial def checkedLoop (lint : Bool) (allowed : List String) (ictx : Parser.InputContext)
    (pstate : Parser.ModuleParserState) (cmdState : Command.State) (acc : MessageLog) (cmds : Array Syntax) :
    IO (MessageLog × Command.State × Option (String × Nat)) := do
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let beginPos := pstate.pos
  let (stx, pstate', parseMsgs) := Parser.parseCommand ictx pmctx pstate {}
  let acc := acc ++ parseMsgs
  let line := (ictx.fileMap.toPosition (stx.getPos?.getD beginPos)).line
  if let some why := (if lint then forbiddenIn cmdState.env scope.opts scope.currNamespace scope.openDecls allowed stx
                      else none) then
    return (acc, cmdState, some (why, line))
  let cmdStateRef ← IO.mkRef { cmdState with messages := .empty, traceState := {}, snapshotTasks := #[] }
  let cmdCtx : Command.Context := { fileName := ictx.fileName, fileMap := ictx.fileMap, cmdPos := beginPos,
                                    snap? := none, cancelTk? := none }
  let (output, _) ← IO.FS.withIsolatedStreams (isolateStderr := Core.stderrAsMessages.get scope.opts) do
    EIO.toBaseIO do
      Command.withLoggingExceptions (Command.elabCommandTopLevel stx cmds) cmdCtx cmdStateRef
  let st ← cmdStateRef.get
  let mut acc := acc ++ st.messages
  if !output.isEmpty then
    acc := acc.add { fileName := ictx.fileName, severity := .information,
                     pos := ictx.fileMap.toPosition beginPos, data := output }
  for t in st.snapshotTasks do
    for snap in t.get.getAll do
      acc := acc ++ snap.diagnostics.msgLog
  let st := { st with messages := .empty, snapshotTasks := #[] }
  if lint then
    for (n, ci) in st.env.constants.map₂.toList do
      if cmdState.env.constants.map₂.contains n then continue
      if let some m := metaTyped ((st.env.find? n).getD ci) then
        return (acc, st, some (s!"forbidden type: {n} mentions {m}", line))
  if Parser.isTerminalCommand stx then return (acc, st, none)
  checkedLoop lint allowed ictx pstate' st acc (cmds.push stx)

/-- Elaborate one file against an environment whose imports have already
been processed, and write its report and export to `outDir`. -/
unsafe def elabOne (file outDir modStr : String) (options : Options) (lint : Bool) (allowed : List String)
    (headerEnv : Environment) (headerMsgs : MessageLog) (inputCtx : Parser.InputContext)
    (parserState : Parser.ModuleParserState) (imports : Array String) (imported : NameHashSet) : IO Unit := do
  let cmdState := Command.mkState headerEnv {} options
  let (log, finalState, forbidden?) ← checkedLoop lint allowed inputCtx parserState cmdState headerMsgs #[]
  stamp s!"commands elaborated: {file}"
  if let some (why, line) := forbidden? then
    IO.FS.createDirAll outDir
    IO.FS.writeFile (System.FilePath.mk outDir / "report.json") <| Json.compress <| Json.mkObj [
      ("module", toJson modStr), ("file", toJson file), ("imports", toJson imports),
      ("forbidden", toJson why), ("forbidden_line", toJson line)]
    return
  let env := finalState.env
  let msgs := log.toList

  let mut msgJson : Array Json := #[]
  for m in msgs do
    let endPos := m.endPos.getD m.pos
    msgJson := msgJson.push <| Json.mkObj [
      ("severity", toJson (sevName m.severity)),
      ("line", toJson m.pos.line), ("column", toJson m.pos.column),
      ("end_line", toJson endPos.line), ("end_column", toJson endPos.column),
      ("text", toJson (← m.data.toString))]

  -- Instances declared in this file.
  let instNames : NameSet := Meta.instanceExtension.getState env |>.instanceNames.foldl
    (init := {}) fun acc n _ => if env.getModuleIdxFor? n |>.isNone then acc.insert n else acc

  let locals := env.constants.map₂.toList
  -- Theorem proofs are elaborated asynchronously; `Environment.find?`
  -- returns the finished constant, the raw map may not.
  let finished : Array (Name × ConstantInfo) := locals.toArray.map fun (n, ci0) => (n, (env.find? n).getD ci0)
  -- `value?` hides theorem proofs unless asked (allowOpaque).
  let ownValSorry (ci : ConstantInfo) : Option Bool := (ci.value? (allowOpaque := true)).bind sorryIn
  let mut consts : Array Json := #[]
  for (n, ci) in finished do
    let r? := declRangeExt.find? (level := .server) env n
    let mut tySorry := sorryIn ci.type
    if let .inductInfo iv := ci then
      for c in iv.ctors do
        if let some cc := env.find? c then tySorry := orSorry tySorry (sorryIn cc.type)
    let mut valSorry := ownValSorry ci
    for (m, cm) in finished do
      if m != n && n.isPrefixOf m && isCompilerHelper m then
        valSorry := orSorry valSorry (orSorry (sorryIn cm.type) (ownValSorry cm))
    consts := consts.push <| Json.mkObj [
      ("name", toJson n.toString),
      ("name_parts", Json.arr (nameParts n)),
      ("binders", Json.arr (leadingBinders ci.type)),
      ("user_name", toJson ((privateToUserName? n).getD n).toString),
      ("kind", toJson (kindName ci)),
      ("level_params", toJson (ci.levelParams.map Name.toString)),
      ("line", toJson (r?.map (·.range.pos.line) |>.getD 0)),
      ("end_line", toJson (r?.map (·.range.endPos.line) |>.getD 0)),
      ("has_range", toJson r?.isSome),
      ("internal", toJson n.isInternal),
      ("private", toJson (isPrivateName n)),
      ("instance", toJson (instNames.contains n)),
      ("type_sorry", toJson tySorry.isSome),
      ("value_sorry", toJson valSorry.isSome),
      ("value_sorry_synthetic", toJson (valSorry.getD false))]

  IO.FS.createDirAll outDir
  let errors := msgs.filter (·.severity == .error) |>.length
  let report := Json.mkObj [
    ("module", toJson modStr),
    ("file", toJson file),
    ("imports", toJson imports),
    ("forbidden", Json.null),
    ("errors", toJson errors),
    ("clean_compile", toJson (errors == 0)),
    ("messages", Json.arr msgJson),
    ("constants", Json.arr consts)]
  IO.FS.writeFile (System.FilePath.mk outDir / "report.json") report.compress

  -- Imported constants are marked as already written, so only this file's
  -- own constants are exported; the checker takes everything else from the
  -- trusted compiled environment.
  let h ← IO.FS.Handle.mk (System.FilePath.mk outDir / "candidate.ndjson") .write
  let old ← IO.setStdout (IO.FS.Stream.ofHandle h)
  try
    -- lean4export's initState scans every constant for recursors; only this
    -- file's own recursors matter here, so the state is set up directly.
    let mut recursorMap : NameMap NameSet := {}
    for (_, ci) in locals do
      if let .recInfo rv := ci then
        for ind in rv.all do
          recursorMap := recursorMap.alter ind fun
            | none => some (NameSet.empty.insert rv.name)
            | some s => some (s.insert rv.name)
    M.run env do
      modify fun st => { st with visitedConstants := imported, recursorMap }
      dumpMetadata
      for (n, _) in locals do
        dumpConstant n
  finally
    let _ ← IO.setStdout old
  h.flush
  stamp s!"export written: {file}"
  -- A file that compiles clean is also written as a compiled module, for
  -- the grader's Comparator strict check (design section 3, stage 5).
  if errors == 0 then
    writeModule env (System.FilePath.mk outDir / "Candidate.olean")
    stamp s!"module written: {file}"

def parseOptions (opts : List String) : Options := Id.run do
  let mut options : Options := {}
  for o in opts do
    let kv := (o.drop 2).toString.splitOn "="
    let some k := kv.head? | continue
    let v := "=".intercalate kv.tail
    let key := k.toName
    options := match v with
      | "true" => options.setBool key true
      | "false" => options.setBool key false
      | _ => match v.toNat? with
        | some n => options.insert key (DataValue.ofNat n)
        | none => options.insert key (DataValue.ofString v)
  return options

/-- `rtelab <file.lean> <Module.Name> <out-dir> [-Dkey=value ...] [--tstack=KB]`.
`--tstack` sets the stack size of Lean's threads, as the `lean` binary's
option of that name does. -/
unsafe def main (args : List String) : IO UInt32 := do
  stamp "start"
  let (stack, args) := args.partition (·.startsWith "--tstack=")
  for a in stack do
    if let some kb := (a.drop 9).toString.toNat? then
      setThreadStackSize (kb / 4 * 4 * 1024).toUSize
  let (noLint, args) := args.partition (· == "--no-lint")
  let (allow, args) := args.partition (·.startsWith "--allow-attrs=")
  let allowed : List String := allow.foldl (init := []) fun acc a =>
    acc ++ (((a.drop 14).toString.splitOn ",").filter (· ≠ ""))
  let (opts, args) := args.partition (·.startsWith "-D")
  let options := parseOptions opts
  let (file, modStr, out) ← match args with
    | [f, m, o] => pure (f, m, o)
    | _ =>
      IO.eprintln "usage: rtelab <file.lean> <Module.Name> <out-dir> [-Dkey=value ...]"
      return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let imports := (headerToImports header (includeInit := false)).map (·.module.toString)
  let (env, msgs) ← processHeader header options messages inputCtx (trustLevel := 1024)
    (mainModule := modStr.toName)
  let imported : NameHashSet := env.constants.map₁.fold (init := {}) fun acc n _ => acc.insert n
  stamp s!"header processed: {file}"
  elabOne file out modStr options noLint.isEmpty allowed env msgs inputCtx parserState imports imported
  return 0
