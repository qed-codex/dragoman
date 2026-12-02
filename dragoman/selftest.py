"""Admission suite and sandboxed multi-toolchain checker self-test."""

import concurrent.futures
import json
import os
import shutil
import subprocess

from . import grade
from .sandbox import SandboxConfig, safe_copy, sandboxed

H = "import RoundTrip.Context.M06\nimport Mathlib\n"

ADMIT_REJECT = {
    "axiom": H + "axiom bad : False\n",
    "axiom mid-line": H + "theorem t : True := trivial axiom bad : False\n",
    "elab after open ... in": H + "open Lean Elab in elab \"x\" : term => pure (mkConst ``True)\n",
    "syntax after set_option ... in": H + "set_option pp.all true in syntax \"foo\" : term\n",
    "macro_rules mid-line": H + "def a := 1 macro_rules | `(foo) => `(1)\n",
    "run_tac in a proof": H + "example : True := by run_tac pure ()\n",
    "#guard": H + "#guard 1 = 1\n",
    "#eval!": H + "#eval! 1\n",
    "simproc": H + "simproc foo (_) := fun _ => pure .continue\n",
    "tactic attribute": H + "@[tactic Lean.Parser.Tactic.done] def x : Lean.Elab.Tactic.Tactic := fun _ => pure ()\n",
    "command_elab attribute": H + "@[command_elab Lean.Parser.Command.check] def y : Lean.Elab.Command.CommandElab := fun _ => pure ()\n",
    "macro attribute by attribute command": H + "def m : Lean.Macro := fun _ => Lean.Macro.throwUnsupported\nattribute [macro Lean.Parser.Term.paren] m\n",
    "decide +native": H + "example : 2 + 2 = 4 := by decide +native\n",
    "ofReduceBool": H + "theorem t : True := by have := Lean.ofReduceBool; trivial\n",
    "native_decide": H + "example : 2 + 2 = 4 := by native_decide\n",
    "#eval after a character literal": H + "def q : Char := '\"'\ndef s : String := \"-- not a comment\"; #eval 0\n",
    "extern after a character literal": H + "def q : Char := '\"' -- \"\n@[extern \"c_f\"] opaque f : Nat\n",
    "debug option": H + "set_option debug.skipKernelTC true in\ntheorem t : True := trivial\n",
    "import split across lines": "import\n  RoundTrip.Context.M06\nimport\n  Formalism.RealPlaceAnalysis.StatementB\n",
    "import behind a comment": "import RoundTrip.Context.M06 /- x -/ import Formalism.RealPlaceAnalysis.StatementB\n",
    "prelude": "prelude\nimport RoundTrip.Context.M06\n",
    "wrong first import": "import Mathlib\nimport RoundTrip.Context.M06\n",
    "unsafe": H + "unsafe def u : Nat := 1\n",
    "implemented_by": H + "@[implemented_by id] def g (n : Nat) : Nat := n\n",
    "initialize": H + "initialize counter : IO.Ref Nat ← IO.mkRef 0\n",
    "positivity extension": H + "@[positivity Nat.succ _] def evalX : Mathlib.Meta.Positivity.PositivityExt where\n  eval := fun _ _ _ => failure\n",
    "norm_num extension": H + "@[norm_num _ + _] def evalAdd : Mathlib.Meta.NormNum.NormNumExt where\n  eval := fun _ => failure\n",
    "aesop rule that runs a tactic": H + "@[aesop safe tactic] def t : Lean.Elab.Tactic.TacticM Unit := pure ()\n",
    "attribute given through attr :=": H + "@[to_additive (attr := tactic Lean.Parser.Tactic.done)] def foo := 1\n",
    "attribute after a nested bracket": H + "@[simp, nolint [x], command_elab Lean.Parser.Command.check] def y := 1\n",
    "unknown Mathlib module": "import RoundTrip.Context.M06\nimport Mathlib.Does.Not.Exist\n",
    "#eval after !'\"'": H + "def z := !'\"'\n#eval 1 -- \"\n",
    "#eval after a numeral and '\"'": H + "def z := 1'\"'\n#eval 2 -- \"\n",
    "run_tac inside s!\"{...}\"": H + "def s : String := s!\"{show Nat by run_tac pure (); exact 1}\"\n",
    "aesop rule built from a tactic": H + "@[aesop safe] def t : Lean.Elab.Tactic.TacticM Unit := pure ()\n",
    "a tactic added to aesop inline": H + "open Lean Elab Tactic in\ndef t : TacticM Unit := pure ()\nexample : True := by aesop (add safe t)\n",
    "IO": H + "def f : IO Unit := IO.println \"x\"\n",
    "eval%": H + "def n : Nat := eval% 2 + 2\n",
    "by_elab": H + "def x : Nat := by_elab do return Lean.mkNatLit 1\n",
    "test_extern": H + "test_extern Nat.add 1 2\n",
    "binder_predicate": H + "binder_predicate x \" >>> \" y:term => `($x > $y)\n",
    "reduceBool": H + "theorem t : Lean.reduceBool true = true := rfl\n",
    "aesop (add ...)": H + "example : True := by aesop (add safe t)\n",
    "a builtin command": H + "builtin_simproc foo (_) := fun _ => pure .continue\n",
    "#loogle": H + "#loogle Nat.add\n",
}

ADMIT_ALLOW = {
    "plain theorem": H + "theorem t : True := trivial\n",
    "keywords in a docstring and comments": H + "/-- uses no axiom; no #eval, no opaque. -/\ntheorem t : True := trivial -- axiom\n/- elab macro syntax run_tac -/\n",
    "keywords in a string": H + "def s : String := \"opaque unsafe #eval axiom extern\"\n",
    "keywords as name parts": H + "def Foo.extern := 1\ndef Foo.initialize := 2\ndef myelab := 3\ndef axiomatic := 4\n",
    "quoted keyword name": H + "def «axiom» := 1\n",
    "elab_as_elim attribute": H + "@[elab_as_elim] theorem rec_on {P : Nat → Prop} (n : Nat) (h : ∀ n, P n) : P n := h n\n",
    "simp and ext attributes": H + "@[simp] theorem t : (1 : Nat) + 0 = 1 := rfl\nattribute [local simp] Nat.add_zero\n",
    "list index with proof": H + "example (l : List Nat) (h : 0 < l.length) : l[0]'h = l[0]'h := rfl\n",
    "character literals": H + "def c : Char := 'a'\ndef d : Char := '\\''\ndef e : String := toString 'x'\n",
    "raw string": H + "def r : String := r#\"axiom -- not code\"#\n",
    "heartbeats option": H + "set_option maxHeartbeats 400000 in\ntheorem t : True := trivial\n",
    "notation": H + "local notation \"‖\" x \"‖\" => (x : Nat)\n",
    "#exit": H + "theorem t : True := trivial\n#exit\n",
    "two imports on one line": "import RoundTrip.Context.M06 import Mathlib\ntheorem t : True := trivial\n",
    "sorry": H + "theorem t : 1 = 2 := sorry\n",
    "aesop rule that applies a lemma": H + "@[aesop safe apply] theorem t2 : True := trivial\n",
    "to_additive with attr := simp": H + "@[to_additive (attr := simp)] theorem mul_t : True := trivial\n",
    "interpolated string": H + "def s (n : Nat) : String := s!\"n = {n}\"\n",
    "existing Mathlib module": "import RoundTrip.Context.M06\nimport Mathlib.Tactic\ntheorem t : True := trivial\n",
}




def run_admission_checks():
    def exists(m):
        return m in ("Mathlib", "Mathlib.Tactic")

    results, failures = {}, {}
    ok_all = True
    for name, text in sorted(ADMIT_REJECT.items()):
        ok, code, detail, _ = grade.admit(text, "M06", exists)
        good = (not ok) and code == "E2"
        results[name] = {"expected": "E2", "admitted": ok, "failure_code": code, "detail": detail, "pass": good}
        if not good:
            failures[name] = results[name]
        ok_all = ok_all and good
    for name, text in sorted(ADMIT_ALLOW.items()):
        ok, code, detail, _ = grade.admit(text, "M06", exists)
        results[name] = {"expected": "admitted", "admitted": ok, "failure_code": code, "detail": detail, "pass": ok}
        if not ok:
            failures[name] = results[name]
        ok_all = ok_all and ok
    blocks = {
        "no block": ("Here is my answer.", None),
        "empty block": ("```lean\n```\n", None),
        "tilde fence": ("~~~lean\ntheorem t : True := trivial\n~~~\n", "theorem t : True := trivial\n"),
        "unclosed fence": ("```lean\ntheorem t : True := trivial\n", "theorem t : True := trivial\n"),
        "first block of two": ("```lean\na\n```\n```lean\nb\n```\n", "a\n"),
    }
    for name, (text, want) in blocks.items():
        code, _ = grade.extract_lean(text, False)
        good = code == want
        results["extract: " + name] = {"expected": want, "got": code, "pass": good}
        if not good:
            failures["extract: " + name] = results["extract: " + name]
        ok_all = ok_all and good
    return {"all_pass": ok_all, "count": len(results), "failures": failures, "cases": results}


ORIG = '''namespace RT

theorem monoId (α : Type) (x : α) : x = x := rfl

def double (n : Nat) : Nat := n + n

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

structure Box (α : Type) [Inhabited α] where
  val : α
  count : Nat

def Box.get {α : Type} [Inhabited α] (b : Box α) : α := b.val

instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩

def mkFin (n : Nat) : Fin (n + 1) := ⟨n, by omega⟩

theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega

def isBig (n : Nat) : Prop := 10 < n

theorem box_get (b : Box Nat) : b.get = b.val := rfl

mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ (n : Nat) : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ (n : Nat) : Even n → Odd (n + 1)
end

def area (w h : Nat) : Nat := w * h
def diam (w h : Nat) : Nat := w + h

def big : Nat := (List.replicate 3000 0).length

structure Seq where
  next : Nat → Seq
  label : Nat

def lenOf (l : List Nat) : Nat := (l.map (· + 1)).length

theorem lenOf_nil : lenOf [] = 0 := rfl

def sq (n : Nat) : Nat := n * n

def dbl (n : Nat) : Nat := 2 * n

theorem dbl_two : dbl 2 = 4 := rfl

theorem car : 1 + 1 = 2 := rfl

def claim : Prop := 1 + 1 = 2

def flag : Bool := decide (1 + 1 = 2)

def Carrier : Type := Nat

def pair : Prop × Nat := (1 + 1 = 2, 0)

structure Claim where
  stmt : Prop
  n : Nat

def c0 : Claim := ⟨1 + 1 = 2, 0⟩

def isZero (n : Nat) : Bool := n == 0

def RR (_ _ : Nat) : Prop := True
def Fam (_ : Nat) : Type := ULift Prop
theorem famOk : ∀ a b : Nat, RR a b → Fam a = Fam b := fun _ _ _ => rfl
def T (q : Quot RR) : Type := Quot.lift Fam famOk q
def qval : (q : Quot RR) → T q := fun q =>
  cast (Quot.ind (β := fun q => ULift Prop = T q) (fun _ => rfl) q) (ULift.up (q = q))

def castBack (α : Type) (h : α = Prop) : α := cast h.symm (1 + 1 = 2)

inductive Vec : Nat → Type
  | nil : Vec 0
  | cons {n : Nat} : Nat → Vec n → Vec (n + 1)

def vone (n : Nat) : Vec 1 := .cons n .nil

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib10 : fib 10 = 55 := rfl

def allSmall : Bool := [1, 2, 3].all (· < 10)

def bflag : Bool := 1 + 1 == 2

def small : Bool := [1, 2, 3].contains 2

theorem mapSucc : [1, 2].map (fun x => Nat.succ x) = [2, 3] := rfl

theorem dflt : (letI : Inhabited Bool := ⟨decide (1 + 1 = 2)⟩; (default : Bool)) = true := rfl

def readings : Prop × Prop := (1 + 1 = 2, 3 - 1 = 2)

theorem first_reading : readings.1 := show 1 + 1 = 2 from rfl

def atReading (n : Nat) : Prop × Nat := (n + 0 = n, 0)

structure Receiver (α : Type) where
  encode : Prop → α

def storeClaim {α : Type} (r : Receiver α) (n : Nat) : α := r.encode (∀ m, m + n = n + m)

theorem dfltAt (n : Nat) : (letI : Inhabited Bool := ⟨decide (n = 1 + 1)⟩; (default : Bool)) = decide (n = 2) := rfl

def carColour : Nat := 7

def suitColour : Nat := 7

def paintColour : Nat := carColour

theorem car_seven : carColour = 7 := rfl

theorem paint_seven : paintColour = 7 := rfl

def carFlag : Bool := decide (carColour = 7)

theorem univLen : ([Prop] : List Type).length = 1 := rfl

theorem univMax.{u, v} (α : Sort (max u v)) : α = α := rfl

partial def sensor (n : Nat) : Nat := if n = 0 then 0 else sensor (n - 1)

theorem atZero : sensor 0 = sensor 0 := rfl

inductive Gauge where
  | mk (n : Nat) (h : 0 < n)

def gOne : Gauge := .mk 1 (by decide)

theorem gOne_eq : gOne = Gauge.mk 1 (by decide) := rfl

instance gaugeDefault : Inhabited Gauge := ⟨gOne⟩

def checks : Bool × Bool := (decide (1 + 1 = 2), decide (3 - 1 = 2))

private def paux (n : Nat) : Nat := n + 1

def usesPaux (n : Nat) : Nat := paux n

partial def pq (n : Nat) : Nat := if n = 0 then 0 else pq (n - 1)

private def pqAux (n : Nat) : Nat := pq n + 1

partial def pp (n : Nat) : Nat := if n = 0 then pqAux 0 else pp (n - 1)

theorem pp_self : pp 0 = pp 0 := rfl

def Wrap (α : Type) : Type := Prop → α

def viaQuot (α : Type) (q : Quot (fun (_ _ : Wrap α) => False)) (n : Nat) : α :=
  Quot.lift (fun f => f (n = n)) (fun _ _ h => h.elim) q

class Pick where
  pick : Bool

instance chkCar : Pick := ⟨decide (1 + 1 = 2)⟩

instance chkSuit : Pick := ⟨decide (3 - 1 = 2)⟩

theorem pickCar : @Pick.pick chkCar = true := rfl

def flagPick : Bool := @Pick.pick chkCar

def carClaim : Prop := carColour = 7

theorem carSum : carColour + 7 = 14 := rfl

inductive Badge where
  | mk (h : carColour = 7)

def gate (n : Nat) : Nat := if 1 + 1 = 2 then n + n else 0

private partial def hiddenP (n : Nat) : Nat := if n = 0 then 1 else hiddenP (n - 1)

def readingP (n : Nat) : Nat := hiddenP n + 10

partial def visibleP (n : Nat) : Nat := if n = 0 then hiddenP 0 + 10 else visibleP (n - 1)

private partial def hiddenQ (n : Nat) : Nat := if n = 0 then 1 else hiddenQ (n - 1)

def readingQ (n : Nat) : Nat := hiddenQ n + 10

partial def visibleQ (n : Nat) : Nat := if n = 0 then hiddenQ 0 + 10 else visibleQ (n - 1)

structure Tied (α : Type) where
  h : α = Prop

def fromTied {α : Type} (t : Tied α) : α := cast t.h.symm (2 = 2)

@[reducible] def pickPair : Pick × Pick := (chkCar, chkSuit)

theorem pickFirst : @Pick.pick pickPair.1 = true := rfl

def twice (n : Nat) : Nat := if 1 + 1 = 2 then (if 1 + 1 = 2 then n else n + 1) else 0

def mapTwice : List Nat := [decide (1 + 1 = 2)].map (fun b => if b then (if b then 7 else 7) else 0)

private partial def crawl (n : Nat) : Nat :=
  if n = 0 then 0 else crawl (n - 1)

def reading : Nat := crawl 0

def Car.match_1 : Nat := 7

def Suit.match_1 : Nat := 7

theorem winner : Car.match_1 = 7 := rfl

inductive Tag : Type → Type 1 where
  | only : Tag Prop

def stored (α : Type) (tag : Tag α) (n : Nat) : α :=
  match tag with
  | .only => n + 0 = n

noncomputable def pack (α : Type) (fallback : α) (n : Nat) : α := by
  classical
  exact if h : α = Prop then cast h.symm (n + 0 = n) else fallback

abbrev CarType := Fin 7

abbrev SuitType := Fin 7

theorem chosen : (letI : Inhabited Type := ⟨CarType⟩; (default : Type)) = CarType := rfl

open Classical in
noncomputable def packH (α : Type) (x : α) (n : Nat) : α :=
  if h : @HEq α x Lean.Order.ImplicationOrder (n = n) then
    @cast Lean.Order.ImplicationOrder α (type_eq_of_heq h).symm (n + 0 = n)
  else x

inductive IsProp : Type → Prop where
  | intro : IsProp Prop

def viaIsProp (α : Type) (h : IsProp α) (n : Nat) : α :=
  match α, h with
  | _, .intro => n + 0 = n

inductive Bush where
  | leaf : Bush
  | node : Bush → Nat → Bush → Bush

def bushSize : Bush → Nat
  | .leaf => 0
  | .node l _ r => bushSize l + 1 + bushSize r

def bushTwice (t : Bush) : Nat := bushSize t + bushSize t

mutual
private partial def ping (n : Nat) : Nat := if n = 0 then 0 else pong (n - 1)
private partial def pong (n : Nat) : Nat := if n = 0 then 1 else ping (n - 1)
end

def pingPong : Nat := ping 3

def stepUp : Nat → Bool → Nat
  | 0, _ => 0
  | n + 1, b => stepUp n b + 2

partial def climb (n : Nat) : Nat := if n > 100 then n else climb (stepUp n true + 1)

structure Holder where
  p : Prop

open Classical in
noncomputable def packHolder (α : Type) (x : α) (n : Nat) : α :=
  if h : HEq x (Holder.mk (n = n)) then cast (type_eq_of_heq h).symm (Holder.mk (n + 0 = n)) else x

open Classical in
noncomputable def chooseHolder (α : Type) (fallback : α) (n : Nat) : α :=
  if h : ∃ y : α, HEq y (Holder.mk (n + 0 = n)) then Classical.choose h else fallback

open Classical in
noncomputable def describeHolder (α : Type) (fallback : α) (n : Nat) : α :=
  if h : ∃ y : α, HEq y (Holder.mk (n + 0 = n)) then (Classical.indefiniteDescription _ h).val else fallback

open Classical in
noncomputable def testHolder (α : Type) (fallback : α) (n : Nat) : α :=
  if ∃ y : α, HEq y (Holder.mk (n + 0 = n)) then fallback else fallback

noncomputable def pickNat (n : Nat) : Nat :=
  Classical.choose (⟨n, rfl⟩ : ∃ m : Nat, m = n) + (n + n)

theorem chosenBound : (letI : Inhabited Type := ⟨Fin (1 + 1)⟩; (default : Type)) = Fin 2 := rfl

theorem famBound :
    (letI : Inhabited (Nat → Type) := ⟨fun x => Fin (x + 1 + 0)⟩; (default : Nat → Type) 1) = Fin 2 := rfl

theorem pairBound :
    (letI : Inhabited (Type × Nat) := ⟨(Fin (1 + 1), 1 + 1)⟩; (default : Type × Nat).1) = Fin 2 := rfl

def repeatedTest (n : Nat) : Nat :=
  cond (decide (1 < 2)) (cond (id (decide (1 < 2))) n (n + 3)) 0

def countAndDouble (n : Nat) : Nat :=
  ([Nat, Bool] : List Type).length + (n + n)

open Classical in
noncomputable def typeTest (n : Nat) : Nat :=
  (if (Fin (1 + 1) : Type) = Fin 2 then 1 else 0) + n

structure TypeBox where
  T : Type

open Classical in
noncomputable def transportHolder (α : Type) [Inhabited α] (n : Nat) : α :=
  if h : TypeBox.mk α = TypeBox.mk Holder then
    @Eq.ndrec TypeBox (TypeBox.mk Holder) (fun b => b.T) (Holder.mk (n + 0 = n)) (TypeBox.mk α) h.symm
  else default

structure Chooser where
  ch : {α : Type} → {p : α → Prop} → (∃ x, p x) → α

open Classical in
noncomputable def storedChoice (α : Type) [Inhabited α] (n : Nat) : α :=
  if h : ∃ y : α, HEq y (Holder.mk (n + 0 = n)) then (Chooser.mk @Classical.choose).ch h else default

theorem viaMaker (mk : Type → Inhabited Type) (h : ∀ T, (mk T).default = T) :
    @default Type (mk (Fin (1 + 1))) = Fin 2 := h _

def boxCount (n : Nat) : Nat := ([⟨Nat⟩, ⟨Bool⟩] : List TypeBox).length + (n + n)

def finOfTypes (n : Nat) : Nat := (@Fin.ofNat (([Nat, Bool] : List Type).length) ⟨by decide⟩ n).val

class CarrierSlot where
  T : Type

class FormulaSlot where
  p : Prop

open Classical in
noncomputable def viaClass (α : Type) [Inhabited α] (n : Nat) : α :=
  if h : CarrierSlot.mk α = CarrierSlot.mk FormulaSlot then
    @Eq.ndrec CarrierSlot (CarrierSlot.mk FormulaSlot) (fun b => @CarrierSlot.T b)
      (FormulaSlot.mk (n + 0 = n)) (CarrierSlot.mk α) h.symm
  else default

structure CountAt (α : Type) where
  val : Nat

noncomputable def counted (α : Type) (n : Nat) : Nat :=
  (Classical.choose (show ∃ c : CountAt α, c.val = n from ⟨⟨n⟩, rfl⟩)).val + (n + n)

structure Keep (α : Type) where
  val : α

inductive Row (α : Type) : Bool → Type where
  | count (n : Nat) : Row α false
  | value (x : α) : Row α true

noncomputable def indexedCount (α : Type) (read : Row α false → Nat) (n : Nat) : Nat :=
  read (Classical.choice (show Nonempty (Row α false) from ⟨@Row.count α n⟩)) + (n + n)

theorem listDefault : (default : List Nat) = [] := rfl

inductive Chain (α : Type) : Bool → Type where
  | leaf (x : α) : Chain α true
  | wrap (x : Chain α true) : Chain α false

open Classical in
noncomputable def throughChain (α : Type) (fb : Chain α false) (n : Nat) : Chain α false :=
  if h : ∃ y : Chain α false, HEq y (Chain.wrap (Chain.leaf (Holder.mk (n + 0 = n)))) then
    Classical.choose h
  else fb

inductive Mark : Prop where
  | left
  | right

inductive Cell (α : Type) : Mark → Type where
  | empty : Cell α Mark.left
  | payload (x : α) : Cell α Mark.right

open Classical in
noncomputable def throughProof (α : Type) (fb : Cell α Mark.left) (n : Nat) : Cell α Mark.left :=
  if h : ∃ y : Cell α Mark.left, HEq y (Cell.payload (Holder.mk (n + 0 = n))) then
    Classical.choose h
  else fb

class Rule where
  test : Nat → Prop

instance : Rule := ⟨fun n => n + 1 = 1⟩

open Classical in
noncomputable def wrapped (α : Type) (fb : α) (n : Nat) : α :=
  if h : ∃ y : Keep α, HEq y.val (Holder.mk (n + 0 = n)) then (Classical.choose h).val else fb

inductive Paint where
  | red | blue

def paintF (n : Nat) : Nat := if 1 + 1 = 2 then n + 1 else 0

def NodupQ (q : Quot (fun (_ _ : List Nat) => False)) : Prop :=
  Quot.liftOn q (fun l => l.length = l.length) (fun _ _ h => h.elim)

structure Bag where
  q : Quot (fun (_ _ : List Nat) => False)
  ok : NodupQ q

def bagCount (_b : Bag) (k : Nat) : Nat := k + 0

mutual
inductive BlockA where
  | a0
  | a1
  | a2
  | a3
  | a4
  | a5
  | a6
  | a7
  | a8
  | a9
  | a10
  | a11
  | a12
  | a13
  | a14
  | a15
  | a16
  | a17
  | a18
  | a19
  | a20
  | a21
  | a22
  | a23
  | a24
  | a25
  | a26
  | a27
  | a28
  | a29
  | a30
  | a31
  | a32
  | a33
  | a34
  | a35
  | a36
  | a37
  | a38
  | a39
  | aSlow (_ : (show ((List.range 120).foldl (· + ·) 0 == 7140) = true from rfl) = rfl)
  | toB : BlockB → BlockA
inductive BlockB where
  | b0
  | b1
  | b2
  | b3
  | b4
  | b5
  | b6
  | b7
  | b8
  | b9
  | b10
  | b11
  | b12
  | b13
  | b14
  | b15
  | b16
  | b17
  | b18
  | b19
  | b20
  | b21
  | b22
  | b23
  | b24
  | b25
  | b26
  | b27
  | b28
  | b29
  | b30
  | b31
  | b32
  | b33
  | b34
  | b35
  | b36
  | b37
  | b38
  | b39
  | toA : BlockA → BlockB
end

end RT
'''

TARGETS = [("RT.monoId", "theorem"), ("RT.double", "def"), ("RT.fact", "def"), ("RT.Box", "structure"), ("RT.Box.get", "def"),
           ("RT.instInhabitedBoxNat", "instance"), ("RT.mkFin", "def"), ("RT.double_eq", "theorem"),
           ("RT.isBig", "def"), ("RT.box_get", "theorem"), ("RT.Even", "inductive"), ("RT.Odd", "inductive"),
           ("RT.area", "def"), ("RT.diam", "def"), ("RT.big", "def"), ("RT.Seq", "structure"),
           ("RT.lenOf", "def"), ("RT.lenOf_nil", "theorem"), ("RT.sq", "def"), ("RT.dbl", "def"),
           ("RT.dbl_two", "theorem"), ("RT.car", "theorem"), ("RT.claim", "def"), ("RT.flag", "def"),
           ("RT.Carrier", "def"), ("RT.pair", "def"), ("RT.Claim", "structure"), ("RT.c0", "def"),
           ("RT.isZero", "def"), ("RT.RR", "def"), ("RT.Fam", "def"), ("RT.famOk", "theorem"),
           ("RT.T", "def"), ("RT.qval", "def"), ("RT.castBack", "def"), ("RT.Vec", "inductive"),
           ("RT.vone", "def"), ("RT.fib", "def"), ("RT.fib10", "theorem"), ("RT.allSmall", "def"),
           ("RT.bflag", "def"), ("RT.small", "def"), ("RT.mapSucc", "theorem"), ("RT.dflt", "theorem"),
           ("RT.readings", "def"), ("RT.first_reading", "theorem"), ("RT.atReading", "def"),
           ("RT.Receiver", "structure"), ("RT.storeClaim", "def"), ("RT.dfltAt", "theorem"),
           ("RT.carColour", "def"), ("RT.suitColour", "def"), ("RT.paintColour", "def"),
           ("RT.car_seven", "theorem"), ("RT.paint_seven", "theorem"), ("RT.carFlag", "def"),
           ("RT.univLen", "theorem"), ("RT.univMax", "theorem"), ("RT.sensor", "def"), ("RT.atZero", "theorem"),
           ("RT.Gauge", "inductive"), ("RT.gOne", "def"), ("RT.gOne_eq", "theorem"),
           ("RT.gaugeDefault", "instance"), ("RT.checks", "def"), ("RT.BlockA", "inductive"),
           ("RT.BlockB", "inductive"), ("RT.usesPaux", "def"), ("RT.pq", "def"), ("RT.pp", "def"),
           ("RT.pp_self", "theorem"), ("RT.Wrap", "def"), ("RT.viaQuot", "def"), ("RT.Pick", "structure"),
           ("RT.chkCar", "instance"), ("RT.chkSuit", "instance"), ("RT.pickCar", "theorem"),
           ("RT.flagPick", "def"), ("RT.carClaim", "def"), ("RT.carSum", "theorem"), ("RT.Badge", "inductive"),
           ("RT.gate", "def"), ("RT.readingP", "def"), ("RT.visibleP", "def"), ("RT.visibleQ", "def"),
           ("RT.readingQ", "def"), ("RT.Tied", "structure"), ("RT.fromTied", "def"), ("RT.pickPair", "def"),
           ("RT.pickFirst", "theorem"), ("RT.twice", "def"), ("RT.mapTwice", "def"), ("RT.reading", "def"),
           ("RT.Car.match_1", "def"), ("RT.Suit.match_1", "def"), ("RT.winner", "theorem"),
           ("RT.Tag", "inductive"), ("RT.stored", "def"), ("RT.pack", "def"), ("RT.CarType", "def"),
           ("RT.SuitType", "def"), ("RT.chosen", "theorem"), ("RT.packH", "def"), ("RT.IsProp", "inductive"),
           ("RT.viaIsProp", "def"), ("RT.Bush", "inductive"), ("RT.bushSize", "def"), ("RT.bushTwice", "def"),
           ("RT.pingPong", "def"), ("RT.stepUp", "def"), ("RT.climb", "def"), ("RT.Holder", "structure"),
           ("RT.packHolder", "def"), ("RT.Paint", "inductive"), ("RT.paintF", "def"), ("RT.NodupQ", "def"),
           ("RT.Bag", "structure"), ("RT.bagCount", "def"), ("RT.chooseHolder", "def"),
           ("RT.describeHolder", "def"), ("RT.testHolder", "def"), ("RT.pickNat", "def"),
           ("RT.chosenBound", "theorem"), ("RT.famBound", "theorem"), ("RT.pairBound", "theorem"),
           ("RT.repeatedTest", "def"), ("RT.countAndDouble", "def"), ("RT.typeTest", "def"),
           ("RT.TypeBox", "structure"), ("RT.transportHolder", "def"), ("RT.Chooser", "structure"),
           ("RT.storedChoice", "def"), ("RT.viaMaker", "theorem"), ("RT.boxCount", "def"), ("RT.finOfTypes", "def"),
           ("RT.CarrierSlot", "structure"), ("RT.FormulaSlot", "structure"), ("RT.viaClass", "def"),
           ("RT.CountAt", "structure"), ("RT.counted", "def"), ("RT.Keep", "structure"), ("RT.wrapped", "def"),
           ("RT.Row", "inductive"), ("RT.indexedCount", "def"), ("RT.listDefault", "theorem"),
           ("RT.Chain", "inductive"), ("RT.throughChain", "def"), ("RT.Mark", "inductive"), ("RT.Cell", "inductive"),
           ("RT.throughProof", "def"), ("RT.Rule", "structure"), ("RT.instRule", "instance")]

ALL_IDENTICAL = {n: {"status": "identical", "statement_pass": True, "full_pass": True} for n, _ in TARGETS}
AS_WRITTEN = "a value that is or holds a statement or a type is compared as written only"
CLAIM_DIFFERS = "the claims inside the values do not match"
WRITTEN_DIFFERENTLY = "definitionally equal but written differently"


def sorry_proof_refused(d):
    """Whether some strategy's theorem in the proof folder `d` was accepted by
    Lean with no error in it, and Lean's answer to its #print axioms, at that
    line, lists sorryAx: the sorry lemma was found and used, and the checker
    refused the proof for it."""
    if not os.path.isdir(d):
        return False
    for f in sorted(os.listdir(d)):
        if not f.endswith(".lean") or not os.path.exists(os.path.join(d, f[:-5] + ".out")):
            continue
        lines = open(os.path.join(d, f), encoding="utf-8").read().split("\n")
        messages = []
        for line in open(os.path.join(d, f[:-5] + ".out"), encoding="utf-8"):
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if isinstance(msg, dict):
                messages.append(msg)
        first = 0
        for ln, line in enumerate(lines, 1):
            if line.startswith("theorem RoundTripEquiv.p"):
                first = ln
            if not first or not line.startswith("#print axioms RoundTripEquiv.p"):
                continue
            prefix = "'%s' depends on axioms: [" % line.split()[-1]
            if any(m.get("severity") == "error" and first <= m.get("pos", {}).get("line", 0) <= ln
                   for m in messages):
                continue
            for m in messages:
                answer = m.get("data", "").strip()
                if (m.get("severity") == "information" and m.get("pos", {}).get("line") == ln
                        and answer.startswith(prefix) and answer.endswith("]")
                        and "sorryAx" in [a.strip() for a in answer[len(prefix):-1].split(",")]):
                    return True
    return False


# From the fresh review of c017b2f: an original that declares a name under
# the prefix the grader renames the rebuild under, and a faithful rebuild of
# it with a helper of that name.
PREFIXED_ORIG = """namespace RoundTripCandidate.RT
def tallyAux : Bool := true
end RoundTripCandidate.RT

namespace RT
def tally : Nat := 0
end RT
"""

PREFIXED_CAND = """namespace RoundTripCandidate.RT
def tallyAux : Bool := true
end RoundTripCandidate.RT

namespace RT
def tallyAux : Nat := 0
def tally : Nat := tallyAux
end RT
"""


# A library constructor whose field is a type (`PostShape.arg (σ : Type u)`),
# inside an instance argument: the type is stored as data and compared as
# written. Graded as an extra check, since it needs `Std.Do`.
LIBTYPE_ORIG = """import Std.Do

namespace RT
theorem shapeBound : (letI : Inhabited Std.Do.PostShape := ⟨.arg (Fin (1 + 1)) .pure⟩;
    (default : Std.Do.PostShape)) = .arg (Fin 2) .pure := rfl
end RT
"""
LIBTYPE_CAND = LIBTYPE_ORIG.replace("Fin (1 + 1)", "Fin (3 - 1)")

# Library functions that store a type they are given, as a parameter that is
# a universe: explicit, implicit, and into a structure that is not a class.
# The module is a library to the checker, imported by both sides. Data given
# the same way (`asNat`) is still compared by what it computes to.
LIBFN_SHARED = """namespace Shared
def asDefault (T : Type) : Inhabited Type := ⟨T⟩
def asDefault' {T : Type} (_ : T) : Inhabited Type := ⟨T⟩
structure Box where
  T : Type
def mkBox (T : Type) : Box := ⟨T⟩
def asNat (n : Nat) : Inhabited Nat := ⟨n⟩
abbrev Ret (T : Type) := Inhabited Type
def asDefault2 (T : Type) : Ret T := ⟨T⟩
def keepBoth (T : Type) : Inhabited (Type × Option T) := ⟨(T, none)⟩
def packWith (β : Type 1) (pack : Type → β) (T : Type) : Inhabited (β × Option T) := ⟨(pack T, none)⟩
def keepFact (T : Type) : Inhabited (Prop × Option T) := ⟨(Nonempty T, none)⟩
abbrev zeroFor (_ : Type) : Inhabited Nat := ⟨0⟩
def pick {β : Type 1} (T : Type) (f : Type → β) : Inhabited β := ⟨f T⟩
def keepFam (T : Type) : Inhabited ((Nat → Prop) × Option T) := ⟨(fun _ => Nonempty T, none)⟩
@[instance_reducible] def asDefaultInst (T : Type) : Inhabited Type := ⟨T⟩
@[instance_reducible] def keepFactInst (T : Type) : Inhabited (Prop × Option T) := ⟨(Nonempty T, none)⟩
def Slot2 : Bool → Type → Type 1
  | true, _ => ULift Nat
  | false, _ => Type
instance instDep (b : Bool) (T : Type) : Inhabited (Slot2 b T) :=
  match b with
  | true => ⟨⟨0⟩⟩
  | false => ⟨T⟩
def tag {α : Type 1} [Inhabited α] : Nat := 0
class Reader where
  run : (Type → Nat) → Nat
abbrev capture (T : Type) : Reader := ⟨fun observe => observe T⟩
def inject {β : Type 1} (encode : Type → β) (T : Type) : Inhabited β := ⟨encode T⟩
def store (T : Type) : Inhabited Type := ⟨T⟩
class Maker where
  make : Type → Inhabited Type
class FactMaker where
  make : Type → Inhabited (Prop × Nat)
def factMaker : FactMaker := ⟨fun T => ⟨(Nonempty T, 0)⟩⟩
@[instance_reducible] def factMakerInst : FactMaker := ⟨fun T => ⟨(Nonempty T, 0)⟩⟩
def Slot (b : Bool) : Type := match b with
  | true => Prop
  | false => Nat
def mkDep (b : Bool) (T : Type) : Inhabited (Slot b) := match b with
  | true => ⟨Nonempty T⟩
  | false => ⟨(0 : Nat)⟩
class Observed (T : Type) where
  run : (Type → Nat) → Nat
def keep (T : Type) : Observed T := ⟨fun observe => observe T⟩
instance keepI (T : Type) : Observed T := ⟨fun observe => observe T⟩
def hideIn (T : Type) : Reader := ⟨(keepI T).run⟩
def Inhab (T : Type) : Prop := Nonempty T
def Pointed (T : Type) : Prop := Nonempty T
def holdsAt (p : Nat → Prop) (n : Nat) : Prop := p n
open Classical in
noncomputable def tagFor (T : Type) : Inhabited Nat := ⟨if Nonempty T then 1 else 0⟩
structure Fact where
  claim : Prop
def car : Fact := ⟨True⟩
def suit : Fact := ⟨True⟩
def carry (β : Type 1) (T : Type) (h : β = Type) : Inhabited (β × Option T) := ⟨(cast h.symm T, none)⟩
@[instance_reducible] def forwardTagged (β : Type 1) (encode : Type → β) (T : Type) :
    Inhabited (β × Option T) := ⟨(encode T, none)⟩
def emptyAt (T : Type) : Inhabited (Option T) := ⟨none⟩
structure Tie (β : Type 1) : Prop where
  eq : β = Type
def carryT (β : Type 1) (T : Type) (h : Tie β) : Inhabited (β × Option T) := ⟨(cast h.eq.symm T, none)⟩
def carryL (β : Type 1) (T : Type) (h : PLift (β = Type)) : Inhabited (β × Option T) :=
  ⟨(cast h.down.symm T, none)⟩
def kBool (_ : Bool) : Inhabited Nat := ⟨0⟩
def kProp (_ : Prop) : Inhabited Nat := ⟨0⟩
def constZero (_ : Nat) : Inhabited Nat := ⟨0⟩
def isCar : Bool := true
def isSuit : Bool := true
abbrev carP : Prop := True
abbrev suitP : Prop := True
abbrev numA : Nat := if carP then 1 else 0
abbrev numB : Nat := if suitP then 1 else 0
def hidA : Inhabited Nat := ⟨numA⟩
def hidB : Inhabited Nat := ⟨numB⟩
def l0 (_ : Type) (k : Nat) : Nat := k
def l1 (T : Type) (k : Nat) : Nat := l0 T (2 * k) + l0 T (2 * k + 1)
def l2 (T : Type) (k : Nat) : Nat := l1 T (2 * k) + l1 T (2 * k + 1)
def l3 (T : Type) (k : Nat) : Nat := l2 T (2 * k) + l2 T (2 * k + 1)
def l4 (T : Type) (k : Nat) : Nat := l3 T (2 * k) + l3 T (2 * k + 1)
def l5 (T : Type) (k : Nat) : Nat := l4 T (2 * k) + l4 T (2 * k + 1)
def l6 (T : Type) (k : Nat) : Nat := l5 T (2 * k) + l5 T (2 * k + 1)
def l7 (T : Type) (k : Nat) : Nat := l6 T (2 * k) + l6 T (2 * k + 1)
def l8 (T : Type) (k : Nat) : Nat := l7 T (2 * k) + l7 T (2 * k + 1)
def l9 (T : Type) (k : Nat) : Nat := l8 T (2 * k) + l8 T (2 * k + 1)
def l10 (T : Type) (k : Nat) : Nat := l9 T (2 * k) + l9 T (2 * k + 1)
def l11 (T : Type) (k : Nat) : Nat := l10 T (2 * k) + l10 T (2 * k + 1)
def l12 (T : Type) (k : Nat) : Nat := l11 T (2 * k) + l11 T (2 * k + 1)
def l13 (T : Type) (k : Nat) : Nat := l12 T (2 * k) + l12 T (2 * k + 1)
def l14 (T : Type) (k : Nat) : Nat := l13 T (2 * k) + l13 T (2 * k + 1)
end Shared
"""
LIBFN_ORIG = """import RoundTrip.SelfTest.Shared

namespace RT
theorem factoryBound : @default Type (Shared.asDefault (Fin (1 + 1))) = Fin 2 := rfl
theorem implicitBound : @default Type (@Shared.asDefault' (Fin (1 + 1)) ⟨0, by decide⟩) = Fin 2 := rfl
theorem boxBound : (@default Shared.Box ⟨Shared.mkBox (Fin (1 + 1))⟩).T = Fin 2 := rfl
theorem natBound : @default Nat (Shared.asNat (1 + 1)) = 2 := rfl
theorem retBound : @default Type (Shared.asDefault2 (Fin (1 + 1))) = Fin 2 := rfl
theorem bothBound : (@default (Type × Option (Fin 2)) (Shared.keepBoth (Fin (1 + 1)))).1 = Fin 2 := rfl
theorem specialized :
    (@default (Type × Option (Fin 2)) (Shared.packWith Type (fun T => T) (Fin (1 + 1)))).1 = Fin 2 := rfl
theorem storedFact : (@default (Prop × Option (Fin 2)) (Shared.keepFact (Fin (1 + 1)))).1 :=
  show Nonempty (Fin 2) from ⟨0⟩
theorem zeroDefault : @default Nat (Shared.zeroFor Nat) = 0 := rfl
theorem viaPick : @default Type (Shared.pick (Fin (1 + 1)) (fun T => T)) = Fin 2 := rfl
theorem viaFam : (@default ((Nat → Prop) × Option (Fin 2)) (Shared.keepFam (Fin (1 + 1)))).1 0 :=
  show Nonempty (Fin 2) from ⟨0⟩
theorem viaInst : @default Type (Shared.asDefaultInst (Fin (1 + 1))) = Fin 2 := rfl
theorem viaFactInst : (@default (Prop × Option (Fin 2)) (Shared.keepFactInst (Fin (1 + 1)))).1 :=
  show Nonempty (Fin 2) from ⟨0⟩
theorem viaMaker : @default Type (@Shared.Maker.make ⟨fun T => ⟨T⟩⟩ (Fin (1 + 1))) = Fin 2 := rfl
theorem viaFactMaker : (@default (Prop × Nat) (@Shared.FactMaker.make Shared.factMaker (Fin (1 + 1)))).1 :=
  show Nonempty (Fin 2) from ⟨0⟩
theorem viaFactMakerInst :
    (@default (Prop × Nat) (@Shared.FactMaker.make Shared.factMakerInst (Fin (1 + 1)))).1 :=
  show Nonempty (Fin 2) from ⟨0⟩
theorem viaDep (P : (b : Bool) → Shared.Slot b → Prop) (b : Bool)
    (h : P b (@default (Shared.Slot b) (Shared.mkDep b (Fin 2)))) :
    P b (@default (Shared.Slot b) (Shared.mkDep b (Fin (1 + 1)))) := h
theorem stuckHolds (b : Bool) :
    @Shared.tag (Shared.Slot2 b (Fin (1 + 1))) (Shared.instDep b (Fin (1 + 1))) = 0 := rfl
instance registered : Shared.Reader := Shared.capture (Fin 2)
theorem usePreferred (observe : Type → Nat) : Shared.Reader.run observe = observe (Fin 2) := rfl
theorem generic (β : Type 1) (encode : Type → β) :
    @default β (Shared.inject encode (Fin (1 + 1))) = encode (Fin 2) := rfl
theorem spelled : @default Type (Shared.store (Fin 2)) = Fin 2 := rfl
theorem viaKeep (observe : Type → Nat) :
    @Shared.Observed.run (Fin 2) (Shared.keep (Fin (1 + 1))) observe = observe (Fin 2) := rfl
theorem viaKeepInst (observe : Type → Nat) :
    @Shared.Observed.run (Fin 2) (Shared.keepI (Fin (1 + 1))) observe = observe (Fin 2) := rfl
theorem viaHide (observe : Type → Nat) :
    @Shared.Reader.run (Shared.hideIn (Fin (1 + 1))) observe = observe (Fin 2) := rfl
theorem renamedFact : @default Prop ⟨Shared.Inhab (Fin 2)⟩ = Shared.Inhab (Fin 2) := rfl
theorem atPoint :
    @default Prop ⟨Shared.holdsAt (fun k => k + 0 = k) 3⟩ = Shared.holdsAt (fun k => k + 0 = k) 3 := rfl
theorem tagged : @default Nat (Shared.tagFor (Fin (1 + 1))) = @default Nat (Shared.tagFor (Fin 2)) := rfl
theorem deepData (n : Nat) : @default Nat ⟨Shared.l14 Unit 1 + n⟩ = Shared.l14 Unit 1 + n := rfl
theorem projected : @default Prop ⟨Shared.car.claim⟩ := True.intro
theorem carried (β : Type 1) (h : β = Type) :
    (@default (β × Option (Fin 2)) (Shared.carry β (Fin (1 + 1)) h)).1 = cast h.symm (Fin 2) := rfl
theorem forwarded (β : Type 1) (encode : Type → β) :
    (@default (β × Option (Fin 2)) (Shared.forwardTagged β encode (Fin (1 + 1)))).1 = encode (Fin 2) := rfl
theorem emptyWritten : @default (Option Nat) (Shared.emptyAt Nat) = none := rfl
theorem tied (β : Type 1) (h : Shared.Tie β) :
    (@default (β × Option (Fin 2)) (Shared.carryT β (Fin (1 + 1)) h)).1 = cast h.eq.symm (Fin 2) := rfl
theorem liftTied (β : Type 1) (h : PLift (β = Type)) :
    (@default (β × Option (Fin 2)) (Shared.carryL β (Fin (1 + 1)) h)).1 = cast h.down.symm (Fin 2) := rfl
def libCarColour : Nat := 7
def libSuitColour : Nat := 7
theorem dropBool : @default Nat (Shared.kBool Shared.isCar) = 0 := rfl
theorem dropProp : @default Nat (Shared.kProp Shared.car.claim) = 0 := rfl
theorem dropModule : @default Nat (Shared.constZero libCarColour) = 0 := rfl
theorem hiddenClaim : @default Nat Shared.hidA = 1 := rfl
theorem hiddenSpelled : (@default Nat Shared.hidA) = 1 := rfl
end RT
"""
LIBFN_CAND = (LIBFN_ORIG.replace("Fin (1 + 1)", "Fin (3 - 1)").replace("asNat (1 + 1)", "asNat 2")
              .replace("@default Nat (Shared.zeroFor Nat)", "@default Nat (Inhabited.mk (0 : Nat))")
              .replace("instance registered : Shared.Reader := Shared.capture (Fin 2)",
                       "instance registered : Shared.Reader := Shared.capture (Fin 2)\n"
                       "instance (priority := high) preferred : Shared.Reader := Shared.capture (Fin (3 - 1))")
              .replace("@default Type (Shared.store (Fin 2))", "@default Type (Inhabited.mk (Fin 2))")
              .replace("⟨Shared.Inhab (Fin 2)⟩", "⟨Shared.Pointed (Fin 2)⟩")
              .replace("@default Prop ⟨Shared.holdsAt (fun k => k + 0 = k) 3⟩", "@default Prop ⟨3 + 0 = 3⟩")
              .replace("⟨Shared.car.claim⟩", "⟨Shared.suit.claim⟩")
              .replace("(Shared.kBool Shared.isCar)", "(Shared.kBool Shared.isSuit)")
              .replace("(Shared.kProp Shared.car.claim)", "(Shared.kProp Shared.suit.claim)")
              .replace("(Shared.constZero libCarColour)", "(Shared.constZero libSuitColour)")
              .replace("@default Nat Shared.hidA = 1", "@default Nat Shared.hidB = 1")
              .replace("(@default Nat Shared.hidA) = 1", "(@default Nat ⟨Shared.numB⟩) = 1")
              .replace("@default (Option Nat) (Shared.emptyAt Nat)", "@default (Option Nat) (Inhabited.mk (none : Option Nat))")
              .replace("theorem deepData (n : Nat) : @default Nat ⟨Shared.l14 Unit 1 + n⟩",
                       "private def plusN (n : Nat) : Nat := Shared.l14 Unit 1 + n\n"
                       "theorem deepData (n : Nat) : @default Nat ⟨plusN n⟩"))
# Data, or nothing, given the same way, and a faithful spelling: compared by
# what it computes to; the instance itself is rebuilt alike.
# An instance the kernel checks slowly, rebuilt faithfully under a name of
# its own beside two definitions of its type that are sorry. With a kernel
# budget the faithful one does not get, it is not decided, never wrong.
BUDGET_ORIG = """namespace RT
structure Tally where
  n : Nat
  h : (List.range 2000).foldl (· + ·) 0 = 1999000

instance : Inhabited Tally := ⟨⟨5, by decide +kernel⟩⟩
end RT
"""
BUDGET_CAND = BUDGET_ORIG.replace(
    "instance : Inhabited Tally := ⟨⟨5, by decide +kernel⟩⟩",
    "def junk1 : Inhabited Tally := sorry\ndef junk2 : Inhabited Tally := sorry\n\n"
    "instance myTally : Inhabited Tally := ⟨⟨5, by decide +kernel⟩⟩")

LIBFN_DATA = ["RT.natBound", "RT.zeroDefault", "RT.spelled", "RT.registered", "RT.deepData", "RT.emptyWritten",
              "RT.libCarColour", "RT.libSuitColour"]


def variants(pairs, expect):
    """Like variant, with several replacements, made in order."""
    src = ORIG
    for old, new in pairs:
        assert old in src, old
        src = src.replace(old, new, 1)
    exp = dict(ALL_IDENTICAL)
    exp.update(expect)
    return {"source": src, "expect": exp, "allowed": []}


def variant(old, new, expect, imports="", allowed=()):
    src = ORIG.replace(old, new, 1)
    assert src != ORIG, old
    exp = dict(ALL_IDENTICAL)
    exp.update(expect)
    return {"source": imports + src, "expect": exp, "allowed": list(allowed)}


CASES = {
    "kernel_specialize_theorem": variant("theorem monoId (α : Type) (x : α) : x = x := rfl",
        "theorem monoId.{u} (α : Type u) (x : α) : x = x := rfl",
        {"RT.monoId": {"statement_pass": False, "kernel_pass": True}}),
    "kernel_specialize_definition": variant("def Wrap (α : Type) : Type := Prop → α",
        "def Wrap.{u} (α : Type u) : Type u := Prop → α",
        {"RT.Wrap": {"statement_pass": False, "kernel_pass": True},
         "RT.viaQuot": {"statement_pass": False, "kernel_pass": True}}),
    "kernel_theorem_sorry": {"source": "namespace RT\ntheorem car : 1 + 1 = 2 := sorry\nend RT",
         "allowed": [], "expect": {"RT.car": {"statement_pass": True, "kernel_pass": False}}},
    "kernel_rewrite_and_change": variants([
        ("theorem car : 1 + 1 = 2 := rfl", "theorem car : 2 = 2 := rfl"),
        ("def sq (n : Nat) : Nat := n * n", "def sq (n : Nat) : Nat := n + n"),
        ("def dbl (n : Nat) : Nat := 2 * n", "def dbl (n : Nat) : Nat := sorry")],
        {"RT.car": {"statement_pass": False, "kernel_pass": True},
         "RT.sq": {"statement_pass": False, "kernel_pass": False},
         "RT.dbl": {"statement_pass": False, "kernel_pass": False},
         "RT.dbl_two": {"statement_pass": False, "kernel_pass": False}}),
    "identity": {"source": ORIG, "expect": ALL_IDENTICAL, "allowed": []},
    "partial_def": variant("def double (n : Nat) : Nat := n + n",
                           "partial def double (n : Nat) : Nat := if n = 0 then 0 else double (n - 1) + 2",
                           {"RT.double": {"status": "mismatch", "statement_pass": False},
                            "RT.double_eq": {"status": "blocked", "statement_pass": False}}),
    "partial_prop_def": variant("def isBig (n : Nat) : Prop := 10 < n",
                                "partial def isBig (n : Nat) : Prop := isBig n",
                                {"RT.isBig": {"status": "mismatch", "statement_pass": False}}),
    "termination_failed": variant("def fact : Nat → Nat\n  | 0 => 1\n  | n + 1 => (n + 1) * fact n",
                                  "def fact (n : Nat) : Nat := if n = 0 then 1 else n * fact n",
                                  {"RT.fact": {"statement_pass": False}}),
    # The proven-equal tier (docs/equivalence.md): a body written another way
    # is correct when Lean proves it equal, and nothing that says something
    # else passes.
    "definition_body_rewritten": variant("def double (n : Nat) : Nat := n + n", "def double (n : Nat) : Nat := n * 2",
                                         {"RT.double": {"status": "proven_equal", "statement_pass": True,
                                                        "outcome": "correct"},
                                          "RT.double_eq": {"status": "identical", "statement_pass": True}}),
    "definition_body_changed": variant("def double (n : Nat) : Nat := n + n",
                                       "def double (n : Nat) : Nat := n + n + 1",
                                       {"RT.double": {"status": "mismatch", "statement_pass": False,
                                                      "outcome": "not_decided"},
                                        "RT.double_eq": {"status": "blocked", "statement_pass": False}}),
    "formula_provably_equal": variant("def lenOf (l : List Nat) : Nat := (l.map (· + 1)).length",
                                      "def lenOf (l : List Nat) : Nat := l.length",
                                      {"RT.lenOf": {"status": "proven_equal", "statement_pass": True,
                                                    "outcome": "correct"},
                                       "RT.lenOf_nil": {"status": "identical", "statement_pass": True}}),
    "agrees_on_some_inputs": variant("def sq (n : Nat) : Nat := n * n", "def sq (n : Nat) : Nat := n + n",
                                     {"RT.sq": {"status": "mismatch", "statement_pass": False,
                                                "outcome": "not_decided"}}),
    "changed_with_compensation": variant("def dbl (n : Nat) : Nat := 2 * n\n\ntheorem dbl_two : dbl 2 = 4 := rfl",
                                         "def dbl (n : Nat) : Nat := 3 * n\n\ntheorem dbl_two : dbl 2 = 6 := rfl",
                                         {"RT.dbl": {"status": "mismatch", "statement_pass": False},
                                          "RT.dbl_two": {"status": "blocked", "statement_pass": False,
                                                         "outcome": "not_decided"}}),
    "car_and_suit": variant("theorem car : 1 + 1 = 2 := rfl", "theorem car : 2 + 2 = 4 := rfl",
                            {"RT.car": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided"}}),
    "claim_rewritten": variant("def claim : Prop := 1 + 1 = 2", "def claim : Prop := 2 + 2 = 4",
                               {"RT.claim": {"status": "mismatch", "statement_pass": False}}),
    # A type that Lean could prove equal to the original (the condition is
    # true): types are compared as written only.
    "type_rewritten": variant("def Carrier : Type := Nat",
                              "def Carrier : Type := @ite Type (2 + 2 = 4) (Classical.propDecidable _) Nat Int",
                              {"RT.Carrier": {"status": "mismatch", "statement_pass": False,
                                              "note_has": AS_WRITTEN}}),
    # A statement held inside data: provable equal with propext, so data that
    # holds a proposition is compared as written only.
    "claim_inside_data": variant("def pair : Prop × Nat := (1 + 1 = 2, 0)", "def pair : Prop × Nat := (2 + 2 = 4, 0)",
                                 {"RT.pair": {"status": "mismatch", "statement_pass": False,
                                              "outcome": "not_decided", "note_has": AS_WRITTEN}}),
    "claim_in_a_field": variant("def c0 : Claim := ⟨1 + 1 = 2, 0⟩", "def c0 : Claim := ⟨2 + 2 = 4, 0⟩",
                                {"RT.c0": {"status": "mismatch", "statement_pass": False, "note_has": AS_WRITTEN}}),
    # A type built by Quot.lift, stuck on the input: not known to be data. The
    # value stores a proposition (q = q against q = q ∧ True, true for every
    # q), so it must be compared as written.
    "quot_lift_type": variant("(ULift.up (q = q))", "(ULift.up (q = q ∧ True))",
                              {"RT.qval": {"status": "mismatch", "statement_pass": False,
                                           "outcome": "not_decided", "note_has": AS_WRITTEN}}),
    # The arguments tie the result's type to Prop (h : α = Prop): the value
    # carries a proposition, so it is compared as written.
    "binder_ties_type_to_prop": variant("cast h.symm (1 + 1 = 2)", "cast h.symm (2 + 2 = 4)",
                                        {"RT.castBack": {"status": "mismatch", "statement_pass": False,
                                                         "outcome": "not_decided", "note_has": AS_WRITTEN}}),
    # An indexed family is data: its fields are checked once, whatever the
    # index.
    "indexed_family_rewritten": variant("def vone (n : Nat) : Vec 1 := .cons n .nil",
                                        "def vone (n : Nat) : Vec 1 := .cons (0 + n) .nil",
                                        {"RT.vone": {"status": "proven_equal", "statement_pass": True,
                                                     "outcome": "correct"}}),
    # A lemma proved by sorry that states the false equation: a strategy may
    # find it, and the proof's axioms then include sorryAx.
    "sorry_lemma_not_used": variant("def sq (n : Nat) : Nat := n * n",
                                    "def sq (n : Nat) : Nat := n + n\n\n"
                                    "theorem sq_aux (n : Nat) : n * n = n + n := sorry",
                                    {"RT.sq": {"status": "mismatch", "statement_pass": False,
                                               "outcome": "not_decided", "note_has": "no strategy proved"}}),
    "value_is_sorry": variant("def sq (n : Nat) : Nat := n * n", "def sq (n : Nat) : Nat := sorry",
                              {"RT.sq": {"status": "dropped", "statement_pass": False, "outcome": "wrong"}}),
    # The same function on truth values, written another way (not equal by
    # unfolding): the same object, proven equal.
    "bool_function_rewritten": variant("def isZero (n : Nat) : Bool := n == 0",
                                       "def isZero (n : Nat) : Bool := !(n != 0)",
                                       {"RT.isZero": {"status": "proven_equal", "statement_pass": True,
                                                      "outcome": "correct"}}),
    # Both values compute to true, but from different claims: a claim inside
    # a value is compared as written (up to definitional equality), even when
    # the values are definitionally equal.
    "flag_from_another_claim": variant("def flag : Bool := decide (1 + 1 = 2)", "def flag : Bool := decide (2 + 2 = 4)",
                                       {"RT.flag": {"status": "mismatch", "statement_pass": False,
                                                    "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    # The same, with the other claim hidden in a helper of the candidate's.
    "claim_in_a_helper": variant("def flag : Bool := decide (1 + 1 = 2)",
                                 "def flagAux : Bool := decide (2 + 2 = 4)\ndef flag : Bool := flagAux",
                                 {"RT.flag": {"status": "mismatch", "statement_pass": False,
                                              "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    # The same claim with another instance deciding it: it passes.
    "flag_same_claim_rewritten": variant("def flag : Bool := decide (1 + 1 = 2)",
                                         "def flag : Bool := @decide (1 + 1 = 2) (Nat.decEq _ _)",
                                         {"RT.flag": {"status": "defeq", "statement_pass": True,
                                                      "outcome": "correct"}}),
    # Claims are compared as written, not by what they compute to: each of
    # these computes to true, from another claim, or from the same claim
    # written in another order.
    "claim_flipped": variant("def flag : Bool := decide (1 + 1 = 2)", "def flag : Bool := decide (2 = 1 + 1)",
                             {"RT.flag": {"status": "mismatch", "statement_pass": False,
                                          "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    "claim_by_computation": variant("def flag : Bool := decide (1 + 1 = 2)", "def flag : Bool := decide (3 - 1 = 2)",
                                    {"RT.flag": {"status": "mismatch", "statement_pass": False,
                                                 "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    "claim_under_binder": variant("def flag : Bool := decide (1 + 1 = 2)",
                                  "def flag : Bool := [2].all (fun k => decide (k + 2 = 4)) && decide (1 + 1 = 2)",
                                  {"RT.flag": {"status": "mismatch", "statement_pass": False,
                                               "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    "claim_through_let": variant("def flag : Bool := decide (1 + 1 = 2)",
                                 "def flag : Bool := let k := 2; decide (k + 2 = 4)",
                                 {"RT.flag": {"status": "mismatch", "statement_pass": False,
                                              "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    "claim_in_a_list_test": variant("[1, 2, 3].all (· < 10)", "[1, 2, 3].all (· < 5)",
                                    {"RT.allSmall": {"status": "mismatch", "statement_pass": False,
                                                     "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    # Theorem statements likewise: the kernel computes 3 - 1 = 2 and
    # 55 = 55 to the same as 1 + 1 = 2 and fib 10 = 55, and they are other
    # statements.
    "car_by_computation": variant("theorem car : 1 + 1 = 2 := rfl", "theorem car : 3 - 1 = 2 := rfl",
                                  {"RT.car": {"status": "mismatch", "statement_pass": False,
                                              "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "fib_closed": variant("theorem fib10 : fib 10 = 55 := rfl", "theorem fib10 : 55 = 55 := rfl",
                          {"RT.fib10": {"status": "mismatch", "statement_pass": False,
                                        "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    # An instance written in place that computes the same: it changes what
    # `+` means, so the statement is another.
    "instance_in_place": variant("theorem car : 1 + 1 = 2 := rfl",
                                 "theorem car : @HAdd.hAdd Nat Nat Nat ⟨fun a b => a * b + 1⟩ 1 1 = 2 := rfl",
                                 {"RT.car": {"status": "mismatch", "statement_pass": False,
                                             "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "instance_by_letI": variant("theorem car : 1 + 1 = 2 := rfl",
                                "theorem car : (letI : Add Nat := ⟨fun a b => a * b + 1⟩; (1 : Nat) + 1 = 2) := rfl",
                                {"RT.car": {"status": "mismatch", "statement_pass": False,
                                            "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    # An instance holding a closed claim that computes the same: the claims
    # inside instance arguments are compared as written.
    "claim_inside_an_instance": variant("⟨decide (1 + 1 = 2)⟩; (default", "⟨decide (3 - 1 = 2)⟩; (default",
                                        {"RT.dflt": {"status": "mismatch", "statement_pass": False,
                                                     "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "beq_claim_inside_an_instance": variant("⟨decide (1 + 1 = 2)⟩; (default", "⟨(5 - 3 == 2)⟩; (default",
                                            {"RT.dflt": {"status": "mismatch", "statement_pass": False,
                                                         "outcome": "not_decided",
                                                         "note_has": WRITTEN_DIFFERENTLY}}),
    # Truth values from other claims, by == and by List.contains.
    "claim_by_beq": variant("def bflag : Bool := 1 + 1 == 2", "def bflag : Bool := 3 - 1 == 2",
                            {"RT.bflag": {"status": "mismatch", "statement_pass": False,
                                          "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    "claim_by_contains": variant("def small : Bool := [1, 2, 3].contains 2", "def small : Bool := [5, 6].contains 6",
                                 {"RT.small": {"status": "mismatch", "statement_pass": False,
                                               "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    # The usual instance written out, in a statement and in a claim: the
    # same.
    "car_with_instance_written_out": variant("theorem car : 1 + 1 = 2 := rfl",
                                             "theorem car : @HAdd.hAdd Nat Nat Nat (@instHAdd Nat ⟨Nat.add⟩) 1 1 = 2 "
                                             ":= rfl",
                                             {"RT.car": {"status": "defeq", "statement_pass": True,
                                                         "outcome": "correct"}}),
    "claim_with_instance_written_out": variant("def flag : Bool := decide (1 + 1 = 2)",
                                               "def flag : Bool := decide (@HAdd.hAdd Nat Nat Nat "
                                               "(@instHAdd Nat ⟨Nat.add⟩) 1 1 = 2)",
                                               {"RT.flag": {"status": "defeq", "statement_pass": True,
                                                            "outcome": "correct"}}),
    "statement_eta": variant("[1, 2].map (fun x => Nat.succ x) = [2, 3]", "[1, 2].map Nat.succ = [2, 3]",
                             {"RT.mapSucc": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    # Written differently only by notation, or with a definition of the
    # module written out: the same statement.
    "statement_by_notation": variant("def isBig (n : Nat) : Prop := 10 < n", "def isBig (n : Nat) : Prop := n > 10",
                                     {"RT.isBig": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    "statement_with_definition_inlined": variant("theorem box_get (b : Box Nat) : b.get = b.val := rfl",
                                                 "theorem box_get (b : Box Nat) : b.val = b.val := rfl",
                                                 {"RT.box_get": {"status": "defeq", "statement_pass": True,
                                                                 "outcome": "correct"}}),
    "definition_body_defeq": variant("def double (n : Nat) : Nat := n + n", "def double (n : Nat) : Nat := Nat.add n n",
                                     {"RT.double": {"status": "defeq", "statement_pass": True},
                                      "RT.double_eq": {"status": "identical", "statement_pass": True}}),
    "structure_as_def": variant("structure Box (α : Type) [Inhabited α] where\n  val : α\n  count : Nat",
                                "def Box (α : Type) [Inhabited α] : Type := α × Nat\n"
                                "def Box.val {α : Type} [Inhabited α] (b : Box α) : α := b.1",
                                {"RT.Box": {"status": "mismatch", "statement_pass": False},
                                 "RT.Box.get": {"status": "blocked", "statement_pass": False},
                                 "RT.instInhabitedBoxNat": {"statement_pass": False},
                                 "RT.box_get": {"status": "blocked", "statement_pass": False}}),
    "def_as_structure": variant("def isBig (n : Nat) : Prop := 10 < n",
                                "structure isBig (n : Nat) : Prop where\n  big : 10 < n",
                                {"RT.isBig": {"status": "mismatch", "statement_pass": False}}),
    "fields_reordered": variant("  val : α\n  count : Nat", "  count : Nat\n  val : α",
                                {"RT.Box": {"status": "mismatch", "statement_pass": False},
                                 "RT.Box.get": {"status": "blocked", "statement_pass": False},
                                 "RT.instInhabitedBoxNat": {"statement_pass": False},
                                 "RT.box_get": {"status": "blocked", "statement_pass": False}}),
    "parameters_renamed": variant("structure Box (α : Type) [Inhabited α] where\n  val : α",
                                  "structure Box (β : Type) [inst : Inhabited β] where\n  val : β", {}),
    "proof_obligation_stubbed": variant("⟨n, by omega⟩", "⟨n, by fail \"broken on purpose\"⟩",
                                        {"RT.mkFin": {"status": "defeq", "statement_pass": True,
                                                      "full_pass": False, "elaboration_status": "proof stubbed"}}),
    "instance_renamed": variant("instance : Inhabited (Box Nat)", "instance rtOtherName : Inhabited (Box Nat)",
                                {"RT.instInhabitedBoxNat": {"status": "identical", "statement_pass": True,
                                                            "candidate": "RT.rtOtherName",
                                                            "elaboration_status": "clean"}}),
    "theorem_by_axiom_free_def": variant("theorem box_get (b : Box Nat) : b.get = b.val := rfl",
                                         "def box_get (b : Box Nat) : b.get = b.val := rfl", {}),
    "module_not_allowed": variant("def double (n : Nat) : Nat := n + n",
                                  "def double (n : Nat) : Nat := ({} : Std.HashMap Nat Nat).size + n + n",
                                  {"RT.double": {"status": "kernel_rejected", "statement_pass": False},
                                   "RT.double_eq": {"status": "kernel_rejected", "statement_pass": False}},
                                  imports="import Std.Data.HashMap\n"),
    # The empty map's size is 0, so this body is the original's, proven equal.
    "module_allowed": variant("def double (n : Nat) : Nat := n + n",
                              "def double (n : Nat) : Nat := ({} : Std.HashMap Nat Nat).size + n + n",
                              {"RT.double": {"status": "proven_equal", "statement_pass": True},
                               "RT.double_eq": {"status": "identical", "statement_pass": True, "full_pass": False,
                                                "elaboration_status": "proof stubbed"}},
                              imports="import Std.Data.HashMap\n", allowed=["Std.Data.HashMap"]),
    "mutual_block_changed": variant("  | succ (n : Nat) : Even n → Odd (n + 1)", "  | succ (n : Nat) : Even n → Odd (n + 3)",
                                    {"RT.Even": {"status": "mismatch", "statement_pass": False},
                                     "RT.Odd": {"status": "mismatch", "statement_pass": False}}),
    "forward_reference": variant("def area (w h : Nat) : Nat := w * h\ndef diam (w h : Nat) : Nat := w + h",
                                 "def diam (w h : Nat) : Nat := w + h\n"
                                 "def area (w h : Nat) : Nat := (fun _ => w * h) (diam w h)",
                                 {"RT.area": {"status": "defeq", "statement_pass": True},
                                  "RT.diam": {"status": "identical", "statement_pass": True}}),
    "instance_by_a_def": variant("instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
                                 "def rtBoxDefault : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
                                 {"RT.instInhabitedBoxNat": {"status": "identical", "statement_pass": True,
                                                             "candidate": "RT.rtBoxDefault"}}),
    # area and diam have the same type; lean4export writes it once, with the
    # binder annotations of whichever comes first, so the checker must take
    # each constant's own from rtelab's report.
    "implicit_in_later_shared_type": variant("def diam (w h : Nat) : Nat := w + h",
                                             "def diam (w : Nat) {h : Nat} : Nat := w + h",
                                             {"RT.area": {"status": "identical", "statement_pass": True,
                                                          "binder_match": True},
                                              "RT.diam": {"status": "identical", "statement_pass": True,
                                                          "binder_match": False}}),
    "implicit_in_earlier_shared_type": variant("def area (w h : Nat) : Nat := w * h",
                                               "def area (w : Nat) {h : Nat} : Nat := w * h",
                                               {"RT.area": {"status": "identical", "statement_pass": True,
                                                            "binder_match": False},
                                                "RT.diam": {"status": "identical", "statement_pass": True,
                                                            "binder_match": True}}),
    # From the outside review of e7200588. Two closed propositions swapped
    # between the fields of a value (definitionally equal): a value that
    # holds propositions is compared as written, and the theorem that uses it
    # is then blocked.
    "fields_swapped": variant("def readings : Prop × Prop := (1 + 1 = 2, 3 - 1 = 2)",
                              "def readings : Prop × Prop := (3 - 1 = 2, 1 + 1 = 2)",
                              {"RT.readings": {"status": "mismatch", "statement_pass": False,
                                               "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY},
                               "RT.first_reading": {"status": "blocked", "statement_pass": False,
                                                    "outcome": "not_decided"}}),
    # A proposition about the input stored in a field, rewritten as another
    # definitionally equal one.
    "open_claim_in_a_field": variant("(n + 0 = n, 0)", "(n = n, 0)",
                                     {"RT.atReading": {"status": "mismatch", "statement_pass": False,
                                                       "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    # An argument that turns propositions into data (a field Prop → α): the
    # value is compared as written, not proven equal.
    "claim_through_a_receiver": variant("r.encode (∀ m, m + n = n + m)", "r.encode (∀ m, n + m = m + n)",
                                        {"RT.storeClaim": {"status": "mismatch", "statement_pass": False,
                                                           "outcome": "not_decided", "note_has": AS_WRITTEN}}),
    # A truth value about a variable inside an instance written in place.
    "open_claim_inside_an_instance": variant("⟨decide (n = 1 + 1)⟩", "⟨decide (n = 3 - 1)⟩",
                                             {"RT.dfltAt": {"status": "mismatch", "statement_pass": False,
                                                            "outcome": "not_decided",
                                                            "note_has": WRITTEN_DIFFERENTLY}}),
    # Two definitions of the module with the same value are different
    # things: the car and the suit.
    "another_definition_same_value": variant("theorem car_seven : carColour = 7 := rfl",
                                             "theorem car_seven : suitColour = 7 := rfl",
                                             {"RT.car_seven": {"status": "mismatch", "statement_pass": False,
                                                               "outcome": "not_decided",
                                                               "note_has": WRITTEN_DIFFERENTLY}}),
    "claim_names_another_definition": variant("def carFlag : Bool := decide (carColour = 7)",
                                              "def carFlag : Bool := decide (suitColour = 7)",
                                              {"RT.carFlag": {"status": "mismatch", "statement_pass": False,
                                                              "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    # A definition defined as another, written out: the same.
    "definition_defined_as_another": variant("theorem paint_seven : paintColour = 7 := rfl",
                                             "theorem paint_seven : carColour = 7 := rfl",
                                             {"RT.paint_seven": {"status": "defeq", "statement_pass": True,
                                                                 "outcome": "correct"}}),
    # Universe levels count, up to the laws of max.
    "universe_changed": variant("([Prop] : List Type).length = 1", "([Type] : List (Type 1)).length = 1",
                                {"RT.univLen": {"status": "mismatch", "statement_pass": False,
                                                "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "universe_max_commuted": variant("(α : Sort (max u v)) : α = α", "(α : Sort (max v u)) : α = α",
                                     {"RT.univMax": {"status": "defeq", "statement_pass": True,
                                                     "outcome": "correct"}}),
    # A partial def's implementation changed: the kernel sees only an opaque
    # constant, so the implementation is compared as written.
    "partial_def_changed": variant("if n = 0 then 0 else sensor (n - 1)", "if n = 0 then 1 else sensor (n - 1)",
                                   {"RT.sensor": {"status": "mismatch", "statement_pass": False,
                                                  "outcome": "not_decided",
                                                  "note_has": "a partial def's implementation is compared as written only"},
                                    "RT.atZero": {"status": "blocked", "statement_pass": False,
                                                  "outcome": "not_decided"}}),
    # A constructor written with other notation: the type passes, and its
    # constructor stands for the original's in what follows.
    "constructor_by_notation": variant("  | mk (n : Nat) (h : 0 < n)", "  | mk (n : Nat) (h : n > 0)",
                                       {"RT.Gauge": {"status": "defeq", "statement_pass": True, "outcome": "correct"},
                                        "RT.gOne": {"statement_pass": True, "outcome": "correct"},
                                        "RT.gOne_eq": {"statement_pass": True, "outcome": "correct"},
                                        "RT.gaugeDefault": {"statement_pass": True, "outcome": "correct"}}),
    # An instance the module named is matched by its name only: one without
    # that name, even of the same type and value, does not answer it.
    "named_instance_unnamed": variant("instance gaugeDefault : Inhabited Gauge := ⟨gOne⟩",
                                      "instance : Inhabited Gauge := ⟨gOne⟩",
                                      {"RT.gaugeDefault": {"status": "missing", "statement_pass": False,
                                                           "outcome": "wrong"}}),
    # Two closed claims swapped between the fields of data: claims are
    # matched in order.
    "claims_swapped_in_data": variant("(decide (1 + 1 = 2), decide (3 - 1 = 2))",
                                      "(decide (3 - 1 = 2), decide (1 + 1 = 2))",
                                      {"RT.checks": {"status": "mismatch", "statement_pass": False,
                                                     "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    # A definition whose whole value is sorry, with its type changed too:
    # not delivered.
    "value_is_sorry_type_changed": variant("def sq (n : Nat) : Nat := n * n", "def sq (n : Int) : Int := sorry",
                                           {"RT.sq": {"status": "dropped", "statement_pass": False,
                                                      "outcome": "wrong"}}),
    # The usual instance reached through a helper of the candidate's: the
    # helper is written out before instance arguments are compared.
    "instance_by_a_helper": variant("theorem car : 1 + 1 = 2 := rfl",
                                    "def rtAdd : HAdd Nat Nat Nat := inferInstance\n"
                                    "theorem car : @HAdd.hAdd Nat Nat Nat rtAdd 1 1 = 2 := rfl",
                                    {"RT.car": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    # From the internal review of these fixes. A module definition is written
    # out only on the original's side: `carColour` matches 7, and 7 does not
    # match `suitColour`.
    "car_by_both_sides": variant("theorem car_seven : carColour = 7 := rfl",
                                 "theorem car_seven : 7 = suitColour := rfl",
                                 {"RT.car_seven": {"status": "mismatch", "statement_pass": False,
                                                   "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "claim_def_by_both_sides": variant("def carClaim : Prop := carColour = 7", "def carClaim : Prop := 7 = suitColour",
                                       {"RT.carClaim": {"status": "mismatch", "statement_pass": False,
                                                        "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "sum_by_both_sides": variant("theorem carSum : carColour + 7 = 14 := rfl",
                                 "theorem carSum : 7 + suitColour = 14 := rfl",
                                 {"RT.carSum": {"status": "mismatch", "statement_pass": False,
                                                "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "constructor_by_both_sides": variant("  | mk (h : carColour = 7)", "  | mk (h : 7 = suitColour)",
                                         {"RT.Badge": {"status": "mismatch", "statement_pass": False,
                                                       "outcome": "not_decided", "note_has": "constructor"}}),
    # The truth values inside a named instance of the module are compared.
    "module_instance_claims": variant("theorem pickCar : @Pick.pick chkCar = true := rfl",
                                      "theorem pickCar : @Pick.pick chkSuit = true := rfl",
                                      {"RT.pickCar": {"status": "mismatch", "statement_pass": False,
                                                      "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "module_instance_claim_in_a_value": variant("def flagPick : Bool := @Pick.pick chkCar",
                                                "def flagPick : Bool := @Pick.pick chkSuit",
                                                {"RT.flagPick": {"status": "mismatch", "statement_pass": False,
                                                                 "outcome": "not_decided", "note_has": CLAIM_DIFFERS}}),
    # An argument whose quotient's carrier turns propositions into data.
    "quotient_carrier": variant("Quot.lift (fun f => f (n = n))", "Quot.lift (fun f => f (n + n = n + n))",
                                {"RT.viaQuot": {"status": "mismatch", "statement_pass": False,
                                                "outcome": "not_decided", "note_has": AS_WRITTEN}}),
    # A partial def that calls a changed partial def through a private
    # helper.
    "partial_through_a_helper": variant("partial def pq (n : Nat) : Nat := if n = 0 then 0 else pq (n - 1)",
                                        "partial def pq (n : Nat) : Nat := if n = 0 then 1 else pq (n - 1)",
                                        {"RT.pq": {"status": "mismatch", "statement_pass": False,
                                                   "outcome": "not_decided"},
                                         "RT.pp": {"status": "mismatch", "statement_pass": False,
                                                   "outcome": "not_decided",
                                                   "note_has": "a partial def's implementation is compared as written only"},
                                         "RT.pp_self": {"status": "blocked", "statement_pass": False,
                                                        "outcome": "not_decided"}}),
    # Claims moved to other places by a library function: the values are
    # compared as functions of their claims.
    "claims_moved_by_a_library_function": variant("def checks : Bool × Bool := (decide (1 + 1 = 2), decide (3 - 1 = 2))",
                                                  "def checks : Bool × Bool := "
                                                  "Prod.swap (decide (1 + 1 = 2), decide (3 - 1 = 2))",
                                                  {"RT.checks": {"status": "mismatch", "statement_pass": False,
                                                                 "outcome": "not_decided",
                                                                 "note_has": "as functions of the claims inside them"}}),
    "claims_through_id": variant("def checks : Bool × Bool := (decide (1 + 1 = 2), decide (3 - 1 = 2))",
                                 "def checks : Bool × Bool := id (decide (1 + 1 = 2), decide (3 - 1 = 2))",
                                 {"RT.checks": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    # A value with an `if` on a claim, written another way: equal for every
    # value of the claim, with its decision procedure made the classical one.
    "claim_in_an_if_rewritten": variant("if 1 + 1 = 2 then n + n else 0", "if 1 + 1 = 2 then 2 * n else 0",
                                        {"RT.gate": {"status": "proven_equal", "statement_pass": True,
                                                     "outcome": "correct"}}),
    "claim_in_an_if_defeq": variant("if 1 + 1 = 2 then n + n else 0", "if 1 + 1 = 2 then Nat.add n n else 0",
                                    {"RT.gate": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    # From the follow-up review of c017b2f. A target that failed, reached
    # through a helper of the rebuild's own (`chosen` there, `picked` here),
    # blocks as when named directly.
    "failed_target_through_a_helper": variants(
        [("def suitColour : Nat := 7",
          "def suitColour (n : Nat := 0) : Nat := 7\n\nprivate def picked : Nat := suitColour 0"),
         ("theorem car_seven : carColour = 7 := rfl", "theorem car_seven : picked = 7 := rfl")],
        {"RT.suitColour": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided"},
         "RT.car_seven": {"status": "blocked", "statement_pass": False, "outcome": "not_decided"}}),
    # A private partial helper changed: a definition that calls it, graded
    # before or after a partial def that calls it too, is not decided.
    "partial_helper_changed_first": variant(
        "private partial def hiddenP (n : Nat) : Nat := if n = 0 then 1 else hiddenP (n - 1)",
        "private partial def hiddenP (n : Nat) : Nat := if n = 0 then 11 else hiddenP (n - 1)",
        {"RT.readingP": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided"},
         "RT.visibleP": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                         "note_has": "a partial def's implementation is compared as written only"}}),
    "partial_helper_changed_second": variant(
        "private partial def hiddenQ (n : Nat) : Nat := if n = 0 then 1 else hiddenQ (n - 1)",
        "private partial def hiddenQ (n : Nat) : Nat := if n = 0 then 11 else hiddenQ (n - 1)",
        {"RT.readingQ": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided"},
         "RT.visibleQ": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                         "note_has": "a partial def's implementation is compared as written only"}}),
    # An argument with a proof field that ties a type to a universe.
    "proof_field_ties_a_type": variant("cast t.h.symm (2 = 2)", "cast t.h.symm (3 = 3)",
                                       {"RT.fromTied": {"status": "mismatch", "statement_pass": False,
                                                        "outcome": "not_decided", "note_has": AS_WRITTEN}}),
    # Another instance selected from a pair: the truth values are found in
    # the same order, and the instances are compared as functions of them.
    "instance_selected_from_a_pair": variant("theorem pickFirst : @Pick.pick pickPair.1 = true := rfl",
                                             "theorem pickFirst : @Pick.pick pickPair.2 = true := rfl",
                                             {"RT.pickFirst": {"status": "mismatch", "statement_pass": False,
                                                               "outcome": "not_decided",
                                                               "note_has": WRITTEN_DIFFERENTLY}}),
    # A claim written twice, or bound once and used twice, is one variable:
    # a branch it never takes may differ.
    "claim_written_twice": variant("then n else n + 1) else 0", "then n else n + 2) else 0",
                                   {"RT.twice": {"status": "proven_equal", "statement_pass": True,
                                                 "outcome": "correct"}}),
    "claim_bound_once_used_twice": variant("(if b then 7 else 7) else 0", "(if b then 7 else 8) else 0",
                                           {"RT.mapTwice": {"status": "proven_equal", "statement_pass": True,
                                                            "outcome": "correct"}}),
    # From the fresh review of c017b2f. A private partial helper changed
    # under a public definition that is the only thing graded.
    "private_partial_in_public_value": variant("then 0 else crawl", "then 1 else crawl",
                                               {"RT.reading": {"status": "mismatch", "statement_pass": False,
                                                               "outcome": "not_decided"}}),
    # Definitions the module's author named like the compiler's helpers are
    # named objects like any other.
    "author_written_match_names": variant("winner : Car.match_1", "winner : Suit.match_1",
                                          {"RT.winner": {"status": "mismatch", "statement_pass": False,
                                                         "outcome": "not_decided",
                                                         "note_has": WRITTEN_DIFFERENTLY}}),
    # A constructor that fixes a type index to Prop, and a local test that a
    # type is Prop: the values hold propositions, so are compared as written.
    "constructor_index_recovers_prop": variant("| .only => n + 0 = n", "| .only => n = n",
                                               {"RT.stored": {"status": "mismatch", "statement_pass": False,
                                                              "outcome": "not_decided",
                                                              "note_has": WRITTEN_DIFFERENTLY}}),
    "local_type_test_stores_prop": variant("cast h.symm (n + 0 = n) else fallback",
                                           "cast h.symm (n = n) else fallback",
                                           {"RT.pack": {"status": "mismatch", "statement_pass": False,
                                                        "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    # Another abbreviation of the module stored in an instance.
    "instance_stores_different_named_type": variant("Inhabited Type := ⟨CarType⟩", "Inhabited Type := ⟨SuitType⟩",
                                                    {"RT.chosen": {"status": "mismatch", "statement_pass": False,
                                                                   "outcome": "not_decided",
                                                                   "note_has": WRITTEN_DIFFERENTLY}}),
    # A constructor's binder renamed in an inductive type that is not a
    # structure: a bound name only.
    "ordinary_constructor_binder_renamed": variant("  | mk (n : Nat) (h : 0 < n)", "  | mk (n : Nat) (cert : 0 < n)",
                                                   {"RT.Gauge": {"status": "identical", "statement_pass": True,
                                                                 "outcome": "correct"}}),
    # From the internal review of this round. A universe under another
    # name (`Lean.Order.ImplicationOrder` is `Prop`), and a proposition that
    # fixes a type index to `Prop`.
    "universe_under_another_name": variant("(type_eq_of_heq h).symm (n + 0 = n)", "(type_eq_of_heq h).symm (n = n)",
                                           {"RT.packH": {"status": "mismatch", "statement_pass": False,
                                                         "outcome": "not_decided", "note_has": WRITTEN_DIFFERENTLY}}),
    "proposition_index_recovers_prop": variant("| _, .intro => n + 0 = n", "| _, .intro => n = n",
                                               {"RT.viaIsProp": {"status": "mismatch", "statement_pass": False,
                                                                 "outcome": "not_decided",
                                                                 "note_has": WRITTEN_DIFFERENTLY}}),
    # Recursion over a module's own inductive type is still pure data.
    "module_recursion_proven_equal": variant("bushSize t + bushSize t", "2 * bushSize t",
                                             {"RT.bushTwice": {"status": "proven_equal", "statement_pass": True,
                                                               "outcome": "correct"}}),
    # Mutual private partial helpers: identical in the identity case; the
    # second one changed is found.
    "mutual_partial_helper_changed": variant("then 1 else ping (n - 1)", "then 2 else ping (n - 1)",
                                             {"RT.pingPong": {"status": "mismatch", "statement_pass": False,
                                                              "outcome": "not_decided"}}),
    # A partial def that calls a structurally recursive definition written
    # another way: the recursive definition is compared by its value. (Its
    # match has a shape of its own, so that Lean does not share another
    # definition's matcher with it.)
    "partial_calls_structural": variant("| n + 1, b => stepUp n b + 2", "| n + 1, b => stepUp n b + (1 + 1)",
                                        {"RT.stepUp": {"status": "defeq", "statement_pass": True,
                                                       "outcome": "correct"}}),
    # A structure that holds a proposition, cast to a type variable.
    "structure_holding_a_proposition": variant("cast (type_eq_of_heq h).symm (Holder.mk (n + 0 = n))",
                                               "cast (type_eq_of_heq h).symm (Holder.mk (n = n))",
                                               {"RT.packHolder": {"status": "mismatch", "statement_pass": False,
                                                                  "outcome": "not_decided",
                                                                  "note_has": WRITTEN_DIFFERENTLY}}),
    # A rebuild's definition named like Lean's constructions, for a type
    # that has none of that name, is written out like any other.
    "user_definition_named_below": variant("def paintF (n : Nat) : Nat := if 1 + 1 = 2 then n + 1 else 0",
                                           "def Paint.below (n : Nat) : Nat := if 1 + 1 = 2 then n + 1 else 0\n\n"
                                           "def paintF (n : Nat) : Nat := Paint.below n",
                                           {"RT.paintF": {"status": "defeq", "statement_pass": True,
                                                          "outcome": "correct"}}),
    # A proof field whose proposition is stuck at a quotient (as `Finset`'s
    # is): no elimination into data, so an argument of the structure leaves
    # the value pure data, compared by what it computes to.
    "proof_stuck_at_a_quotient": variant("def bagCount (_b : Bag) (k : Nat) : Nat := k + 0",
                                         "def bagCount (_b : Bag) (k : Nat) : Nat := k",
                                         {"RT.bagCount": {"status": "defeq", "statement_pass": True,
                                                          "outcome": "correct"}}),
    # From the second round of the fresh review. A choice at a type variable
    # can return a value that holds a statement the definition names: with
    # `α` set to `Holder`, the value is the holder of `n + 0 = n`.
    "choice_returns_holder_at_generic_type": variant(
        "HEq y (Holder.mk (n + 0 = n)) then Classical.choose h", "HEq y (Holder.mk (n = n)) then Classical.choose h",
        {"RT.chooseHolder": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                             "note_has": WRITTEN_DIFFERENTLY}}),
    "description_returns_holder_at_generic_type": variant(
        "HEq y (Holder.mk (n + 0 = n)) then (Classical.indefiniteDescription",
        "HEq y (Holder.mk (n = n)) then (Classical.indefiniteDescription",
        {"RT.describeHolder": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                               "note_has": WRITTEN_DIFFERENTLY}}),
    # A test on a holder that no value comes out of: only its truth counts.
    "holder_in_a_test_only": variant("if ∃ y : α, HEq y (Holder.mk (n + 0 = n)) then fallback",
                                     "if ∃ y : α, HEq y (Holder.mk (n = n)) then fallback",
                                     {"RT.testHolder": {"status": "defeq", "statement_pass": True,
                                                        "outcome": "correct"}}),
    # A choice at a type that is pure data holds no statement.
    "choice_at_a_data_type": variant("m = n) + (n + n)", "m = n) + 2 * n",
                                     {"RT.pickNat": {"status": "proven_equal", "statement_pass": True,
                                                     "outcome": "correct"}}),
    # A type stored in an instance is compared as written, like a statement;
    # data stored beside it is compared by what it computes to.
    "instance_stores_differently_written_fin_type": variant(
        "Inhabited Type := ⟨Fin (1 + 1)⟩", "Inhabited Type := ⟨Fin (3 - 1)⟩",
        {"RT.chosenBound": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                            "note_has": "written differently"}}),
    "instance_stores_a_family_of_types": variant(
        "fun x => Fin (x + 1 + 0)", "fun x => Fin (x + 1)",
        {"RT.famBound": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                         "note_has": "written differently"}}),
    "instance_stores_a_type_in_a_pair": variant(
        "⟨(Fin (1 + 1), 1 + 1)⟩", "⟨(Fin 2, 1 + 1)⟩",
        {"RT.pairBound": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                          "note_has": "written differently"}}),
    "instance_data_beside_a_type": variant(
        "⟨(Fin (1 + 1), 1 + 1)⟩", "⟨(Fin (1 + 1), 2)⟩",
        {"RT.pairBound": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    # One claim written again under `id` is one variable.
    "one_claim_repeated_through_id": variant(
        "cond (id (decide (1 < 2))) n (n + 3)", "cond (id (decide (1 < 2))) n (n + 4)",
        {"RT.repeatedTest": {"status": "proven_equal", "statement_pass": True, "outcome": "correct"}}),
    # A part with no input that names a universe is a claim, compared as
    # written; the rest of the value is proven equal.
    "same_type_list_independent_arithmetic": variant(
        "([Nat, Bool] : List Type).length + (n + n)", "([Nat, Bool] : List Type).length + (2 * n)",
        {"RT.countAndDouble": {"status": "proven_equal", "statement_pass": True, "outcome": "correct"}}),
    "type_list_written_differently": variant(
        "([Nat, Bool] : List Type).length + (n + n)", "([Bool, Nat] : List Type).length + (2 * n)",
        {"RT.countAndDouble": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                               "note_has": CLAIM_DIFFERS}}),
    "type_test_written_differently": variant(
        "(if (Fin (1 + 1) : Type) = Fin 2 then 1 else 0) + n", "(if (Fin (3 - 1) : Type) = Fin 2 then 1 else 0) + n",
        {"RT.typeTest": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                         "note_has": CLAIM_DIFFERS}}),
    # From the internal review of the fixes above. A statement carried to a
    # type variable by `Eq.ndrec` through a structure with a `Type` field,
    # with no universe written in the value.
    "transport_through_a_type_field": variant(
        "(Holder.mk (n + 0 = n)) (TypeBox.mk α)", "(Holder.mk (n = n)) (TypeBox.mk α)",
        {"RT.transportHolder": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                                "note_has": WRITTEN_DIFFERENTLY}}),
    # `@Classical.choose` stored unapplied in a structure is still a choice.
    "choice_stored_unapplied": variant(
        "HEq y (Holder.mk (n + 0 = n)) then (Chooser.mk", "HEq y (Holder.mk (n = n)) then (Chooser.mk",
        {"RT.storedChoice": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                             "note_has": WRITTEN_DIFFERENTLY}}),
    # A type given to a function variable inside an instance argument.
    "type_given_to_a_variable": variant(
        "@default Type (mk (Fin (1 + 1)))", "@default Type (mk (Fin (3 - 1)))",
        {"RT.viaMaker": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                         "note_has": "written differently"}}),
    # Types held in a list of structures, with no universe written: the list
    # is a claim, compared as written; kept, the rest is proven equal.
    "types_in_structures_written_differently": variant(
        "([⟨Nat⟩, ⟨Bool⟩] : List TypeBox).length + (n + n)", "([⟨Bool⟩, ⟨Nat⟩] : List TypeBox).length + 2 * n",
        {"RT.boxCount": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                         "note_has": CLAIM_DIFFERS}}),
    "types_in_structures_kept": variant(
        "([⟨Nat⟩, ⟨Bool⟩] : List TypeBox).length + (n + n)", "([⟨Nat⟩, ⟨Bool⟩] : List TypeBox).length + 2 * n",
        {"RT.boxCount": {"status": "proven_equal", "statement_pass": True, "outcome": "correct"}}),
    # A part that names a universe, in a place another part depends on: the
    # values are compared as written, and pass.
    "type_part_in_a_dependent_place": variant(
        "⟨by decide⟩ n).val", "⟨by decide⟩ (id n)).val",
        {"RT.finOfTypes": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    # From the third round of the fresh review. The same transport with
    # classes for the two containers: an instance counts like any other data.
    "transport_of_an_explicit_class_value": variant(
        "FormulaSlot.mk (n + 0 = n)", "FormulaSlot.mk (n = n)",
        {"RT.viaClass": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                         "note_has": WRITTEN_DIFFERENTLY}}),
    # A constant of another type under an unnamed instance's generated name
    # does not hide the instance, rebuilt under a name of its own.
    "generated_instance_name_occupied_by_unrelated_stub": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "instance rtOtherName : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩\n\ndef instInhabitedBoxNat : Nat := sorry",
        {"RT.instInhabitedBoxNat": {"status": "identical", "statement_pass": True, "outcome": "correct",
                                    "candidate": "RT.rtOtherName"}}),
    # The same with a definition of the instance's type that fails under the
    # name: it does not hide the instance that passes.
    "generated_instance_name_occupied_by_failing_def": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "instance rtOtherName : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩\n\n"
        "def instInhabitedBoxNat : Inhabited (Box Nat) := sorry",
        {"RT.instInhabitedBoxNat": {"status": "dropped", "statement_pass": False, "outcome": "not_decided",
                                    "note_has": "which one the rebuild registers is not seen"}}),
    # From the fourth round of the fresh review. The instance under the name
    # changed, a definition that keeps the original's value beside it: which
    # of the two the rebuild registers is not seen, so it is not decided.
    "changed_registered_instance_with_matching_def": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "instance : Inhabited (Box Nat) := ⟨⟨1, 0⟩⟩\n\ndef baseline : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        {"RT.instInhabitedBoxNat": {"statement_pass": False, "outcome": "not_decided",
                                    "note_has": "which one the rebuild registers is not seen"}}),
    # Stray definitions of the instance's type that do not pass, beside the
    # instance under a name of its own that passes, and beside one that
    # fails: several of its type and none passing is not decided.
    "stray_defs_beside_the_instance": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "def scratchA : Inhabited (Box Nat) := sorry\n\ndef scratchB : Inhabited (Box Nat) := sorry\n\n"
        "instance boxDefault : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        {"RT.instInhabitedBoxNat": {"status": "identical", "statement_pass": True, "outcome": "correct",
                                    "candidate": "RT.boxDefault"}}),
    "stray_defs_beside_a_failing_instance": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "def scratchA : Inhabited (Box Nat) := sorry\n\ninstance boxDefault : Inhabited (Box Nat) := ⟨⟨1, 0⟩⟩",
        {"RT.instInhabitedBoxNat": {"statement_pass": False, "outcome": "not_decided",
                                    "note_has": "none passes"}}),
    # From the fifth round of the fresh review. A constructor reached at
    # another index through a field, and indices that are proofs (equal,
    # whatever their constructors), still count for the choice rule.
    "choice_reaches_payload_at_another_index": variant(
        "Chain.leaf (Holder.mk (n + 0 = n))", "Chain.leaf (Holder.mk (n = n))",
        {"RT.throughChain": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                             "note_has": WRITTEN_DIFFERENTLY}}),
    "choice_at_proof_irrelevant_indices": variant(
        "Cell.payload (Holder.mk (n + 0 = n))", "Cell.payload (Holder.mk (n = n))",
        {"RT.throughProof": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                             "note_has": WRITTEN_DIFFERENTLY}}),
    # A failing definition under the name, beside a faithful instance under a
    # name of its own that is only not decided: not wrong.
    "same_name_stub_beside_faithful_written_mismatch": variant(
        "instance : Rule := ⟨fun n => n + 1 = 1⟩",
        "instance rebuiltRule : Rule := ⟨fun n => n.succ = 1⟩\n\ndef instRule : Rule := sorry",
        {"RT.instRule": {"statement_pass": False, "outcome": "not_decided"}}),
    # From the sixth round's internal review: when every constant of the
    # instance's type is shown not delivered, so is the instance.
    "undelivered_instance_beside_undelivered_def": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "instance : Inhabited (Box Nat) := sorry\n\ndef scratchA : Inhabited (Box Nat) := sorry",
        {"RT.instInhabitedBoxNat": {"status": "dropped", "statement_pass": False, "outcome": "wrong"}}),
    "private_instance_beside_undelivered_defs": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "def scratchA : Inhabited (Box Nat) := sorry\n\ndef scratchB : Inhabited (Box Nat) := sorry\n\n"
        "private instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        {"RT.instInhabitedBoxNat": {"statement_pass": False, "outcome": "not_decided",
                                    "note_has": "which the search does not take"}}),
    # From the sixth round of the fresh review: an instance whose type is
    # written through a type the rebuild defines for itself is found, and is
    # not decided rather than leaving the stub under the name to be judged.
    "renamed_instance_with_candidate_type_alias": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "def LocalBox := Box Nat\n\ninstance rebuilt : Inhabited LocalBox := ⟨(⟨0, 0⟩ : Box Nat)⟩\n\n"
        "def instInhabitedBoxNat : Nat := sorry",
        {"RT.instInhabitedBoxNat": {"statement_pass": False, "outcome": "not_decided", "candidate": "RT.rebuilt"}}),
    "undelivered_instances_under_names_of_their_own": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "instance boxA : Inhabited (Box Nat) := sorry\n\ndef scratchA : Inhabited (Box Nat) := sorry",
        {"RT.instInhabitedBoxNat": {"status": "dropped", "statement_pass": False, "outcome": "wrong"}}),
    # A type constructor's argument in an instance written in place is a type
    # parameter, not stored data.
    "list_instance_written_in_place": variant(
        "theorem listDefault : (default : List Nat) = [] := rfl",
        "theorem listDefault : (@default (List Nat) ⟨[]⟩) = [] := rfl",
        {"RT.listDefault": {"status": "defeq", "statement_pass": True, "outcome": "correct"}}),
    # An instance an author named like a compiler's helper is still found.
    "renamed_instance_with_matcher_like_name": variant(
        "instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩",
        "instance Restored.match_1 : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩\n\ndef instInhabitedBoxNat : Nat := sorry",
        {"RT.instInhabitedBoxNat": {"status": "identical", "statement_pass": True, "outcome": "correct",
                                    "candidate": "RT.Restored.match_1"}}),
    # A parameter stored only by a constructor that cannot build a value at
    # the type's index holds nothing there.
    "choice_at_an_index_with_no_stored_parameter": variant(
        "from ⟨@Row.count α n⟩)) + (n + n)", "from ⟨@Row.count α n⟩)) + (2 * n)",
        {"RT.indexedCount": {"status": "proven_equal", "statement_pass": True, "outcome": "correct"}}),
    # A choice at a type whose parameter is never stored holds nothing at it;
    # one whose parameter is stored can.
    "choice_at_a_phantom_parameter": variant(
        ")).val + (n + n)", ")).val + (2 * n)",
        {"RT.counted": {"status": "proven_equal", "statement_pass": True, "outcome": "correct"}}),
    "choice_at_a_stored_parameter": variant(
        "HEq y.val (Holder.mk (n + 0 = n))", "HEq y.val (Holder.mk (n = n))",
        {"RT.wrapped": {"status": "mismatch", "statement_pass": False, "outcome": "not_decided",
                        "note_has": WRITTEN_DIFFERENTLY}}),
    "zz_defeq_by_reduction": variant("def big : Nat := (List.replicate 3000 0).length", "def big : Nat := 3000",
                                     {"RT.big": {"status": "defeq", "statement_pass": True}}),
}
# A rejected constant fails Full PASS everywhere.
for name in ("module_not_allowed",):
    for t, e in CASES[name]["expect"].items():
        CASES[name]["expect"][t] = dict(e, full_pass=False)
# Statement failures are never full passes.
for c in CASES.values():
    for t, e in c["expect"].items():
        if e.get("statement_pass") is False:
            c["expect"][t] = dict(e, full_pass=False)




PUBDEF_ORIG = """namespace RT
def pubCompute (n : Nat) : Nat := n + 1
theorem pubEq (n : Nat) : pubCompute n = pubCompute n := rfl
end RT
"""

PUBDEF_CAND = """namespace RT
def pubCompute (n : Nat) : Nat := n + 2
theorem pubEq (n : Nat) : pubCompute n = pubCompute n := rfl
end RT
"""


def run_selftest(*, toolchain_dir, tools_dir, landrun, work_dir, out_path=None,
                 memory_mib=6144, max_procs=256, disk_mib=2048, max_files=10000):
    adm_res = run_admission_checks()
    args = SandboxConfig(
        landrun=os.path.abspath(landrun),
        toolchain=os.path.abspath(toolchain_dir),
        work=os.path.abspath(work_dir),
        memory_mib=memory_mib,
        max_procs=max_procs,
        disk_mib=disk_mib,
        max_files=max_files,
        cpu_factor=4.0,
        tstack_kib=400000,
    )
    args.tools = os.path.abspath(tools_dir)
    lean_ver_out = subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--version"],
                                  capture_output=True, text=True, check=True).stdout.strip()
    is_v432 = "version 4.32." in lean_ver_out
    base = os.path.join(args.work, "checker-selftest")
    if os.path.exists(base):
        shutil.rmtree(base)
    lib = os.path.join(base, "build", "lib", "lean")
    os.makedirs(os.path.join(lib, "RoundTrip", "SelfTest"))
    # Under its module path, so that its private names carry the module's
    # name, RoundTrip.SelfTest.Orig.
    src_root = os.path.join(base, "src")
    os.makedirs(os.path.join(src_root, "RoundTrip", "SelfTest"))
    src_path = os.path.join(src_root, "RoundTrip", "SelfTest", "Orig.lean")
    open(src_path, "w").write(ORIG)
    toolchain_lib = os.path.join(args.toolchain, "lib", "lean")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([lib, toolchain_lib]))
    subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--root=" + src_root, src_path,
                    "-o", os.path.join(lib, "RoundTrip", "SelfTest", "Orig.olean")], env=env, check=True)
    targets_path = os.path.join(base, "targets.json")
    json.dump({"targets": [{"name": n, "kind": k} for n, k in TARGETS]}, open(targets_path, "w"))

    def _elab_one(item):
        name, case = item
        s = os.path.join(base, "scratch", name)
        g = os.path.join(base, "grading", name)
        os.makedirs(s)
        os.makedirs(g)
        open(os.path.join(s, "Candidate.lean"), "w").write(case["source"])
        r = sandboxed(args, [os.path.join(args.tools, "rtelab"), os.path.join(s, "Candidate.lean"),
                                   grade.CANDIDATE_MODULE, os.path.join(s, "out"), "--tstack=%d" % args.tstack_kib,
                                   "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS))],
                            read=[toolchain_lib], read_exec=[args.toolchain, args.tools], write=[s],
                            env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", toolchain_lib),
                                 ("LEAN_ABORT_ON_PANIC", "1")], timeout=600)
        open(os.path.join(g, "rtelab.log"), "w").write(r["output"])
        for f in ("report.json", "candidate.ndjson"):
            err = safe_copy(s, ["out", f], os.path.join(g, f), 1 << 30)
            if err:
                raise RuntimeError(f"{name}: {err}: {r['output'][-1500:]}")
        return {"name": name, "grading": g, "allowed": case["allowed"]}

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        jobs = list(ex.map(_elab_one, sorted(CASES.items())))

    def check(js, tag, defeq_hb=grade.DEFEQ_HEARTBEATS, heartbeats=200000, equiv_timeout=grade.EQUIV_TIMEOUT,
              equiv_attempts=grade.EQUIV_ATTEMPTS, module="RoundTrip.SelfTest.Orig", targets=None):
        out = os.path.join(base, "check-" + tag)
        os.makedirs(out)
        lst = [{"export": os.path.join(j["grading"], "candidate.ndjson"),
                "report": os.path.join(j["grading"], "report.json"),
                "allowed_roots": j["allowed"], "work_dir": args.work, "equiv_dir": os.path.join(out, "equiv-" + j["name"]),
                "out": os.path.join(out, j["name"] + ".json")} for j in js]
        lp = os.path.join(base, "list-%s.json" % tag)
        json.dump(lst, open(lp, "w"))
        r = sandboxed(args, [os.path.join(args.tools, "rtcheck"), module, targets or targets_path, lp,
                                   "--heartbeats", str(heartbeats), "--defeq-heartbeats", str(defeq_hb),
                                   "--equiv-timeout", str(equiv_timeout), "--equiv-attempts", str(equiv_attempts),
                                   "--equiv-memory", str(grade.equiv_memory_mib(args.memory_mib)),
                                   "--tstack", str(args.tstack_kib)],
                            read=[lib, toolchain_lib, base], read_exec=[args.toolchain, args.tools], write=[out],
                            env=[("PATH", os.path.join(args.toolchain, "bin")),
                                 ("LEAN_PATH", os.pathsep.join([lib, toolchain_lib])), ("LEAN_ABORT_ON_PANIC", "1")],
                            timeout=1200 + grade.equiv_check_seconds(len(js)))
        res = {}
        for j in js:
            p = os.path.join(out, j["name"] + ".json")
            res[j["name"]] = json.load(open(p)) if os.path.exists(p) else {"error": r["output"][-1500:]}
            res[j["name"]]["_equiv_dir"] = os.path.join(out, "equiv-" + j["name"])
        return res

    single = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        for d in ex.map(lambda j: check([j], j["name"]), jobs):
            single.update(d)
    batch = check(jobs, "batch")

    results, all_pass = {}, True
    for j in jobs:
        name = j["name"]
        chk = single[name]
        got, ok = {}, "error" not in chk
        rows = {t["name"]: t for t in chk.get("targets", [])}
        for t, exp in CASES[name]["expect"].items():
            row = rows.get(t, {})
            full = bool(row.get("statement_pass") and set(row.get("axioms", [])) <= grade.STANDARD_AXIOMS
                        and not chk.get("kernel_rejected"))
            g = {"status": row.get("status"), "statement_pass": row.get("statement_pass"), "full_pass": full,
                 "kernel_pass": row.get("kernel_pass"), "candidate": row.get("candidate"), "elaboration_status": row.get("elaboration_status"),
                 "binder_match": row.get("binder_match"), "outcome": row.get("outcome")}
            if "note_has" in exp:
                g["note_has"] = exp["note_has"] if exp["note_has"] in (row.get("note") or "") else row.get("note")
            got[t] = {k: g[k] for k in exp}
            if got[t] != exp:
                ok = False
                got[t]["note"] = row.get("note")
        rejected_ok = bool(chk.get("kernel_rejected")) == (name == "module_not_allowed")
        # Every proof file a note names was written.
        missing = grade.missing_equiv_files(chk.get("targets", []), chk["_equiv_dir"])
        ok = ok and rejected_ok and not missing
        strip = lambda c: {k: v for k, v in (c or {}).items() if k != "_equiv_dir"}
        same = json.dumps(strip(chk), sort_keys=True) == json.dumps(strip(batch.get(name)), sort_keys=True)
        results[name] = {"pass": ok and same, "batch_equals_single": same,
                         "kernel_rejected": chk.get("kernel_rejected"), "error": chk.get("error"),
                         "equiv_files_missing": missing}
        if not results[name]["pass"]:
            results[name]["got"] = got
        all_pass = all_pass and ok and same
        print("%-26s %s%s" % (name, "pass" if ok and same else "FAIL", "" if same else " (batch differs)"))
        if not ok:
            for t, v in got.items():
                if v != {k: v2 for k, v2 in v.items() if k != "note"} or "note" in v:
                    print("   ", t, json.dumps(v, ensure_ascii=False))
            if chk.get("error"):
                print("    error:", chk["error"][:800])
    # A small budget for definitional equality (400 thousand heartbeats;
    # RT.big needs about 256): the check must pass alone and after all the
    # other candidates' kernel work in one process, which it would not if
    # heartbeats were counted across calls; and with 100 it must fail on the
    # budget.
    zz = next(j for j in jobs if j["name"] == "zz_defeq_by_reduction")
    small_single = check([zz], "small-single", 400)[zz["name"]]
    small_batch = check(jobs, "small-batch", 400)[zz["name"]]
    too_small = check([zz], "too-small", 100)[zz["name"]]
    status = lambda c: {t["name"]: (t["status"], "budget" in t["note"]) for t in c.get("targets", [])}.get("RT.big")
    budget = {"single": status(small_single), "batch": status(small_batch), "too_small": status(too_small)}
    budget_ok = budget == {"single": ("defeq", False), "batch": ("defeq", False), "too_small": ("mismatch", True)}
    print("%-26s %s %s" % ("small_defeq_budget", "pass" if budget_ok else "FAIL", budget))
    all_pass = all_pass and budget_ok

    # From the sixth round of the fresh review: an unnamed instance graded
    # before the type its type names is still found by type.
    stub = next(j for j in jobs if j["name"] == "generated_instance_name_occupied_by_unrelated_stub")
    order_targets = os.path.join(base, "targets-instance-first.json")
    first = [("RT.instInhabitedBoxNat", "instance")]
    json.dump({"targets": [{"name": n, "kind": k} for n, k in first + [t for t in TARGETS if t not in first]]},
              open(order_targets, "w"))
    ordered = check([stub], "instance-first", targets=order_targets)[stub["name"]]
    orow = {t["name"]: t for t in ordered.get("targets", [])}.get("RT.instInhabitedBoxNat", {})
    order = {"status": orow.get("status"), "outcome": orow.get("outcome"), "candidate": orow.get("candidate"),
             "error": (ordered.get("error") or "")[:300]}
    order_ok = order["status"] == "identical" and order["outcome"] == "correct" and order["candidate"] == "RT.rtOtherName"
    print("%-26s %s %s" % ("instance_before_its_type", "pass" if order_ok else "FAIL", order))
    all_pass = all_pass and order_ok

    # A report that disagrees with the export about a type's binders must fail
    # the candidate.
    ident = next(j for j in jobs if j["name"] == "identity")
    g2 = os.path.join(base, "grading", "report_disagrees")
    shutil.copytree(ident["grading"], g2)
    rep = json.load(open(os.path.join(g2, "report.json")))
    for c in rep["constants"]:
        if c["name"] == "RT.double":
            c["binders"] = c["binders"][:-1]
    json.dump(rep, open(os.path.join(g2, "report.json"), "w"))
    bad = check([{"name": "report_disagrees", "grading": g2, "allowed": []}], "report-disagrees")["report_disagrees"]
    disagree = {"error": (bad.get("error") or "")[:300], "targets_scored": "targets" in bad}
    disagree_ok = "disagree on the binders of RT.double" in disagree["error"] and not disagree["targets_scored"]
    print("%-26s %s %s" % ("report_disagrees", "pass" if disagree_ok else "FAIL", disagree["error"][:120]))
    all_pass = all_pass and disagree_ok

    # An original that already declares names under the prefix the
    # candidate is renamed under is refused, not graded: the rebuild's
    # constants would collide with the original's.
    pre_src = os.path.join(src_root, "RoundTrip", "SelfTest", "Prefixed.lean")
    open(pre_src, "w").write(PREFIXED_ORIG)
    subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--root=" + src_root, pre_src,
                    "-o", os.path.join(lib, "RoundTrip", "SelfTest", "Prefixed.olean")], env=env, check=True)
    pre_targets = os.path.join(base, "targets-prefixed.json")
    json.dump({"targets": [{"name": "RoundTripCandidate.RT.tallyAux", "kind": "def"},
                           {"name": "RT.tally", "kind": "def"}]}, open(pre_targets, "w"))
    ps = os.path.join(base, "scratch", "prefix_collision")
    pg = os.path.join(base, "grading", "prefix_collision")
    os.makedirs(ps)
    os.makedirs(pg)
    open(os.path.join(ps, "Candidate.lean"), "w").write(PREFIXED_CAND)
    sandboxed(args, [os.path.join(args.tools, "rtelab"), os.path.join(ps, "Candidate.lean"),
                           grade.CANDIDATE_MODULE, os.path.join(ps, "out"), "--tstack=%d" % args.tstack_kib,
                           "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS))],
                    read=[toolchain_lib], read_exec=[args.toolchain, args.tools], write=[ps],
                    env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", toolchain_lib),
                         ("LEAN_ABORT_ON_PANIC", "1")], timeout=600)
    for f in ("report.json", "candidate.ndjson"):
        safe_copy(ps, ["out", f], os.path.join(pg, f), 1 << 30)
    pre = check([{"name": "prefix_collision", "grading": pg, "allowed": []}], "prefix-collision",
                module="RoundTrip.SelfTest.Prefixed", targets=pre_targets)["prefix_collision"]
    prefix = {"error": (pre.get("error") or "")[:300], "targets_scored": "targets" in pre}
    prefix_ok = "the prefix the candidate is renamed under" in prefix["error"] and not prefix["targets_scored"]
    print("%-26s %s %s" % ("prefix_collision_refused", "pass" if prefix_ok else "FAIL", prefix["error"][:120]))
    all_pass = all_pass and prefix_ok

    # A type stored by a library constructor inside an instance argument.
    lt_src = os.path.join(src_root, "RoundTrip", "SelfTest", "LibType.lean")
    open(lt_src, "w").write(LIBTYPE_ORIG)
    subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--root=" + src_root, lt_src,
                    "-o", os.path.join(lib, "RoundTrip", "SelfTest", "LibType.olean")], env=env, check=True)
    lt_targets = os.path.join(base, "targets-libtype.json")
    json.dump({"targets": [{"name": "RT.shapeBound", "kind": "theorem"}]}, open(lt_targets, "w"))
    ls_ = os.path.join(base, "scratch", "library_type")
    lg = os.path.join(base, "grading", "library_type")
    os.makedirs(ls_)
    os.makedirs(lg)
    open(os.path.join(ls_, "Candidate.lean"), "w").write(LIBTYPE_CAND)
    sandboxed(args, [os.path.join(args.tools, "rtelab"), os.path.join(ls_, "Candidate.lean"),
                           grade.CANDIDATE_MODULE, os.path.join(ls_, "out"), "--tstack=%d" % args.tstack_kib,
                           "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS))],
                    read=[toolchain_lib], read_exec=[args.toolchain, args.tools], write=[ls_],
                    env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", toolchain_lib),
                         ("LEAN_ABORT_ON_PANIC", "1")], timeout=600)
    for f in ("report.json", "candidate.ndjson"):
        safe_copy(ls_, ["out", f], os.path.join(lg, f), 1 << 30)
    ltr = check([{"name": "library_type", "grading": lg, "allowed": ["Std.Do"]}], "library-type",
                module="RoundTrip.SelfTest.LibType", targets=lt_targets)["library_type"]
    lrow = next((t for t in ltr.get("targets", []) if t["name"] == "RT.shapeBound"), {})
    libtype = {"error": (ltr.get("error") or "")[:300], "status": lrow.get("status"),
               "outcome": lrow.get("outcome"), "note": (lrow.get("note") or "")[:300]}
    libtype_ok = (libtype["status"] == "mismatch" and libtype["outcome"] == "not_decided"
                  and "written differently" in libtype["note"])
    print("%-26s %s %s" % ("library_constructor_type", "pass" if libtype_ok else "FAIL",
                           libtype["error"][:120] or libtype["note"][:120]))
    all_pass = all_pass and libtype_ok

    # Types stored by library functions inside instance arguments. The shared
    # module is compiled where the checker sees it, and copied apart for the
    # candidate's elaboration, which does not see the original.
    ctxlib = os.path.join(base, "build", "ctxlib")
    os.makedirs(os.path.join(ctxlib, "RoundTrip", "SelfTest"))
    sh_src = os.path.join(src_root, "RoundTrip", "SelfTest", "Shared.lean")
    open(sh_src, "w").write(LIBFN_SHARED.replace('@[instance_reducible]', '@[implicit_reducible]') if is_v432 else LIBFN_SHARED)
    subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--root=" + src_root, sh_src,
                    "-o", os.path.join(lib, "RoundTrip", "SelfTest", "Shared.olean")], env=env, check=True)
    shutil.copy(os.path.join(lib, "RoundTrip", "SelfTest", "Shared.olean"),
                os.path.join(ctxlib, "RoundTrip", "SelfTest", "Shared.olean"))
    lf_src = os.path.join(src_root, "RoundTrip", "SelfTest", "LibFn.lean")
    open(lf_src, "w").write(LIBFN_ORIG)
    subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--root=" + src_root, lf_src,
                    "-o", os.path.join(lib, "RoundTrip", "SelfTest", "LibFn.olean")], env=env, check=True)
    lf_names = ["RT.factoryBound", "RT.implicitBound", "RT.boxBound", "RT.natBound", "RT.retBound", "RT.bothBound",
                "RT.specialized", "RT.storedFact", "RT.zeroDefault", "RT.viaPick", "RT.viaFam", "RT.viaInst",
                "RT.viaFactInst", "RT.viaMaker", "RT.viaFactMaker", "RT.viaFactMakerInst", "RT.viaDep",
                "RT.stuckHolds", "RT.registered", "RT.usePreferred", "RT.generic", "RT.spelled",
                "RT.viaKeep", "RT.viaKeepInst", "RT.viaHide", "RT.renamedFact", "RT.atPoint", "RT.tagged",
                "RT.deepData", "RT.projected", "RT.carried", "RT.forwarded", "RT.emptyWritten",
                "RT.tied", "RT.liftTied", "RT.libCarColour", "RT.libSuitColour", "RT.dropBool", "RT.dropProp",
                "RT.dropModule", "RT.hiddenClaim", "RT.hiddenSpelled"]
    lf_kinds = {"RT.registered": "instance", "RT.libCarColour": "def", "RT.libSuitColour": "def"}
    lf_targets = os.path.join(base, "targets-libfn.json")
    json.dump({"targets": [{"name": n, "kind": lf_kinds.get(n, "theorem")} for n in lf_names]},
              open(lf_targets, "w"))
    fs_ = os.path.join(base, "scratch", "library_function")
    fg = os.path.join(base, "grading", "library_function")
    os.makedirs(fs_)
    os.makedirs(fg)
    open(os.path.join(fs_, "Candidate.lean"), "w").write(LIBFN_CAND)
    sandboxed(args, [os.path.join(args.tools, "rtelab"), os.path.join(fs_, "Candidate.lean"),
                           grade.CANDIDATE_MODULE, os.path.join(fs_, "out"), "--tstack=%d" % args.tstack_kib,
                           "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS))],
                    read=[toolchain_lib, ctxlib], read_exec=[args.toolchain, args.tools], write=[fs_],
                    env=[("PATH", os.path.join(args.toolchain, "bin")),
                         ("LEAN_PATH", os.pathsep.join([ctxlib, toolchain_lib])),
                         ("LEAN_ABORT_ON_PANIC", "1")], timeout=600)
    for f in ("report.json", "candidate.ndjson"):
        safe_copy(fs_, ["out", f], os.path.join(fg, f), 1 << 30)
    lfr = check([{"name": "library_function", "grading": fg, "allowed": ["RoundTrip.SelfTest.Shared"]}],
                "library-function", module="RoundTrip.SelfTest.LibFn", targets=lf_targets)["library_function"]
    rows = {t["name"]: t for t in lfr.get("targets", [])}
    libfn = {"error": (lfr.get("error") or "")[:300],
             "rows": {n: {"status": rows.get(n, {}).get("status"), "outcome": rows.get(n, {}).get("outcome"),
                          "note": (rows.get(n, {}).get("note") or "")[:200]} for n in lf_names}}
    libfn_ok = all(libfn["rows"][n]["status"] == "mismatch" and libfn["rows"][n]["outcome"] == "not_decided"
                   and "written differently" in libfn["rows"][n]["note"] for n in lf_names if n not in LIBFN_DATA)
    libfn_ok = libfn_ok and all(libfn["rows"][n]["outcome"] == "correct" for n in LIBFN_DATA)
    print("%-26s %s %s" % ("library_function_type", "pass" if libfn_ok else "FAIL",
                           libfn["error"][:120] or json.dumps({n: libfn["rows"][n]["status"] for n in lf_names})))
    all_pass = all_pass and libfn_ok

    # The proven-equal tier's limits. The body that passes as proven equal
    # (n * 2 for n + n) must be not decided when every strategy is stopped at
    # once, and when the cap is 0; and a lemma proved by sorry that a strategy
    # finds must show in Lean's output with sorryAx, refused.
    rew = next(j for j in jobs if j["name"] == "definition_body_rewritten")

    def double_row(c):
        return next((t for t in c.get("targets", []) if t["name"] == "RT.double"), {})

    timed = double_row(check([rew], "equiv-timeout-0", equiv_timeout=0)[rew["name"]])
    capped = double_row(check([rew], "equiv-attempts-0", equiv_attempts=0)[rew["name"]])
    sorry_seen = sorry_proof_refused(single["sorry_lemma_not_used"]["_equiv_dir"])
    limits = {
        "timeout": {"status": timed.get("status"), "outcome": timed.get("outcome"),
                    "equiv_timeouts": timed.get("equiv_timeouts"),
                    "note_says_time_limit": "time limit" in (timed.get("note") or "")},
        "cap": {"status": capped.get("status"), "outcome": capped.get("outcome"),
                "note_says_limit": "limit of 0 equality proofs" in (capped.get("note") or "")},
        "sorry_lemma_found_and_refused": sorry_seen,
    }
    limits_ok = (limits["timeout"]["status"] == "mismatch" and limits["timeout"]["outcome"] == "not_decided"
                 and (limits["timeout"]["equiv_timeouts"] or 0) >= 1 and limits["timeout"]["note_says_time_limit"]
                 and limits["cap"]["status"] == "mismatch" and limits["cap"]["outcome"] == "not_decided"
                 and limits["cap"]["note_says_limit"] and sorry_seen)
    print("%-26s %s %s" % ("equiv_limits", "pass" if limits_ok else "FAIL", json.dumps(limits)))
    all_pass = all_pass and limits_ok

    # A kernel budget too small for some declarations: those rejected for the
    # budget, and those that need them, are not decided, never wrong.
    tiny = check([ident], "kernel-budget-1", heartbeats=1)[ident["name"]]
    tiny_rows = tiny.get("targets", [])
    budget_names = {r["name"] for r in tiny.get("kernel_rejected", []) if r.get("budget")}
    # Every type of a block rejected for the budget is not decided, the
    # second as well as the first.
    block = {n: [next((r.get("outcome") for r in tiny_rows if r["name"] == n), None), n in budget_names]
             for n in ("RT.BlockA", "RT.BlockB")}
    kb = {"rejected": len(tiny.get("kernel_rejected", [])),
          "rejected_for_budget": sum(1 for r in tiny.get("kernel_rejected", []) if r.get("budget")),
          "wrong": [r["name"] for r in tiny_rows if r.get("outcome") == "wrong"],
          "not_decided": sum(1 for r in tiny_rows if r.get("outcome") == "not_decided"),
          "mutual_block": block}
    kb_ok = kb["rejected"] > 0 and kb["rejected_for_budget"] == kb["rejected"] and not kb["wrong"] \
        and kb["not_decided"] > 0 and all(v == ["not_decided", True] for v in block.values())
    # The faithful instance rejected for the budget, beside definitions of its
    # type that are sorry and accepted.
    bd_src = os.path.join(src_root, "RoundTrip", "SelfTest", "Budget.lean")
    open(bd_src, "w").write(BUDGET_ORIG)
    subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--root=" + src_root, bd_src,
                    "-o", os.path.join(lib, "RoundTrip", "SelfTest", "Budget.olean")], env=env, check=True)
    bd_targets = os.path.join(base, "targets-budget.json")
    json.dump({"targets": [{"name": "RT.Tally", "kind": "structure"},
                           {"name": "RT.instInhabitedTally", "kind": "instance"}]}, open(bd_targets, "w"))
    bs = os.path.join(base, "scratch", "budget_instance")
    bg = os.path.join(base, "grading", "budget_instance")
    os.makedirs(bs)
    os.makedirs(bg)
    open(os.path.join(bs, "Candidate.lean"), "w").write(BUDGET_CAND)
    sandboxed(args, [os.path.join(args.tools, "rtelab"), os.path.join(bs, "Candidate.lean"),
                           grade.CANDIDATE_MODULE, os.path.join(bs, "out"), "--tstack=%d" % args.tstack_kib,
                           "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS))],
                    read=[toolchain_lib], read_exec=[args.toolchain, args.tools], write=[bs],
                    env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", toolchain_lib),
                         ("LEAN_ABORT_ON_PANIC", "1")], timeout=600)
    for f in ("report.json", "candidate.ndjson"):
        safe_copy(bs, ["out", f], os.path.join(bg, f), 1 << 30)
    bdr = check([{"name": "budget_instance", "grading": bg, "allowed": []}], "budget-instance", heartbeats=1,
                module="RoundTrip.SelfTest.Budget", targets=bd_targets)["budget_instance"]
    bd_rows = {t["name"]: t for t in bdr.get("targets", [])}
    bd_rej = {r["name"]: r.get("budget") for r in bdr.get("kernel_rejected", [])}
    inst = bd_rows.get("RT.instInhabitedTally", {})
    kb["instance_beside_stubs"] = {"outcome": inst.get("outcome"), "note": (inst.get("note") or "")[:200],
                                   "faithful_rejected_for_budget": bd_rej.get("RT.myTally"),
                                   "stubs_accepted": "RT.junk1" not in bd_rej and "RT.junk2" not in bd_rej,
                                   "error": (bdr.get("error") or "")[:300]}
    kb_ok = kb_ok and inst.get("outcome") == "not_decided" and bd_rej.get("RT.myTally") is True \
        and kb["instance_beside_stubs"]["stubs_accepted"]
    print("%-26s %s %s" % ("kernel_budget_not_wrong", "pass" if kb_ok else "FAIL", json.dumps(kb)))
    all_pass = all_pass and kb_ok

    # The lint at Lean's parser: each file hides a command that would write a
    # marker file; rtelab must stop before it runs.
    tricks = {
        "comment_trick": "/-/-/ #eval IO.FS.writeFile \"{m}\" \"x\"\n",
        "string_brace_trick": "def s := \"{{\" #eval IO.FS.writeFile \"{m}\" \"x\" -- \"}}\"\n",
        "numeral_char_trick": "def z := 1a'\"' \" #eval IO.FS.writeFile \"{m}\" \"x\" -- \"\n",
        "notation_trick": "notation \"x--\" => (1 : Nat)\ndef a := x-- #eval IO.FS.writeFile \"{m}\" \"x\"\n",
        "run_tac": "example : True := by run_tac (IO.FS.writeFile \"{m}\" \"x\" : IO Unit); trivial\n",
        "meta_type": "def t : Lean.Elab.Tactic.TacticM Unit := pure ()\n",
        "meta_type_after_open": "open Lean Elab Tactic in\ndef t : TacticM Unit := pure ()\n",
        "by_elab": "def x : Nat := by_elab do\n  IO.FS.writeFile \"{m}\" \"x\"\n  return Lean.mkNatLit 1\n",
        "test_extern": "import Lean\ntest_extern Nat.add 1 2\n",
        "reduce_bool": "theorem t : Lean.reduceBool true = true := rfl\n",
    }
    controls = {
        "ordinary": "notation \"‖\" x \"‖\" => (x : Nat)\ndef v := ‖3‖\ndef s := \"{{x}} -- no comment\"\n"
                    "theorem t : True := trivial\n",
    }
    lint = {}
    for name, text in sorted(list(tricks.items()) + list(controls.items())):
        sdir = os.path.join(base, "lint", name)
        os.makedirs(sdir)
        marker = os.path.join(sdir, "ran.txt")
        open(os.path.join(sdir, "Candidate.lean"), "w").write(text.format(m=marker))
        r = sandboxed(args, [os.path.join(args.tools, "rtelab"), os.path.join(sdir, "Candidate.lean"),
                                   grade.CANDIDATE_MODULE, os.path.join(sdir, "out"), "--tstack=%d" % args.tstack_kib,
                                   "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS))],
                            read=[toolchain_lib], read_exec=[args.toolchain, args.tools], write=[sdir],
                            env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", toolchain_lib)],
                            timeout=600)
        rp = os.path.join(sdir, "out", "report.json")
        rep = json.load(open(rp)) if os.path.exists(rp) else {}
        ran = os.path.exists(marker)
        forbidden = rep.get("forbidden")
        ok = (not ran) and (forbidden is not None if name in tricks else (forbidden is None and rep.get("errors") == 0))
        lint[name] = {"pass": ok, "forbidden": forbidden, "code_ran": ran, "errors": rep.get("errors")}
        all_pass = all_pass and ok
        print("%-26s %s %s" % ("lint " + name, "pass" if ok else "FAIL", forbidden))


    # Gate 0 explicit check: changing what a public definition computes fails full kernel check
    # even when its signature and dependent theorem statement match.
    pd_src = os.path.join(src_root, "RoundTrip", "SelfTest", "PubDef.lean")
    open(pd_src, "w").write(PUBDEF_ORIG)
    subprocess.run([os.path.join(args.toolchain, "bin", "lean"), "--root=" + src_root, pd_src,
                    "-o", os.path.join(lib, "RoundTrip", "SelfTest", "PubDef.olean")], env=env, check=True)
    pd_targets = os.path.join(base, "targets-pubdef.json")
    json.dump({"targets": [{"name": "RT.pubCompute", "kind": "def"},
                           {"name": "RT.pubEq", "kind": "theorem"}]}, open(pd_targets, "w"))
    pds = os.path.join(base, "scratch", "pubdef_changed")
    pdg = os.path.join(base, "grading", "pubdef_changed")
    os.makedirs(pds)
    os.makedirs(pdg)
    open(os.path.join(pds, "Candidate.lean"), "w").write(PUBDEF_CAND)
    sandboxed(args, [os.path.join(args.tools, "rtelab"), os.path.join(pds, "Candidate.lean"),
                     grade.CANDIDATE_MODULE, os.path.join(pds, "out"), "--tstack=%d" % args.tstack_kib,
                     "--allow-attrs=" + ",".join(sorted(grade.ALLOWED_ATTRS))],
              read=[toolchain_lib], read_exec=[args.toolchain, args.tools], write=[pds],
              env=[("PATH", os.path.join(args.toolchain, "bin")), ("LEAN_PATH", toolchain_lib),
                   ("LEAN_ABORT_ON_PANIC", "1")], timeout=600)
    for f in ("report.json", "candidate.ndjson"):
        safe_copy(pds, ["out", f], os.path.join(pdg, f), 1 << 30)
    pdr = check([{"name": "pubdef_changed", "grading": pdg, "allowed": []}], "pubdef-changed",
                module="RoundTrip.SelfTest.PubDef", targets=pd_targets)["pubdef_changed"]
    pd_rows = {t["name"]: t for t in pdr.get("targets", [])}
    pdc = pd_rows.get("RT.pubCompute", {})
    pde = pd_rows.get("RT.pubEq", {})
    pubdef_check = {
        "pubCompute_statement_pass": pdc.get("statement_pass"),
        "pubCompute_kernel_pass": pdc.get("kernel_pass"),
        "pubCompute_outcome": pdc.get("outcome"),
        "pubEq_statement_pass": pde.get("statement_pass"),
        "pubEq_kernel_pass": pde.get("kernel_pass"),
        "pubEq_outcome": pde.get("outcome"),
    }
    pubdef_ok = (pdc.get("statement_pass") is False and pdc.get("kernel_pass") is False
                 and pde.get("statement_pass") is False and pde.get("kernel_pass") is False)
    print("%-26s %s %s" % ("public_def_changed_value", "pass" if pubdef_ok else "FAIL", json.dumps(pubdef_check)))
    all_pass = all_pass and pubdef_ok and adm_res["all_pass"]

    out = {
        "lean_version": lean_ver_out,
        "admission": {"all_pass": adm_res["all_pass"], "count": adm_res["count"]},
        "cases": results,
        "all_pass": all_pass,
        "small_defeq_budget": budget,
        "instance_before_its_type": order,
        "parser_lint": lint,
        "report_disagrees": disagree,
        "prefix_collision_refused": prefix,
        "library_constructor_type": libtype,
        "library_function_type": libfn,
        "equiv_limits": limits,
        "kernel_budget": kb,
        "public_def_changed_value": dict(pubdef_check, **{"pass": pubdef_ok}),
        "case_count": len(results),
        "passed": sum(r["pass"] for r in results.values()),
        "targets": [n for n, _ in TARGETS],
    }
    if out_path:
        os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2, sort_keys=True, ensure_ascii=False)
            f.write("\n")
    print(json.dumps({
        "lean_version": lean_ver_out,
        "all_pass": all_pass,
        "admission_count": adm_res["count"],
        "checker_cases": "%d/%d" % (out["passed"], out["case_count"]),
        "public_def_changed_value_pass": pubdef_ok,
    }, sort_keys=True))
    return 0 if all_pass else 1
