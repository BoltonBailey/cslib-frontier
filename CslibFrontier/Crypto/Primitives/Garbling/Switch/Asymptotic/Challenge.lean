/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic.Codec
public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Batteries.Data.List.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Word-level switch challenges, admissibility checking, and typed decoding

Word-level ASTs and encodings for arithmetic switch systems (`WordSwitchGate`, `SwitchChallenge`,
`SwitchSimInput`, `WordMaterial`, `WordSwitchView`, `SwitchAdversary`), the runtime admissibility
checker `admissibleSwitch`, typed decoding `toSystem`, soundness `toSystem_of_admissible`, and
polynomial-time certificates.

## Main definitions

* `Cslib.Crypto.Garbling.Switch.WordSwitchGate`, `Cslib.Crypto.Garbling.Switch.SwitchChallenge`,
  `Cslib.Crypto.Garbling.Switch.SwitchSimInput`, `Cslib.Crypto.Garbling.Switch.WordSwitchView`,
  `Cslib.Crypto.Garbling.Switch.SwitchAdversary`: word-level ASTs, encodings, and adversary type.
* `Cslib.Crypto.Garbling.Switch.admissibleSwitch`: runtime admissibility checker.
* `Cslib.Crypto.Garbling.Switch.toSystem`: typed decoder from word challenges to `SwitchSystem`.

## Main results

* `Cslib.Crypto.Garbling.Switch.toGate?_eq_some_cases`: case-inversion eliminator for `toGate?`.
* `Cslib.Crypto.Garbling.Switch.toSystem_of_admissible`: admissible challenges decode to
  well-formed, satisfied switch systems matching `SwitchChallenge.controls`.
* `Cslib.Crypto.Garbling.Switch.admissibleSwitch_polyTime`: `admissibleSwitch` is polynomial-time.
-/

public section

namespace Cslib.Crypto.Garbling.Switch

open Probability Turing.MultiTapeTM

/-! ### Word ASTs, encodings, and views -/

/-- An arithmetic switch-system gate over `ZMod (2 ^ (b + 1))`, represented with natural-number
coefficients and unary wire indices. -/
structure WordSwitchGate where
  /-- Gate kind tag: `0` for affine, `1` for switch, `2` for join. -/
  kind : ℕ
  /-- `(wire, coeff)` summands for an affine gate. -/
  terms : List ((ℕ ⊕ ℕ) × ℕ)
  /-- Constant bias for an affine gate. -/
  bias : ℕ
  /-- Source wire (`switch`) or left wire (`join`). -/
  src : ℕ ⊕ ℕ
  /-- Right wire (`join`). -/
  rhs : ℕ ⊕ ℕ
  /-- Output internal wire index (`affine`, `switch`). -/
  out : ℕ
  /-- Control wire (`switch`). -/
  ctrl : ℕ ⊕ ℕ
  deriving DecidableEq

/-- Default fallback gate (an empty affine gate writing wire `0`). -/
instance : Inhabited WordSwitchGate :=
  ⟨⟨0, [], 0, .inl 0, .inl 0, 0, .inl 0⟩⟩

/-- Construct an affine `WordSwitchGate`. -/
@[expose] def WordSwitchGate.affine (terms : List ((ℕ ⊕ ℕ) × ℕ)) (bias out : ℕ) :
    WordSwitchGate :=
  ⟨0, terms, bias, .inl 0, .inl 0, out, .inl 0⟩

/-- Construct a switch `WordSwitchGate`. -/
@[expose] def WordSwitchGate.switch (src : ℕ ⊕ ℕ) (out : ℕ) (ctrl : ℕ ⊕ ℕ) :
    WordSwitchGate :=
  ⟨1, [], 0, src, .inl 0, out, ctrl⟩

/-- Construct a join `WordSwitchGate`. -/
@[expose] def WordSwitchGate.join (left right : ℕ ⊕ ℕ) : WordSwitchGate :=
  ⟨2, [], 0, left, right, 0, .inl 0⟩

/-- Encoding for a `WordSwitchGate`, framing all fields in field order before `ctrl`. -/
enc_structure encWordSwitchGate : WordSwitchGate where
  kind : encUnary,
  terms : encTermList,
  bias : encNat,
  src : encWireRef,
  rhs : encWireRef,
  out : encUnary,
  ctrl : encWireRef

/-- An adversary's challenge tuple for control-bit-conditioned switch garbling: a switch system,
input values, and an internal assignment. -/
structure SwitchChallenge where
  /-- Number of input wires `n`. -/
  numInputs : ℕ
  /-- Number of output wires `m`. -/
  numOutputs : ℕ
  /-- Number of internal wires `N`. -/
  numInternal : ℕ
  /-- Gates of the switch system, in order. -/
  gates : List WordSwitchGate
  /-- Output wires (`numOutputs` entries). -/
  outputs : List (ℕ ⊕ ℕ)
  /-- Input values (`numInputs` entries, each `< 2 ^ (b + 1)`). -/
  input : List ℕ
  /-- Internal wire values (`numInternal` entries, each `< 2 ^ (b + 1)`). -/
  internal : List ℕ
  deriving DecidableEq

/-- Encoding for a `SwitchChallenge`, framing dimensions, gates, outputs, and wire values. -/
enc_structure encSwitchChallenge : SwitchChallenge where
  numInputs : encUnary,
  numOutputs : encUnary,
  numInternal : encUnary,
  gates : (encList encWordSwitchGate),
  outputs : (encList encWireRef),
  input : (encList encNat),
  internal : (encList encNat)

/-- Public skeleton and control bits supplied to a control-bit-conditioned simulator. -/
structure SwitchSimInput where
  /-- Number of input wires `n`. -/
  numInputs : ℕ
  /-- Number of internal wires `N`. -/
  numInternal : ℕ
  /-- Gates of the switch system, in order. -/
  gates : List WordSwitchGate
  /-- Input-dependent control bits, one per gate. -/
  controls : List Bool
  deriving DecidableEq

/-- Encoding for a `SwitchSimInput`, framing dimensions and gate list before `controls`. -/
enc_structure encSwitchSimInput : SwitchSimInput where
  numInputs : encUnary,
  numInternal : encUnary,
  gates : (encList encWordSwitchGate),
  controls : encBits

/-- Encoded material of one garbled gate: `none` for affine, `some (.inl bit)` for switch colour,
`some (.inr diffWord)` for join shift. -/
abbrev WordMaterial := Option (Bool ⊕ List Bool)

/-- Encoding for `WordMaterial`, kept named to avoid repeating compound combinators. -/
abbrev encWordMaterial : WordMaterial ↪ List Bool :=
  encSilentOption (encSum encBool encBits)

/-- Word-level view of a garbled switch system. -/
structure WordSwitchView where
  /-- Emitted gate materials in gate order. -/
  material : List WordMaterial
  /-- Garbled label words for the input wires. -/
  input : List (List Bool)
  deriving DecidableEq

/-- Encoding for a `WordSwitchView`, framing gate `material` before `input` labels. -/
enc_structure encWordSwitchView : WordSwitchView where
  material : (encList encWordMaterial),
  input : (encList encBits)

/-- Encode a typed `Material` entry as a `WordMaterial`. -/
@[expose] def wordMaterialOf (b d : ℕ) :
    Material (Fin (d + 1) → ZMod (2 ^ (b + 1))) → WordMaterial
  | .none => none
  | .colour bit => some (.inl (decide (bit = 1)))
  | .shift diff => some (.inr (switchLabelBits b d diff))

/-- Encode a typed `SwitchView` as a `WordSwitchView`. -/
@[expose] def wordViewOf (b d : ℕ) {n : ℕ}
    (V : SwitchView (Fin (d + 1) → ZMod (2 ^ (b + 1))) n) : WordSwitchView :=
  ⟨V.material.map (wordMaterialOf b d), List.ofFn fun i => switchLabelBits b d (V.input i)⟩

/-- A two-stage adversary against control-bit-conditioned switch garbling. -/
abbrev SwitchAdversary (σ : Type) :=
  TwoStage Unit SwitchChallenge (Option WordSwitchView) Bool σ

/-! ### Admissibility checker and typed decoding -/

/-- Check whether wire reference `w` lies in bounds for `n` inputs and `N` internal wires. -/
@[expose] def wireValid (n N : ℕ) (w : ℕ ⊕ ℕ) : Bool :=
  w.elim (fun i => decide (i < n)) (fun j => decide (j < N))

/-- Check whether wire reference `w` is an input or an already-defined internal wire. -/
@[expose] def wireDefined (n : ℕ) (defined : List Bool) (w : ℕ ⊕ ℕ) : Bool :=
  w.elim (fun i => decide (i < n)) (fun j => defined.getD j false)

/-- Read the natural-number value of wire `w` from `(input, internal)`. -/
@[expose] def wireValNat (input internal : List ℕ) (w : ℕ ⊕ ℕ) : ℕ :=
  w.elim (fun i => input.getD i 0) (fun j => internal.getD j 0)

/-- Evaluate an affine term list modulo `M` over `(input, internal)`. -/
@[expose] def wordTermSum (M : ℕ) (input internal : List ℕ)
    (terms : List ((ℕ ⊕ ℕ) × ℕ)) : ℕ :=
  terms.foldl (fun acc p => (acc + p.2 * wireValNat input internal p.1) % M) 0

/-- Check well-placement and satisfaction of a single gate `g` modulo `2 ^ (b + 1)`. -/
@[expose] def stepGateOk (b n N : ℕ) (input internal : List ℕ) (defBits : List Bool)
    (g : WordSwitchGate) : Bool :=
  let M := 2 ^ (b + 1)
  if decide (g.kind = 0) then
    g.terms.all (fun p => wireDefined n defBits p.1 && decide (p.2 < M)) &&
      decide (g.bias < M) && decide (g.out < N) && !(defBits.getD g.out false) &&
      decide (internal.getD g.out 0 % M = (wordTermSum M input internal g.terms + g.bias) % M)
  else if decide (g.kind = 1) then
    let cv := wireValNat input internal g.ctrl % M
    wireDefined n defBits g.src && wireDefined n defBits g.ctrl &&
      decide (g.out < N) && !(defBits.getD g.out false) &&
      (decide (cv = 0) || decide (cv = 1)) &&
      if decide (cv = 0) then
        decide (internal.getD g.out 0 % M = wireValNat input internal g.src % M)
      else true
  else if decide (g.kind = 2) then
    wireDefined n defBits g.src && wireDefined n defBits g.rhs &&
      decide (wireValNat input internal g.src % M = wireValNat input internal g.rhs % M)
  else false

/-- Fold step advancing `(ok, definedBits)` across one `WordSwitchGate`. -/
@[expose] def stepAdmissible (b n N : ℕ) (input internal : List ℕ)
    (st : Bool × List Bool) (g : WordSwitchGate) : Bool × List Bool :=
  if st.1 && stepGateOk b n N input internal st.2 g then
    (true, if decide (g.kind = 0) || decide (g.kind = 1) then st.2.set g.out true else st.2)
  else (false, st.2)

/-- Runtime admissibility predicate for a `SwitchChallenge` at ring bit-width `b`: dimensions and
output wire references match, every coordinate is canonically reduced (`< 2 ^ (b + 1)`), every
gate is well-placed with distinct outputs, and every gate holds modulo `2 ^ (b + 1)`. Verified for
soundness (`toSystem` succeeds with a well-formed satisfying system when `admissibleSwitch = true`;
malformed or unreduced challenges evaluate `guess state none`, so completeness is unneeded). -/
@[expose] def admissibleSwitch (b : ℕ) (ch : SwitchChallenge) : Bool :=
  let M := 2 ^ (b + 1)
  decide (ch.input.length = ch.numInputs) &&
    decide (ch.internal.length = ch.numInternal) &&
    decide (ch.outputs.length = ch.numOutputs) &&
    ch.input.all (fun v => decide (v < M)) &&
    ch.internal.all (fun v => decide (v < M)) &&
    ch.outputs.all (wireValid ch.numInputs ch.numInternal) &&
    (ch.gates.foldl (stepAdmissible b ch.numInputs ch.numInternal ch.input ch.internal)
      (true, List.replicate ch.numInternal false)).1

/-- Whether `g` is an open switch gate under `(input, internal)` modulo `2 ^ (b + 1)`. -/
@[expose] def isOpenWord (b : ℕ) (input internal : List ℕ) (g : WordSwitchGate) : Bool :=
  if decide (g.kind = 1) then decide (0 < wireValNat input internal g.ctrl % 2 ^ (b + 1))
  else false

/-- Input-dependent control bits of a `SwitchChallenge` at ring bit-width `b`. -/
@[expose] def SwitchChallenge.controls (b : ℕ) (ch : SwitchChallenge) : List Bool :=
  ch.gates.map (isOpenWord b ch.input ch.internal)

/-- Simulator input extracted from a `SwitchChallenge`. -/
@[expose] def SwitchChallenge.toSimInput (b : ℕ) (ch : SwitchChallenge) : SwitchSimInput :=
  ⟨ch.numInputs, ch.numInternal, ch.gates, ch.controls b⟩

/-- Decode a word-level wire reference to a typed `Fin n ⊕ Fin N` wire if in bounds. -/
@[expose] def toWire? (n N : ℕ) : ℕ ⊕ ℕ → Option (Fin n ⊕ Fin N)
  | .inl i => if h : i < n then some (.inl ⟨i, h⟩) else none
  | .inr j => if h : j < N then some (.inr ⟨j, h⟩) else none

/-- Decode a `WordSwitchGate` to a typed `SwitchGate` over `ZMod (2 ^ (b + 1))`. -/
def toGate? (b n N : ℕ) (g : WordSwitchGate) :
    Option (SwitchGate n N (ZMod (2 ^ (b + 1)))) :=
  if g.kind == 0 then
    (g.terms.mapM fun p => (toWire? n N p.1).map fun w' =>
        (w', (p.2 : ZMod (2 ^ (b + 1))))).bind fun terms =>
      if h : g.out < N then
        some (.affine terms (g.bias : ZMod (2 ^ (b + 1))) ⟨g.out, h⟩)
      else none
  else if g.kind == 1 then
    (toWire? n N g.src).bind fun src => (toWire? n N g.ctrl).bind fun ctrl =>
      if h : g.out < N then some (.switch src ⟨g.out, h⟩ ctrl) else none
  else if g.kind == 2 then
    (toWire? n N g.src).bind fun lhs => (toWire? n N g.rhs).map fun rhs => .join lhs rhs
  else none

/-- Typed switch system decoded from an admissible `SwitchChallenge`. -/
def toSystem (b : ℕ) (ch : SwitchChallenge) :
    Option (SwitchSystem ch.numInputs ch.numOutputs ch.numInternal (ZMod (2 ^ (b + 1)))) := do
  let gates ← ch.gates.mapM (toGate? b ch.numInputs ch.numInternal)
  let outs ← ch.outputs.mapM (toWire? ch.numInputs ch.numInternal)
  if hlen : outs.length = ch.numOutputs then
    return ⟨gates, fun i => outs[i.val]'(by omega)⟩
  else none

/-- Typed input `Fin ch.numInputs → ZMod (2 ^ (b + 1))` from `ch.input`. -/
@[expose] def SwitchChallenge.toInput (b : ℕ) (ch : SwitchChallenge) :
    Fin ch.numInputs → ZMod (2 ^ (b + 1)) :=
  fun i => (ch.input.getD i.val 0 : ZMod (2 ^ (b + 1)))

/-- Typed wire assignment `Fin ch.numInputs ⊕ Fin ch.numInternal → ZMod (2 ^ (b + 1))`
extending `ch.toInput` by `ch.internal`. -/
@[expose] def SwitchChallenge.toAssignment (b : ℕ) (ch : SwitchChallenge) :
    Fin ch.numInputs ⊕ Fin ch.numInternal → ZMod (2 ^ (b + 1)) :=
  Sum.elim (ch.toInput b) fun j => (ch.internal.getD j.val 0 : ZMod (2 ^ (b + 1)))

/-- Typed wire assignment built directly from natural-number `inp` and `int_` tables. -/
abbrev rawAssign (b n N : ℕ) (inp int_ : List ℕ) :
    Fin n ⊕ Fin N → ZMod (2 ^ (b + 1)) :=
  Sum.elim (fun i => (inp.getD i.val 0 : ZMod (2 ^ (b + 1))))
    fun j => (int_.getD j.val 0 : ZMod (2 ^ (b + 1)))

/-- Characterization of successful `toWire?` decoding. -/
theorem toWire?_eq_some_iff {n N : ℕ} {w : ℕ ⊕ ℕ} {w' : Fin n ⊕ Fin N} :
    toWire? n N w = some w' ↔
      (∃ (i : ℕ) (hi : i < n), w = .inl i ∧ w' = .inl ⟨i, hi⟩) ∨
      (∃ (j : ℕ) (hj : j < N), w = .inr j ∧ w' = .inr ⟨j, hj⟩) := by
  cases w with
  | inl i => by_cases hi : i < n <;> simp [toWire?, hi, eq_comm]
  | inr j => by_cases hj : j < N <;> simp [toWire?, hj, eq_comm]

/-- Case-inversion eliminator for `toGate? b n N g = some g'`. -/
theorem toGate?_eq_some_cases {b n N : ℕ} {g : WordSwitchGate}
    {g' : SwitchGate n N (ZMod (2 ^ (b + 1)))} (hg : toGate? b n N g = some g') :
    (g.kind = 0 ∧ ∃ typedTerms, ∃ ho : g.out < N,
      g.terms.mapM (fun p => (toWire? n N p.1).map fun w' =>
        (w', (p.2 : ZMod (2 ^ (b + 1))))) = some typedTerms ∧
      g' = .affine typedTerms (g.bias : ZMod (2 ^ (b + 1))) ⟨g.out, ho⟩) ∨
    (g.kind = 1 ∧ ∃ src' ctrl', ∃ ho : g.out < N,
      toWire? n N g.src = some src' ∧ toWire? n N g.ctrl = some ctrl' ∧
      g' = .switch src' ⟨g.out, ho⟩ ctrl') ∨
    (g.kind = 2 ∧ ∃ lhs' rhs',
      toWire? n N g.src = some lhs' ∧ toWire? n N g.rhs = some rhs' ∧
      g' = .join lhs' rhs') := by
  match hk : g.kind with
  | 0 =>
    simp only [toGate?, hk, Option.bind_eq_some_iff, beq_self_eq_true, ↓reduceIte] at hg
    rcases hg with ⟨typedTerms, hterms, hg⟩
    split_ifs at hg with ho
    exact .inl ⟨rfl, typedTerms, ho, hterms, (Option.some.inj hg).symm⟩
  | 1 =>
    simp only [toGate?, hk, Option.bind_eq_some_iff, Nat.reduceBEq, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true] at hg
    rcases hg with ⟨src', hsrc, ctrl', hctrl, hg⟩
    split_ifs at hg with ho
    exact .inr (.inl ⟨rfl, src', ctrl', ho, hsrc, hctrl, (Option.some.inj hg).symm⟩)
  | 2 =>
    simp only [toGate?, hk, Option.bind_eq_some_iff, Option.map_eq_some_iff, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hg
    rcases hg with ⟨lhs', hlhs, rhs', hrhs, rfl⟩
    exact .inr (.inr ⟨rfl, lhs', rhs', hlhs, hrhs, rfl⟩)
  | k + 3 => simp [toGate?, hk] at hg

/-- Casting `wireValNat` of a decoded wire equals the typed wire assignment. -/
theorem wireValNat_cast_of_toWire? {b n N : ℕ} {inp int_ : List ℕ}
    {w : ℕ ⊕ ℕ} {w' : Fin n ⊕ Fin N} (hw : toWire? n N w = some w') :
    (wireValNat inp int_ w : ZMod (2 ^ (b + 1))) = rawAssign b n N inp int_ w' := by
  rcases toWire?_eq_some_iff.mp hw with ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ <;> rfl

/-- Successful `toSystem` implies `ch.gates.mapM (toGate? ...) = some S.gates`. -/
theorem toSystem_eq_some_gates {b : ℕ} {ch : SwitchChallenge}
    {S : SwitchSystem ch.numInputs ch.numOutputs ch.numInternal (ZMod (2 ^ (b + 1)))}
    (hs : toSystem b ch = some S) :
    ch.gates.mapM (toGate? b ch.numInputs ch.numInternal) = some S.gates := by
  unfold toSystem at hs
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hs
  rcases hs with ⟨typedGs, hgs, _, _, h⟩
  split_ifs at h
  cases Option.some.inj h
  exact hgs

/-- `SwitchGate.isOpen` on a decoded gate matches `isOpenWord`. -/
theorem isOpen_of_toGate? {b n N : ℕ} {inp int_ : List ℕ}
    {g : WordSwitchGate} {g' : SwitchGate n N (ZMod (2 ^ (b + 1)))}
    (hg : toGate? b n N g = some g') :
    SwitchGate.isOpen (rawAssign b n N inp int_) g' = isOpenWord b inp int_ g := by
  rcases toGate?_eq_some_cases hg with
    ⟨hk0, _, _, _, rfl⟩ | ⟨hk1, _, ctrl', _, _, hctrl, rfl⟩ | ⟨hk2, _, _, _, _, rfl⟩
  · simp [isOpenWord, hk0, SwitchGate.isOpen]
  · simp [SwitchGate.isOpen, isOpenWord, hk1, ← wireValNat_cast_of_toWire? hctrl,
      ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.pos_iff_ne_zero]
  · simp [isOpenWord, hk2, SwitchGate.isOpen]

private theorem zmod_cast_eq_of_mod_eq {b x y : ℕ}
    (h : x % 2 ^ (b + 1) = y % 2 ^ (b + 1)) :
    (x : ZMod (2 ^ (b + 1))) = (y : ZMod (2 ^ (b + 1))) := by
  simpa only [ZMod.natCast_mod] using congrArg (fun k : ℕ => (k : ZMod (2 ^ (b + 1)))) h

private theorem foldl_stepAdmissible_false (b n N : ℕ) (inp int_ : List ℕ)
    (defB : List Bool) (gs : List WordSwitchGate) :
    (gs.foldl (stepAdmissible b n N inp int_) (false, defB)).1 = false := by
  induction gs generalizing defB with
  | nil => rfl
  | cons _ gs ih => simp [stepAdmissible, ih]

private def setFromBits {n N : ℕ} (defBits : List Bool) : Set (Fin n ⊕ Fin N) :=
  {w | match w with | .inl _ => True | .inr j => defBits.getD j.val false = true}

private theorem wireDefined_of_length {n N : ℕ} {defBits : List Bool}
    (hlen : defBits.length = N) {w : ℕ ⊕ ℕ} (hw : wireDefined n defBits w = true) :
    ∃ w', toWire? n N w = some w' ∧ w' ∈ setFromBits defBits := by
  cases w with
  | inl i =>
    simp only [wireDefined, Sum.elim_inl, decide_eq_true_eq] at hw
    exact ⟨.inl ⟨i, hw⟩, by simp [toWire?, hw], trivial⟩
  | inr j =>
    have hjN : j < N := by
      by_contra hge
      simp [wireDefined, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : defBits.length ≤ j)] at hw
    exact ⟨.inr ⟨j, hjN⟩, by simp [toWire?, hjN], hw⟩

private theorem setFromBits_replicate_false (n N : ℕ) :
    setFromBits (n := n) (N := N) (List.replicate N false) = Set.range Sum.inl := by
  ext w
  cases w <;> simp [setFromBits, List.getD_eq_getElem?_getD]

private theorem setFromBits_set_true {n N : ℕ} {defBits : List Bool} (hlen : defBits.length = N)
    {out : ℕ} (hout : out < N) :
    setFromBits (n := n) (N := N) (defBits.set out true) =
      insert (.inr ⟨out, hout⟩) (setFromBits defBits) := by
  ext w
  cases w with
  | inl _ => simp [setFromBits]
  | inr j =>
    by_cases hjo : j.val = out
    · have hj : j.val < defBits.length := hlen ▸ j.isLt
      subst hjo
      simp [setFromBits, List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
    · simp [setFromBits, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjo),
        Fin.ext_iff, hjo]

private theorem wordTermSum_fold_cast {b n N : ℕ} {inp int_ : List ℕ} {defBits : List Bool}
    (hlen : defBits.length = N) :
    ∀ (init : ℕ) (ts : List ((ℕ ⊕ ℕ) × ℕ)),
      (∀ p ∈ ts, wireDefined n defBits p.1 = true) →
      ∃ typedTs : List ((Fin n ⊕ Fin N) × ZMod (2 ^ (b + 1))),
        ts.mapM (fun p => (toWire? n N p.1).map fun w' =>
            (w', (p.2 : ZMod (2 ^ (b + 1))))) = some typedTs ∧
        (∀ p ∈ typedTs, p.1 ∈ setFromBits defBits) ∧
        ((ts.foldl (fun acc p => (acc + p.2 * wireValNat inp int_ p.1) % 2 ^ (b + 1)) init : ℕ) :
            ZMod (2 ^ (b + 1))) =
          (init : ZMod (2 ^ (b + 1))) + SwitchGate.termSum (rawAssign b n N inp int_) typedTs
  | _, [], _ => ⟨[], rfl, (fun _ hm => nomatch hm), by simp [SwitchGate.termSum]⟩
  | init, p :: ts, hts => by
    obtain ⟨w', hw', hdef⟩ := wireDefined_of_length hlen (hts p List.mem_cons_self)
    obtain ⟨typedTs, hm, hmem, hsum⟩ := wordTermSum_fold_cast (inp := inp) (int_ := int_) hlen
      ((init + p.2 * wireValNat inp int_ p.1) % 2 ^ (b + 1)) ts
      fun q hq => hts q (List.mem_cons_of_mem _ hq)
    refine ⟨(w', (p.2 : ZMod (2 ^ (b + 1)))) :: typedTs, by simp [List.mapM_cons, hw', hm],
      fun q hq => (List.mem_cons.mp hq).elim (fun e => by simpa [e] using hdef) (hmem q), ?_⟩
    simp only [List.foldl_cons, hsum, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, add_assoc,
      SwitchGate.termSum, List.map_cons, List.sum_cons, smul_eq_mul, wireValNat_cast_of_toWire? hw']

private theorem stepAdmissible_gate_sound {b n N : ℕ} {inp int_ : List ℕ}
    {defB : List Bool} (hlen : defB.length = N) (g : WordSwitchGate)
    (hs : stepGateOk b n N inp int_ defB g = true) :
    ∃ g' defB', toGate? b n N g = some g' ∧
      stepAdmissible b n N inp int_ (true, defB) g = (true, defB') ∧
      defB'.length = N ∧ setFromBits (n := n) (N := N) defB' = g'.define (setFromBits defB) ∧
      g'.WellPlaced (setFromBits defB) ∧ g'.Holds (rawAssign b n N inp int_) := by
  have hs' := hs
  rcases hk : g.kind with _ | _ | _ | k
  · simp only [stepGateOk, hk, decide_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hs'
    rcases hs' with ⟨⟨⟨⟨ht, _⟩, hout⟩, hfresh⟩, heq⟩
    obtain ⟨typedTerms, hm, hmem, hsum⟩ :=
      wordTermSum_fold_cast (b := b) (inp := inp) (int_ := int_)
        hlen 0 g.terms fun p hp => (ht p hp).1
    simp only [Nat.cast_zero, zero_add] at hsum
    refine ⟨.affine typedTerms (g.bias : ZMod (2 ^ (b + 1))) ⟨g.out, hout⟩, defB.set g.out true,
      by simp [toGate?, hk, hm, hout], by simp [stepAdmissible, hs, hk], by simp [hlen],
      setFromBits_set_true hlen hout,
      ⟨hmem, by simpa [setFromBits, List.getD_eq_getElem?_getD] using hfresh⟩, ?_⟩
    simpa only [SwitchGate.Holds, rawAssign, Sum.elim_inr, Nat.cast_add, wordTermSum, hsum] using
      zmod_cast_eq_of_mod_eq heq
  · simp only [stepGateOk, hk, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.or_eq_true] at hs'
    rcases hs' with ⟨⟨⟨⟨⟨hsrcD, hctrlD⟩, hout⟩, hfresh⟩, hcv⟩, heq⟩
    obtain ⟨src', hsrc, hsrcSet⟩ := wireDefined_of_length hlen hsrcD
    obtain ⟨ctrl', hctrl, hctrlSet⟩ := wireDefined_of_length hlen hctrlD
    have hcvMod : ((wireValNat inp int_ g.ctrl % 2 ^ (b + 1) : ℕ) : ZMod (2 ^ (b + 1))) =
        rawAssign b n N inp int_ ctrl' := by
      rw [ZMod.natCast_mod, wireValNat_cast_of_toWire? hctrl]
    refine ⟨.switch src' ⟨g.out, hout⟩ ctrl', defB.set g.out true,
      by simp [toGate?, hk, hsrc, hctrl, hout], by simp [stepAdmissible, hs, hk], by simp [hlen],
      setFromBits_set_true hlen hout,
      ⟨hsrcSet, hctrlSet, by simpa [setFromBits, List.getD_eq_getElem?_getD] using hfresh⟩,
      ⟨hcv.imp (fun h0 => by rw [← hcvMod, h0, Nat.cast_zero])
        (fun h1 => by rw [← hcvMod, h1, Nat.cast_one]), fun hσ0 => ?_⟩⟩
    have hcv0 : wireValNat inp int_ g.ctrl % 2 ^ (b + 1) = 0 :=
      hcv.resolve_right fun h1 => by
        have hv := congrArg ZMod.val (hcvMod.trans hσ0)
        simp [h1, ZMod.val_one_eq_one_mod,
          Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero b))] at hv
    have heq' : int_.getD g.out 0 % 2 ^ (b + 1) = wireValNat inp int_ g.src % 2 ^ (b + 1) := by
      simpa only [hcv0, decide_true, ↓reduceIte, decide_eq_true_eq] using heq
    exact (zmod_cast_eq_of_mod_eq heq').trans (wireValNat_cast_of_toWire? hsrc)
  · simp only [stepGateOk, hk, Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_true, Bool.and_eq_true, decide_eq_true_eq] at hs'
    rcases hs' with ⟨⟨hsrcD, hrhsD⟩, heq⟩
    obtain ⟨src', hsrc, hsrcSet⟩ := wireDefined_of_length hlen hsrcD
    obtain ⟨rhs', hrhs, hrhsSet⟩ := wireDefined_of_length hlen hrhsD
    refine ⟨.join src' rhs', defB, by simp [toGate?, hk, hsrc, hrhs],
      by simp [stepAdmissible, hs, hk], hlen, rfl, ⟨hsrcSet, hrhsSet⟩, ?_⟩
    simpa only [SwitchGate.Holds, ← wireValNat_cast_of_toWire? hsrc,
      ← wireValNat_cast_of_toWire? hrhs] using zmod_cast_eq_of_mod_eq heq
  · simp [stepGateOk, hk] at hs'

private theorem foldl_stepAdmissible_sound {b n N : ℕ} {inp int_ : List ℕ} :
    ∀ (gs : List WordSwitchGate) (defB : List Bool), defB.length = N →
      (gs.foldl (stepAdmissible b n N inp int_) (true, defB)).1 = true →
      ∃ typedGs, gs.mapM (toGate? b n N) = some typedGs ∧
        SwitchSystem.WellFormedFrom (setFromBits defB) typedGs ∧
        ∀ g' ∈ typedGs, g'.Holds (rawAssign b n N inp int_)
  | [], _, _, _ => ⟨[], rfl, trivial, fun _ hm => nomatch hm⟩
  | g :: gs, defB, hlen, hs => by
    have hstep : stepGateOk b n N inp int_ defB g = true := by
      by_contra hne
      simp [List.foldl_cons, stepAdmissible, hne, foldl_stepAdmissible_false] at hs
    obtain ⟨g', defB', hg', hstepEq, hlen', hset, hwp, hholds⟩ :=
      stepAdmissible_gate_sound hlen g hstep
    simp only [List.foldl_cons, hstepEq] at hs
    obtain ⟨typedGs, hgs, hwf, hholdGs⟩ := foldl_stepAdmissible_sound gs defB' hlen' hs
    exact ⟨g' :: typedGs, by simp [List.mapM_cons, hg', hgs], ⟨hwp, hset ▸ hwf⟩,
      fun g'' hg'' => (List.mem_cons.mp hg'').elim (· ▸ hholds) (hholdGs g'')⟩

private theorem mapM_toWire_of_valid {n N : ℕ} (outs : List (ℕ ⊕ ℕ))
    (hw : ∀ w ∈ outs, wireValid n N w = true) :
    ∃ typedOuts, outs.mapM (toWire? n N) = some typedOuts ∧ typedOuts.length = outs.length := by
  obtain ⟨typedOuts, hto⟩ := (List.exists_mapM_eq_some_iff (f := toWire? n N)).mpr fun w h => by
    have h0 := hw w h
    cases w with
    | inl i =>
      have hi : i < n := by simpa [wireValid] using h0
      exact ⟨.inl ⟨i, hi⟩, by simp [toWire?, hi]⟩
    | inr j =>
      have hj : j < N := by simpa [wireValid] using h0
      exact ⟨.inr ⟨j, hj⟩, by simp [toWire?, hj]⟩
  exact ⟨typedOuts, hto, (List.mapM_eq_some_iff_forall₂.mp hto).length_eq.symm⟩

private theorem controls_map_gate {b n N : ℕ} {inp int_ : List ℕ}
    {gs : List WordSwitchGate} {typedGs : List (SwitchGate n N (ZMod (2 ^ (b + 1))))}
    (hm : gs.mapM (toGate? b n N) = some typedGs) :
    typedGs.map (SwitchGate.isOpen (rawAssign b n N inp int_)) =
      gs.map (isOpenWord b inp int_) := by
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  clear hm
  induction hfa with
  | nil => rfl
  | cons hg _ ih => simp only [List.map_cons, isOpen_of_toGate? hg, ih]

/-- An admissible `SwitchChallenge` decodes via `toSystem` to a well-formed `SwitchSystem` whose
assignment satisfies every gate and matches `ch.controls b`. -/
theorem toSystem_of_admissible {b : ℕ} {ch : SwitchChallenge}
    (h : admissibleSwitch b ch = true) :
    ∃ S, toSystem b ch = some S ∧ S.WellFormed ∧
      S.Satisfies (ch.toInput b) (ch.toAssignment b) ∧
      S.controls (ch.toAssignment b) = ch.controls b := by
  simp only [admissibleSwitch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, hm⟩, _⟩, _⟩, houts⟩, hfold⟩
  obtain ⟨typedGs, hgs, hwf, hholds⟩ :=
    foldl_stepAdmissible_sound ch.gates (List.replicate ch.numInternal false)
      List.length_replicate hfold
  obtain ⟨typedOuts, hto, hlen⟩ := mapM_toWire_of_valid ch.outputs houts
  refine ⟨⟨typedGs, fun i => typedOuts[i.val]'(by omega)⟩,
    by simp [toSystem, hgs, hto, hlen, hm], ?_, ⟨fun _ => rfl, hholds⟩, controls_map_gate hgs⟩
  simpa only [SwitchSystem.WellFormed, ← setFromBits_replicate_false ch.numInputs ch.numInternal]
    using hwf

/-! ### Polynomial-time certificates for admissibility and control bits -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

@[local fun_prop]
private theorem wireValid_polyTime {n N : γ → ℕ} {w : γ → ℕ ⊕ ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun x => wireValid (n x) (N x) (w x)) encIn encBool := by
  unfold wireValid
  exact wireRef_elim_polyTime hw (by polytime) (by polytime)

@[local fun_prop]
private theorem wireDefined_polyTime {n : γ → ℕ} {defB : γ → List Bool} {w : γ → ℕ ⊕ ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hdef : ComputableInPolyTime defB encIn encBits)
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun x => wireDefined (n x) (defB x) (w x)) encIn encBool := by
  unfold wireDefined
  exact wireRef_elim_polyTime hw (by polytime) (by polytime)

/-- `wireValNat` is polynomial-time computable in input/internal value tables and wire reference. -/
@[scoped fun_prop]
theorem wireValNat_polyTime {inp int_ : γ → List ℕ} {w : γ → ℕ ⊕ ℕ}
    (hinp : ComputableInPolyTime inp encIn (encList encNat))
    (hint : ComputableInPolyTime int_ encIn (encList encNat))
    (hw : ComputableInPolyTime w encIn encWireRef) :
    ComputableInPolyTime (fun x => wireValNat (inp x) (int_ x) (w x)) encIn encNat := by
  unfold wireValNat
  exact wireRef_elim_polyTime hw (by polytime) (by polytime)

private structure TermSumCtx where
  modulus : ℕ
  input : List ℕ
  internal : List ℕ

private enc_structure encTermSumCtx : TermSumCtx where
  modulus : encNat,
  input : (encList encNat),
  internal : (encList encNat)

@[local fun_prop]
private theorem wordTermSum_polyTime {b : γ → ℕ} {inp int_ : γ → List ℕ}
    {ts : γ → List ((ℕ ⊕ ℕ) × ℕ)}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hinp : ComputableInPolyTime inp encIn (encList encNat))
    (hint : ComputableInPolyTime int_ encIn (encList encNat))
    (hts : ComputableInPolyTime ts encIn encTermList) :
    ComputableInPolyTime (fun x => wordTermSum (2 ^ (b x + 1)) (inp x) (int_ x) (ts x))
      encIn encNat := by
  unfold wordTermSum
  refine ComputableInPolyTime.foldlWith_nat_le (encIn := encIn) (encP := encTermSumCtx)
    (encA := encProd encWireRef encNat)
    (par := fun x => ⟨2 ^ (b x + 1), inp x, int_ x⟩) (list := ts)
    (init := fun _ => 0) (bound := fun x => 2 ^ (b x + 1))
    (step := fun ctx acc t => (acc + t.2 * wireValNat ctx.input ctx.internal t.1) % ctx.modulus)
    (by polytime) hts (by polytime) (by polytime) (by polytime)
    (fun _ => Nat.zero_le _) (fun _ _ _ _ _ => (Nat.mod_lt _ (by positivity)).le)

private structure AdmissibleCtx where
  b : ℕ
  numInputs : ℕ
  numInternal : ℕ
  input : List ℕ
  internal : List ℕ

private enc_structure encAdmissibleCtx : AdmissibleCtx where
  b : encUnary,
  numInputs : encUnary,
  numInternal : encUnary,
  input : (encList encNat),
  internal : (encList encNat)

private abbrev AdmissibleStepArg := (AdmissibleCtx × (Bool × List Bool)) × WordSwitchGate

private abbrev encAdmissibleStepArg : AdmissibleStepArg ↪ List Bool :=
  encProd (encProd encAdmissibleCtx (encProd encBool encBits)) encWordSwitchGate

@[local fun_prop]
private theorem stepGateOk_polyTime :
    ComputableInPolyTime
      (fun p : AdmissibleStepArg =>
        stepGateOk p.1.1.b p.1.1.numInputs p.1.1.numInternal p.1.1.input p.1.1.internal
          p.1.2.2 p.2)
      encAdmissibleStepArg encBool := by
  unfold stepGateOk
  polytime

private theorem stepAdmissible_polyTime :
    ComputableInPolyTime
      (fun p : AdmissibleStepArg =>
        stepAdmissible p.1.1.b p.1.1.numInputs p.1.1.numInternal p.1.1.input p.1.1.internal
          p.1.2 p.2)
      encAdmissibleStepArg (encProd encBool encBits) := by
  have hset : ComputableInPolyTime (fun p : AdmissibleStepArg => p.1.2.2.set p.2.out true)
      encAdmissibleStepArg encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.listSetWithInput encBool
        (ComputableInPolyTime.bitsToList.comp (by fun_prop))
        (by fun_prop) (ComputableInPolyTime.const true))
  unfold stepAdmissible
  polytime

@[local fun_prop]
private theorem admissibleSwitch_fold_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × SwitchChallenge =>
        p.2.gates.foldl
          (stepAdmissible p.1 p.2.numInputs p.2.numInternal p.2.input p.2.internal)
          (true, List.replicate p.2.numInternal false))
      (encProd encUnary encSwitchChallenge) (encProd encBool encBits) := by
  refine ComputableInPolyTime.foldlWith_inv
    (encIn := encProd encUnary encSwitchChallenge) (encP := encAdmissibleCtx)
    (encA := encWordSwitchGate) (encB := encProd encBool encBits)
    (par := fun p => ⟨p.1, p.2.numInputs, p.2.numInternal, p.2.input, p.2.internal⟩)
    (list := fun p => p.2.gates)
    (init := fun p => (true, List.replicate p.2.numInternal false))
    (step := fun ctx acc g =>
      stepAdmissible ctx.b ctx.numInputs ctx.numInternal ctx.input ctx.internal acc g)
    (inv := fun p st => st.2.length = p.2.numInternal)
    (by polytime) (by polytime) (by polytime) stepAdmissible_polyTime
    (fun _ => by simp)
    (fun _ _ _ _ hacc => by
      simp only [stepAdmissible]
      split_ifs <;> simp [hacc])
    (size := fun p => p.2.numInternal + 3) (by growth_poly) (fun _ _ hacc => by enc_len [hacc])

/-- `admissibleSwitch` is polynomial-time computable in unary ring width and word challenge. -/
@[scoped fun_prop]
theorem admissibleSwitch_polyTime :
    ComputableInPolyTime (fun p : ℕ × SwitchChallenge => admissibleSwitch p.1 p.2)
      (encProd encUnary encSwitchChallenge) encBool := by
  unfold admissibleSwitch
  polytime

/-- `isOpenWord` is polynomial-time computable. -/
@[scoped fun_prop]
theorem isOpenWord_polyTime {b : γ → ℕ} {inp int_ : γ → List ℕ} {g : γ → WordSwitchGate}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hinp : ComputableInPolyTime inp encIn (encList encNat))
    (hint : ComputableInPolyTime int_ encIn (encList encNat))
    (hg : ComputableInPolyTime g encIn encWordSwitchGate) :
    ComputableInPolyTime (fun a => isOpenWord (b a) (inp a) (int_ a) (g a)) encIn encBool := by
  unfold isOpenWord
  fun_prop

end PolyTime

end Cslib.Crypto.Garbling.Switch
