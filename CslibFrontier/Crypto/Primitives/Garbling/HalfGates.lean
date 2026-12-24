/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Local
public import CslibFrontier.Computability.Circuit.Topology
public import CslibFrontier.Crypto.Primitives.Garbling.CircularCorrelationRobust
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Computability.Circuit.Program

/-!
# Half-gates garbling

The half-gates garbling scheme of Zahur, Rosulek and Evans [ZahurRosulekEvans2015] for Boolean
circuits over the basis of binary XOR and AND gates. Labels live in `K × Bool` for a finite
additive group `K` in which every element is its own negative; the `Bool` component is the
label's *colour* (the least significant bit in [ZahurRosulekEvans2015]). A global offset
`Δ = (R, true)` has colour `true`, and every wire `w` has the labels `W w` (bit `0`) and
`W w + Δ` (bit `1`).

* XOR gates are free [KolesnikovSchneider2008]: the zero label of the output is the sum of the
  zero labels of the arguments, and no ciphertext is sent.
* An AND gate with argument zero labels `a`, `b` and tweaks `t`, `t'` sends two ciphertexts,
  the generator half `H(a, t) + H(a + Δ, t) + p_b Δ` and the evaluator half
  `H(b, t') + H(b + Δ, t') + a`, where `p_b` is the colour of `b` and `H` is a tweakable hash.
  Its zero label is what the evaluator computes from the zero labels (`andEval`).

The garbled table therefore has exactly two entries per AND gate and none per XOR gate: it is
indexed by `Slot C` (`card_slot`). The zero labels and the evaluator's labels are materialized in
topological wire order in a single `O(n + size)` array pass (`programWireArray`); on the ordered
topology of a circuit the result is the unique labelling fixed by one evaluation round, since the
round is local (`zeroLabels_isFixed`, `evalLabels_isFixed`, `Cslib.Circuits.IsLocal.eq_of_isFixed`).

Correctness (`Garbled.run_garbleWith`) holds for every hash and tweak assignment, every offset
key and every choice of input zero labels, provided `x + x = 0` in `K`: the evaluator holding
the labels of an input holds, on every wire, the label of the bit that wire carries
(`evalStep_activeLabel`).

## Main definitions

* `Cslib.Crypto.Garbling.HalfGates.signature`, `Cslib.Crypto.Garbling.HalfGates.interpretation`:
  the XOR–AND basis.
* `Cslib.Crypto.Garbling.HalfGates.Slot`: the two ciphertext slots of each AND gate, with
  `Slot.gate` its gate.
* `Cslib.Crypto.Garbling.HalfGates.garbleWith`, `Cslib.Crypto.Garbling.HalfGates.garble`:
  half-gates garbling with given and with uniform randomness.
* `Cslib.Crypto.Garbling.HalfGates.evaluate`, `Cslib.Crypto.Garbling.HalfGates.Garbled.run`: the
  evaluator.

## Main results

* `Cslib.Crypto.Garbling.HalfGates.card_slot`: two ciphertexts per AND gate.
* `Cslib.Crypto.Garbling.HalfGates.andEval_active`: the half-gates identity for one AND gate.
* `Cslib.Crypto.Garbling.HalfGates.Garbled.run_garbleWith`,
  `Cslib.Crypto.Garbling.HalfGates.Garbled.run_of_mem_support`: correctness.

## References

* [S. Zahur, M. Rosulek, D. Evans, *Two Halves Make a Whole: Reducing Data Transfer in Garbled
  Circuits using Half Gates*][ZahurRosulekEvans2015]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
-/

@[expose] public section

namespace Cslib.Crypto.Garbling.HalfGates

open Cslib.Circuits

/-! ### The XOR–AND basis -/

/-- The operations of the half-gates basis. -/
inductive Op where
  /-- Exclusive or. -/
  | xor
  /-- Conjunction. -/
  | and
  deriving DecidableEq

/-- The XOR–AND signature: both operations are binary. -/
abbrev signature : Signature where
  Op := Op
  Arity _ := 2

/-- XOR is addition and AND is multiplication in the Boolean ring `Bool`. -/
def interpretation : Interpretation signature Bool
  | .xor, x => x 0 + x 1
  | .and, x => x 0 * x 1

theorem interpretation_eq (o : Op) (x : Fin (signature.Arity o) → Bool) :
    interpretation o x = if o = .and then x 0 * x 1 else x 0 + x 1 := by
  cases o <;> rfl

variable {n m : ℕ} (C : Circuit signature n m)

/-- The operation of a gate. -/
abbrev op (g : Fin C.size) : Op := (C.program.lines g).op

/-- The first argument wire of a gate. -/
def left (g : Fin C.size) : Wire n C.size := (C.program.lines g).wires 0

/-- The second argument wire of a gate. -/
def right (g : Fin C.size) : Wire n C.size := (C.program.lines g).wires 1

theorem toNat_left_lt (g : Fin C.size) : (left C g).toNat < n + g := by
  have h := C.isOrdered_topology g (0 : Fin 2)
  rw [Wire.toNat_gate] at h
  exact h

theorem toNat_right_lt (g : Fin C.size) : (right C g).toNat < n + g := by
  have h := C.isOrdered_topology g (1 : Fin 2)
  rw [Wire.toNat_gate] at h
  exact h

/-- The value of a gate on an input, from the values of its arguments. -/
theorem trace_gate (I : Fin n → Bool) (g : Fin C.size) :
    C.program.trace interpretation I (.gate g) =
      if op C g = .and then C.program.trace interpretation I (left C g) *
        C.program.trace interpretation I (right C g)
      else C.program.trace interpretation I (left C g) +
        C.program.trace interpretation I (right C g) := by
  rw [Program.trace_gate, interpretation_eq]
  rfl

/-- A ciphertext slot: an AND gate and one of its halves, `false` for the generator half and
`true` for the evaluator half. XOR gates have no slots. -/
abbrev Slot : Type := {g : Fin C.size // op C g = .and} × Bool

/-- The AND gate of a slot. -/
abbrev Slot.gate (p : Slot C) : Fin C.size := p.1.val

/-- **Two ciphertexts per AND gate**: the garbled table has `2 * #AND` entries. -/
theorem card_slot :
    Fintype.card (Slot C) = 2 * (Finset.univ.filter fun g => op C g = .and).card := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype, mul_comm]

/-! ### Garbling and evaluation -/

variable {K T : Type} [AddCommGroup K]

/-- The evaluator's AND gate: from argument labels `a`, `b` and ciphertexts `TG`, `TE`, the label
`(H(a, t) + s_a TG) + (H(b, t') + s_b (TE + a))`, where `s_a`, `s_b` are the colours of `a`, `b`. -/
def andEval (H : K × Bool → T → K × Bool) (t t' : T) (TG TE a b : K × Bool) : K × Bool :=
  H a t + bitOffset TG a.2 + (H b t' + bitOffset (TE + a) b.2)

/-- The generator half-ciphertext `H(a, t) + H(a + Δ, t) + p_b Δ` of an AND gate with argument
zero labels `a`, `b`, where `p_b` is the colour of `b`. -/
def genCt (H : K × Bool → T → K × Bool) (Δ : K × Bool) (t : T) (a b : K × Bool) : K × Bool :=
  H a t + H (a + Δ) t + bitOffset Δ b.2

/-- The evaluator half-ciphertext `H(b, t) + H(b + Δ, t) + a` of an AND gate with argument zero
labels `a`, `b`. -/
def evCt (H : K × Bool → T → K × Bool) (Δ : K × Bool) (t : T) (a b : K × Bool) : K × Bool :=
  H b t + H (b + Δ) t + a

/-- One evaluation round with table `ct` and input labels `X`: an input reads its label, an XOR
gate adds its argument labels, and an AND gate applies `andEval` to its argument labels and its
two ciphertexts. -/
def evalStep (H : K × Bool → T → K × Bool) (tw : Slot C → T) (ct : Slot C → K × Bool)
    (X : Fin n → K × Bool) (A : Wire n C.size → K × Bool) : Wire n C.size → K × Bool
  | .input i => X i
  | .gate g =>
    if h : op C g = .and then
      andEval H (tw (⟨g, h⟩, false)) (tw (⟨g, h⟩, true)) (ct (⟨g, h⟩, false))
        (ct (⟨g, h⟩, true)) (A (left C g)) (A (right C g))
    else A (left C g) + A (right C g)

/-- A gate's round reads only its ciphertexts and its argument labels. -/
theorem evalStep_gate_congr (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    {ct ct' : Slot C → K × Bool} (X : Fin n → K × Bool) {A A' : Wire n C.size → K × Bool}
    (g : Fin C.size) (hct : ∀ (h : op C g = .and) b, ct (⟨g, h⟩, b) = ct' (⟨g, h⟩, b))
    (hl : A (left C g) = A' (left C g)) (hr : A (right C g) = A' (right C g)) :
    evalStep C H tw ct X A (.gate g) = evalStep C H tw ct' X A' (.gate g) := by
  simp only [evalStep]
  split_ifs with h
  · rw [hct h, hct h, hl, hr]
  · rw [hl, hr]

/-- A round whose table is computed from the labelling by a rule that reads, for each slot, only
the labels of its gate's arguments, is local. -/
theorem isLocal_evalStep (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (tab : (Wire n C.size → K × Bool) → Slot C → K × Bool) (X : Fin n → K × Bool)
    (htab : ∀ A B (p : Slot C), A (left C p.gate) = B (left C p.gate) →
      A (right C p.gate) = B (right C p.gate) → tab A p = tab B p) :
    IsLocal fun A => evalStep C H tw (tab A) X A := by
  intro A B w hAB
  cases w with
  | input i => rfl
  | gate g =>
    have hl := hAB _ (by simpa using toNat_left_lt C g)
    have hr := hAB _ (by simpa using toNat_right_lt C g)
    exact evalStep_gate_congr C H tw X g (fun h b => htab A B _ hl hr) hl hr

/-- The garbled table for zero labels `W`: the generator and evaluator halves of each AND gate. -/
def garbleTable (H : K × Bool → T → K × Bool) (tw : Slot C → T) (Δ : K × Bool)
    (W : Wire n C.size → K × Bool) (p : Slot C) : K × Bool :=
  if p.2 then evCt H Δ (tw p) (W (left C p.gate)) (W (right C p.gate))
  else genCt H Δ (tw p) (W (left C p.gate)) (W (right C p.gate))

/-- Compute wire labels in topological order by structural recursion on `p : Program signature n s`
in a single `O(n + s)` pass over an `Array`, avoiding `Program.lines` (whose nested `Fin.lastCases`
costs `Θ(2^s)` per lookup at runtime). Inputs `0 ..< n` receive `init i`, XOR gates add their
already-materialized argument labels, and AND gates apply `step`. The proof `hinv` ties each prefix
gate to its operation in `C` and is erased at runtime. -/
def programWireArray (init : Fin n → K × Bool)
    (step : (g : Fin C.size) → op C g = .and → K × Bool → K × Bool → K × Bool) :
    {s : ℕ} → (p : Program signature n s) → (hs : s ≤ C.size) →
    (∀ j : Fin s, (p.lines j).op = op C ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) →
    Array (K × Bool)
  | 0, .empty, _, _ => Array.ofFn init
  | k + 1, .gate p line, hs, hinv =>
    let arr := programWireArray init step p (Nat.le_of_succ_le hs) fun j => by
      have h := hinv j.castSucc
      simpa only [Program.lines_gate_castSucc, Line.mapWires_op, Fin.val_castSucc] using h
    let a := arr.getD (line.wires 0).toNat 0
    let b := arr.getD (line.wires 1).toNat 0
    let out :=
      if hop : line.op = .and then
        let g : Fin C.size := ⟨k, hs⟩
        have hg : op C g = .and := by
          have h := hinv (Fin.last k)
          simp only [Program.lines_gate_last, Line.mapWires_op, Fin.val_last] at h
          exact h.symm.trans hop
        step g hg a b
      else a + b
    arr.push out

private theorem size_programWireArray (init : Fin n → K × Bool)
    (step : (g : Fin C.size) → op C g = .and → K × Bool → K × Bool → K × Bool) :
    ∀ {s : ℕ} (p : Program signature n s) (hs : s ≤ C.size)
      (hinv : ∀ j : Fin s, (p.lines j).op = op C ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩),
      (programWireArray C init step p hs hinv).size = n + s
  | 0, .empty, _, _ => by simp [programWireArray]
  | k + 1, .gate p line, hs, hinv => by
    simp only [programWireArray, Array.size_push]
    exact congrArg (· + 1) (size_programWireArray init step p _ _)

private theorem getD_programWireArray_input (init : Fin n → K × Bool)
    (step : (g : Fin C.size) → op C g = .and → K × Bool → K × Bool → K × Bool) :
    ∀ {s : ℕ} (p : Program signature n s) (hs : s ≤ C.size)
      (hinv : ∀ j : Fin s, (p.lines j).op = op C ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩)
      (i : Fin n),
      (programWireArray C init step p hs hinv).getD i.val 0 = init i
  | 0, .empty, _, _, i => by simp [programWireArray, Array.getD_eq_getD_getElem?]
  | k + 1, .gate p line, hs, hinv, i => by
    simp only [programWireArray, Array.getD_eq_getD_getElem?, Array.getElem?_push,
      size_programWireArray, ite_eq_right (show i.val ≠ n + k by omega)]
    rw [← Array.getD_eq_getD_getElem?]
    exact getD_programWireArray_input init step p _ _ i

private theorem getD_programWireArray_gate (init : Fin n → K × Bool)
    (step : (g : Fin C.size) → op C g = .and → K × Bool → K × Bool → K × Bool) :
    ∀ {s : ℕ} (p : Program signature n s) (hs : s ≤ C.size)
      (hinv : ∀ j : Fin s, (p.lines j).op = op C ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩)
      (j : Fin s),
      let arr := programWireArray C init step p hs hinv
      let g : Fin C.size := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩
      arr.getD (n + j.val) 0 =
        if h : op C g = .and then
          step g h (arr.getD ((p.lines j).wires 0).toNat 0)
            (arr.getD ((p.lines j).wires 1).toNat 0)
        else
          arr.getD ((p.lines j).wires 0).toNat 0 + arr.getD ((p.lines j).wires 1).toNat 0
  | 0, .empty, _, _, j => Fin.elim0 j
  | k + 1, .gate p line, hs, hinv, j => by
    intro arr
    have hlt {idx : ℕ} (hidx : idx < n + k) :
        arr.getD idx 0 = (programWireArray C init step p (Nat.le_of_succ_le hs)
          (fun j' => by
            have h := hinv j'.castSucc
            simpa only [Program.lines_gate_castSucc, Line.mapWires_op, Fin.val_castSucc]
              using h)).getD idx 0 := by
      simp only [arr, programWireArray, Array.getD_eq_getD_getElem?, Array.getElem?_push,
        size_programWireArray, ite_eq_right (Nat.ne_of_lt hidx)]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have h0 : (((p.gate line).lines (Fin.last k)).wires 0).toNat = (line.wires 0).toNat := by
        rw [Program.lines_gate_last]
        exact Wire.toNat_castSucc _
      have h1 : (((p.gate line).lines (Fin.last k)).wires 1).toNat = (line.wires 1).toNat := by
        rw [Program.lines_gate_last]
        exact Wire.toNat_castSucc _
      have hopEq : line.op = op C ⟨k, hs⟩ := by
        have h := hinv (Fin.last k)
        simpa only [Program.lines_gate_last, Line.mapWires_op, Fin.val_last] using h
      simp only [Fin.val_last, h0, h1, hlt (line.wires 0).toNat_lt, hlt (line.wires 1).toNat_lt]
      simp only [arr, programWireArray, Array.getD_eq_getD_getElem?, Array.getElem?_push,
        size_programWireArray, ↓reduceIte, Option.getD_some]
      simp only [← Array.getD_eq_getD_getElem?, hopEq]
    · have h0 : (((p.gate line).lines j'.castSucc).wires 0).toNat =
          ((p.lines j').wires 0).toNat := by
        rw [Program.lines_gate_castSucc]
        exact Wire.toNat_castSucc _
      have h1 : (((p.gate line).lines j'.castSucc).wires 1).toNat =
          ((p.lines j').wires 1).toNat := by
        rw [Program.lines_gate_castSucc]
        exact Wire.toNat_castSucc _
      have h0lt : ((p.lines j').wires 0).toNat < n + k := ((p.lines j').wires 0).toNat_lt
      have h1lt : ((p.lines j').wires 1).toNat < n + k := ((p.lines j').wires 1).toNat_lt
      simp only [Fin.val_castSucc, h0, h1, hlt (show n + j'.val < n + k by omega),
        hlt h0lt, hlt h1lt]
      exact getD_programWireArray_gate init step p _ _ j'

/-- Extract `(left.toNat, right.toNat)` for every gate of `p` in a single `O(s)` structural pass,
avoiding `Program.lines` at runtime. -/
private def programArgWires : {s : ℕ} → Program signature n s → Array (ℕ × ℕ)
  | 0, .empty => #[]
  | _, .gate p line =>
    (programArgWires p).push ((line.wires 0).toNat, (line.wires 1).toNat)

private theorem size_programArgWires :
    ∀ {s : ℕ} (p : Program signature n s), (programArgWires p).size = s
  | 0, .empty => rfl
  | _, .gate p _ => by
    simp only [programArgWires, Array.size_push]
    exact congrArg (· + 1) (size_programArgWires p)

private theorem getD_programArgWires :
    ∀ {s : ℕ} (p : Program signature n s) (g : Fin s),
      (programArgWires p).getD g.val (0, 0) =
        (((p.lines g).wires 0).toNat, ((p.lines g).wires 1).toNat)
  | 0, .empty, g => Fin.elim0 g
  | k + 1, .gate p line, g => by
    refine Fin.lastCases ?_ (fun j => ?_) g
    · rw [Program.lines_gate_last]
      simp only [programArgWires, Array.getD_eq_getD_getElem?, Array.getElem?_push,
        size_programArgWires, Fin.val_last, ↓reduceIte, Option.getD_some, Line.mapWires_wires,
        Wire.Renaming.castSucc_apply, Wire.toNat_castSucc]
    · rw [Program.lines_gate_castSucc]
      simp only [programArgWires, Array.getD_eq_getD_getElem?, Array.getElem?_push,
        size_programArgWires, Fin.val_castSucc, ite_eq_right (Nat.ne_of_lt j.isLt),
        Line.mapWires_wires, Wire.Renaming.castSucc_apply, Wire.toNat_castSucc]
      rw [← Array.getD_eq_getD_getElem?]
      exact getD_programArgWires p j

/-- Compiler implementation of `garbleTable` that reads each gate's argument wire indices from an
`O(C.size)` materialized array instead of invoking `Program.lines` on every slot lookup. -/
@[no_expose] def garbleTableImpl (H : K × Bool → T → K × Bool) (tw : Slot C → T) (Δ : K × Bool)
    (W : Wire n C.size → K × Bool) : Slot C → K × Bool :=
  let args := programArgWires C.program
  fun p =>
    let (la, lb) := args.getD p.gate.val (0, 0)
    let a := if h : la < n + C.size then W (Wire.ofNat la h) else 0
    let b := if h : lb < n + C.size then W (Wire.ofNat lb h) else 0
    if p.2 then evCt H Δ (tw p) a b else genCt H Δ (tw p) a b

/-- Proved compiler replacement of `garbleTable` by `garbleTableImpl`. -/
@[csimp] theorem garbleTable_eq_garbleTableImpl : @garbleTable = @garbleTableImpl := by
  funext n m C K T _ H tw Δ W p
  simp only [garbleTable, garbleTableImpl, getD_programArgWires, left, right]
  have hL : ((C.program.lines p.gate).wires 0).toNat < n + C.size := (left C p.gate).toNat_lt
  have hR : ((C.program.lines p.gate).wires 1).toNat < n + C.size := (right C p.gate).toNat_lt
  rw [dite_eq_left hL, dite_eq_left hR, Wire.ofNat_toNat ((C.program.lines p.gate).wires 0),
    Wire.ofNat_toNat ((C.program.lines p.gate).wires 1)]

/-- The zero labels: input zero labels `Z`, free XOR, and at each AND gate the evaluator's label on
the zero labels of its arguments, materialized in topological order. -/
@[macro_inline] def zeroLabels (H : K × Bool → T → K × Bool) (tw : Slot C → T) (Δ : K × Bool)
    (Z : Fin n → K × Bool) : Wire n C.size → K × Bool :=
  let arr := programWireArray C Z (fun g h a b =>
    let tg := tw (⟨g, h⟩, false)
    let te := tw (⟨g, h⟩, true)
    andEval H tg te (genCt H Δ tg a b) (evCt H Δ te a b) a b)
    C.program le_rfl fun _ => rfl
  fun w => arr.getD w.toNat 0

/-- The zero labels are fixed by one garbling round. -/
theorem zeroLabels_isFixed (H : K × Bool → T → K × Bool) (tw : Slot C → T) (Δ : K × Bool)
    (Z : Fin n → K × Bool) :
    evalStep C H tw (garbleTable C H tw Δ (zeroLabels C H tw Δ Z)) Z (zeroLabels C H tw Δ Z) =
      zeroLabels C H tw Δ Z := by
  funext w
  cases w with
  | input i => exact (getD_programWireArray_input C Z _ C.program le_rfl (fun _ => rfl) i).symm
  | gate g =>
    have hg := getD_programWireArray_gate C Z (fun g h a b =>
      let tg := tw (⟨g, h⟩, false)
      let te := tw (⟨g, h⟩, true)
      andEval H tg te (genCt H Δ tg a b) (evCt H Δ te a b) a b) C.program le_rfl (fun _ => rfl) g
    change evalStep C H tw (garbleTable C H tw Δ (zeroLabels C H tw Δ Z)) Z
      (zeroLabels C H tw Δ Z) (.gate g) =
        (programWireArray C Z _ C.program le_rfl (fun _ => rfl)).getD (n + g.val) 0
    rw [hg]
    simp only [evalStep, garbleTable, zeroLabels, left, right, Slot.gate,
      Bool.false_eq_true, ↓reduceIte]

/-- A half-gates garbled circuit: the ciphertexts, the input encoding and the output decoding. -/
structure Garbled (K : Type) where
  /-- The two ciphertexts of each AND gate. -/
  table : Slot C → K × Bool
  /-- The label of each bit of each input. -/
  encoding : Fin n → Bool → K × Bool
  /-- The colour of the zero label of each output wire. -/
  decoding : Fin m → Bool

/-- Garble with offset key `R` and input zero labels `Z`. -/
def garbleWith (H : K × Bool → T → K × Bool) (tw : Slot C → T) (R : K)
    (Z : Fin n → K × Bool) : Garbled C K where
  table := garbleTable C H tw (CCR.offset R) (zeroLabels C H tw (CCR.offset R) Z)
  encoding i b := Z i + bitOffset (CCR.offset R) b
  decoding o := (zeroLabels C H tw (CCR.offset R) Z (C.outputs o)).2

/-- Compiler implementation of `garbleWith` that materializes the wire zero-label array and gate
argument-wire table once in `O(n + C.size)` time, so every `table` and `decoding` lookup runs in
`O(1)`. -/
@[no_expose] def garbleWithImpl (H : K × Bool → T → K × Bool) (tw : Slot C → T) (R : K)
    (Z : Fin n → K × Bool) : Garbled C K :=
  let Δ := CCR.offset R
  let arr := programWireArray C Z (fun g h a b =>
    let tg := tw (⟨g, h⟩, false)
    let te := tw (⟨g, h⟩, true)
    andEval H tg te (genCt H Δ tg a b) (evCt H Δ te a b) a b) C.program le_rfl fun _ => rfl
  let args := programArgWires C.program
  { table := fun p =>
      let (la, lb) := args.getD p.gate.val (0, 0)
      let a := arr.getD la 0
      let b := arr.getD lb 0
      if p.2 then evCt H Δ (tw p) a b else genCt H Δ (tw p) a b
    encoding := fun i b => Z i + bitOffset Δ b
    decoding := fun o => (arr.getD (C.outputs o).toNat 0).2 }

/-- Proved compiler replacement of `garbleWith` by `garbleWithImpl`. -/
@[csimp] theorem garbleWith_eq_garbleWithImpl : @garbleWith = @garbleWithImpl := by
  funext n m C K T _ H tw R Z
  simp only [garbleWith, garbleWithImpl, zeroLabels]
  congr 1
  funext p
  simp only [garbleTable, getD_programArgWires, left, right]

/-- Garble with a uniform offset key and uniform input zero labels. -/
noncomputable def garble [Fintype K] [Nonempty K] (H : K × Bool → T → K × Bool)
    (tw : Slot C → T) : ProbComp (Garbled C K) := do
  let R ← ProbComp.uniform K
  let Z ← ProbComp.uniform (Fin n → K × Bool)
  return garbleWith C H tw R Z

/-- The evaluator's labels on all wires, materialized in topological order. -/
@[macro_inline] def evalLabels (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (ct : Slot C → K × Bool) (X : Fin n → K × Bool) : Wire n C.size → K × Bool :=
  let arr := programWireArray C X (fun g h a b =>
    andEval H (tw (⟨g, h⟩, false)) (tw (⟨g, h⟩, true)) (ct (⟨g, h⟩, false))
      (ct (⟨g, h⟩, true)) a b)
    C.program le_rfl fun _ => rfl
  fun w => arr.getD w.toNat 0

/-- The evaluator's labels are fixed by one evaluation round. -/
theorem evalLabels_isFixed (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (ct : Slot C → K × Bool) (X : Fin n → K × Bool) :
    evalStep C H tw ct X (evalLabels C H tw ct X) = evalLabels C H tw ct X := by
  funext w
  cases w with
  | input i => exact (getD_programWireArray_input C X _ C.program le_rfl (fun _ => rfl) i).symm
  | gate g =>
    have hg := getD_programWireArray_gate C X (fun g h a b =>
      andEval H (tw (⟨g, h⟩, false)) (tw (⟨g, h⟩, true)) (ct (⟨g, h⟩, false))
        (ct (⟨g, h⟩, true)) a b) C.program le_rfl (fun _ => rfl) g
    change evalStep C H tw ct X (evalLabels C H tw ct X) (.gate g) =
      (programWireArray C X _ C.program le_rfl (fun _ => rfl)).getD (n + g.val) 0
    rw [hg]
    rfl

theorem isLocal_evalStep_const (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (ct : Slot C → K × Bool) (X : Fin n → K × Bool) : IsLocal (evalStep C H tw ct X) :=
  isLocal_evalStep C H tw (fun _ => ct) X fun _ _ _ _ _ => rfl

/-- Evaluate a garbled table on input labels: the labels of the output wires. -/
@[macro_inline] def evaluate (H : K × Bool → T → K × Bool) (tw : Slot C → T)
    (ct : Slot C → K × Bool) (X : Fin n → K × Bool) : Fin m → K × Bool :=
  let E := evalLabels C H tw ct X
  fun o => E (C.outputs o)

/-- Evaluate a garbled circuit on an input and decode: colour plus decoding bit. -/
@[macro_inline] def Garbled.run {C : Circuit signature n m} (G : Garbled C K)
    (H : K × Bool → T → K × Bool) (tw : Slot C → T) (x : Fin n → Bool) : Fin m → Bool :=
  let E := evaluate C H tw G.table (fun i => G.encoding i (x i))
  fun o => (E o).2 + G.decoding o

/-! ### Correctness -/

section Correctness

variable (hK : ∀ k : K, k + k = 0)
include hK

private theorem add_self_label (a : K × Bool) : a + a = 0 :=
  Prod.ext (hK a.1) (BooleanRing.add_self a.2)

theorem add_add_cancel_label (a b : K × Bool) : a + (a + b) = b := by
  rw [← add_assoc, add_self_label hK, zero_add]

omit hK in
private theorem snd_add_offset (a : K × Bool) (R : K) : (a + CCR.offset R).2 = !a.2 := by
  obtain ⟨k, c⟩ := a
  cases c <;> rfl

omit hK in
theorem snd_add_bitOffset_offset (a : K × Bool) (b : Bool) (R : K) :
    (a + bitOffset (CCR.offset R) b).2 = a.2 + b := by
  obtain ⟨k, c⟩ := a
  cases b <;> cases c <;> rfl

/-- **The half-gates identity.** With the two ciphertexts of an AND gate built from zero labels
`a`, `b`, the evaluator holding the labels `a + v_a Δ` and `b + v_b Δ` obtains
`andEval … a b + (v_a v_b) Δ`: the generator half contributes `v_a p_b Δ`, the evaluator half
`v_a (v_b + p_b) Δ`. -/
theorem andEval_active (H : K × Bool → T → K × Bool) (R : K) (t t' : T) (a b : K × Bool)
    (va vb : Bool) :
    andEval H t t' (genCt H (CCR.offset R) t a b) (evCt H (CCR.offset R) t' a b)
        (a + bitOffset (CCR.offset R) va) (b + bitOffset (CCR.offset R) vb) =
      andEval H t t' (genCt H (CCR.offset R) t a b) (evCt H (CCR.offset R) t' a b) a b +
        bitOffset (CCR.offset R) (va * vb) := by
  have hc := add_add_cancel_label hK
  have hz := add_self_label hK
  have hmt : (true : Bool) * true = true := rfl
  have hmf : (true : Bool) * false = false := rfl
  have hfm : (false : Bool) * true = false := rfl
  have hffm : (false : Bool) * false = false := rfl
  cases va <;> cases vb <;> cases ha : a.2 <;> cases hb : b.2 <;>
    simp only [andEval, genCt, evCt, bitOffset, hmt, hmf, hfm, hffm, add_zero, snd_add_offset, ha,
      hb, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
    simp only [add_assoc, add_comm, add_left_comm, hc, hz, add_zero, zero_add]

/-- The label of the bit that wire `w` carries on input `x`. -/
def activeLabel (W : Wire n C.size → K × Bool) (Δ : K × Bool) (x : Fin n → Bool)
    (w : Wire n C.size) : K × Bool :=
  W w + bitOffset Δ (C.program.trace interpretation x w)

/-- One round of evaluation on the garbled table, from the labels of the bits every wire
carries, gives them back, for zero labels `W` fixed by one garbling round. -/
theorem evalStep_activeLabel (H : K × Bool → T → K × Bool) (tw : Slot C → T) (R : K)
    (Z : Fin n → K × Bool) (x : Fin n → Bool) (W : Wire n C.size → K × Bool)
    (hW : evalStep C H tw (garbleTable C H tw (CCR.offset R) W) Z W = W) :
    evalStep C H tw (garbleTable C H tw (CCR.offset R) W)
        (fun i => Z i + bitOffset (CCR.offset R) (x i)) (activeLabel C W (CCR.offset R) x) =
      activeLabel C W (CCR.offset R) x := by
  funext w
  cases w with
  | input i =>
    have hi : W (.input i) = Z i := (congrFun hW (.input i)).symm
    simp [evalStep, activeLabel, hi]
  | gate g =>
    have hg := congrFun hW (.gate g)
    rw [activeLabel, ← hg, trace_gate]
    simp only [evalStep, activeLabel]
    split_ifs with h
    · simp only [garbleTable, ite_true, Bool.false_eq_true, ite_false]
      exact andEval_active hK H R _ _ _ _ _ _
    · rw [bitOffset_add_of_add_self (add_self_label hK _)]
      abel

/-- **Correctness**: evaluating a garbled circuit on an encoded input and decoding gives the
circuit's output, for every hash, tweak assignment, offset key and input zero labels. -/
theorem Garbled.run_garbleWith (H : K × Bool → T → K × Bool) (tw : Slot C → T) (R : K)
    (Z : Fin n → K × Bool) (x : Fin n → Bool) :
    (garbleWith C H tw R Z).run H tw x = C.eval interpretation x := by
  have h := (isLocal_evalStep_const C H tw _ _).eq_of_isFixed (evalLabels_isFixed C H tw _ _)
    (evalStep_activeLabel C hK H tw R Z x _ (zeroLabels_isFixed C H tw (CCR.offset R) Z))
  funext o
  simp only [Garbled.run, garbleWith, evaluate, h, activeLabel, Circuit.eval,
    Function.comp_apply, snd_add_bitOffset_offset]
  rw [add_comm, ← add_assoc, BooleanRing.add_self, zero_add]

/-- **Correctness** of the randomized garbling. -/
theorem Garbled.run_of_mem_support [Fintype K] [Nonempty K] (H : K × Bool → T → K × Bool)
    (tw : Slot C → T) {G : Garbled C K} (hG : G ∈ (ProbComp.eval (garble C H tw)).support)
    (x : Fin n → Bool) : G.run H tw x = C.eval interpretation x := by
  simp only [garble, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hG
  obtain ⟨R, -, Z, -, rfl⟩ := hG
  exact Garbled.run_garbleWith C hK H tw R Z x

end Correctness

end Cslib.Crypto.Garbling.HalfGates
