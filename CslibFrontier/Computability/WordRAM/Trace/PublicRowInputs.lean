/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.WordRAM.Trace.PublicWiring
public import CslibFrontier.Computability.WordRAM.Trace.RowPacking

/-!
# Consecutive inputs for public trace checks

A single chronological witness stores the initial row, all guessed successors
and one slot per tick. The predecessor of a positive tick is the previous guess.
The comparison circuit gets both rows and the slot through wires alone.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

namespace PublicBuses

open Circuits Circuits.Boolean BinaryChoice RowAdjacency PublicWiring

/-- Input claim and nondeterminism bits in chronological order. -/
@[expose] def slotBits {w t : ℕ} (xs : Fin t → Slot w) : BitString (t * (w + 1)) :=
  BitString.blocksEquiv.symm (fun j => Fin.append ((BitString.equivFin w).symm (xs j).2)
    (fun _ => (xs j).1))

/-- The initial row precedes slot zero; later slots read the previous guessed successor. -/
@[expose] def previous {r k t : ℕ} (start : Row r k) (ys : Fin t → Row r k) (j : Fin t) : Row r k :=
  if j.val = 0 then start else ys ⟨j.val - 1, by omega⟩

/-- Shifting the clock by one tick reads the first guessed row as its new initial row. -/
theorem previous_tail {r k t : ℕ} (a : Row r k) (ys : Fin (t + 1) → Row r k) (j : Fin t) :
    previous a ys j.succ = previous (ys 0) (Fin.tail ys) j := by
  by_cases h : j.val = 0
  · simp only [previous, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      h, ite_true]
    congr
  · simp only [previous, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, h,
      Fin.tail]
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

/-- Keep the first `t` of the `t + 1` stored rows (the initial row and the guessed rows) at their
wire numbers, so that tick `j` reads the row before guessed row `j`. -/
@[expose] def prefixPins (D t : ℕ) : Fin (t * D) → Fin (D + t * D) :=
  Fin.castLE (Nat.le_add_left _ _)

private theorem prefix_eval {r k t : ℕ} (start : Row r k) (ys : Fin t → Row r k) :
    Fin.append (packedRow start) ((rowBits r k t).symm ys) ∘ prefixPins ((r + 2) * k) t =
      (rowBits r k t).symm (previous start ys) := by
  funext u
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective u
  change _ = BitString.block ((rowBits r k t).symm (previous start ys)) j b
  rw [block_rowBits_symm]
  by_cases hj : j.val = 0
  · have he : prefixPins ((r + 2) * k) t (finProdFinEquiv (j, b)) =
        Fin.castAdd (t * ((r + 2) * k)) b := by
      apply Fin.ext
      simp [prefixPins, finProdFinEquiv_apply_val, hj]
    simp [Function.comp_apply, he, previous, hj]
  · let i : Fin t := ⟨j.val - 1, by omega⟩
    have hu : j.val = i.val + 1 := by dsimp [i]; omega
    have he : prefixPins ((r + 2) * k) t (finProdFinEquiv (j, b)) =
        Fin.natAdd ((r + 2) * k) (finProdFinEquiv (i, b)) := by
      apply Fin.ext
      simp only [prefixPins, Fin.val_castLE, finProdFinEquiv_apply_val, Fin.val_natAdd, hu]
      ring
    simp only [Function.comp_apply, he, Fin.append_right, previous, hj, ite_false]
    exact congrFun (block_rowBits_symm ys i) b

/-- Shift the fixed initial and guessed rows into the shared frontend while retaining all
public slot bits. The last guessed row is consumed by the final comparison. -/
@[expose] def shiftRows (D S t : ℕ) :
    Circuit signature ((D + t * D) + t * S) (t * D + t * S) :=
  ((Circuit.wiring signature (prefixPins D t)).comp
    (Circuit.wiring signature (Fin.castAdd (t * S)))).append
      (Circuit.wiring signature (Fin.natAdd (D + t * D)))

/-- Shifting the chronological witness is pure wiring. -/
theorem size_shiftRows (D S t : ℕ) : (shiftRows D S t).size = 0 := by simp [shiftRows]

/-- The predecessor wiring exactly implements the one-tick shift of guessed rows. -/
theorem eval_shiftRows {r k w t : ℕ} (start : Row r k) (ys : Fin t → Row r k)
    (xs : Fin t → Slot w) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    (shiftRows ((r + 2) * k) (w + 1) t).eval interpretation bits =
      Fin.append ((rowBits r k t).symm (previous start ys)) (slotBits xs) := by
  dsimp only
  simp only [shiftRows, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring,
    Function.comp_def, Fin.append_left, Fin.append_right]
  exact congrArg (fun bits => Fin.append bits (slotBits xs)) (prefix_eval start ys)

end PublicBuses

namespace PublicClock

open Circuits Circuits.Boolean BinaryChoice RowAdjacency PublicWiring PublicBuses

/-- Join two bus streams in chronological order using pure wiring after both producers. -/
@[expose] def join {n t a b : ℕ} (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) : Circuit signature n (t * (a + b)) :=
  (Circuit.wiring signature (Circuit.rowPins a b t)).comp (l.append r)

/-- Interleaving two outputs adds no gates to the two producers. -/
theorem size_join {n t a b : ℕ} (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) : (join l r).size = l.size + r.size := by
  simp [join]

/-- Each joined block consists of its two source blocks in order. -/
theorem block_join {n t a b : ℕ} (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) (x : BitString n) (j : Fin t) :
    BitString.block ((join l r).eval interpretation x) j =
      Fin.append (BitString.block (l.eval interpretation x) j)
        (BitString.block (r.eval interpretation x) j) := by
  simp only [join, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Circuit.block_rowPins]

/-- The primary inputs are the initial state, the guessed rows and the public slots. -/
abbrev clockWidth (D S t : ℕ) := (D + t * D) + t * S

/-- Separate prior row, next row and public slot for each tick. -/
@[expose] def rowAux (D S t : ℕ) : Circuit signature (clockWidth D S t) (t * (D + (D + S))) :=
  let prior := (Circuit.wiring signature (Fin.castAdd (t * S))).comp (shiftRows D S t)
  let next := (Circuit.wiring signature (Fin.natAdd D)).comp
    (Circuit.wiring signature (Fin.castAdd (t * S)))
  let slots := Circuit.wiring signature (Fin.natAdd (D + t * D))
  join prior (join next slots)

/-- Extracting a predecessor, a successor and a slot uses no gates. -/
theorem size_rowAux (D S t : ℕ) : (rowAux D S t).size = 0 := by
  simp [rowAux, size_join, size_shiftRows]

/-- Each auxiliary row consists entirely of projections of the one chronological witness. -/
theorem block_rowAux {r k w t : ℕ} (start : Row r k) (ys : Fin t → Row r k)
    (xs : Fin t → Slot w) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    BitString.block ((rowAux ((r + 2) * k) (w + 1) t).eval interpretation bits) j =
      Fin.append (packedRow (previous start ys j)) (Fin.append (packedRow (ys j))
        (Fin.append ((BitString.equivFin w).symm (xs j).2) (fun _ => (xs j).1))) := by
  dsimp only
  simp only [rowAux, block_join, Circuit.eval_comp, Circuit.eval_wiring, eval_shiftRows,
    Function.comp_def, Fin.append_left, Fin.append_right]
  rw [block_rowBits_symm, block_rowBits_symm]
  simp only [slotBits, BitString.block_blocksEquiv_symm]

end PublicClock

end Cslib.WordRAM.RegisterTrace.Compiler
