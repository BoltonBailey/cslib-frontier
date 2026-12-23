/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

-- upstream: local-only (external comparison client)

import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Padding
import CslibFrontier.Computability.Circuit.Boolean.SelectedRows
import HalfClique.WalshCertificate
import Lean.Util.CollectAxioms

/-!
# A linear exponent for the separation of adjacent negation budgets

The pinned Walsh lower bound and the Boolean span circuit apply to the same
arithmetic layout. Use one fifth of the available inputs for the seed, then
attach the control pairs and ignore the unused suffix. Both budgets are
feasible at every sufficiently large total length.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString

namespace WalshSeed

open PCL.Walsh PCL.SpanGame
open scoped Classical

variable {q m : ℕ}

private theorem cols_le (hq : 0 < q) (large : q ^ 16 ≤ m) :
    Fintype.card (Cols (level q m) q) ≤ 8 * m + 1 := by
  have pos := pow_pos hq 16
  have h : 1 ≤ m / q ^ 16 := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
  have cap : 4 ^ (level q m) * q ^ 16 ≤ m :=
    (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 4 (by omega))
  have width : 4 ^ (level q m) * q ≤ m :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 16 ≠ 0) q)).trans cap
  unfold Cols
  rw [Fintype.card_option, Fintype.card_prod, arc_count, vertex_count, Fintype.card_fin, mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 8 width) 1

/-- The same seed as in `WalshSeed.exponential` has a cubic ordinary circuit.
Each row uses its assigned input bit. Unused positions stay free. -/
theorem seed_circuit (hq : 0 < q) (large : q ^ 16 ≤ m) :
    ∃ c : Circuit signature m 1, c.size ≤ 2500 * (9 * m + 2) ^ 3 ∧
      ∀ x, c.eval interpretation x 0 = seed q m x := by
  let n := level q m
  have hr : Fintype.card (Rows n q) ≤ m :=
    (Fintype.card_le_of_embedding (positions hq large)).trans_eq (Fintype.card_fin m)
  have hd : Fintype.card (Cols n q) ≤ 8 * m + 1 := cols_le hq large
  obtain ⟨c, size, correct⟩ := exists_boolean_selected_rows
    (R := Rows n q) (D := Cols n q)
    (row (incident n) (charge n)) target (positions hq large)
  refine ⟨c, size.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)), ?_⟩
  intro x
  exact Bool.eq_iff_iff.mpr ((correct x).trans (witness hq large x).symm)

end WalshSeed

namespace Cslib.Circuits.Boolean.NegationTransfer

/-- **One extra NOT takes exponential size to cubic size.** A single Walsh
alphabet works for every sufficiently large total length. The lower budget
is feasible. All gates, including constants and NOTs, count towards size.
The monotone seed is extended to a single-output function with control pairs. -/
theorem walsh_negation_separation :
    ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ, 5 * ((384 + 4 * q ^ 16) * (4 * q ^ 16)) ≤ N →
      let m := N / 5
      let r := Nat.clog 2 m
      let f : BooleanFunction N :=
        fun x => attach (2 ^ r - 1) (WalshSeed.seed q m) (zeroExtend x)
      (∃ d : Circuit signature N 1, d.program.cost notCost = r + 1 ∧
        d.size ≤ 40100 * (N + 1) ^ 3 ∧ ∀ x, d.eval interpretation x 0 = f x) ∧
      (∃ d : Circuit signature N 1, d.program.cost notCost = r ∧
        ∀ x, d.eval interpretation x 0 = f x) ∧
      (∀ d : Circuit signature N 1, d.program.cost notCost ≤ r →
        (∀ x, d.eval interpretation x 0 = f x) → 2 ^ (N / (20 * q ^ 16)) ≤ d.size) := by
  obtain ⟨q, hq, mono, hard⟩ := WalshSeed.exponential
  refine ⟨q, hq, ?_⟩
  intro N hN m r f
  have hm : (384 + 4 * q ^ 16) * (4 * q ^ 16) ≤ m := by omega
  have large : q ^ 16 ≤ m := by
    have := Nat.le_mul_of_pos_left (4 * q ^ 16) (by omega : 0 < 384 + 4 * q ^ 16)
    omega
  obtain ⟨c, size, correct⟩ := WalshSeed.seed_circuit hq large
  obtain ⟨⟨d, hd, hs, he⟩, small, lower⟩ := padded_negation_transfer
    (mono m) ((pow_pos hq _).trans_le large) (show 5 * m ≤ N by omega) c correct
  refine ⟨⟨d, hd, hs.trans ?_, he⟩, small, ?_⟩
  · have le := size.trans (Nat.mul_le_mul_left 2500
      (Nat.pow_le_pow_left (show 9 * m + 2 ≤ 2 * (N + 1) by omega) 3))
    rw [mul_pow] at le
    omega
  · intro u cost eval
    have lb := Nat.lt_succ_iff.mp (hard m hm _ (lower u cost eval))
    dsimp only [m] at lb
    rw [Nat.div_div_eq_div_mul, ← mul_assoc, show 5 * 4 = 20 by rfl] at lb
    exact lb

-- Even at the first admitted length the lower-bound exponent is at least 388.
private example (q : ℕ) (hq : 0 < q) :
    388 ≤ 5 * ((384 + 4 * q ^ 16) * (4 * q ^ 16)) / (20 * q ^ 16) := by
  have hp := pow_pos hq 16
  rw [Nat.le_div_iff_mul_le (by omega), mul_left_comm 5, ← mul_assoc 5 4]
  exact Nat.mul_le_mul_right _ (by omega)

open Lean in
run_cmd do
  let axioms ← collectAxioms ``walsh_negation_separation
  logInfo m!"walsh_negation_separation depends on {axioms}"
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end Cslib.Circuits.Boolean.NegationTransfer
