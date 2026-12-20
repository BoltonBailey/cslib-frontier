/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshBundles
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySlotEnergy
import Mathlib.Algebra.Order.Chebyshev

/-!
# Demand fields and energy for a shrinking bundle

Concatenate the thick–thick fields in the same order at both ends. Slice the resulting
string into balanced pieces, one for each assigned thin wire. The paired six-party demands
recover the entire product of original wire equalities. When the thin wires outnumber the
thick wires by a factor of at least three, we also control the increase in energy.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset SixPartyLayout PortRefresh Cslib.ForMathlib.Fin

variable {h q : ℕ} {R : Type*} [CommMonoidWithZero R]

/-- AB carries one balanced piece of the bundled thick wires, while CD carries the
entire assigned old wire. -/
def pairWidth (thick : Fin h → ℕ) (thin : Fin q → ℕ) (i : Fin q) : Demand → ℕ
  | .ab => balancedBlockSize (∑ j, thick j) q i
  | .cd => thin i

/-- Repartition the original strings into their balanced AB fields, without changing
the order or number of bits. -/
def bundlePieces (thick : Fin h → ℕ) (hq : 0 < q) :
    ((j : Fin h) → BitString (thick j)) ≃
      ((i : Fin q) → BitString (balancedBlockSize (∑ j, thick j) q i)) :=
  (sliceFields thick).symm.trans <|
    sliceAtWidth _ (sum_balancedBlockSize (∑ j, thick j) hq)

/-- The six exterior fields of a paired bundle demand. -/
def pairFields (thick : Fin h → ℕ) (thin : Fin q → ℕ) (hq : 0 < q)
    (a b : (j : Fin h) → BitString (thick j)) (c d : (i : Fin q) → BitString (thin i))
    (i : Fin q) : TargetFields (pairWidth thick thin i)
  | .a => bundlePieces thick hq a i
  | .b => bundlePieces thick hq b i
  | .c => c i
  | .d => d i
  | .m | .n => fun j => j.elim0

/-- The paired AB and CD demands impose exactly the old thick and thin equalities,
including empty fields and a bundle with total width zero. -/
theorem pair_kernel (thick : Fin h → ℕ) (thin : Fin q → ℕ) (hq : 0 < q)
    (a b : (j : Fin h) → BitString (thick j)) (c d : (i : Fin q) → BitString (thin i)) :
    (∏ i, demandKernel (R := R) (pairWidth thick thin i) (pairFields thick thin hq a b c d i)) =
      (∏ j, tie (a j) (b j)) * (∏ i, tie (c i) (d i)) := by
  classical
  unfold demandKernel
  rw [Fintype.prod_boole, prod_tie, prod_tie]
  have hab : (∀ i, bundlePieces thick hq a i = bundlePieces thick hq b i) ↔ a = b :=
    funext_iff.symm.trans (bundlePieces thick hq).injective.eq_iff
  have hcd : (∀ i, c i = d i) ↔ c = d := funext_iff.symm
  trans if a = b ∧ c = d then 1 else 0
  · congr 1
    exact propext (forall_and.trans (hab.and hcd))
  · by_cases he : a = b <;> simp [he]

/-- For `3h ≤ q` the AB mass pays for the original thick bundle. Balanced rounding adds
at most `3q/4` to the normalized energy, and each assigned CD wire keeps its old energy. -/
theorem pair_energy (thick : Fin h → ℕ) (thin : Fin q → ℕ)
    (hr : 3 * h ≤ q) :
    (∑ i, demandEnergy (pairWidth thick thin i)) ≤
      (∑ j, (thick j : ℝ) ^ 2) + (∑ i, (thin i : ℝ) ^ 2) + 3 * (q : ℝ) / 4 := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [univ_eq_empty, sum_empty]
    positivity
  let b := ∑ j, thick j
  have split := sum_sq_balancedBlockSize (K := ℝ) b hq
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => (thick j : ℝ))
  rw [card_univ, Fintype.card_fin, ← Nat.cast_sum] at cs
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrel : 3 * (h : ℝ) ≤ q := by exact_mod_cast hr
  have hcost : 3 * ((b : ℝ) ^ 2 / q) ≤ ∑ j, (thick j : ℝ) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hqr]
    dsimp only [b]
    linarith only [cs, mul_le_mul_of_nonneg_left hrel
      (show 0 ≤ ∑ j, (thick j : ℝ) ^ 2 by positivity)]
  simp only [demandEnergy, pairWidth, sum_add_distrib, ← mul_sum]
  change 3 * (∑ i : Fin q, (balancedBlockSize b q i : ℝ) ^ 2) + _ ≤ _
  linarith only [split, hcost]

end Cslib.Circuits.Frontier.ShrinkPacking
