/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ColumnSector
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ParityCorrection
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
import CslibFrontier.Probability.SupplierNearStar
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Vandermonde
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Weighted
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Vandermonde minor-table price at a centered star

The matrix exterior estimate [OpenAI2026HamiltonianPermanent, Theorem 8.1] supplies the lower
price of a minor table in the no-ports dictionary bound. The parity correction costs at most
one bit per site
[Anonymous2026MonotoneCNF, Lemma 15]. Transport of the binary alphabet from the tip gives the upper
price.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 8 and 11
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

section Centered
open Finset Matrix Cslib.PartyTensor Cslib.SubspaceExpr Cslib.SubspaceExpr.AdditiveSupplierValue
open Cslib.CAT0

variable {K X : Type} [Field K] [Infinite K] [MetricSpace X] [CompleteCAT0Space X] [DecidableEq X]

/-- The Vandermonde exterior estimate at centered unit sites, in the matrix coordinates
and midpoint bias order used by the packing theorem. -/
private theorem exists_vandermonde_matrix_near_star (S : SpectralSpace K X) (C : SiteCone X)
    (hhom : S.HasHomogeneousPrice C) (hconv : S.HasConvexPrice C) {d q : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hev : Even (d * q))
    (u : Fin d → X) (hbar : IsBarycenter (fun _ => 1) u C.tip)
    (hunit : ∀ i, dist (u i) C.tip = 1) {M : ℝ} (hM : 100 * Real.log (d * (q : ℝ)) ≤ M) :
    ∃ ξ : Fin (d * q) → K, Function.Injective ξ ∧
      ((∑ l : Fin (d * q), Real.softplus (midpointGrid q M (finProdFinEquiv.symm l).2) -
        200 * M * (1 + (d : ℝ) / q) * Real.log (d * (q : ℝ)) : ℝ) : EReal) ≤
          exteriorValue S.toPricedSpace (rectVandermonde ξ 1 (d * q / 2)).transpose
            (u ∘ siteOf) (fun l => midpointGrid q M (finProdFinEquiv.symm l).2) := by
  have hdq := Nat.mul_pos hd hq
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d * q) := ⟨hdq.ne'⟩
  obtain ⟨m, hm⟩ := hev
  have hdim : d * q = 2 * (d * q / 2) := by omega
  let θ := fun l : Fin (d * q) => midpointGrid q M (finProdFinEquiv.symm l).2
  obtain ⟨ξ, hξ, _, hbound⟩ := S.exists_vandermonde_near_star C hhom hconv
    finProdFinEquiv.symm hdim (by omega) u hbar hunit θ (by simpa using hM) (fun _ => rfl)
  refine ⟨ξ, hξ, ?_⟩
  rw [exteriorValue_eq_supplierValue S _
    (iSup_colSub_transpose_rectVandermonde ξ hξ (by omega))]
  apply EReal.coe_le_coe
  change ∑ l, Real.softplus (θ l) - _ ≤ S.supplierValue _ _
  have heq : (↑(d * q) : ℝ) / (q : ℝ) ^ 2 = (d : ℝ) / q := by
    push_cast
    field_simp
  rw [heq, Nat.cast_mul] at hbound
  exact sub_le_comm.mp hbound

end Centered

open Finset Matrix Cslib.PartyTensor

variable {K X : Type} [Field K] [PseudoMetricSpace X] [DecidableEq X] {k n d q : ℕ}

/-- Supplying every binary leg from a common point at distance one costs the sum of the
softplus functions of the biases. -/
private theorem minorWeightedPrice_le_transportBudget [Nonempty (Fin n)] (S : SpectralSpace K X)
    (C : Matrix (Fin k) (Fin n) K) (y : Fin n → X) (o : X) (hy : ∀ i, dist (y i) o = 1)
    (θ : Fin n → ℝ) :
    S.toPricedSpace.weightedPrice y (minorTensor C) (binaryWeights θ) ≤
      (transportBudget θ : EReal) := by
  let V := fun _ : Fin n => (univ : Finset Bool)
  have hV (i : Fin n) : (V i).Nonempty := univ_nonempty
  have hzero : S.toPricedSpace.price (fun _ : Fin n => o) (minorTensor C) ≤ 0 := by
    simp [PricedSpace.price, SpectralSpace.toPricedSpace, Finset.image_const, S.delta_singleton]
  have hb := S.toPricedSpace.weightedPrice_le y (fun _ => o) (minorTensor C) (binaryWeights θ)
    V hV (fun _ _ _ => mem_univ _) hzero
  have hc (i : Fin n) : PricedSpace.legBound (dist (y i) o) (V i) (hV i) (binaryWeights θ i) =
      Real.softplus (θ i) := by
    rw [hy, PricedSpace.legBound, ite_eq_left one_pos]
    change 1 * Real.log (∑ b : Bool, Real.exp (binaryWeights θ i b / 1)) = _
    rw [Fintype.sum_bool]
    simp [binaryWeights, Real.softplus, add_comm]
  refine hb.trans_eq (congrArg (fun a : ℝ => (a : EReal)) ?_)
  rw [zero_add, transportBudget]
  exact sum_congr rfl fun i _ => hc i

open Cslib.SubspaceExpr Cslib.CAT0

/-- The minor price lies within an explicit error of the transport budget.
The selected minor table has a finite weighted price in the full transport budget interval. -/
theorem exists_vandermonde_minorPrice [Infinite K] {Y : Type} [MetricSpace Y]
    [CompleteCAT0Space Y] [DecidableEq Y] (S : SpectralSpace K Y) (C : SiteCone Y)
    (hhom : S.HasHomogeneousPrice C) (hconv : S.HasConvexPrice C) (hd : 0 < d) (hq : 0 < q)
    (hev : Even (d * q)) (u : Fin d → Y) (hbar : IsBarycenter (fun _ => 1) u C.tip)
    (hunit : ∀ i, dist (u i) C.tip = 1) :
    ∃ ξ : Fin (d * q) → K, Function.Injective ξ ∧ ∃ H : ℝ,
      S.toPricedSpace.weightedPrice (u ∘ siteOf)
        (minorTensor (rectVandermonde ξ 1 (d * q / 2)).transpose) (binaryWeights (slotBias d q)) =
          (H : EReal) ∧
      transportBudget (slotBias d q) - 20000 * (d + (1 + (d : ℝ) / q) * Real.log (d * q) ^ 2) ≤ H ∧
      H ≤ transportBudget (slotBias d q) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
  let θ := slotBias d q
  let L := Real.log (d * (q : ℝ))
  obtain ⟨ξ, hξ, hlow⟩ := exists_vandermonde_matrix_near_star S C hhom hconv hd hq hev
    u hbar hunit (M := 100 * L) le_rfl
  let A := (rectVandermonde ξ 1 (d * q / 2)).transpose
  let W := S.toPricedSpace.weightedPrice (u ∘ siteOf) (minorTensor A) (binaryWeights θ)
  change ((transportBudget θ - 200 * (100 * L) * (1 + (d : ℝ) / q) * L : ℝ) : EReal) ≤
    exteriorValue S.toPricedSpace A (u ∘ siteOf) θ at hlow
  have hpar := exteriorValue_le_weightedPrice_add S.toPricedSpace A u C.tip
    (fun i => (hunit i).le) θ
  have hup := minorWeightedPrice_le_transportBudget S A (u ∘ siteOf) C.tip
    (fun i => hunit _) θ
  change W ≤ _ at hup
  have hfin : W ≠ ⊤ := (hup.trans_lt (EReal.coe_lt_top _)).ne
  have h : ((transportBudget θ - 200 * (100 * L) * (1 + (d : ℝ) / q) * L : ℝ) : EReal) ≤
      W + ((d * Real.log 2 : ℝ) : EReal) := hlow.trans hpar
  have hbot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.bot_add] at h
    exact EReal.coe_ne_bot _ (le_bot_iff.mp h)
  have hreal := EReal.coe_toReal hfin hbot
  refine ⟨ξ, hξ, W.toReal, hreal.symm, ?_, EReal.coe_le_coe_iff.mp (hreal.le.trans hup)⟩
  rw [← hreal, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hbit : (d : ℝ) * Real.log 2 ≤ d := by
    apply mul_le_of_le_one_right (Nat.cast_nonneg _)
    linarith [Real.log_two_lt_d9]
  change transportBudget θ - 20000 * (d + (1 + (d : ℝ) / q) * L ^ 2) ≤ _
  nlinarith only [h, hbit, Nat.cast_nonneg (α := ℝ) d]

end Cslib.Circuits
