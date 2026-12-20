/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.GridLaw
import CslibFrontier.Foundations.Geometry.CAT0.GridLawExchange
import CslibFrontier.Foundations.Analysis.PositiveLinearMap.RootMeanSquare
import CslibFrontier.Foundations.Data.Finset.ExpectResample

/-!
# Displacement under averaging of random grids

## Main results

* `GridLaw.sqrt_V_le_avgStep` bounds the loss in root mean square distance of an
  untouched block by the root mean square distance on the averaging block.

## References

* [OpenAI2026HamiltonianPermanent], proof of Lemma 6.3.
-/

public section

open Finset
open Cslib.ForMathlib.PositiveLinearMap (sqrt_map_dist_sq_le)
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
variable {M : HadamardClass}

/-- Sample a placement, a uniform word, and the word after resampling an `l`-block. -/
private noncomputable def pairE (L : GridLaw M ι A) (l : ℕ) :
    (L.Ω × (ι → A) × (ι → A) → ℝ) →ₚ[ℝ] ℝ where
  toFun F := L.E fun ω => 𝔼 S ∈ (L.act ω).powersetCard l, 𝔼 x, 𝔼 y, F (ω, x, S.piecewise y x)
  map_add' F G := by
    simp only [E, Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [E, Pi.smul_apply, smul_eq_mul, ← Finset.mul_expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _
  monotone' := by
    intro F G h
    exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
        Finset.expect_le_expect fun _ _ => h _) (L.p_nonneg ω)

/-- **The lower bound after averaging** [OpenAI2026HamiltonianPermanent, proof of Lemma 6.3]:
`√V_l(L) ≤ √V_l(avg L) + √V_j(L)`. -/
theorem sqrt_V_le_avgStep (L : GridLaw M ι A) (j l : ℕ)
    (hjl : ∀ ω, j + l ≤ (L.act ω).card) :
    √(L.V l) ≤ √((L.avgStep j (fun ω => (Nat.le_add_right j l).trans (hjl ω))).V l) + √(L.V j) := by
  let U := L.avgStep j (fun ω => (Nat.le_add_right j l).trans (hjl ω))
  -- Compare the first slice with the averaged placement using the same block and words.
  let f : ∀ q : U.Ω, (ι → A) → U.Y q := fun ⟨ω, J, u, _⟩ x => L.g ω (J.val.piecewise u x)
  have h := sqrt_map_dist_sq_le (U.pairE l) (Y := fun q => U.Y q.1)
    (fun ⟨ω, x, _⟩ => f ω x) (fun ⟨ω, _, y⟩ => f ω y)
    (fun ⟨ω, x, _⟩ => U.g ω x) (fun ⟨ω, _, y⟩ => U.g ω y)
  have hfirst : U.E (fun ω => 𝔼 S ∈ (U.act ω).powersetCard l, pv (f ω) S) = L.V l := by
    rw [E_avgStep]
    refine congrArg L.E (funext fun ω => ?_)
    rw [← Finset.expect_powersetCard_sdiff (L.act ω) (hjl ω) (fun S => pv (L.g ω) S)]
    rw [Finset.expect_eq_sum_div_card ((L.act ω).powersetCard j), ← Finset.sum_coe_sort,
      ← Fintype.card_coe, ← Fintype.expect_eq_sum_div_card]
    refine Finset.expect_congr rfl fun ⟨J, _⟩ _ => ?_
    change 𝔼 u, 𝔼 _v : ι → A, 𝔼 S ∈ (L.act ω \ J).powersetCard l,
      pv (fun x => L.g ω (J.piecewise u x)) S = _
    simp only [Finset.expect_const Finset.univ_nonempty]
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun S hS => expect_pv_slice _ <|
      Finset.disjoint_of_subset_right (Finset.mem_powersetCard.1 hS).1 Finset.disjoint_sdiff
  -- Both endpoints have the same marginal, and each moves by half the slice distance.
  let D (ω : U.Ω) (x : ι → A) := dist (f ω x) (U.g ω x) ^ 2
  have hsame : U.pairE l (fun ⟨ω, _, y⟩ => D ω y) = U.pairE l (fun ⟨ω, x, _⟩ => D ω x) := by
    refine congrArg U.E (funext fun ω => Finset.expect_congr rfl fun S _ => ?_)
    change 𝔼 x, 𝔼 y, D ω (S.piecewise y x) = 𝔼 x, 𝔼 _y : ι → A, D ω x
    rw [Finset.expect_comm, Fintype.expect_expect_piecewise]
    simp only [Finset.expect_const Finset.univ_nonempty]
  have hdisp : U.pairE l (fun ⟨ω, x, _⟩ => D ω x) = L.V j / 2 ^ 2 := by
    change U.E (fun ω => 𝔼 _S ∈ (U.act ω).powersetCard l, 𝔼 x, 𝔼 _y : ι → A, D ω x) = _
    rw [E_avgStep]
    unfold V E
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_div_assoc, Finset.expect_div]
    rw [Finset.expect_eq_sum_div_card ((L.act ω).powersetCard j), ← Finset.sum_coe_sort,
      ← Fintype.card_coe, ← Fintype.expect_eq_sum_div_card]
    congr 1
    refine Finset.expect_congr rfl fun ⟨J, hJ⟩ _ => ?_
    have hne : ((L.act ω \ J).powersetCard l).Nonempty := Finset.powersetCard_nonempty.2 (by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 hJ).1,
        (Finset.mem_powersetCard.1 hJ).2]
      have := hjl ω
      omega)
    change 𝔼 u, 𝔼 v, 𝔼 _S ∈ (L.act ω \ J).powersetCard l, 𝔼 x, 𝔼 _y : ι → A,
      dist (L.g ω (J.piecewise u x))
        (mid (L.g ω (J.piecewise u x)) (L.g ω (J.piecewise v x))) ^ 2 = _
    simp only [Finset.expect_const hne, Finset.expect_const Finset.univ_nonempty,
      dist_mid_left, div_pow, ← Finset.expect_div, pv_eq_expect_slices]
  change √(U.E fun ω => 𝔼 S ∈ (U.act ω).powersetCard l, pv (f ω) S) ≤ √(U.V l) +
    (√(U.pairE l fun ⟨ω, x, _⟩ => D ω x) + √(U.pairE l fun ⟨ω, _, y⟩ => D ω y)) at h
  rw [hfirst, hsame, hdisp, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num),
    add_halves] at h
  exact h

end Cslib.CAT0.GridLaw
