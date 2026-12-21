/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Multilinear Extension, Matroid Independence Polytope, and Deterministic Pipage Rounding

This module develops the multilinear extension `F(x)` of a set function `f : Finset ι → β`,
the matroid independence polytope `P(M)`, and deterministic pipage rounding
([CalinescuChekuriPalVondrak2011], Section 3.2).

`multilinearExt` is defined directly on set functions `Finset ι → β` as a computable finite sum
over `Finset ι` (enabling direct ordered-field evaluation in `continuousGreedy`), distinct from
the noncomputable `MvPolynomial`-valued `Cslib.BitString.multilinearExtension` on Boolean cube
functions `(ι → Bool) → R` in `CslibFrontier/Foundations/BooleanAnalysis/MultilinearExtension.lean`.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.subsetWeight`: product-distribution weight
  `(∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i))`.
* `Cslib.Algorithms.Lean.Submodular.multilinearExt`: the multilinear extension
  `F(x) = ∑ S, f S * subsetWeight x S`.
* `Cslib.Algorithms.Lean.Submodular.multilinearPartial`: first partial derivative
  `∂_i F(x) = F(x_{i ← 1}) - F(x_{i ← 0})`.
* `Cslib.Algorithms.Lean.Submodular.multilinearSecondPartial`: mixed second partial derivative
  `∂_i ∂_j F(x) = ∂_i F(x_{j ← 1}) - ∂_i F(x_{j ← 0})`.
* `Cslib.Algorithms.Lean.Submodular.matroidRk`: natural-valued finite-set rank
  `(M.eRk (S : Set ι)).toNat`.
* `Cslib.Algorithms.Lean.Submodular.matroidPolytope`: the matroid independence polytope
  `{x | (∀ i, 0 ≤ x i) ∧ ∀ S, ∑ i ∈ S, x i ≤ matroidRk M S}`.
* `Cslib.Algorithms.Lean.Submodular.pipageRound`: deterministic pipage rounding mapping a point
  `x ∈ matroidPolytope M` to an independent set `I : Finset ι`.

## Main results

* `multilinearExt_indicator`: `multilinearExt f (Set.indicator (S : Set ι) 1) = f S`.
* `multilinearExt_update`, `multilinearPartial_eq_sum`: multilinearity and marginal-gain
  expectation formula for `∂_i F(x)` (`0 ≤ ∂_i F(x)` for monotone `f` on `[0, 1]^ι`).
* `multilinearSecondPartial_nonpos`: `∂_i ∂_j F(x) ≤ 0` (`i ≠ j`) for submodular `f` on
  `[0, 1]^ι`.
* `sub_multilinearExt_le_sum_partial`: `f O - F(x) ≤ ∑ i ∈ O, ∂_i F(x)` for monotone submodular
  `f` on `[0, 1]^ι`.
* `multilinearExt_swap_le_max`: convexity along swap directions `e_i - e_j` (`i ≠ j`) for
  submodular `f`, yielding `F(x) ≤ max (F(x + a (e_i - e_j))) (F(x + b (e_i - e_j)))` for
  `a ≤ 0 ≤ b`.
* `multilinearExt_addOn_sub_ge`: discrete directional lower bound along `δ • 1_I` for monotone
  submodular `f`, driving the discretized continuous greedy analysis.
* `indicator_mem_matroidPolytope`, `convex_matroidPolytope`, `isCompact_matroidPolytope`:
  geometry of `matroidPolytope M`.
* `pipageRound_indep`, `multilinearExt_le_pipageRound`: for every submodular `f` (not necessarily
  monotone), finite matroid `M`, and `x ∈ matroidPolytope M`, `pipageRound f M x` is independent
  in `M` and satisfies `multilinearExt f x ≤ f (pipageRound f M x)`.

## References

* [CalinescuChekuriPalVondrak2011] Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák,
  *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, 2011 (Section 3.2
  pipage rounding and multilinear extension properties; exact theorem numbers not verified against
  primary PDF).
-/

public section

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Multilinear extension -/

section Multilinear

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Product-distribution weight `(∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i))` of subset `S` at `x`. -/
@[expose] def subsetWeight [CommRing β] (x : ι → β) (S : Finset ι) : β :=
  (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i))

/-- The **multilinear extension** `F(x) = ∑ S, f S * (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, (1 - x i))`
of a set function `f : Finset ι → β` ([CalinescuChekuriPalVondrak2011]). -/
@[expose] def multilinearExt [CommRing β] (f : Finset ι → β) (x : ι → β) : β :=
  ∑ S : Finset ι, f S * subsetWeight x S

/-- First partial derivative `∂_i F(x) = F(x_{i ← 1}) - F(x_{i ← 0})` of `multilinearExt f`. -/
@[expose] def multilinearPartial [CommRing β] (f : Finset ι → β) (x : ι → β) (i : ι) : β :=
  multilinearExt f (Function.update x i 1) - multilinearExt f (Function.update x i 0)

/-- Mixed second partial derivative `∂_i ∂_j F(x)` of `multilinearExt f`. -/
@[expose] def multilinearSecondPartial [CommRing β]
    (f : Finset ι → β) (x : ι → β) (i j : ι) : β :=
  multilinearPartial f (Function.update x j 1) i - multilinearPartial f (Function.update x j 0) i

/-- Adding `δ` to every coordinate in `I`. -/
@[expose] def addOn [Add β] (x : ι → β) (I : Finset ι) (δ : β) : ι → β :=
  fun i => if i ∈ I then x i + δ else x i

section RingProperties

variable [CommRing β]

/-- The subset weights sum to `1` for every vector `x`. -/
theorem sum_subsetWeight (x : ι → β) : ∑ S : Finset ι, subsetWeight x S = 1 := by
  simpa [subsetWeight, Finset.compl_eq_univ_sdiff] using
    (Finset.prod_add x (fun i => 1 - x i) Finset.univ).symm

/-- On the indicator vector of `S`, `subsetWeight` puts weight `1` on `S` and `0` elsewhere. -/
theorem subsetWeight_indicator (S T : Finset ι) :
    subsetWeight (Set.indicator (S : Set ι) (1 : ι → β)) T = if T = S then 1 else 0 := by
  split_ifs with hTS
  · subst hTS
    rw [subsetWeight, Finset.prod_eq_one fun i hi => by simp [hi],
      Finset.prod_eq_one fun i hi => by simp [Finset.mem_compl.mp hi], one_mul]
  · unfold subsetWeight
    by_cases hsub : T ⊆ S
    · obtain ⟨i, hiS, hiT⟩ := Finset.exists_of_ssubset (hsub.ssubset_of_ne hTS)
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_compl.mpr hiT) (by simp [hiS]))
    · obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hsub
      exact mul_eq_zero_of_left (Finset.prod_eq_zero hiT (by simp [hiS])) _

/-- The multilinear extension agrees with `f` on every indicator vector `1_S`. -/
@[simp] theorem multilinearExt_indicator (f : Finset ι → β) (S : Finset ι) :
    multilinearExt f (Set.indicator (S : Set ι) (1 : ι → β)) = f S := by
  simp [multilinearExt, subsetWeight_indicator]

/-- `multilinearExt f 0 = f ∅`. -/
@[simp] theorem multilinearExt_zero (f : Finset ι → β) :
    multilinearExt f 0 = f ∅ := by
  simpa [Set.indicator_empty, Pi.zero_def] using multilinearExt_indicator f (∅ : Finset ι)

/-- `multilinearExt` of a constant set function is that constant. -/
@[simp] theorem multilinearExt_const (c : β) (x : ι → β) :
    multilinearExt (fun _ : Finset ι => c) x = c := by
  simp [multilinearExt, ← Finset.mul_sum, sum_subsetWeight]

private theorem subsetWeight_factor (x : ι → β) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    subsetWeight x (insert i S) = x i * ((∏ k ∈ S, x k) * ∏ k ∈ Sᶜ.erase i, (1 - x k)) ∧
    subsetWeight x S = (1 - x i) * ((∏ k ∈ S, x k) * ∏ k ∈ Sᶜ.erase i, (1 - x k)) := by
  have hc : (insert i S)ᶜ = Sᶜ.erase i := Finset.ext fun _ => by simp
  refine ⟨by rw [subsetWeight, Finset.prod_insert hi, hc, mul_assoc], ?_⟩
  rw [subsetWeight, ← Finset.mul_prod_erase Sᶜ _ (Finset.mem_compl.mpr hi)]
  ring

private theorem subsetWeight_cofactor_update (x : ι → β) {i : ι} (t : β) {S : Finset ι}
    (hi : i ∉ S) :
    (∏ k ∈ S, Function.update x i t k) * ∏ k ∈ Sᶜ.erase i, (1 - Function.update x i t k) =
      (∏ k ∈ S, x k) * ∏ k ∈ Sᶜ.erase i, (1 - x k) := by
  congr 1
  · exact Finset.prod_congr rfl fun k hk => Function.update_of_ne (fun h : k = i => hi (h ▸ hk)) t x
  · exact Finset.prod_congr rfl fun k hk =>
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Pointwise affinity of `subsetWeight` in a single coordinate `i`. -/
theorem subsetWeight_update (x : ι → β) (i : ι) (t : β) (S : Finset ι) :
    subsetWeight (Function.update x i t) S =
      t * subsetWeight (Function.update x i 1) S +
        (1 - t) * subsetWeight (Function.update x i 0) S := by
  by_cases hi : i ∈ S
  · have h := fun s => (subsetWeight_factor (Function.update x i s) (Finset.notMem_erase i S)).1
    simp only [Finset.insert_erase hi, Function.update_self,
      subsetWeight_cofactor_update x _ (Finset.notMem_erase i S)] at h
    rw [h t, h 1, h 0]
    ring
  · have h := fun s => (subsetWeight_factor (Function.update x i s) hi).2
    simp only [Function.update_self, subsetWeight_cofactor_update x _ hi] at h
    rw [h t, h 1, h 0]
    ring

/-- **Multilinearity in a single coordinate**:
`F(x_{i ← t}) = t F(x_{i ← 1}) + (1 - t) F(x_{i ← 0})`. -/
theorem multilinearExt_update (f : Finset ι → β) (x : ι → β) (i : ι) (t : β) :
    multilinearExt f (Function.update x i t) =
      t * multilinearExt f (Function.update x i 1) +
        (1 - t) * multilinearExt f (Function.update x i 0) := by
  rw [multilinearExt,
    Finset.sum_congr rfl fun S _ => congrArg (f S * ·) (subsetWeight_update x i t S)]
  sum_ring [multilinearExt]

/-- Exact first-order update formula:
`F(x_{i ← t}) = F(x) + (t - x i) * multilinearPartial f x i`. -/
theorem multilinearExt_update_eq_add (f : Finset ι → β) (x : ι → β) (i : ι) (t : β) :
    multilinearExt f (Function.update x i t) =
      multilinearExt f x + (t - x i) * multilinearPartial f x i := by
  have hx := multilinearExt_update f x i (x i)
  rw [Function.update_eq_self] at hx
  rw [multilinearExt_update, hx, multilinearPartial]
  ring

private theorem multilinearExt_eq_sum_notMem (f : Finset ι → β) (x : ι → β) (i : ι) :
    multilinearExt f x =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∉ S),
        (x i * f (insert i S) + (1 - x i) * f S) *
          ((∏ k ∈ S, x k) * ∏ k ∈ Sᶜ.erase i, (1 - x k)) := by
  rw [multilinearExt,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => i ∈ S)]
  have himg : Finset.univ.filter (fun S : Finset ι => i ∈ S) =
      (Finset.univ.filter (fun S : Finset ι => i ∉ S)).image (insert i) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨T.erase i, Finset.notMem_erase i T, Finset.insert_erase h⟩,
      fun ⟨S, _, hST⟩ => hST ▸ Finset.mem_insert_self i S⟩
  rw [himg, Finset.sum_image fun S₁ h₁ S₂ h₂ h => by
    have := congrArg (·.erase i) h
    simpa [Finset.erase_insert (Finset.mem_filter.mp h₁).2,
      Finset.erase_insert (Finset.mem_filter.mp h₂).2] using this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨h1, h2⟩ := subsetWeight_factor x (Finset.mem_filter.mp hS).2
  rw [h1, h2]
  ring

/-- Setting coordinate `i` to `1` equals the multilinear extension of `S ↦ f (insert i S)`. -/
theorem multilinearExt_update_one (f : Finset ι → β) (x : ι → β) (i : ι) :
    multilinearExt f (Function.update x i 1) =
      multilinearExt (fun S => f (insert i S)) x := by
  rw [multilinearExt_eq_sum_notMem f _ i, multilinearExt_eq_sum_notMem _ _ i]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Function.update_self, subsetWeight_cofactor_update x 1 (Finset.mem_filter.mp hS).2,
    Finset.insert_idem]
  ring

/-- Setting coordinate `i` to `0` equals the multilinear extension of `S ↦ f (S.erase i)`. -/
theorem multilinearExt_update_zero (f : Finset ι → β) (x : ι → β) (i : ι) :
    multilinearExt f (Function.update x i 0) =
      multilinearExt (fun S => f (S.erase i)) x := by
  rw [multilinearExt_eq_sum_notMem f _ i, multilinearExt_eq_sum_notMem _ _ i]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := (Finset.mem_filter.mp hS).2
  rw [Function.update_self, subsetWeight_cofactor_update x 0 hi,
    Finset.erase_insert hi, Finset.erase_eq_of_notMem hi]
  ring

/-- Marginal-gain expectation formula:
`multilinearPartial f x i = ∑ S, (f (insert i S) - f (S.erase i)) * subsetWeight x S`. -/
theorem multilinearPartial_eq_sum (f : Finset ι → β) (x : ι → β) (i : ι) :
    multilinearPartial f x i =
      ∑ S : Finset ι, (f (insert i S) - f (S.erase i)) * subsetWeight x S := by
  rw [multilinearPartial, multilinearExt_update_one, multilinearExt_update_zero]
  sum_ring [multilinearExt]

/-- Mixed second partial derivative expectation formula for `i ≠ j`. -/
theorem multilinearSecondPartial_eq_sum (f : Finset ι → β) (x : ι → β) {i j : ι} (hij : i ≠ j) :
    multilinearSecondPartial f x i j =
      ∑ S : Finset ι,
        (marginalGain f (insert j ((S.erase j).erase i)) i -
          marginalGain f ((S.erase j).erase i) i) * subsetWeight x S := by
  simp only [multilinearSecondPartial, multilinearPartial, multilinearExt_update_one,
    multilinearExt_update_zero]
  simp only [multilinearExt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : insert i (insert j S) = insert i (insert j ((S.erase j).erase i)) := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
  have h2 : (insert j S).erase i = insert j ((S.erase j).erase i) := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]
  have h3 : insert i (S.erase j) = insert i ((S.erase j).erase i) := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
  rw [h1, h2, h3]
  simp only [marginalGain]
  ring

/-- Exact first-order update of `multilinearPartial f · i` along another coordinate `j ≠ i`. -/
theorem multilinearPartial_update_ne (f : Finset ι → β) (x : ι → β) {i j : ι}
    (hij : i ≠ j) (t : β) :
    multilinearPartial f (Function.update x j t) i =
      multilinearPartial f x i + (t - x j) * multilinearSecondPartial f x i j := by
  simp only [multilinearSecondPartial, multilinearPartial, Function.update_comm hij.symm,
    multilinearExt_update_eq_add _ _ j t, Function.update_of_ne hij.symm]
  ring

/-- Quadratic expansion of `F` along the swap direction `e_i - e_j` (`i ≠ j`):
`F(x + t (e_i - e_j)) = F(x) + t * (∂_i F(x) - ∂_j F(x)) - t^2 * ∂_i ∂_j F(x)`. -/
theorem multilinearExt_swap_eq (f : Finset ι → β) (x : ι → β) {i j : ι} (hij : i ≠ j) (t : β) :
    multilinearExt f (Function.update (Function.update x i (x i + t)) j (x j - t)) =
      multilinearExt f x + t * (multilinearPartial f x i - multilinearPartial f x j) -
        t ^ 2 * multilinearSecondPartial f x i j := by
  have hsymm : multilinearSecondPartial f x j i = multilinearSecondPartial f x i j := by
    simp only [multilinearSecondPartial, multilinearPartial, Function.update_comm hij]
    ring
  rw [multilinearExt_update_eq_add, Function.update_of_ne hij.symm, multilinearExt_update_eq_add,
    multilinearPartial_update_ne f x hij.symm, hsymm]
  ring

end RingProperties

section OrderedProperties

variable [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]

/-- Nonnegativity of `subsetWeight` on the unit cube `[0, 1]^ι`. -/
theorem subsetWeight_nonneg {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (S : Finset ι) : 0 ≤ subsetWeight x S :=
  mul_nonneg (Finset.prod_nonneg fun i _ => hx0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hx1 i))

/-- Monotone set functions have nonnegative multilinear partial derivatives on `[0, 1]^ι`. -/
theorem multilinearPartial_nonneg {f : Finset ι → β} (hmono : Monotone f)
    {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (i : ι) :
    0 ≤ multilinearPartial f x i := by
  rw [multilinearPartial_eq_sum]
  refine Finset.sum_nonneg fun S _ => mul_nonneg ?_ (subsetWeight_nonneg hx0 hx1 S)
  exact sub_nonneg.mpr (hmono ((Finset.erase_subset i S).trans (Finset.subset_insert i S)))

/-- Submodular set functions have nonpositive mixed second partial derivatives `∂_i ∂_j F(x) ≤ 0`
(`i ≠ j`) on `[0, 1]^ι` ([CalinescuChekuriPalVondrak2011]). -/
theorem multilinearSecondPartial_nonpos {f : Finset ι → β} (hf : IsSubmodular f)
    {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) {i j : ι} (hij : i ≠ j) :
    multilinearSecondPartial f x i j ≤ 0 := by
  rw [multilinearSecondPartial_eq_sum f x hij]
  refine Finset.sum_nonpos fun S _ => mul_nonpos_of_nonpos_of_nonneg ?_
    (subsetWeight_nonneg hx0 hx1 S)
  refine sub_nonpos.mpr (hf.marginalGain_le i (Finset.subset_insert j _) ?_)
  simp [hij]

/-- **Calinescu–Chekuri–Pál–Vondrák directional gradient bound**: for monotone submodular `f`,
`x ∈ [0, 1]^ι`, and any `O : Finset ι`, `f O - F(x) ≤ ∑ i ∈ O, multilinearPartial f x i`. -/
theorem sub_multilinearExt_le_sum_partial {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (O : Finset ι) :
    f O - multilinearExt f x ≤ ∑ i ∈ O, multilinearPartial f x i := by
  have h1 : f O - multilinearExt f x = ∑ S : Finset ι, (f O - f S) * subsetWeight x S := by
    conv_lhs => rw [← mul_one (f O), ← sum_subsetWeight x]
    sum_ring [multilinearExt]
  calc f O - multilinearExt f x
      ≤ ∑ S : Finset ι, (∑ i ∈ O, marginalGain f S i) * subsetWeight x S :=
        h1 ▸ Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
          (hf.sub_le_sum_marginalGain_full_of_monotone hmono S O) (subsetWeight_nonneg hx0 hx1 S)
    _ = ∑ i ∈ O, ∑ S : Finset ι, marginalGain f S i * subsetWeight x S := by
        simpa only [Finset.sum_mul] using Finset.sum_comm
    _ ≤ ∑ i ∈ O, multilinearPartial f x i := Finset.sum_le_sum fun i _ => by
        rw [multilinearPartial_eq_sum]
        exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
          (sub_le_sub_left (hmono (Finset.erase_subset i S)) _) (subsetWeight_nonneg hx0 hx1 S)

/-- Lower bound on `multilinearSecondPartial` for monotone submodular `f`:
`-(f {i} - f ∅) ≤ ∂_i ∂_j F(x)` on `[0, 1]^ι`. -/
theorem neg_sub_empty_le_multilinearSecondPartial {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {i j : ι} (hij : i ≠ j) :
    -(f {i} - f ∅) ≤ multilinearSecondPartial f x i j := by
  rw [multilinearSecondPartial_eq_sum f x hij, ← mul_one (-(f {i} - f ∅)), ← sum_subsetWeight x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (subsetWeight_nonneg hx0 hx1 S)
  have hnonneg := marginalGain_nonneg_of_monotone hmono (insert j ((S.erase j).erase i)) i
  have hle : marginalGain f ((S.erase j).erase i) i ≤ f {i} - f ∅ := by
    simpa [marginalGain] using
      hf.marginalGain_le_of_monotone hmono i (Finset.empty_subset ((S.erase j).erase i))
  linarith

omit [Fintype ι] [CommRing β] [LinearOrder β] [IsStrictOrderedRing β] in
@[local simp] private theorem addOn_empty [Add β] (x : ι → β) (δ : β) : addOn x ∅ δ = x :=
  funext fun _ => by simp [addOn]

omit [Fintype ι] [CommRing β] [LinearOrder β] [IsStrictOrderedRing β] in
private theorem addOn_insert [Add β] (x : ι → β) (a : ι) (I : Finset ι) (δ : β) :
    addOn x (insert a I) δ = Function.update (addOn x I δ) a (x a + δ) :=
  funext fun k => by by_cases h : k = a <;> simp [addOn, h]

omit [Fintype ι] [CommRing β] [LinearOrder β] [IsStrictOrderedRing β] in
private theorem addOn_of_notMem [Add β] (x : ι → β) {I : Finset ι} {a : ι} (ha : a ∉ I) (δ : β) :
    addOn x I δ a = x a := by
  simp [addOn, ha]

private theorem multilinearPartial_addOn_ge {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {δ : β} (hδ : 0 ≤ δ) {J : Finset ι} (hJ1 : ∀ j ∈ J, x j + δ ≤ 1) {a : ι} (ha : a ∉ J) :
    multilinearPartial f x a - (J.card : β) * δ * (f {a} - f ∅) ≤
      multilinearPartial f (addOn x J δ) a := by
  induction J using Finset.induction with
  | empty => simp
  | @insert j J' hj ih =>
    have haJ' : a ∉ J' := fun h => ha (Finset.mem_insert_of_mem h)
    have haj : a ≠ j := fun h => ha (h ▸ Finset.mem_insert_self j J')
    have hJ'1 : ∀ k ∈ J', x k + δ ≤ 1 := fun k hk => hJ1 k (Finset.mem_insert_of_mem hk)
    have hJ'0 : ∀ k, 0 ≤ addOn x J' δ k := fun k => by unfold addOn; split_ifs <;> linarith [hx0 k]
    have hJ'le1 : ∀ k, addOn x J' δ k ≤ 1 := fun k =>
      if hk : k ∈ J' then by simpa [addOn, hk] using hJ'1 k hk
      else by simpa [addOn, hk] using hx1 k
    have h2nd := neg_sub_empty_le_multilinearSecondPartial hf hmono hJ'0 hJ'le1 haj
    have hih := ih hJ'1 haJ'
    simp only [addOn_insert, multilinearPartial_update_ne _ _ haj, addOn_of_notMem _ hj,
      add_sub_cancel_left, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    have := mul_le_mul_of_nonneg_left h2nd hδ
    linarith

/-- **Discrete directional step lower bound**: for monotone submodular `f`, `x ∈ [0, 1]^ι`,
`0 ≤ δ`, `I : Finset ι` with `∀ i ∈ I, x i + δ ≤ 1`, and upper bound `B` on singleton gains
`f {i} - f ∅ ≤ B` (`i ∈ I`),
`δ * ∑ i ∈ I, ∂_i F(x) - δ^2 * (I.card.choose 2) * B ≤ F(addOn x I δ) - F(x)`. -/
theorem multilinearExt_addOn_sub_ge {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {δ B : β} (hδ : 0 ≤ δ) {I : Finset ι} (hI1 : ∀ i ∈ I, x i + δ ≤ 1)
    (hB : ∀ i ∈ I, f {i} - f ∅ ≤ B) :
    δ * (∑ i ∈ I, multilinearPartial f x i) - δ ^ 2 * ((I.card.choose 2 : ℕ) : β) * B ≤
      multilinearExt f (addOn x I δ) - multilinearExt f x := by
  induction I using Finset.induction with
  | empty => simp
  | @insert a I' ha ih =>
    have hI'1 : ∀ i ∈ I', x i + δ ≤ 1 := fun i hi => hI1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hI'1 fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hpart := multilinearPartial_addOn_ge hf hmono hx0 hx1 hδ hI'1 ha
    have hmul_part : δ * (multilinearPartial f x a - (I'.card : β) * δ * B) ≤
        δ * multilinearPartial f (addOn x I' δ) a := by
      refine mul_le_mul_of_nonneg_left ?_ hδ
      have := mul_le_mul_of_nonneg_left (hB a (Finset.mem_insert_self a I'))
        (mul_nonneg (Nat.cast_nonneg I'.card) hδ)
      linarith
    rw [addOn_insert, multilinearExt_update_eq_add, addOn_of_notMem _ ha, add_sub_cancel_left,
      Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.cast_add]
    linarith

/-- **Swap-direction convexity** ([CalinescuChekuriPalVondrak2011], Section 3.2):
for submodular `f`, `x ∈ [0, 1]^ι`, `i ≠ j`, and any `a ≤ 0 ≤ b`,
`F(x) ≤ max (F(x + a (e_i - e_j))) (F(x + b (e_i - e_j)))`. -/
theorem multilinearExt_swap_le_max {f : Finset ι → β} (hf : IsSubmodular f)
    {x : ι → β} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1) {i j : ι} (hij : i ≠ j)
    {a b : β} (ha : a ≤ 0) (hb : 0 ≤ b) :
    multilinearExt f x ≤
      max (multilinearExt f (Function.update (Function.update x i (x i + a)) j (x j - a)))
        (multilinearExt f (Function.update (Function.update x i (x i + b)) j (x j - b))) := by
  have h2nd := multilinearSecondPartial_nonpos hf hx0 hx1 hij
  rw [multilinearExt_swap_eq f x hij a, multilinearExt_swap_eq f x hij b]
  rcases le_total 0 (multilinearPartial f x i - multilinearPartial f x j) with hL | hL
  · exact le_max_of_le_right (by
      linarith [mul_nonneg hb hL, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h2nd])
  · exact le_max_of_le_left (by
      linarith [mul_nonneg_of_nonpos_of_nonpos ha hL,
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h2nd])

end OrderedProperties

end Multilinear

/-! ## Matroid independence polytope -/

section MatroidPolytope

variable {ι : Type*}

/-- Natural-valued rank `(M.eRk (S : Set ι)).toNat` of a finite set `S` in `M`. -/
noncomputable def matroidRk (M : Matroid ι) (S : Finset ι) : ℕ :=
  (M.eRk (S : Set ι)).toNat

theorem matroidRk_cast (M : Matroid ι) (S : Finset ι) :
    ((matroidRk M S : ℕ) : ℕ∞) = M.eRk (S : Set ι) :=
  ENat.natCast_toNat ((M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne)

@[simp] theorem matroidRk_empty (M : Matroid ι) : matroidRk M ∅ = 0 := by
  simp [matroidRk]

theorem matroidRk_le_card (M : Matroid ι) (S : Finset ι) : matroidRk M S ≤ S.card := by
  rw [← Nat.cast_le (α := ℕ∞), matroidRk_cast, ← Set.encard_coe_eq_coe_finsetCard]
  exact M.eRk_le_encard (S : Set ι)

theorem matroidRk_mono (M : Matroid ι) : Monotone (matroidRk M) := by
  intro A B hAB
  rw [← Nat.cast_le (α := ℕ∞), matroidRk_cast, matroidRk_cast]
  exact M.eRk_mono (Finset.coe_subset.mpr hAB)

theorem matroidRk_submod [DecidableEq ι] (M : Matroid ι) (A B : Finset ι) :
    matroidRk M (A ∪ B) + matroidRk M (A ∩ B) ≤ matroidRk M A + matroidRk M B := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_add,
    matroidRk_cast, matroidRk_cast, matroidRk_cast, matroidRk_cast,
    Finset.coe_union, Finset.coe_inter, add_comm]
  exact M.eRk_submod (A : Set ι) (B : Set ι)

theorem indep_iff_matroidRk_eq_card (M : Matroid ι) (I : Finset ι) :
    M.Indep (I : Set ι) ↔ matroidRk M I = I.card := by
  rw [M.indep_iff_eRk_eq_encard_of_finite I.finite_toSet, ← matroidRk_cast,
    Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]

theorem card_inter_le_matroidRk_of_indep [DecidableEq ι] {M : Matroid ι} {I : Finset ι}
    (hI : M.Indep (I : Set ι)) (S : Finset ι) : (S ∩ I).card ≤ matroidRk M S := by
  rw [← (indep_iff_matroidRk_eq_card M (S ∩ I)).mp
    (hI.subset (Finset.coe_subset.mpr Finset.inter_subset_right))]
  exact matroidRk_mono M Finset.inter_subset_left

/-- The **matroid independence polytope**
`P(M) = {x : ι → β | (∀ i, 0 ≤ x i) ∧ ∀ S : Finset ι, ∑ i ∈ S, x i ≤ matroidRk M S}`. -/
@[expose] def matroidPolytope {β : Type*} [CommRing β] [LinearOrder β] (M : Matroid ι) :
    Set (ι → β) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ S : Finset ι, ∑ i ∈ S, x i ≤ (matroidRk M S : β)}

section PolytopeProperties

variable {β : Type*} [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]

theorem zero_mem_matroidPolytope (M : Matroid ι) :
    (0 : ι → β) ∈ matroidPolytope M :=
  ⟨fun _ => le_rfl, fun S => by simp⟩

theorem mem_matroidPolytope_le_one {M : Matroid ι} {x : ι → β}
    (hx : x ∈ matroidPolytope M) (i : ι) : x i ≤ 1 :=
  (show x i ≤ (matroidRk M {i} : β) by simpa using hx.2 {i}).trans
    (by exact_mod_cast (matroidRk_le_card M {i}).trans_eq (Finset.card_singleton i))

/-- Every independent set `I` of `M` has its indicator vector in `matroidPolytope M`. -/
theorem indicator_mem_matroidPolytope {M : Matroid ι} {I : Finset ι} (hI : M.Indep (I : Set ι)) :
    Set.indicator (I : Set ι) (1 : ι → β) ∈ matroidPolytope M := by
  classical
  refine ⟨fun i => by by_cases hi : i ∈ I <;> simp [Set.indicator, hi], fun S => ?_⟩
  simpa [Set.indicator_apply] using
    (Nat.cast_le (α := β)).mpr (card_inter_le_matroidRk_of_indep hI S)

/-- The matroid independence polytope is convex over any linearly ordered commutative ring. -/
theorem convex_matroidPolytope (M : Matroid ι) :
    Convex β (matroidPolytope (β := β) M) := fun x hx y hy a b ha hb hab =>
  ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun S => by
    have hsum : ∑ i ∈ S, (a • x + b • y) i = a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 S) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 S) hb
    have h3 : (a + b) * (matroidRk M S : β) = (matroidRk M S : β) := by rw [hab, one_mul]
    linarith⟩

end PolytopeProperties

/-- Over `ℝ`, `matroidPolytope M` is closed. -/
theorem isClosed_matroidPolytope (M : Matroid ι) :
    IsClosed (matroidPolytope (β := ℝ) M) := by
  have h := (isClosed_iInter fun i =>
      (isClosed_Ici (a := (0 : ℝ))).preimage (continuous_apply i)).inter
    (isClosed_iInter fun S => (isClosed_Iic (a := (matroidRk M S : ℝ))).preimage
      (by fun_prop : Continuous fun x : ι → ℝ => ∑ i ∈ S, x i))
  convert h using 1
  ext
  simp [matroidPolytope]

/-- Over `ℝ`, `matroidPolytope M` is compact. -/
theorem isCompact_matroidPolytope (M : Matroid ι) :
    IsCompact (matroidPolytope (β := ℝ) M) :=
  (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_matroidPolytope M) fun _ hx i _ => ⟨hx.1 i, mem_matroidPolytope_le_one hx i⟩

end MatroidPolytope

/-! ## Deterministic pipage rounding -/

section PipageRounding

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]
  [Field β] [LinearOrder β] [IsStrictOrderedRing β]

private noncomputable def onesSet (x : ι → β) : Finset ι :=
  letI := Classical.decPred fun i : ι => x i = 1
  Finset.univ.filter fun i => x i = 1

private noncomputable def fracCoords (x : ι → β) : Finset ι :=
  letI := Classical.decPred fun i : ι => x i ≠ 0 ∧ x i ≠ 1
  Finset.univ.filter fun i => x i ≠ 0 ∧ x i ≠ 1

private noncomputable def tightSets (M : Matroid ι) (x : ι → β) : Finset (Finset ι) :=
  letI := Classical.decPred fun S : Finset ι => ∑ k ∈ S, x k = (matroidRk M S : β)
  Finset.univ.filter fun S => ∑ k ∈ S, x k = (matroidRk M S : β)

private noncomputable def pipageMeasure (M : Matroid ι) (x : ι → β) : ℕ :=
  (fracCoords x).card + (Fintype.card (Finset ι) - (tightSets M x).card)

omit [DecidableEq ι] [IsStrictOrderedRing β] in
@[local simp] private theorem mem_fracCoords {x : ι → β} {i : ι} :
    i ∈ fracCoords x ↔ x i ≠ 0 ∧ x i ≠ 1 := by
  classical
  simp [fracCoords]

omit [DecidableEq ι] [LinearOrder β] [IsStrictOrderedRing β] in
@[local simp] private theorem mem_tightSets {M : Matroid ι} {x : ι → β} {S : Finset ι} :
    S ∈ tightSets M x ↔ ∑ k ∈ S, x k = (matroidRk M S : β) := by
  classical
  simp [tightSets]

omit [DecidableEq ι] [LinearOrder β] [IsStrictOrderedRing β] in
@[local simp] private theorem mem_onesSet {x : ι → β} {i : ι} : i ∈ onesSet x ↔ x i = 1 := by
  classical
  simp [onesSet]

/-- Uncrossing of tight sets: if `A` and `B` are tight at `x ∈ matroidPolytope M`, then both
`A ∪ B` and `A ∩ B` are tight. -/
private theorem tight_union_and_inter {M : Matroid ι} {x : ι → β} (hx : x ∈ matroidPolytope M)
    {A B : Finset ι} (hA : A ∈ tightSets M x) (hB : B ∈ tightSets M x) :
    (A ∪ B) ∈ tightSets M x ∧ (A ∩ B) ∈ tightSets M x := by
  simp only [mem_tightSets] at hA hB ⊢
  have hsum : ∑ k ∈ A ∪ B, x k + ∑ k ∈ A ∩ B, x k = ∑ k ∈ A, x k + ∑ k ∈ B, x k :=
    Finset.sum_union_inter
  have hsub : (matroidRk M (A ∪ B) : β) + (matroidRk M (A ∩ B) : β) ≤
      (matroidRk M A : β) + (matroidRk M B : β) := by exact_mod_cast matroidRk_submod M A B
  constructor <;> linarith [hx.2 (A ∪ B), hx.2 (A ∩ B)]

omit [DecidableEq ι] in
/-- A tight set containing one fractional coordinate must contain a second distinct fractional
coordinate (since its coordinate sum equals an integer `matroidRk M T`). -/
private theorem exists_other_frac_of_tight {M : Matroid ι} {x : ι → β}
    (hx : x ∈ matroidPolytope M) {T : Finset ι} (hT : T ∈ tightSets M x)
    {i : ι} (hiT : i ∈ T) (hifrac : i ∈ fracCoords x) :
    ∃ j ∈ T, j ≠ i ∧ j ∈ fracCoords x := by
  by_contra hnone
  push Not at hnone
  classical
  set c := ((T.erase i).filter fun k => x k = 1).card
  have hsum_erase : ∑ k ∈ T.erase i, x k = (c : β) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hnf := hnone k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
    by_cases h1 : x k = 1 <;> simp_all
  have hsumT : x i + (c : β) = (matroidRk M T : β) := by
    rw [← hsum_erase, Finset.add_sum_erase T x hiT, ← mem_tightSets.mp hT]
  have hxi0 : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm (mem_fracCoords.mp hifrac).1)
  have hxi1 : x i < 1 :=
    (mem_matroidPolytope_le_one hx i).lt_of_ne (mem_fracCoords.mp hifrac).2
  have hn1 : c < matroidRk M T := Nat.cast_lt.mp (show (c : β) < (matroidRk M T : β) by linarith)
  have hn2 : matroidRk M T < c + 1 := Nat.cast_lt.mp
    (show (matroidRk M T : β) < ((c + 1 : ℕ) : β) by push_cast; linarith)
  omega

omit [DecidableEq ι] in
/-- Moving along any nonzero direction `d` supported on `fracCoords x` and orthogonal to every
tight set yields `t > 0` with `x + t • d ∈ matroidPolytope M` and smaller `pipageMeasure`. -/
private theorem exists_ray_step {M : Matroid ι} {x d : ι → β} (hx : x ∈ matroidPolytope M)
    (hd_ne : ∃ i, d i ≠ 0) (hd_frac : ∀ k, d k ≠ 0 → k ∈ fracCoords x)
    (hd_tight : ∀ S ∈ tightSets M x, ∑ k ∈ S, d k = 0) :
    ∃ t : β, 0 < t ∧ (fun k => x k + t * d k) ∈ matroidPolytope M ∧
      pipageMeasure M (fun k => x k + t * d k) < pipageMeasure M x := by
  classical
  let bounds : Finset β :=
    ((Finset.univ.filter fun k : ι => d k < 0).image fun k => x k / (-d k)) ∪
    ((Finset.univ.filter fun S : Finset ι => 0 < ∑ k ∈ S, d k).image
      fun S => ((matroidRk M S : β) - ∑ k ∈ S, x k) / ∑ k ∈ S, d k)
  have hne : bounds.Nonempty := by
    obtain ⟨i, hi⟩ := hd_ne
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact ⟨_, Finset.mem_union_left _ <| Finset.mem_image_of_mem _ (a := i) (by simp [hlt])⟩
    · exact ⟨_, Finset.mem_union_right _ <| Finset.mem_image_of_mem _ (a := {i}) (by simp [hgt])⟩
  set t := bounds.min' hne with ht_def
  have hsum : ∀ S : Finset ι, ∑ k ∈ S, (x k + t * d k) = (∑ k ∈ S, x k) + t * ∑ k ∈ S, d k :=
    fun S => by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have ht_pos : 0 < t := (Finset.lt_min'_iff bounds hne).mpr fun r hr => by
    rcases Finset.mem_union.mp hr with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h1
      have hdk : d k < 0 := (Finset.mem_filter.mp hk).2
      exact div_pos ((hx.1 k).lt_of_ne' (mem_fracCoords.mp (hd_frac k hdk.ne)).1) (neg_pos.mpr hdk)
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h2
      have hdS : 0 < ∑ k ∈ S, d k := (Finset.mem_filter.mp hS).2
      exact div_pos (sub_pos.mpr
        ((hx.2 S).lt_of_ne fun h => hdS.ne' (hd_tight S (mem_tightSets.mpr h)))) hdS
  have hx'_mem : (fun k => x k + t * d k) ∈ matroidPolytope M := ⟨fun k => by
    rcases lt_or_ge (d k) 0 with hdk | hdk
    · have := (le_div_iff₀ (neg_pos.mpr hdk)).mp (Finset.min'_le bounds _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [hdk]))))
      linarith
    · exact add_nonneg (hx.1 k) (mul_nonneg ht_pos.le hdk), fun S => by
    rw [hsum S]
    rcases lt_or_ge 0 (∑ k ∈ S, d k) with hdS | hdS
    · have := (le_div_iff₀ hdS).mp (Finset.min'_le bounds _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [hdS]))))
      linarith
    · linarith [hx.2 S, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdS]⟩
  have hfrac_sub : fracCoords (fun k => x k + t * d k) ⊆ fracCoords x := fun k hk =>
    if hdk : d k = 0 then by simpa [hdk] using hk else hd_frac k hdk
  have htight_sub : tightSets M x ⊆ tightSets M (fun k => x k + t * d k) := fun S hS => by
    simpa [hsum S, hd_tight S hS] using hS
  refine ⟨t, ht_pos, hx'_mem, ?_⟩
  rcases Finset.mem_union.mp (Finset.min'_mem bounds hne) with h1 | h2
  · obtain ⟨k, hk, htk⟩ := Finset.mem_image.mp h1
    have hdk : d k < 0 := (Finset.mem_filter.mp hk).2
    have hk_not : k ∉ fracCoords (fun k => x k + t * d k) := by
      rw [ht_def, ← htk]
      simp [div_neg, div_mul_cancel₀ _ hdk.ne]
    exact Nat.add_lt_add_of_lt_of_le
      (Finset.card_lt_card <|
        (Finset.ssubset_iff_of_subset hfrac_sub).mpr ⟨k, hd_frac k hdk.ne, hk_not⟩)
      (Nat.sub_le_sub_left (Finset.card_le_card htight_sub) _)
  · obtain ⟨S, hS, htS⟩ := Finset.mem_image.mp h2
    have hdS : 0 < ∑ k ∈ S, d k := (Finset.mem_filter.mp hS).2
    have hS_in : S ∈ tightSets M (fun k => x k + t * d k) := by
      rw [mem_tightSets, hsum S, ht_def, ← htS, div_mul_cancel₀ _ hdS.ne', add_sub_cancel]
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset htight_sub).mpr
      ⟨S, hS_in, fun h => hdS.ne' (hd_tight S h)⟩)
    exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hfrac_sub)
      (Nat.sub_lt_sub_left (hlt.trans_le (Finset.card_le_univ _)) hlt)

/-- One pipage-rounding step produces two polytope points of strictly smaller `pipageMeasure`
whose maximum dominates `multilinearExt f x` for every submodular `f`. -/
private theorem exists_pipageStep_pair {M : Matroid ι} {x : ι → β}
    (hx : x ∈ matroidPolytope M) (hfrac : (fracCoords x).Nonempty) :
    ∃ x₁ x₂ : ι → β, x₁ ∈ matroidPolytope M ∧ x₂ ∈ matroidPolytope M ∧
      pipageMeasure M x₁ < pipageMeasure M x ∧ pipageMeasure M x₂ < pipageMeasure M x ∧
      ∀ (f : Finset ι → β), IsSubmodular f →
        multilinearExt f x ≤ max (multilinearExt f x₁) (multilinearExt f x₂) := by
  classical
  have hpair : ∀ (d : ι → β), (∃ i, d i ≠ 0) → (∀ k, d k ≠ 0 → k ∈ fracCoords x) →
      (∀ S ∈ tightSets M x, ∑ k ∈ S, d k = 0) →
      ∃ a b : β, 0 < a ∧ 0 < b ∧
        (fun k => x k + (-a) * d k) ∈ matroidPolytope M ∧
        (fun k => x k + b * d k) ∈ matroidPolytope M ∧
        pipageMeasure M (fun k => x k + (-a) * d k) < pipageMeasure M x ∧
        pipageMeasure M (fun k => x k + b * d k) < pipageMeasure M x := fun d hne hf ht => by
    obtain ⟨b, hb, hbm, hbl⟩ := exists_ray_step hx hne hf ht
    obtain ⟨a, ha, ham, hal⟩ := exists_ray_step hx (d := -d)
      (let ⟨i, hi⟩ := hne; ⟨i, neg_ne_zero.mpr hi⟩) (fun k hk => hf k (neg_ne_zero.mp hk))
      (fun S hS => by simp [ht S hS])
    have hneg : (fun k => x k + a * (-d) k) = fun k => x k + (-a) * d k := funext fun _ => by simp
    exact ⟨a, b, ha, hb, hneg ▸ ham, hbm, hneg ▸ hal, hbl⟩
  set tightWithFrac := (tightSets M x).filter fun S => (S ∩ fracCoords x).Nonempty
  by_cases htwf : tightWithFrac.Nonempty
  · obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image tightWithFrac Finset.card htwf
    obtain ⟨hT_tight, i, hi_inter⟩ := Finset.mem_filter.mp hT_mem
    obtain ⟨hiT, hifrac⟩ := Finset.mem_inter.mp hi_inter
    obtain ⟨j, hjT, hji, hjfrac⟩ := exists_other_frac_of_tight hx hT_tight hiT hifrac
    have hij : i ≠ j := hji.symm
    have hdir {S a b} (hS : S ∈ tightSets M x) (haT : a ∈ T) (hbT : b ∈ T)
        (haf : a ∈ fracCoords x) (haS : a ∈ S) : b ∈ S := by
      by_contra hbS
      exact (Finset.card_lt_card <|
        (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
          ⟨b, hbT, by simp [hbS]⟩).not_ge <| hT_min (S ∩ T) <| Finset.mem_filter.mpr
            ⟨(tight_union_and_inter hx hS hT_tight).2, a, by simp [haS, haT, haf]⟩
    let d : ι → β := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
    obtain ⟨c, b, hc, hb, hxm, hxp, hxl, hxr⟩ := hpair d ⟨i, by simp [d, hij]⟩
      (fun k hk => if hki : k = i then hki ▸ hifrac else if hkj : k = j then hkj ▸ hjfrac
        else by simp [d, hki, hkj] at hk)
      (fun S hS => by
        have hiff : i ∈ S ↔ j ∈ S := ⟨hdir hS hiT hjT hifrac, hdir hS hjT hiT hjfrac⟩
        simp [d, Finset.sum_sub_distrib, hiff])
    have hupd : ∀ t : β, (fun k => x k + t * d k) =
        Function.update (Function.update x i (x i + t)) j (x j - t) := fun t => funext fun k => by
      by_cases hkj : k = j <;> by_cases hki : k = i <;>
        simp [d, hkj, hki, hij, hij.symm, sub_eq_add_neg]
    refine ⟨_, _, hxm, hxp, hxl, hxr, fun f hf => hupd (-c) ▸ hupd b ▸
      multilinearExt_swap_le_max hf hx.1 (mem_matroidPolytope_le_one hx) hij
        (neg_nonpos.mpr hc.le) hb.le⟩
  · obtain ⟨i, hifrac⟩ := hfrac
    have hnot_tight : ∀ S ∈ tightSets M x, i ∉ S := fun S hS hiS =>
      htwf ⟨S, Finset.mem_filter.mpr ⟨hS, i, Finset.mem_inter.mpr ⟨hiS, hifrac⟩⟩⟩
    let d : ι → β := fun k => if k = i then 1 else 0
    obtain ⟨a, b, ha, hb, hxm, hxp, hxl, hxr⟩ := hpair d ⟨i, by simp [d]⟩
      (fun k hk => if hki : k = i then hki ▸ hifrac else by simp [d, hki] at hk)
      (fun S hS => by simp [d, hnot_tight S hS])
    have hupd : ∀ t : β, (fun k => x k + t * d k) = Function.update x i (x i + t) := fun t =>
      funext fun k => by by_cases hki : k = i <;> simp [d, hki]
    refine ⟨_, _, hxm, hxp, hxl, hxr, fun f _ => ?_⟩
    rw [hupd (-a), hupd b, multilinearExt_update_eq_add, multilinearExt_update_eq_add]
    rcases le_total 0 (multilinearPartial f x i) with hgrad | hgrad
    · exact le_max_of_le_right (by linarith [mul_nonneg hb.le hgrad])
    · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hgrad])

private noncomputable def pipageRoundAux (f : Finset ι → β) (M : Matroid ι)
    (x : ι → β) (hx : x ∈ matroidPolytope M) : Finset ι :=
  if hfrac : (fracCoords x).Nonempty then
    let h := exists_pipageStep_pair hx hfrac
    let x₁ := Classical.choose h
    let x₂ := Classical.choose (Classical.choose_spec h)
    let hspec := Classical.choose_spec (Classical.choose_spec h)
    if multilinearExt f x₁ ≤ multilinearExt f x₂ then
      pipageRoundAux f M x₂ hspec.2.1
    else
      pipageRoundAux f M x₁ hspec.1
  else
    onesSet x
termination_by pipageMeasure M x
decreasing_by
  · exact hspec.2.2.2.1
  · exact hspec.2.2.1

/-- **Deterministic pipage rounding** ([CalinescuChekuriPalVondrak2011], Section 3.2): given
`x ∈ matroidPolytope M`, iteratively eliminates fractional coordinates and tightens matroid rank
constraints along affine and swap directions without decreasing `multilinearExt f`, returning an
independent set `I : Finset ι` (returns `∅` outside `matroidPolytope M`). -/
noncomputable def pipageRound (f : Finset ι → β) (M : Matroid ι) (x : ι → β) : Finset ι :=
  open scoped Classical in
  if hx : x ∈ matroidPolytope M then pipageRoundAux f M x hx else ∅

private theorem pipageRoundAux_indep (f : Finset ι → β) (M : Matroid ι)
    (x : ι → β) (hx : x ∈ matroidPolytope M) :
    M.Indep ((pipageRoundAux f M x hx : Finset ι) : Set ι) := by
  fun_induction pipageRoundAux f M x hx with
  | case1 _ _ _ _ _ _ _ _ ih => exact ih
  | case2 _ _ _ _ _ _ _ _ ih => exact ih
  | case3 x hx _ =>
    rw [indep_iff_matroidRk_eq_card]
    have hsumI : ∑ i ∈ onesSet x, x i = ((onesSet x).card : β) := by
      simpa using Finset.sum_congr rfl fun i hi => show x i = (1 : β) from mem_onesSet.mp hi
    exact Nat.le_antisymm (matroidRk_le_card M _) (Nat.cast_le.mp (hsumI ▸ hx.2 (onesSet x)))

private theorem multilinearExt_le_pipageRoundAux {f : Finset ι → β} (hf : IsSubmodular f)
    (M : Matroid ι) (x : ι → β) (hx : x ∈ matroidPolytope M) :
    multilinearExt f x ≤ f (pipageRoundAux f M x hx) := by
  fun_induction pipageRoundAux f M x hx with
  | case1 _ _ _ _ _ _ hspec hle ih => exact (max_eq_right hle ▸ hspec.2.2.2.2 f hf).trans ih
  | case2 _ _ _ _ _ _ hspec hlt ih =>
    exact (max_eq_left (le_of_not_ge hlt) ▸ hspec.2.2.2.2 f hf).trans ih
  | case3 x _ hfrac =>
    have hx_ind : x = Set.indicator ((onesSet x : Finset ι) : Set ι) (1 : ι → β) := by
      ext i
      have hnot : i ∉ fracCoords x := fun hi => hfrac ⟨i, hi⟩
      simp only [mem_fracCoords, not_and_or, not_not] at hnot
      by_cases h1 : x i = 1 <;> simp_all
    conv_lhs => rw [hx_ind]
    rw [multilinearExt_indicator]

/-- Pipage rounding of any point `x ∈ matroidPolytope M` returns an independent set of `M`. -/
theorem pipageRound_indep (f : Finset ι → β) {M : Matroid ι} {x : ι → β}
    (hx : x ∈ matroidPolytope M) :
    M.Indep ((pipageRound f M x : Finset ι) : Set ι) := by
  simp only [pipageRound, hx, ↓reduceDIte]
  exact pipageRoundAux_indep f M x hx

/-- **Deterministic Pipage Rounding Theorem** ([CalinescuChekuriPalVondrak2011], Section 3.2):
for every submodular `f : Finset ι → β` (not necessarily monotone), every finite matroid `M`, and
every `x ∈ matroidPolytope M`, `multilinearExt f x ≤ f (pipageRound f M x)`. -/
theorem multilinearExt_le_pipageRound {f : Finset ι → β} (hf : IsSubmodular f)
    {M : Matroid ι} {x : ι → β} (hx : x ∈ matroidPolytope M) :
    multilinearExt f x ≤ f (pipageRound f M x) := by
  simp only [pipageRound, hx, ↓reduceDIte]
  exact multilinearExt_le_pipageRoundAux hf M x hx

end PipageRounding

end Cslib.Algorithms.Lean.Submodular
