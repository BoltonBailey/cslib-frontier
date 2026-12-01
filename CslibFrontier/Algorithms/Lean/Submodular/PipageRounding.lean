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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  have h := Finset.prod_add (f := x) (g := fun i => 1 - x i) (s := (Finset.univ : Finset ι))
  have h1 : (∏ i ∈ (Finset.univ : Finset ι), (x i + (1 - x i))) = 1 := by simp
  rw [h1, Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [subsetWeight, Finset.compl_eq_univ_sdiff]

/-- On the indicator vector of `S`, `subsetWeight` puts weight `1` on `S` and `0` elsewhere. -/
theorem subsetWeight_indicator (S T : Finset ι) :
    subsetWeight (Set.indicator (S : Set ι) (1 : ι → β)) T = if T = S then 1 else 0 := by
  split_ifs with hTS
  · subst hTS
    unfold subsetWeight
    have h1 : ∏ i ∈ T, Set.indicator (T : Set ι) (1 : ι → β) i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [Set.indicator_of_mem, hi]
    have h2 : ∏ i ∈ Tᶜ, (1 - Set.indicator (T : Set ι) (1 : ι → β) i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hiT : i ∉ T := Finset.mem_compl.mp hi
        simp [Set.indicator_of_notMem, hiT]
    rw [h1, h2, one_mul]
  · unfold subsetWeight
    by_cases hsub : T ⊆ S
    · have hssub : T ⊂ S := hsub.ssubset_of_ne hTS
      obtain ⟨i, hiS, hiT⟩ := Finset.exists_of_ssubset hssub
      have h2 : ∏ k ∈ Tᶜ, (1 - Set.indicator (S : Set ι) (1 : ι → β) k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hiT) (by simp [Set.indicator_of_mem, hiS])
      rw [h2, mul_zero]
    · obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hsub
      have h1 : ∏ k ∈ T, Set.indicator (S : Set ι) (1 : ι → β) k = 0 :=
        Finset.prod_eq_zero hiT (by simp [Set.indicator_of_notMem, hiS])
      rw [h1, zero_mul]

/-- The multilinear extension agrees with `f` on every indicator vector `1_S`. -/
@[simp] theorem multilinearExt_indicator (f : Finset ι → β) (S : Finset ι) :
    multilinearExt f (Set.indicator (S : Set ι) (1 : ι → β)) = f S := by
  simp [multilinearExt, subsetWeight_indicator]

/-- `multilinearExt f 0 = f ∅`. -/
@[simp] theorem multilinearExt_zero (f : Finset ι → β) :
    multilinearExt f 0 = f ∅ := by
  have h0 : (0 : ι → β) = Set.indicator ((∅ : Finset ι) : Set ι) (1 : ι → β) := by
    ext i
    simp
  rw [h0, multilinearExt_indicator]

/-- `multilinearExt` of a constant set function is that constant. -/
@[simp] theorem multilinearExt_const (c : β) (x : ι → β) :
    multilinearExt (fun _ : Finset ι => c) x = c := by
  simp [multilinearExt, ← Finset.mul_sum, sum_subsetWeight]

private theorem subsetWeight_update_one_of_notMem (x : ι → β) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    subsetWeight (Function.update x i 1) S = 0 := by
  unfold subsetWeight
  have h2 : ∏ k ∈ Sᶜ, (1 - Function.update x i 1 k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp)
  rw [h2, mul_zero]

private theorem subsetWeight_update_zero_of_mem (x : ι → β) {i : ι} {S : Finset ι} (hi : i ∈ S) :
    subsetWeight (Function.update x i 0) S = 0 := by
  unfold subsetWeight
  have h1 : ∏ k ∈ S, Function.update x i 0 k = 0 :=
    Finset.prod_eq_zero hi (by simp)
  rw [h1, zero_mul]

/-- Pointwise affinity of `subsetWeight` in a single coordinate `i`. -/
theorem subsetWeight_update (x : ι → β) (i : ι) (t : β) (S : Finset ι) :
    subsetWeight (Function.update x i t) S =
      t * subsetWeight (Function.update x i 1) S +
        (1 - t) * subsetWeight (Function.update x i 0) S := by
  by_cases hi : i ∈ S
  · rw [subsetWeight_update_zero_of_mem x hi, mul_zero, add_zero]
    unfold subsetWeight
    have h1 : ∏ k ∈ S, Function.update x i t k = t * ∏ k ∈ S, Function.update x i 1 k := by
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi,
        Function.update_self, Function.update_self, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [Function.update_of_ne hki, Function.update_of_ne hki]
    have h2 : ∏ k ∈ Sᶜ, (1 - Function.update x i t k) =
        ∏ k ∈ Sᶜ, (1 - Function.update x i 1 k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun h => (Finset.mem_compl.mp hk) (h ▸ hi)
      rw [Function.update_of_ne hki, Function.update_of_ne hki]
    rw [h1, h2, mul_assoc]
  · rw [subsetWeight_update_one_of_notMem x hi, mul_zero, zero_add]
    unfold subsetWeight
    have h1 : ∏ k ∈ S, Function.update x i t k = ∏ k ∈ S, Function.update x i 0 k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      rw [Function.update_of_ne hki, Function.update_of_ne hki]
    have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    have h2 : ∏ k ∈ Sᶜ, (1 - Function.update x i t k) =
        (1 - t) * ∏ k ∈ Sᶜ, (1 - Function.update x i 0 k) := by
      rw [← Finset.mul_prod_erase Sᶜ _ hiC, ← Finset.mul_prod_erase Sᶜ _ hiC,
        Function.update_self, Function.update_self, sub_zero, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [Function.update_of_ne hki, Function.update_of_ne hki]
    rw [h1, h2]
    ring

/-- **Multilinearity in a single coordinate**:
`F(x_{i ← t}) = t F(x_{i ← 1}) + (1 - t) F(x_{i ← 0})`. -/
theorem multilinearExt_update (f : Finset ι → β) (x : ι → β) (i : ι) (t : β) :
    multilinearExt f (Function.update x i t) =
      t * multilinearExt f (Function.update x i 1) +
        (1 - t) * multilinearExt f (Function.update x i 0) := by
  unfold multilinearExt
  have hpt : ∑ S : Finset ι, f S * subsetWeight (Function.update x i t) S =
      ∑ S : Finset ι, (f S * (t * subsetWeight (Function.update x i 1) S) +
        f S * ((1 - t) * subsetWeight (Function.update x i 0) S)) :=
    Finset.sum_congr rfl fun S _ => by rw [subsetWeight_update, mul_add]
  rw [hpt, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun S _ => by ring

/-- Exact first-order update formula:
`F(x_{i ← t}) = F(x) + (t - x i) * multilinearPartial f x i`. -/
theorem multilinearExt_update_eq_add (f : Finset ι → β) (x : ι → β) (i : ι) (t : β) :
    multilinearExt f (Function.update x i t) =
      multilinearExt f x + (t - x i) * multilinearPartial f x i := by
  have hx : multilinearExt f x =
      x i * multilinearExt f (Function.update x i 1) +
        (1 - x i) * multilinearExt f (Function.update x i 0) := by
    simpa only [Function.update_eq_self] using multilinearExt_update f x i (x i)
  rw [multilinearExt_update, hx, multilinearPartial]
  ring

private theorem subsetWeight_update_zero_eq_insert (x : ι → β) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    subsetWeight (Function.update x i 0) S = subsetWeight (Function.update x i 1) (insert i S) := by
  unfold subsetWeight
  have h1 : ∏ k ∈ insert i S, Function.update x i 1 k =
      ∏ k ∈ S, Function.update x i 0 k := by
    rw [Finset.prod_insert hi, Function.update_self, one_mul]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    rw [Function.update_of_ne hki, Function.update_of_ne hki]
  have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hi
  have hcompl : (insert i S)ᶜ = Sᶜ.erase i := by
    ext k
    simp [Finset.mem_compl, Finset.mem_erase]
  have h2 : ∏ k ∈ Sᶜ, (1 - Function.update x i 0 k) =
      ∏ k ∈ (insert i S)ᶜ, (1 - Function.update x i 1 k) := by
    rw [← Finset.mul_prod_erase Sᶜ _ hiC, Function.update_self, sub_zero, one_mul, hcompl]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [Function.update_of_ne hki, Function.update_of_ne hki]
  rw [h1, h2]

private theorem sum_insert_subsetWeight_update_zero (f : Finset ι → β) (x : ι → β) (i : ι) :
    ∑ S : Finset ι, f (insert i S) * subsetWeight (Function.update x i 0) S =
      multilinearExt f (Function.update x i 1) := by
  unfold multilinearExt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => i ∈ S),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => i ∈ S)]
  have hL1 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S),
      f (insert i S) * subsetWeight (Function.update x i 0) S = 0 :=
    Finset.sum_eq_zero fun S hS => by
      rw [subsetWeight_update_zero_of_mem x (Finset.mem_filter.mp hS).2, mul_zero]
  have hR2 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∉ S),
      f S * subsetWeight (Function.update x i 1) S = 0 :=
    Finset.sum_eq_zero fun S hS => by
      rw [subsetWeight_update_one_of_notMem x (Finset.mem_filter.mp hS).2, mul_zero]
  rw [hL1, zero_add, hR2, add_zero]
  refine Finset.sum_bij (fun S _ => insert i S)
    (fun S _ => by simp)
    (fun S₁ h₁ S₂ h₂ heq => by
      have h1 : i ∉ S₁ := (Finset.mem_filter.mp h₁).2
      have h2 : i ∉ S₂ := (Finset.mem_filter.mp h₂).2
      have := congrArg (fun T => T.erase i) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)
    (fun T hT => ⟨T.erase i, by simp, Finset.insert_erase (Finset.mem_filter.mp hT).2⟩)
    (fun S hS => by rw [subsetWeight_update_zero_eq_insert x (Finset.mem_filter.mp hS).2])

private theorem sum_erase_subsetWeight_update_one (f : Finset ι → β) (x : ι → β) (i : ι) :
    ∑ S : Finset ι, f (S.erase i) * subsetWeight (Function.update x i 1) S =
      multilinearExt f (Function.update x i 0) := by
  unfold multilinearExt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => i ∈ S),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι => i ∈ S)]
  have hL2 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∉ S),
      f (S.erase i) * subsetWeight (Function.update x i 1) S = 0 :=
    Finset.sum_eq_zero fun S hS => by
      rw [subsetWeight_update_one_of_notMem x (Finset.mem_filter.mp hS).2, mul_zero]
  have hR1 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S),
      f S * subsetWeight (Function.update x i 0) S = 0 :=
    Finset.sum_eq_zero fun S hS => by
      rw [subsetWeight_update_zero_of_mem x (Finset.mem_filter.mp hS).2, mul_zero]
  rw [hL2, add_zero, hR1, zero_add]
  refine Finset.sum_bij (fun S _ => S.erase i)
    (fun S _ => by simp)
    (fun S₁ h₁ S₂ h₂ heq => by
      have h1 : i ∈ S₁ := (Finset.mem_filter.mp h₁).2
      have h2 : i ∈ S₂ := (Finset.mem_filter.mp h₂).2
      have := congrArg (fun T => insert i T) heq
      simpa [Finset.insert_erase h1, Finset.insert_erase h2] using this)
    (fun T hT => ⟨insert i T, by simp, Finset.erase_insert (Finset.mem_filter.mp hT).2⟩)
    (fun S hS => by
      have hi : i ∈ S := (Finset.mem_filter.mp hS).2
      have h := subsetWeight_update_zero_eq_insert x (Finset.notMem_erase i S)
      rw [Finset.insert_erase hi] at h
      rw [h])

/-- Setting coordinate `i` to `1` equals the multilinear extension of `S ↦ f (insert i S)`. -/
theorem multilinearExt_update_one (f : Finset ι → β) (x : ι → β) (i : ι) :
    multilinearExt f (Function.update x i 1) =
      multilinearExt (fun S => f (insert i S)) x := by
  have hx := multilinearExt_update (fun S => f (insert i S)) x i (x i)
  rw [Function.update_eq_self] at hx
  have h1 : multilinearExt (fun S => f (insert i S)) (Function.update x i 1) =
      multilinearExt f (Function.update x i 1) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi]
    · rw [subsetWeight_update_one_of_notMem x hi, mul_zero, mul_zero]
  have h0 : multilinearExt (fun S => f (insert i S)) (Function.update x i 0) =
      multilinearExt f (Function.update x i 1) :=
    sum_insert_subsetWeight_update_zero f x i
  rw [hx, h1, h0]
  ring

/-- Setting coordinate `i` to `0` equals the multilinear extension of `S ↦ f (S.erase i)`. -/
theorem multilinearExt_update_zero (f : Finset ι → β) (x : ι → β) (i : ι) :
    multilinearExt f (Function.update x i 0) =
      multilinearExt (fun S => f (S.erase i)) x := by
  have hx := multilinearExt_update (fun S => f (S.erase i)) x i (x i)
  rw [Function.update_eq_self] at hx
  have h0 : multilinearExt (fun S => f (S.erase i)) (Function.update x i 0) =
      multilinearExt f (Function.update x i 0) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only
    by_cases hi : i ∈ S
    · rw [subsetWeight_update_zero_of_mem x hi, mul_zero, mul_zero]
    · rw [Finset.erase_eq_of_notMem hi]
  have h1 : multilinearExt (fun S => f (S.erase i)) (Function.update x i 1) =
      multilinearExt f (Function.update x i 0) :=
    sum_erase_subsetWeight_update_one f x i
  rw [hx, h1, h0]
  ring

/-- Marginal-gain expectation formula:
`multilinearPartial f x i = ∑ S, (f (insert i S) - f (S.erase i)) * subsetWeight x S`. -/
theorem multilinearPartial_eq_sum (f : Finset ι → β) (x : ι → β) (i : ι) :
    multilinearPartial f x i =
      ∑ S : Finset ι, (f (insert i S) - f (S.erase i)) * subsetWeight x S := by
  rw [multilinearPartial, multilinearExt_update_one, multilinearExt_update_zero,
    multilinearExt, multilinearExt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Mixed second partial derivative expectation formula for `i ≠ j`. -/
theorem multilinearSecondPartial_eq_sum (f : Finset ι → β) (x : ι → β) {i j : ι} (hij : i ≠ j) :
    multilinearSecondPartial f x i j =
      ∑ S : Finset ι,
        (marginalGain f (insert j ((S.erase j).erase i)) i -
          marginalGain f ((S.erase j).erase i) i) * subsetWeight x S := by
  unfold multilinearSecondPartial multilinearPartial
  rw [multilinearExt_update_one, multilinearExt_update_zero,
    multilinearExt_update_one, multilinearExt_update_zero,
    multilinearExt_update_one, multilinearExt_update_zero,
    multilinearExt_update_one, multilinearExt_update_zero]
  simp only [multilinearExt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : insert i (insert j S) = insert i (insert j ((S.erase j).erase i)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_erase]; tauto
  have h2 : (insert j S).erase i = insert j ((S.erase j).erase i) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hki, rfl | hkS⟩
      · exact Or.inl rfl
      · by_cases hkj : k = j
        · exact Or.inl hkj
        · exact Or.inr ⟨hki, hkj, hkS⟩
    · rintro (rfl | ⟨hki, _, hkS⟩)
      · exact ⟨hij.symm, Or.inl rfl⟩
      · exact ⟨hki, Or.inr hkS⟩
  have h3 : insert i (S.erase j) = insert i ((S.erase j).erase i) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_erase]; tauto
  rw [h1, h2, h3]
  simp only [marginalGain]
  ring

/-- Exact first-order update of `multilinearPartial f · i` along another coordinate `j ≠ i`. -/
theorem multilinearPartial_update_ne (f : Finset ι → β) (x : ι → β) {i j : ι}
    (hij : i ≠ j) (t : β) :
    multilinearPartial f (Function.update x j t) i =
      multilinearPartial f x i + (t - x j) * multilinearSecondPartial f x i j := by
  have h1 : Function.update (Function.update x j t) i 1 =
      Function.update (Function.update x i 1) j t := Function.update_comm hij.symm t 1 x
  have h0 : Function.update (Function.update x j t) i 0 =
      Function.update (Function.update x i 0) j t := Function.update_comm hij.symm t 0 x
  have h11 : Function.update (Function.update x j 1) i 1 =
      Function.update (Function.update x i 1) j 1 := Function.update_comm hij.symm 1 1 x
  have h01 : Function.update (Function.update x j 1) i 0 =
      Function.update (Function.update x i 0) j 1 := Function.update_comm hij.symm 1 0 x
  have h10 : Function.update (Function.update x j 0) i 1 =
      Function.update (Function.update x i 1) j 0 := Function.update_comm hij.symm 0 1 x
  have h00 : Function.update (Function.update x j 0) i 0 =
      Function.update (Function.update x i 0) j 0 := Function.update_comm hij.symm 0 0 x
  unfold multilinearSecondPartial multilinearPartial
  rw [h1, h0, h11, h01, h10, h00,
    multilinearExt_update_eq_add f (Function.update x i 1) j t,
    multilinearExt_update_eq_add f (Function.update x i 0) j t,
    Function.update_of_ne hij.symm, Function.update_of_ne hij.symm]
  simp only [multilinearPartial]
  ring

/-- Quadratic expansion of `F` along the swap direction `e_i - e_j` (`i ≠ j`):
`F(x + t (e_i - e_j)) = F(x) + t * (∂_i F(x) - ∂_j F(x)) - t^2 * ∂_i ∂_j F(x)`. -/
theorem multilinearExt_swap_eq (f : Finset ι → β) (x : ι → β) {i j : ι} (hij : i ≠ j) (t : β) :
    multilinearExt f (Function.update (Function.update x i (x i + t)) j (x j - t)) =
      multilinearExt f x + t * (multilinearPartial f x i - multilinearPartial f x j) -
        t ^ 2 * multilinearSecondPartial f x i j := by
  have hstep1 := multilinearExt_update_eq_add f (Function.update x i (x i + t)) j (x j - t)
  rw [Function.update_of_ne hij.symm] at hstep1
  have hstep2 := multilinearExt_update_eq_add f x i (x i + t)
  have hpart := multilinearPartial_update_ne f x hij.symm (x i + t)
  -- Show symmetry of `multilinearSecondPartial`
  have hsymm : multilinearSecondPartial f x j i = multilinearSecondPartial f x i j := by
    simp only [multilinearSecondPartial, multilinearPartial]
    rw [Function.update_comm hij 1 1 x, Function.update_comm hij 1 0 x,
      Function.update_comm hij 0 1 x, Function.update_comm hij 0 0 x]
    ring
  rw [hstep1, hstep2, hpart, hsymm]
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
    calc f O - multilinearExt f x
        = f O * (∑ S : Finset ι, subsetWeight x S) -
            ∑ S : Finset ι, f S * subsetWeight x S := by
          rw [sum_subsetWeight, mul_one, multilinearExt]
      _ = ∑ S : Finset ι, f O * subsetWeight x S - ∑ S : Finset ι, f S * subsetWeight x S := by
          rw [Finset.mul_sum]
      _ = ∑ S : Finset ι, (f O - f S) * subsetWeight x S := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ => by ring
  rw [h1]
  calc ∑ S : Finset ι, (f O - f S) * subsetWeight x S
      ≤ ∑ S : Finset ι, (∑ i ∈ O, marginalGain f S i) * subsetWeight x S :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
          (hf.sub_le_sum_marginalGain_full_of_monotone hmono S O) (subsetWeight_nonneg hx0 hx1 S)
    _ = ∑ i ∈ O, ∑ S : Finset ι, marginalGain f S i * subsetWeight x S := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ i ∈ O, multilinearPartial f x i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [multilinearPartial_eq_sum]
        refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_
          (subsetWeight_nonneg hx0 hx1 S)
        exact sub_le_sub_left (hmono (Finset.erase_subset i S)) _

/-- Lower bound on `multilinearSecondPartial` for monotone submodular `f`:
`-(f {i} - f ∅) ≤ ∂_i ∂_j F(x)` on `[0, 1]^ι`. -/
theorem neg_sub_empty_le_multilinearSecondPartial {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {i j : ι} (hij : i ≠ j) :
    -(f {i} - f ∅) ≤ multilinearSecondPartial f x i j := by
  rw [multilinearSecondPartial_eq_sum f x hij]
  have hconst : -(f {i} - f ∅) = ∑ S : Finset ι, (-(f {i} - f ∅)) * subsetWeight x S := by
    rw [← Finset.mul_sum, sum_subsetWeight, mul_one]
  rw [hconst]
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (subsetWeight_nonneg hx0 hx1 S)
  have hnonneg : 0 ≤ marginalGain f (insert j ((S.erase j).erase i)) i :=
    marginalGain_nonneg_of_monotone hmono _ i
  have hle : marginalGain f ((S.erase j).erase i) i ≤ f {i} - f ∅ := by
    simpa [marginalGain] using
      hf.marginalGain_le_of_monotone hmono i (Finset.empty_subset ((S.erase j).erase i))
  linarith

private theorem multilinearPartial_addOn_ge {f : Finset ι → β} (hf : IsSubmodular f)
    (hmono : Monotone f) {x : ι → β} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {δ : β} (hδ : 0 ≤ δ) {J : Finset ι} (hJ1 : ∀ j ∈ J, x j + δ ≤ 1) {a : ι} (ha : a ∉ J) :
    multilinearPartial f x a - (J.card : β) * δ * (f {a} - f ∅) ≤
      multilinearPartial f (addOn x J δ) a := by
  induction J using Finset.induction with
  | empty =>
    have h0 : addOn x ∅ δ = x := by ext i; simp [addOn]
    simp [h0]
  | @insert j J' hj ih =>
    have haJ' : a ∉ J' := fun h => ha (Finset.mem_insert_of_mem h)
    have haj : a ≠ j := fun h => ha (h ▸ Finset.mem_insert_self j J')
    have hJ'1 : ∀ k ∈ J', x k + δ ≤ 1 := fun k hk => hJ1 k (Finset.mem_insert_of_mem hk)
    have hupd : addOn x (insert j J') δ = Function.update (addOn x J' δ) j (x j + δ) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [addOn]
      · simp [addOn, hkj]
    have hJ'0 : ∀ k, 0 ≤ addOn x J' δ k := fun k => by
      unfold addOn; split_ifs <;> linarith [hx0 k]
    have hJ'le1 : ∀ k, addOn x J' δ k ≤ 1 := fun k => by
      unfold addOn; split_ifs with hk
      · exact hJ'1 k hk
      · exact hx1 k
    have hstep : multilinearPartial f (addOn x (insert j J') δ) a =
        multilinearPartial f (addOn x J' δ) a +
          δ * multilinearSecondPartial f (addOn x J' δ) a j := by
      rw [hupd, multilinearPartial_update_ne f (addOn x J' δ) haj (x j + δ)]
      have hxj : addOn x J' δ j = x j := by simp [addOn, hj]
      rw [hxj, add_sub_cancel_left]
    have h2nd := neg_sub_empty_le_multilinearSecondPartial hf hmono hJ'0 hJ'le1 haj
    have hih := ih hJ'1 haJ'
    rw [hstep, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    have hmul : δ * (-(f {a} - f ∅)) ≤ δ * multilinearSecondPartial f (addOn x J' δ) a j :=
      mul_le_mul_of_nonneg_left h2nd hδ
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
  | empty =>
    have h0 : addOn x ∅ δ = x := by ext i; simp [addOn]
    simp [h0]
  | @insert a I' ha ih =>
    have hI'1 : ∀ i ∈ I', x i + δ ≤ 1 := fun i hi => hI1 i (Finset.mem_insert_of_mem hi)
    have hI'B : ∀ i ∈ I', f {i} - f ∅ ≤ B := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hih := ih hI'1 hI'B
    have hupd : addOn x (insert a I') δ = Function.update (addOn x I' δ) a (x a + δ) := by
      ext k
      by_cases hka : k = a
      · subst hka; simp [addOn]
      · simp [addOn, hka]
    have hdiff : multilinearExt f (addOn x (insert a I') δ) - multilinearExt f (addOn x I' δ) =
        δ * multilinearPartial f (addOn x I' δ) a := by
      rw [hupd, multilinearExt_update_eq_add]
      have hxa : addOn x I' δ a = x a := by simp [addOn, ha]
      rw [hxa, add_sub_cancel_left, add_sub_cancel_left]
    have hpart := multilinearPartial_addOn_ge hf hmono hx0 hx1 hδ hI'1 ha
    have hBa : f {a} - f ∅ ≤ B := hB a (Finset.mem_insert_self a I')
    have hcard : ((insert a I').card.choose 2 : β) =
        (I'.card.choose 2 : β) + (I'.card : β) := by
      rw [Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right,
        Nat.cast_add, add_comm]
    have hmul_part : δ * (multilinearPartial f x a - (I'.card : β) * δ * B) ≤
        δ * multilinearPartial f (addOn x I' δ) a := by
      refine mul_le_mul_of_nonneg_left ?_ hδ
      have hI'δ : (0 : β) ≤ (I'.card : β) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
      have hmulB : (I'.card : β) * δ * (f {a} - f ∅) ≤ (I'.card : β) * δ * B :=
        mul_le_mul_of_nonneg_left hBa hI'δ
      linarith
    rw [Finset.sum_insert ha, hcard]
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
  have h2nd : multilinearSecondPartial f x i j ≤ 0 :=
    multilinearSecondPartial_nonpos hf hx0 hx1 hij
  rw [multilinearExt_swap_eq f x hij a, multilinearExt_swap_eq f x hij b]
  set C := multilinearExt f x
  set L := multilinearPartial f x i - multilinearPartial f x j
  set A := -multilinearSecondPartial f x i j
  have hA : 0 ≤ A := neg_nonneg.mpr h2nd
  by_cases ha0 : a = 0
  · subst ha0
    exact le_max_of_le_left (by simp [C])
  · by_cases hb0 : b = 0
    · subst hb0
      exact le_max_of_le_right (by simp [C])
    · have ha_lt : a < 0 := lt_of_le_of_ne ha ha0
      have hb_gt : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hba : 0 < b - a := by linarith
      set ga := C + a * L - a ^ 2 * multilinearSecondPartial f x i j
      set gb := C + b * L - b ^ 2 * multilinearSecondPartial f x i j
      have hcomb : b * ga + (-a) * gb = (b - a) * C + (b - a) * (-a * b) * A := by
        simp only [ga, gb, A]; ring
      have hnonneg : 0 ≤ (b - a) * (-a * b) * A :=
        mul_nonneg (mul_nonneg hba.le (mul_nonneg (by linarith) hb_gt.le)) hA
      have hle_max : b * ga + (-a) * gb ≤ (b - a) * max ga gb := by
        have h1 : b * ga ≤ b * max ga gb := mul_le_mul_of_nonneg_left (le_max_left _ _) hb_gt.le
        have h2 : (-a) * gb ≤ (-a) * max ga gb :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
        linarith
      have hmul_le : (b - a) * C ≤ (b - a) * max ga gb := by linarith
      exact le_of_mul_le_mul_left hmul_le hba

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
  have hSI_ind : M.Indep ((S ∩ I : Finset ι) : Set ι) :=
    hI.subset (Finset.coe_subset.mpr Finset.inter_subset_right)
  rw [← (indep_iff_matroidRk_eq_card M (S ∩ I)).mp hSI_ind]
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
    (hx : x ∈ matroidPolytope M) (i : ι) : x i ≤ 1 := by
  have h1 := hx.2 {i}
  simp only [Finset.sum_singleton] at h1
  have hrk : matroidRk M {i} ≤ 1 := (matroidRk_le_card M {i}).trans_eq (Finset.card_singleton i)
  exact h1.trans (by exact_mod_cast hrk)

/-- Every independent set `I` of `M` has its indicator vector in `matroidPolytope M`. -/
theorem indicator_mem_matroidPolytope {M : Matroid ι} {I : Finset ι} (hI : M.Indep (I : Set ι)) :
    Set.indicator (I : Set ι) (1 : ι → β) ∈ matroidPolytope M := by
  classical
  refine ⟨fun i => by
    by_cases hi : i ∈ I <;> simp [Set.indicator, hi], fun S => ?_⟩
  have hsum : ∑ i ∈ S, Set.indicator (I : Set ι) (1 : ι → β) i = ((S ∩ I).card : β) := by
    simp [Set.indicator_apply]
  rw [hsum]
  exact_mod_cast card_inter_le_matroidRk_of_indep hI S

/-- The matroid independence polytope is convex over any linearly ordered commutative ring. -/
theorem convex_matroidPolytope (M : Matroid ι) :
    Convex β (matroidPolytope (β := β) M) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun S => ?_⟩
  calc ∑ i ∈ S, (a • x + b • y) i
      = a * (∑ i ∈ S, x i) + b * (∑ i ∈ S, y i) := by
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * (matroidRk M S : β) + b * (matroidRk M S : β) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 S) ha)
            (mul_le_mul_of_nonneg_left (hy.2 S) hb)
    _ = (matroidRk M S : β) := by rw [← add_mul, hab, one_mul]

end PolytopeProperties

/-- Over `ℝ`, `matroidPolytope M` is closed. -/
theorem isClosed_matroidPolytope (M : Matroid ι) :
    IsClosed (matroidPolytope (β := ℝ) M) := by
  have h1 : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
    rw [show {x : ι → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} by ext; simp]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
  have h2 : IsClosed {x : ι → ℝ | ∀ S : Finset ι, ∑ i ∈ S, x i ≤ (matroidRk M S : ℝ)} := by
    rw [show {x : ι → ℝ | ∀ S : Finset ι, ∑ i ∈ S, x i ≤ (matroidRk M S : ℝ)} =
        ⋂ S : Finset ι, {x : ι → ℝ | ∑ i ∈ S, x i ≤ (matroidRk M S : ℝ)} by ext; simp]
    exact isClosed_iInter fun S =>
      isClosed_Iic.preimage (by fun_prop : Continuous fun x : ι → ℝ => ∑ i ∈ S, x i)
  exact h1.inter h2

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
private theorem mem_fracCoords {x : ι → β} {i : ι} :
    i ∈ fracCoords x ↔ x i ≠ 0 ∧ x i ≠ 1 := by
  classical
  simp [fracCoords]

omit [DecidableEq ι] [LinearOrder β] [IsStrictOrderedRing β] in
private theorem mem_tightSets {M : Matroid ι} {x : ι → β} {S : Finset ι} :
    S ∈ tightSets M x ↔ ∑ k ∈ S, x k = (matroidRk M S : β) := by
  classical
  simp [tightSets]

omit [DecidableEq ι] [LinearOrder β] [IsStrictOrderedRing β] in
private theorem mem_onesSet {x : ι → β} {i : ι} : i ∈ onesSet x ↔ x i = 1 := by
  classical
  simp [onesSet]

/-- Uncrossing of tight sets: if `A` and `B` are tight at `x ∈ matroidPolytope M`, then both
`A ∪ B` and `A ∩ B` are tight. -/
private theorem tight_union_and_inter {M : Matroid ι} {x : ι → β} (hx : x ∈ matroidPolytope M)
    {A B : Finset ι} (hA : A ∈ tightSets M x) (hB : B ∈ tightSets M x) :
    (A ∪ B) ∈ tightSets M x ∧ (A ∩ B) ∈ tightSets M x := by
  rw [mem_tightSets] at hA hB ⊢
  rw [mem_tightSets]
  have hsum : ∑ k ∈ A ∪ B, x k + ∑ k ∈ A ∩ B, x k = ∑ k ∈ A, x k + ∑ k ∈ B, x k :=
    Finset.sum_union_inter
  have hsub : (matroidRk M (A ∪ B) : β) + (matroidRk M (A ∩ B) : β) ≤
      (matroidRk M A : β) + (matroidRk M B : β) := by
    exact_mod_cast matroidRk_submod M A B
  have hU := hx.2 (A ∪ B)
  have hI := hx.2 (A ∩ B)
  constructor <;> linarith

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
  set ones := (T.erase i).filter fun k => x k = 1
  have hsum_erase : ∑ k ∈ T.erase i, x k = (ones.card : β) := by
    have hsplit : ∑ k ∈ T.erase i, x k = ∑ k ∈ T.erase i, (if x k = 1 then (1 : β) else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkT : k ∈ T := (Finset.mem_erase.mp hk).2
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hnotfrac := hnone k hkT hki
      rw [mem_fracCoords] at hnotfrac
      by_cases h1 : x k = 1
      · simp [h1]
      · have h0 : x k = 0 := by tauto
        simp [h0]
    rw [hsplit, Finset.sum_boole]
  have hsumT : x i + (ones.card : β) = (matroidRk M T : β) := by
    rw [← hsum_erase, Finset.add_sum_erase T x hiT, ← mem_tightSets.mp hT]
  have hxi0 : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm (mem_fracCoords.mp hifrac).1)
  have hxi1 : x i < 1 := lt_of_le_of_ne (mem_matroidPolytope_le_one hx i)
    (mem_fracCoords.mp hifrac).2
  have hlt1 : (ones.card : β) < (matroidRk M T : β) := by linarith
  have hlt2 : (matroidRk M T : β) < ((ones.card + 1 : ℕ) : β) := by
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hn1 : ones.card < matroidRk M T := Nat.cast_lt.mp hlt1
  have hn2 : matroidRk M T < ones.card + 1 := Nat.cast_lt.mp hlt2
  omega

/-- Single-direction swap step along `e_i - e_j` (`t > 0`) when no tight set separates `i`
and `j`. -/
private theorem exists_swap_pos_step {M : Matroid ι} {x : ι → β} (hx : x ∈ matroidPolytope M)
    {i j : ι} (hij : i ≠ j) (hi : i ∈ fracCoords x) (hj : j ∈ fracCoords x)
    (hnosep : ∀ S : Finset ι, S ∈ tightSets M x → (i ∈ S ↔ j ∈ S)) :
    ∃ b : β, 0 < b ∧
      let x' := Function.update (Function.update x i (x i + b)) j (x j - b)
      x' ∈ matroidPolytope M ∧ pipageMeasure M x' < pipageMeasure M x := by
  classical
  set fam : Finset (Finset ι) := Finset.univ.filter fun S : Finset ι => i ∈ S ∧ j ∉ S
  have hfam_ne : fam.Nonempty := ⟨{i}, by simp [fam, hij.symm]⟩
  let slack (S : Finset ι) : β := (matroidRk M S : β) - ∑ k ∈ S, x k
  have hslack_pos : ∀ S ∈ fam, 0 < slack S := fun S hS => by
    obtain ⟨hiS, hjS⟩ := (Finset.mem_filter.mp hS).2
    have hnot : S ∉ tightSets M x := fun hT => hjS ((hnosep S hT).mp hiS)
    have hne : ∑ k ∈ S, x k ≠ (matroidRk M S : β) := fun heq => hnot (mem_tightSets.mpr heq)
    exact sub_pos.mpr (lt_of_le_of_ne (hx.2 S) hne)
  set m := fam.inf' hfam_ne slack
  obtain ⟨Sstar, hSstar_mem, hSstar_eq⟩ := Finset.exists_mem_eq_inf' hfam_ne slack
  have hm_eq : m = slack Sstar := hSstar_eq
  have hm_pos : 0 < m := hm_eq ▸ hslack_pos Sstar hSstar_mem
  have hxj_pos : 0 < x j := lt_of_le_of_ne (hx.1 j) (Ne.symm (mem_fracCoords.mp hj).1)
  set b := min (x j) m
  have hb_pos : 0 < b := lt_min hxj_pos hm_pos
  set x' := Function.update (Function.update x i (x i + b)) j (x j - b)
  -- Helper: how sums over `S` change under `x ↦ x'`.
  have hsum_change : ∀ S : Finset ι,
      ∑ k ∈ S, x' k = (∑ k ∈ S, x k) + (if i ∈ S then b else 0) - (if j ∈ S then b else 0) := by
    intro S
    have hpt : ∀ k : ι, x' k = x k + (if k = i then b else 0) - (if k = j then b else 0) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [x', hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [x', hij]
        · simp [x', hkj, hki]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  have hx'_mem : x' ∈ matroidPolytope M := by
    refine ⟨fun k => ?_, fun S => ?_⟩
    · by_cases hkj : k = j
      · subst hkj; simp only [x', Function.update_self]; linarith [min_le_left (x k) m]
      · by_cases hki : k = i
        · subst hki; simp only [x', Function.update_of_ne hij, Function.update_self]
          linarith [hx.1 k]
        · simp only [x', Function.update_of_ne hkj, Function.update_of_ne hki]; exact hx.1 k
    · rw [hsum_change S]
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
      · simp only [hiS, hjS, ↓reduceIte, add_sub_cancel_right]; exact hx.2 S
      · simp only [hiS, hjS, ↓reduceIte, sub_zero]
        have hSfam : S ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS, hjS⟩
        have hbm : b ≤ slack S := (min_le_right _ _).trans (Finset.inf'_le slack hSfam)
        linarith
      · simp only [hiS, hjS, ↓reduceIte, add_zero]; linarith [hx.2 S]
      · simp only [hiS, hjS, ↓reduceIte, add_zero, sub_zero]; exact hx.2 S
  have hfrac_sub : fracCoords x' ⊆ fracCoords x := by
    intro k hk
    by_cases hkj : k = j
    · exact hkj ▸ hj
    · by_cases hki : k = i
      · exact hki ▸ hi
      · rw [mem_fracCoords] at hk ⊢
        simpa [x', Function.update_of_ne hkj, Function.update_of_ne hki] using hk
  have htight_sub : tightSets M x ⊆ tightSets M x' := by
    intro S hS
    rw [mem_tightSets, hsum_change S]
    have hiff := hnosep S hS
    rw [mem_tightSets] at hS
    by_cases hiS : i ∈ S
    · simp [hiS, hiff.mp hiS, hS]
    · have hjS : j ∉ S := fun h => hiS (hiff.mpr h)
      simp [hiS, hjS, hS]
  have hfrac_le : (fracCoords x').card ≤ (fracCoords x).card := Finset.card_le_card hfrac_sub
  have htight_le : (tightSets M x).card ≤ (tightSets M x').card := Finset.card_le_card htight_sub
  have htight_card_le : (tightSets M x').card ≤ Fintype.card (Finset ι) :=
    Finset.card_le_univ _
  refine ⟨b, hb_pos, hx'_mem, ?_⟩
  change (fracCoords x').card + (Fintype.card (Finset ι) - (tightSets M x').card) <
    (fracCoords x).card + (Fintype.card (Finset ι) - (tightSets M x).card)
  rcases min_cases (x j) m with ⟨hb_eq, _⟩ | ⟨hb_eq, _⟩
  · -- `b = x j`, so `x' j = 0` and `fracCoords` strictly shrinks.
    have hj_not : j ∉ fracCoords x' := by
      rw [mem_fracCoords]
      simp [x', b, hb_eq]
    have hssub : fracCoords x' ⊂ fracCoords x :=
      (Finset.ssubset_iff_of_subset hfrac_sub).mpr ⟨j, hj, hj_not⟩
    have hlt := Finset.card_lt_card hssub
    omega
  · -- `b = m = slack Sstar`, so `Sstar` becomes tight and `tightSets` strictly grows.
    obtain ⟨hiS, hjS⟩ := (Finset.mem_filter.mp hSstar_mem).2
    have hSstar_not : Sstar ∉ tightSets M x := fun hT => hjS ((hnosep Sstar hT).mp hiS)
    have hSstar_in : Sstar ∈ tightSets M x' := by
      rw [mem_tightSets, hsum_change Sstar]
      have hbm : b = slack Sstar := by rw [← hm_eq]; exact hb_eq
      simp only [hiS, hjS, ↓reduceIte, sub_zero, hbm, slack]
      ring
    have hssub : tightSets M x ⊂ tightSets M x' :=
      (Finset.ssubset_iff_of_subset htight_sub).mpr ⟨Sstar, hSstar_in, hSstar_not⟩
    have hlt := Finset.card_lt_card hssub
    omega

/-- One pipage-rounding step produces two polytope points of strictly smaller `pipageMeasure`
whose maximum dominates `multilinearExt f x` for every submodular `f`. -/
private theorem exists_pipageStep_pair {M : Matroid ι} {x : ι → β}
    (hx : x ∈ matroidPolytope M) (hfrac : (fracCoords x).Nonempty) :
    ∃ x₁ x₂ : ι → β, x₁ ∈ matroidPolytope M ∧ x₂ ∈ matroidPolytope M ∧
      pipageMeasure M x₁ < pipageMeasure M x ∧ pipageMeasure M x₂ < pipageMeasure M x ∧
      ∀ (f : Finset ι → β), IsSubmodular f →
        multilinearExt f x ≤ max (multilinearExt f x₁) (multilinearExt f x₂) := by
  classical
  set tightWithFrac := (tightSets M x).filter fun S => (S ∩ fracCoords x).Nonempty
  by_cases htwf : tightWithFrac.Nonempty
  · -- Case 2: pick a minimum-cardinality tight set `T` containing a fractional coordinate.
    obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image tightWithFrac Finset.card htwf
    obtain ⟨hT_tight, hT_frac⟩ := Finset.mem_filter.mp hT_mem
    obtain ⟨i, hi_inter⟩ := hT_frac
    obtain ⟨hiT, hifrac⟩ := Finset.mem_inter.mp hi_inter
    obtain ⟨j, hjT, hji, hjfrac⟩ := exists_other_frac_of_tight hx hT_tight hiT hifrac
    have hij : i ≠ j := hji.symm
    have hnosep : ∀ S : Finset ι, S ∈ tightSets M x → (i ∈ S ↔ j ∈ S) := by
      intro S hS
      have hST_tight : (S ∩ T) ∈ tightSets M x := (tight_union_and_inter hx hS hT_tight).2
      constructor
      · intro hiS
        by_contra hjS
        have hST_twf : S ∩ T ∈ tightWithFrac := Finset.mem_filter.mpr
          ⟨hST_tight, ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hiS, hiT⟩, hifrac⟩⟩⟩
        have hlt : (S ∩ T).card < T.card := Finset.card_lt_card <|
          (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
            ⟨j, hjT, fun h => hjS (Finset.mem_inter.mp h).1⟩
        exact absurd (hT_min (S ∩ T) hST_twf) (not_le.mpr hlt)
      · intro hjS
        by_contra hiS
        have hST_twf : S ∩ T ∈ tightWithFrac := Finset.mem_filter.mpr
          ⟨hST_tight, ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hjS, hjT⟩, hjfrac⟩⟩⟩
        have hlt : (S ∩ T).card < T.card := Finset.card_lt_card <|
          (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
            ⟨i, hiT, fun h => hiS (Finset.mem_inter.mp h).1⟩
        exact absurd (hT_min (S ∩ T) hST_twf) (not_le.mpr hlt)
    obtain ⟨b, hb_pos, hxb_mem, hxb_lt⟩ :=
      exists_swap_pos_step hx hij hifrac hjfrac hnosep
    obtain ⟨c, hc_pos, hxc_mem, hxc_lt⟩ :=
      exists_swap_pos_step hx hij.symm hjfrac hifrac fun S hS => (hnosep S hS).symm
    have hxc_eq : Function.update (Function.update x j (x j + c)) i (x i - c) =
        Function.update (Function.update x i (x i + (-c))) j (x j - (-c)) := by
      rw [Function.update_comm hij]
      simp [sub_eq_add_neg]
    refine ⟨_, _, hxc_mem, hxb_mem, hxc_lt, hxb_lt, fun f hf => ?_⟩
    rw [hxc_eq]
    exact multilinearExt_swap_le_max hf hx.1 (mem_matroidPolytope_le_one hx) hij
      (neg_nonpos.mpr hc_pos.le) hb_pos.le
  · -- Case 1: no tight set contains any fractional coordinate; move a single coordinate `i`.
    rw [Finset.not_nonempty_iff_eq_empty] at htwf
    obtain ⟨i, hifrac⟩ := hfrac
    have hnot_tight : ∀ S : Finset ι, i ∈ S → S ∉ tightSets M x := fun S hiS hS => by
      have hmem : S ∈ tightWithFrac := Finset.mem_filter.mpr
        ⟨hS, ⟨i, Finset.mem_inter.mpr ⟨hiS, hifrac⟩⟩⟩
      simp [htwf] at hmem
    set fam : Finset (Finset ι) := Finset.univ.filter fun S : Finset ι => i ∈ S
    have hfam_ne : fam.Nonempty := ⟨{i}, by simp [fam]⟩
    let slack (S : Finset ι) : β := (matroidRk M S : β) - ∑ k ∈ S, x k
    have hslack_pos : ∀ S ∈ fam, 0 < slack S := fun S hS => by
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      have hne : ∑ k ∈ S, x k ≠ (matroidRk M S : β) :=
        fun heq => hnot_tight S hiS (mem_tightSets.mpr heq)
      exact sub_pos.mpr (lt_of_le_of_ne (hx.2 S) hne)
    set b := fam.inf' hfam_ne slack
    obtain ⟨Sstar, hSstar_mem, hSstar_eq⟩ := Finset.exists_mem_eq_inf' hfam_ne slack
    have hb_eq_slack : b = slack Sstar := hSstar_eq
    have hb_pos : 0 < b := hb_eq_slack ▸ hslack_pos Sstar hSstar_mem
    have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm (mem_fracCoords.mp hifrac).1)
    set x_down := Function.update x i 0
    set x_up := Function.update x i (x i + b)
    have hsum_upd : ∀ (t : β) (S : Finset ι),
        ∑ k ∈ S, Function.update x i t k =
          (∑ k ∈ S, x k) + (if i ∈ S then t - x i else 0) := by
      intro t S
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte]
        rw [← Finset.add_sum_erase S (Function.update x i t) hiS,
          ← Finset.add_sum_erase S x hiS, Function.update_self]
        have heq : ∑ k ∈ S.erase i, Function.update x i t k = ∑ k ∈ S.erase i, x k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 t x
        rw [heq]; ring
      · simp only [hiS, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl fun k hk =>
          Function.update_of_ne (fun h : k = i => hiS (h ▸ hk)) t x
    have hdown_mem : x_down ∈ matroidPolytope M := by
      refine ⟨fun k => ?_, fun S => ?_⟩
      · by_cases hki : k = i
        · subst hki; simp [x_down]
        · simp [x_down, Function.update_of_ne hki, hx.1 k]
      · rw [hsum_upd 0 S]
        split_ifs <;> linarith [hx.2 S, hx.1 i]
    have hup_mem : x_up ∈ matroidPolytope M := by
      refine ⟨fun k => ?_, fun S => ?_⟩
      · by_cases hki : k = i
        · subst hki; simp only [x_up, Function.update_self]; linarith
        · simp [x_up, Function.update_of_ne hki, hx.1 k]
      · rw [hsum_upd (x i + b) S]
        split_ifs with hiS
        · have hbm : b ≤ slack S :=
            Finset.inf'_le slack (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩)
          linarith
        · linarith [hx.2 S]
    have htight_sub_upd : ∀ t : β, tightSets M x ⊆ tightSets M (Function.update x i t) := by
      intro t S hS
      have hiS : i ∉ S := fun hiS => hnot_tight S hiS hS
      rw [mem_tightSets, hsum_upd t S]
      simp only [hiS, ↓reduceIte, add_zero]
      exact mem_tightSets.mp hS
    have hfrac_sub_upd : ∀ t : β, fracCoords (Function.update x i t) ⊆ fracCoords x := by
      intro t k hk
      by_cases hki : k = i
      · exact hki ▸ hifrac
      · rw [mem_fracCoords] at hk ⊢
        simpa [Function.update_of_ne hki] using hk
    have hdown_lt : pipageMeasure M x_down < pipageMeasure M x := by
      change (fracCoords x_down).card + (Fintype.card (Finset ι) - (tightSets M x_down).card) <
        (fracCoords x).card + (Fintype.card (Finset ι) - (tightSets M x).card)
      have hi_not : i ∉ fracCoords x_down := by rw [mem_fracCoords]; simp [x_down]
      have hssub : fracCoords x_down ⊂ fracCoords x :=
        (Finset.ssubset_iff_of_subset (hfrac_sub_upd 0)).mpr ⟨i, hifrac, hi_not⟩
      have h1 := Finset.card_lt_card hssub
      have h2 : (tightSets M x).card ≤ (tightSets M x_down).card :=
        Finset.card_le_card (htight_sub_upd 0)
      have h3 : (tightSets M x_down).card ≤ Fintype.card (Finset ι) := Finset.card_le_univ _
      omega
    have hup_lt : pipageMeasure M x_up < pipageMeasure M x := by
      change (fracCoords x_up).card + (Fintype.card (Finset ι) - (tightSets M x_up).card) <
        (fracCoords x).card + (Fintype.card (Finset ι) - (tightSets M x).card)
      have hiS : i ∈ Sstar := (Finset.mem_filter.mp hSstar_mem).2
      have hSstar_in : Sstar ∈ tightSets M x_up := by
        rw [mem_tightSets, hsum_upd (x i + b) Sstar]
        simp only [hiS, ↓reduceIte, hb_eq_slack, slack]
        ring
      have hssub : tightSets M x ⊂ tightSets M x_up :=
        (Finset.ssubset_iff_of_subset (htight_sub_upd (x i + b))).mpr
          ⟨Sstar, hSstar_in, hnot_tight Sstar hiS⟩
      have h1 : (fracCoords x_up).card ≤ (fracCoords x).card :=
        Finset.card_le_card (hfrac_sub_upd (x i + b))
      have h2 := Finset.card_lt_card hssub
      have h3 : (tightSets M x_up).card ≤ Fintype.card (Finset ι) := Finset.card_le_univ _
      omega
    refine ⟨x_down, x_up, hdown_mem, hup_mem, hdown_lt, hup_lt, fun f _ => ?_⟩
    have hd : multilinearExt f x_down = multilinearExt f x + (0 - x i) * multilinearPartial f x i :=
      multilinearExt_update_eq_add f x i 0
    have hu : multilinearExt f x_up =
        multilinearExt f x + (x i + b - x i) * multilinearPartial f x i :=
      multilinearExt_update_eq_add f x i (x i + b)
    by_cases hgrad : 0 ≤ multilinearPartial f x i
    · exact le_max_of_le_right (by rw [hu]; nlinarith)
    · exact le_max_of_le_left (by rw [hd]; nlinarith)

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
  | case1 x hx hfrac h x₁ x₂ hspec hle ih => exact ih
  | case2 x hx hfrac h x₁ x₂ hspec hlt ih => exact ih
  | case3 x hx hfrac =>
    rw [indep_iff_matroidRk_eq_card]
    have hsumI : ∑ i ∈ onesSet x, x i = ((onesSet x).card : β) := by
      have : ∑ i ∈ onesSet x, x i = ∑ _i ∈ onesSet x, (1 : β) :=
        Finset.sum_congr rfl fun i hi => mem_onesSet.mp hi
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : (onesSet x).card ≤ matroidRk M (onesSet x) := by
      have h := hx.2 (onesSet x)
      rw [hsumI] at h
      exact Nat.cast_le.mp h
    exact Nat.le_antisymm (matroidRk_le_card M (onesSet x)) hle

private theorem multilinearExt_le_pipageRoundAux {f : Finset ι → β} (hf : IsSubmodular f)
    (M : Matroid ι) (x : ι → β) (hx : x ∈ matroidPolytope M) :
    multilinearExt f x ≤ f (pipageRoundAux f M x hx) := by
  fun_induction pipageRoundAux f M x hx with
  | case1 x hx hfrac h x₁ x₂ hspec hle ih =>
    have hmax := hspec.2.2.2.2 f hf
    rw [max_eq_right hle] at hmax
    exact hmax.trans ih
  | case2 x hx hfrac h x₁ x₂ hspec hlt ih =>
    have hmax := hspec.2.2.2.2 f hf
    rw [max_eq_left (le_of_not_ge hlt)] at hmax
    exact hmax.trans ih
  | case3 x hx hfrac =>
    have hx_ind : x = Set.indicator ((onesSet x : Finset ι) : Set ι) (1 : ι → β) := by
      ext i
      have hnot : i ∉ fracCoords x := fun hi => hfrac ⟨i, hi⟩
      rw [mem_fracCoords] at hnot
      by_cases h1 : x i = 1
      · have hi : i ∈ onesSet x := mem_onesSet.mpr h1
        simp [Set.indicator_of_mem, hi, h1]
      · have h0 : x i = 0 := by tauto
        have hi : i ∉ onesSet x := fun hm => h1 (mem_onesSet.mp hm)
        simp [Set.indicator_of_notMem, hi, h0]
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
