/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Order.BigOperators.Expect
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Conditional Uniform Distributions on Finite Subsets and Rejection Resampling

This module proves finite-subset uniformity and density-bound lemmas for `PMF.uniformOfFinset` and
`PMF.uniformOfFintype`:

* `Cslib.Probability.PMF.unifOn_rehash_eq`: starting from a uniform draw on `E_prev`, keeping the
  sample when it lies in `E_curr ⊆ E_prev` and rejection-sampling uniformly from `E_curr` on
  `E_prev \ E_curr` yields the exact uniform distribution `PMF.uniformOfFinset E_curr`.
* `Cslib.Probability.PMF.uniformOfFinset_le_mul_uniformOfFintype`: when `|Θ| ≤ c * |E|`, the
  conditional uniform distribution on `E` is pointwise bounded by `c * PMF.uniformOfFintype Θ`.
* `Cslib.Probability.PMF.uniformOfFinset_le_two_mul_uniformOfFintype`: the `c = 2` specialization.
* `Cslib.Probability.PMF.sum_uniformOfFinset_le_mul_uniformOfFintype`: when `|Θ| ≤ c * |E|`, the
  expectation of a nonnegative function under `PMF.uniformOfFinset E` is at most `c` times its
  expectation under `PMF.uniformOfFintype Θ`.
* `Cslib.Probability.PMF.card_le_two_mul_card_of_uniformOfFintype_compl_le_half`: if `{θ | θ ∉ E}`
  has uniform probability mass at most `1 / 2`, then `|Θ| ≤ 2 * |E|` and `E` is nonempty.
* `Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const`: any `PMF Θ` taking a constant value
  on a nonempty finset `E` and `0` outside `E` equals `PMF.uniformOfFinset E`.
* `Cslib.Probability.PMF.uniformOfFinset_bind_le_uniformOfFintype`: binding a `[0, 1]` Boolean
  experiment over a nonempty subset `s` has `true`-mass at most over the full space when every
  element outside `s` succeeds with probability `1`.
* `Cslib.Probability.PMF.uniformOfFintype_units_bind_le_uniformOfFintype`: finite-field
  specialization comparing uniform draws over `Fˣ` and `F` when `f 0 true = 1`.
-/

public section

namespace Cslib.Probability.PMF

open scoped BigOperators ENNReal

/-- **Conditional-uniform subset resampling identity**:
If `E_curr ⊆ E_prev` are nonempty finite sets, then starting from a sample drawn uniformly from
`E_prev`, keeping the sample when it lies in `E_curr` and rejection-sampling uniformly from `E_curr`
when it lies in `E_prev \ E_curr` produces the exact uniform distribution on `E_curr`:
`1 / |E_prev| + ((|E_prev| - |E_curr|) / |E_prev|) * (1 / |E_curr|) = 1 / |E_curr|`. -/
theorem unifOn_rehash_eq {Θ : Type*} [DecidableEq Θ] {E_prev E_curr : Finset Θ}
    (hsub : E_curr ⊆ E_prev) (hprev : E_prev.Nonempty) (hcurr : E_curr.Nonempty) :
    (PMF.uniformOfFinset E_prev hprev).bind
      (fun θ => if θ ∈ E_curr then PMF.pure θ else PMF.uniformOfFinset E_curr hcurr) =
      PMF.uniformOfFinset E_curr hcurr := by
  refine bind_pure_or_resample_eq (E_curr : Set Θ)
    (c := (E_curr.card : ℝ≥0∞) * (E_prev.card : ℝ≥0∞)⁻¹) fun θ => ?_
  by_cases hθ : θ ∈ E_curr
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hθ),
      PMF.uniformOfFinset_apply, ite_eq_left (hsub hθ),
      PMF.uniformOfFinset_apply, ite_eq_left hθ, mul_right_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcurr.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  · simp [PMF.uniformOfFinset_apply, hθ]

/-- Whenever `|Θ| ≤ c * |E|`, the conditional uniform distribution `PMF.uniformOfFinset E`
is pointwise bounded by `c * PMF.uniformOfFintype Θ`. -/
theorem uniformOfFinset_le_mul_uniformOfFintype {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    {E : Finset Θ} (hE : E.Nonempty) {c : ℕ} (hcard : Fintype.card Θ ≤ c * E.card) (θ : Θ) :
    PMF.uniformOfFinset E hE θ ≤ (c : ℝ≥0∞) * PMF.uniformOfFintype Θ θ := by
  classical
  rw [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply]
  split_ifs with hθ
  · rw [← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr hE.card_ne_zero) (ENNReal.natCast_ne_top _)]
    exact_mod_cast hcard.trans_eq (mul_comm _ _)
  · exact bot_le

/-- Whenever `|Θ| ≤ 2 * |E|`, the conditional uniform distribution `PMF.uniformOfFinset E`
is pointwise bounded by `2 * PMF.uniformOfFintype Θ`. -/
theorem uniformOfFinset_le_two_mul_uniformOfFintype {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    {E : Finset Θ} (hE : E.Nonempty) (hcard : Fintype.card Θ ≤ 2 * E.card) (θ : Θ) :
    PMF.uniformOfFinset E hE θ ≤ 2 * PMF.uniformOfFintype Θ θ := by
  simpa only [Nat.cast_ofNat] using uniformOfFinset_le_mul_uniformOfFintype hE hcard θ

/-- Whenever `|Θ| ≤ c * |E|`, the expectation of a nonnegative function under
`PMF.uniformOfFinset E` is at most `c` times its expectation under `PMF.uniformOfFintype Θ`. -/
theorem sum_uniformOfFinset_le_mul_uniformOfFintype {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    {E : Finset Θ} (hE : E.Nonempty) {c : ℕ} (hcard : Fintype.card Θ ≤ c * E.card)
    (G : Θ → ℝ) (hG : ∀ θ, 0 ≤ G θ) :
    ∑ θ : Θ, (PMF.uniformOfFinset E hE θ).toReal * G θ ≤
      (c : ℝ) * ∑ θ : Θ, (PMF.uniformOfFintype Θ θ).toReal * G θ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hG θ)
  ennreal_to_real using uniformOfFinset_le_mul_uniformOfFintype hE hcard θ

/-- If the complement of `E : Finset Θ` has uniform probability mass at most `1 / 2` in a nonempty
finite space `Θ`, then `|Θ| ≤ 2 * |E|` and `E` is nonempty. -/
theorem card_le_two_mul_card_of_uniformOfFintype_compl_le_half {Θ : Type*} [Fintype Θ]
    [Nonempty Θ] {E : Finset Θ}
    (hprob : (PMF.uniformOfFintype Θ).toOuterMeasure {θ : Θ | θ ∉ E} ≤ 1 / 2) :
    Fintype.card Θ ≤ 2 * E.card ∧ E.Nonempty := by
  classical
  have hfilter : (Finset.univ.filter (· ∈ {θ : Θ | θ ∉ E})).card = Fintype.card Θ - E.card := by
    have hset : Finset.univ.filter (· ∈ {θ : Θ | θ ∉ E}) = Finset.univ \ E := by
      ext θ
      simp
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ]
  rw [toOuterMeasure_uniformOfFintype, hfilter, ← div_eq_mul_inv,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)] at hprob
  have hnat : (Fintype.card Θ - E.card) * 2 ≤ Fintype.card Θ := by exact_mod_cast hprob
  have hΘ_pos : 0 < Fintype.card Θ := Fintype.card_pos
  exact ⟨by omega, Finset.card_pos.mp (by omega)⟩

/-- Any probability mass function `ν : PMF Θ` that takes a constant value `c` on a nonempty finset
`E` and `0` outside `E` equals `PMF.uniformOfFinset E hE`. -/
theorem pmf_eq_uniformOfFinset_of_ite_const {Θ : Type*} [DecidableEq Θ]
    {ν : PMF Θ} {E : Finset Θ} (hE : E.Nonempty) {c : ℝ≥0∞}
    (hν : ∀ θ, ν θ = if θ ∈ E then c else 0) :
    ν = PMF.uniformOfFinset E hE := by
  have h1 : c * E.card = 1 := by
    rw [← ν.tsum_coe, tsum_eq_sum (s := E)]
    · simp [hν, mul_comm]
    · intro θ hθ
      simp [hν θ, hθ]
  have hc : c = (E.card : ℝ≥0∞)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left h1
  ext θ
  rw [hν θ, hc, PMF.uniformOfFinset_apply]
  split_ifs <;> rfl

/-- Conditioning a uniform sample on membership in a nonempty subset increases the
average of a score in `[0, 1]` by at most the excluded probability. -/
theorem expect_finset_le_expect_add_compl {α : Type*} [Fintype α] [Nonempty α]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (h₀ : ∀ a, 0 ≤ f a) (h₁ : ∀ a, f a ≤ 1) :
    (𝔼 a ∈ s, f a) ≤ (𝔼 a, f a) + ((uniformOfFintype α).toOuterMeasure {a | a ∉ s}).toReal := by
  classical
  have hcard : s.card ≤ Fintype.card α := Finset.card_le_univ s
  have hs0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hα0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hle := Finset.expect_le hs (fun a _ => h₁ a)
  have hsum : ∑ a ∈ s, f a ≤ ∑ a, f a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => h₀ a
  have hfilter : Finset.univ.filter (fun a : α => a ∉ s) = Finset.univ \ s := by
    ext a
    simp
  rw [toOuterMeasure_uniformOfFintype_toReal]
  change (𝔼 a ∈ s, f a) ≤ (𝔼 a, f a) +
    ((Finset.univ.filter (fun a : α => a ∉ s)).card : ℝ) / Fintype.card α
  rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
    Nat.cast_sub hcard]
  have hdiff : (0 : ℝ) ≤ (Fintype.card α - s.card : ℝ) / Fintype.card α := by
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hcard)) hα0.le
  rw [Finset.expect_eq_sum_div_card] at hle
  rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  calc
    _ = (∑ a ∈ s, f a) / (Fintype.card α : ℝ) +
          ((∑ a ∈ s, f a) / s.card) * (((Fintype.card α : ℝ) - s.card) / Fintype.card α) := by
      field_simp [hs0.ne', hα0.ne']
      ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hsum hα0.le)
      (mul_le_of_le_one_left hdiff hle)

/-- **Subset-vs-ambient average bound when the complement succeeds with probability `1`**: for any
nonempty finset `s : Finset α` and Boolean experiment `f : α → PMF Bool` satisfying
`∀ a ∉ s, f a true = 1`, drawing from `PMF.uniformOfFinset s hs` succeeds with probability at most
drawing from `PMF.uniformOfFintype α`. -/
theorem uniformOfFinset_bind_le_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    {s : Finset α} (hs : s.Nonempty) (f : α → PMF Bool)
    (hcompl : ∀ a, a ∉ s → f a true = 1) :
    ((PMF.uniformOfFinset s hs).bind f) true ≤ ((PMF.uniformOfFintype α).bind f) true := by
  classical
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply,
    ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  set S : ℝ≥0∞ := ∑ a ∈ s, f a true
  set c : ℕ := (Finset.univ \ s).card
  have hcard : s.card + c = Fintype.card α := by
    dsimp only [c]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]
    exact Nat.add_sub_of_le (Finset.card_le_univ s)
  have hsum : ∑ a : α, f a true = S + (c : ℝ≥0∞) := by
    rw [← Finset.sum_add_sum_compl s (fun a => f a true)]
    congr 1
    calc ∑ a ∈ sᶜ, f a true
        = ∑ a ∈ Finset.univ \ s, (1 : ℝ≥0∞) := by
            refine Finset.sum_congr (by ext a; simp) fun a ha => ?_
            exact hcompl a (Finset.mem_sdiff.mp ha).2
      _ = (c : ℝ≥0∞) := by simp [c]
  have hSle : S ≤ (s.card : ℝ≥0∞) :=
    (Finset.sum_le_sum fun a _ => PMF.coe_le_one (f a) true).trans_eq (by simp)
  rw [hsum, ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul,
    ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hs.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← hcard, Nat.cast_add, mul_add, add_mul, mul_comm (c : ℝ≥0∞)]
  gcongr

/-- **Finite-field units-vs-ambient average bound**: for any finite field `F` and Boolean
experiment `f : F → PMF Bool` satisfying `f 0 true = 1`, drawing uniformly from `Fˣ` succeeds with
probability at most drawing uniformly from `F`. -/
theorem uniformOfFintype_units_bind_le_uniformOfFintype {F : Type*} [Field F] [Fintype F]
    [Fintype Fˣ] (f : F → PMF Bool) (h0 : f 0 true = 1) :
    ((PMF.uniformOfFintype Fˣ).bind fun u => f (u : F)) true ≤
      ((PMF.uniformOfFintype F).bind f) true := by
  classical
  let s : Finset F := Finset.univ.erase 0
  have hs : s.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  let e : Fˣ ≃ s :=
    { toFun := fun u => ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩⟩
      invFun := fun x => Units.mk0 x.val (Finset.mem_erase.mp x.property).1
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hlaw : (PMF.uniformOfFintype Fˣ).bind (fun u => f (u : F)) =
      (PMF.uniformOfFinset s hs).bind f := by
    change (PMF.uniformOfFintype Fˣ).bind (f ∘ Units.val) = _
    rw [← PMF.bind_map, show (Units.val : Fˣ → F) = Subtype.val ∘ e from rfl,
      ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_finset_map_val]
  rw [hlaw]
  exact uniformOfFinset_bind_le_uniformOfFintype hs f fun a ha => by
    obtain rfl : a = 0 := by simpa [s] using ha
    exact h0

end Cslib.Probability.PMF
