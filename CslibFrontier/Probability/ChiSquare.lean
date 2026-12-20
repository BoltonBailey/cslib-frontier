/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing

/-!
# Chi-square divergence for discrete distributions

The Pearson `χ²` divergence `χ²(p ‖ q)` of `p : PMF α` with respect to reference distribution
`q : PMF α` (corresponding to `exp(D₂(p ‖ q)) - 1`, where `D₂` is Rényi divergence of order `2`):
* `echiSquare p q : ℝ≥0∞` equals `∑' a, ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a`,
  so it is `⊤` whenever `p.support` is not contained in `q.support` (on finite types).
* `chiSquare p q : ℝ` is `(echiSquare p q).toReal`. Real-valued upper bounds and identities
  state `p.support ⊆ q.support` explicitly so off-support terms cannot silently vanish via
  `x / 0 = 0`.

Note that the reference/denominator distribution `q` is the **second** argument, matching
`MeasureTheory.InformationTheory.klDiv p.toMeasure q.toMeasure`.

## Main definitions

* `Cslib.Probability.PMF.echiSquare`: extended `ℝ≥0∞`-valued `χ²` divergence `χ²(p ‖ q)`.
* `Cslib.Probability.PMF.chiSquare`: real-valued `χ²` divergence `(echiSquare p q).toReal`.

## Main results

* `Cslib.Probability.PMF.echiSquare_ne_top_iff`: `echiSquare p q ≠ ⊤ ↔ p.support ⊆ q.support`.
* `Cslib.Probability.PMF.chiSquare_eq_sum`, `chiSquare_eq_sum_div_sub_one`,
  `one_add_chiSquare_eq_sum`: standard finite-sum formulas when `p.support ⊆ q.support`.
* `Cslib.Probability.PMF.one_add_echiSquare_pi`, `one_add_chiSquare_pi`,
  `one_add_echiSquare_iid`, `one_add_chiSquare_iid`: product and `iid` tensorization
  `1 + χ²(p^{\otimes n} ‖ q^{\otimes n}) = (1 + χ²(p ‖ q)) ^ n`.
* `Cslib.Probability.PMF.ofReal_four_mul_dist_sq_le_echiSquare`, `dist_le_sqrt_chiSquare_div_two`,
  `tvDist_le_sqrt_chiSquare`, `closeTo_of_echiSquare_le`: `TV ≤ √(χ²) / 2` (for half-`L¹` `dist`,
  full-`L¹` `tvDist`, and countable `CloseTo`).
* `Cslib.Probability.PMF.echiSquare_eq_efDiv`: identification as a Csiszár `f`-divergence.
* `Cslib.Probability.PMF.echiSquare_bind_le`, `chiSquare_bind_le`, `chiSquare_map_le`:
  data processing via `FDivergence`.
* `Cslib.Probability.PMF.one_add_chiSquare_bind_eq`, `one_add_chiSquare_bind_iid_eq`:
  the mixture second-moment identity (`Ingster` / `Le Cam`).
* `Cslib.Probability.PMF.exp_neg_half_sum_mul_log_div_le_bhattacharyya`:
  the classical overlap bounds the exponential of minus half the divergence.
* `Cslib.Probability.PMF.two_mul_hellingerSq_le_toReal_klDiv`,
  `toReal_klDiv_le_log_one_add_chiSquare`, `toReal_klDiv_le_chiSquare`,
  `two_mul_hellingerSq_le_chiSquare`: comparison hierarchy `2 h² ≤ KL ≤ log(1 + χ²) ≤ χ²`.

## References

* [Alexandre B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Springer,
  2009, Section 2.4.
* [Clément L. Canonne, *Topics and Techniques in Distribution Testing*][Canonne2022], Foundations
  and Trends in Communications and Information Theory, 2022; locators checked against the
  author-hosted draft (March 10, 2024): Appendix B (Definition B.1, `(B.2)`, `(B.5)`, Lemmas B.2
  and B.5) and Section 3.1 (Lemma 3.1 and `(3.10)`).
-/

public section

namespace Cslib.Probability.PMF

open Finset MeasureTheory InformationTheory
open scoped BigOperators Cslib.Probability.PMF ENNReal

variable {α β θ ι : Type*}

private lemma apply_eq_zero_of_support {p q : PMF α} (h : p.support ⊆ q.support) {a : α}
    (ha : q a = 0) : p a = 0 :=
  (PMF.apply_eq_zero_iff p a).mpr fun hap => (PMF.apply_eq_zero_iff q a).mp ha (h hap)

private lemma finset_prod_sq_div (s : Finset ι) (f g : ι → ℝ≥0∞)
    (hg : ∀ i ∈ s, g i ≠ ⊤) :
    (∏ i ∈ s, f i) ^ 2 / ∏ i ∈ s, g i = ∏ i ∈ s, f i ^ 2 / g i := by
  classical
  by_cases hfz : ∃ i ∈ s, f i = 0
  · obtain ⟨i, hi, hfi⟩ := hfz
    rw [Finset.prod_eq_zero hi hfi, zero_pow two_ne_zero, ENNReal.zero_div,
      Finset.prod_eq_zero hi (by simp [hfi])]
  · push Not at hfz
    by_cases hgz : ∃ i ∈ s, g i = 0
    · obtain ⟨i, hi, hgi⟩ := hgz
      rw [Finset.prod_eq_zero hi hgi,
        ENNReal.div_zero (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr hfz)),
        ← Finset.mul_prod_erase _ _ hi, hgi, ENNReal.div_zero (pow_ne_zero 2 (hfz i hi)),
        ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun j hj =>
          mt ENNReal.div_eq_zero_iff.mp (not_or.mpr
            ⟨pow_ne_zero 2 (hfz j (Finset.mem_of_mem_erase hj)),
              hg j (Finset.mem_of_mem_erase hj)⟩))]
    · push Not at hgz
      rw [← Finset.prod_pow, div_eq_mul_inv,
        ENNReal.prod_inv_distrib fun i hi _ _ _ => .inl (hgz i hi), ← Finset.prod_mul_distrib]
      simp_rw [div_eq_mul_inv]

private lemma echiTerm_eq_top {p q : PMF α} {a : α} (hpa : p a ≠ 0) (hqa : q a = 0) :
    ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a = ⊤ := by
  rw [hqa, ENNReal.toReal_zero, sub_zero,
    ENNReal.div_zero
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (ENNReal.toReal_pos hpa (p.apply_ne_top a)))).ne']

/-- Extended Pearson `χ²` divergence of `p` with respect to `q`, valued in `ℝ≥0∞`.
It equals `∑' a, (p a - q a)² / q a` when `p.support ⊆ q.support`, and `⊤` otherwise (on finite
types). -/
noncomputable def echiSquare (p q : PMF α) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a

/-- Real-valued Pearson `χ²` divergence `(echiSquare p q).toReal` of `p` with respect to `q`.
Real-valued theorems assume `p.support ⊆ q.support` so off-support mass cannot be dropped via
`toReal ⊤ = 0`. -/
noncomputable def chiSquare (p q : PMF α) : ℝ :=
  (echiSquare p q).toReal

theorem echiSquare_eq_tsum (p q : PMF α) :
    echiSquare p q = ∑' a, ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a := by
  rfl

@[simp]
theorem echiSquare_self (p : PMF α) : echiSquare p p = 0 := by
  simp [echiSquare]

theorem chiSquare_nonneg (p q : PMF α) : 0 ≤ chiSquare p q :=
  ENNReal.toReal_nonneg

@[simp]
theorem chiSquare_self (p : PMF α) : chiSquare p p = 0 := by
  simp [chiSquare]

theorem echiSquare_ne_top_iff [Finite α] {p q : PMF α} :
    echiSquare p q ≠ ⊤ ↔ p.support ⊆ q.support := by
  let := Fintype.ofFinite α
  rw [echiSquare, tsum_fintype, ne_eq, ENNReal.sum_eq_top]
  refine ⟨fun h a hap => by_contra fun haq => h ⟨a, Finset.mem_univ _, ?_⟩, fun h ⟨a, _, ha⟩ => ?_⟩
  · exact echiTerm_eq_top ((PMF.mem_support_iff p a).mp hap) ((PMF.apply_eq_zero_iff q a).mpr haq)
  · by_cases haq : q a = 0
    · simp [haq, apply_eq_zero_of_support h haq] at ha
    · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top haq ha

theorem echiSquare_eq_top_iff [Finite α] {p q : PMF α} :
    echiSquare p q = ⊤ ↔ ¬ p.support ⊆ q.support := by
  simpa using not_congr (@echiSquare_ne_top_iff α _ p q)

theorem echiSquare_eq_ofReal [Finite α] {p q : PMF α} (h : p.support ⊆ q.support) :
    echiSquare p q = ENNReal.ofReal (chiSquare p q) := by
  rw [chiSquare, ENNReal.ofReal_toReal (echiSquare_ne_top_iff.mpr h)]

theorem chiSquare_eq_sum [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    chiSquare p q = ∑ a, ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
  rw [chiSquare, echiSquare, tsum_fintype, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp
    (by simpa only [echiSquare, tsum_fintype] using echiSquare_ne_top_iff.mpr h))]
  ennreal_to_real

theorem chiSquare_eq_sum_div_sub_one [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    chiSquare p q = (∑ a, (p a).toReal ^ 2 / (q a).toReal) - 1 := by
  rw [chiSquare_eq_sum h]
  have hpt (a : α) : ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal =
      (p a).toReal ^ 2 / (q a).toReal - 2 * (p a).toReal + (q a).toReal := by
    by_cases ha : q a = 0
    · simp [ha, apply_eq_zero_of_support h ha]
    · have := (ENNReal.toReal_pos ha (q.apply_ne_top a)).ne'
      field_simp; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal]
  ring

theorem one_add_chiSquare_eq_sum [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    1 + chiSquare p q = ∑ a, (p a).toReal ^ 2 / (q a).toReal := by
  linarith [chiSquare_eq_sum_div_sub_one h]

/-- Identification of extended `χ²` divergence as a Csiszár `f`-divergence with generator
`chiSquareGen` and recession slope `⊤`. -/
theorem echiSquare_eq_efDiv (p q : PMF α) :
    echiSquare p q = efDiv chiSquareGen ⊤ p q := by
  rw [echiSquare, efDiv_eq_tsum]
  refine tsum_congr fun a => ?_
  rcases eq_or_ne (q a) 0 with hqa | hqa
  · rcases eq_or_ne (p a) 0 with hpa | hpa
    · simp [hqa, hpa]
    · rw [echiTerm_eq_top hpa hqa, hqa, efDivTerm_zero_right, ENNReal.top_mul hpa]
  · rw [efDivTerm_of_ne_zero _ _ hqa, chiSquareGen]
    have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
    have hqa_top := q.apply_ne_top a
    have hsub : ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal =
        (q a).toReal * ((p a).toReal / (q a).toReal - 1) ^ 2 := by
      field_simp [hq_pos.ne']
    ennreal_to_real using hsub

theorem echiSquare_eq_zero_iff {p q : PMF α} : echiSquare p q = 0 ↔ p = q := by
  rw [echiSquare_eq_efDiv]
  exact efDiv_eq_zero_iff isFDivGen_chiSquareGen.nonneg (by simp [chiSquareGen])
    (fun t _ ht => by simpa [chiSquareGen, sub_eq_zero] using ht) p q

theorem chiSquare_eq_zero_iff [Finite α] {p q : PMF α} (h : p.support ⊆ q.support) :
    chiSquare p q = 0 ↔ p = q := by
  rw [chiSquare, ENNReal.toReal_eq_zero_iff, or_iff_left (echiSquare_ne_top_iff.mpr h),
    echiSquare_eq_zero_iff]

theorem one_add_echiSquare_eq_tsum (p q : PMF α) :
    1 + echiSquare p q = ∑' a, p a ^ 2 / q a := by
  have hpt (a : α) :
      ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a + 2 * p a =
        p a ^ 2 / q a + q a := by
    rcases eq_or_ne (q a) 0 with hqa | hqa
    · rcases eq_or_ne (p a) 0 with hpa | hpa
      · simp [hqa, hpa]
      · rw [echiTerm_eq_top hpa hqa, hqa, ENNReal.div_zero (pow_ne_zero 2 hpa), top_add, top_add]
    · have hq_pos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hpa_top := p.apply_ne_top a
      have hqa_top := q.apply_ne_top a
      have halg : ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal + 2 * (p a).toReal =
          (p a).toReal ^ 2 / (q a).toReal + (q a).toReal := by
        field_simp [hq_pos.ne']
        ring
      ennreal_to_real using halg
  have hsum : (1 + echiSquare p q) + 1 = (∑' a, p a ^ 2 / q a) + 1 := by
    calc (1 + echiSquare p q) + 1
        = echiSquare p q + 2 := by rw [add_comm 1 (echiSquare p q), add_assoc, one_add_one_eq_two]
      _ = ∑' a, (ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a + 2 * p a) := by
            rw [tsum_add, ENNReal.tsum_mul_left, p.tsum_coe, mul_one, echiSquare]
      _ = ∑' a, (p a ^ 2 / q a + q a) := tsum_congr hpt
      _ = (∑' a, p a ^ 2 / q a) + 1 := by rw [tsum_add, q.tsum_coe]
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum

/-- Multiplicative tensorization of `1 + echiSquare` over finite independent products, valid
without any support assumption. -/
theorem one_add_echiSquare_pi [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p q : ∀ i, PMF (α i)) :
    1 + echiSquare (pi p) (pi q) = ∏ i, (1 + echiSquare (p i) (q i)) := by
  let (i : ι) := Fintype.ofFinite (α i)
  classical
  simp_rw [one_add_echiSquare_eq_tsum, tsum_fintype, Fintype.prod_sum, pi_apply]
  exact Finset.sum_congr rfl fun u _ => finset_prod_sq_div Finset.univ
    (fun i => p i (u i)) (fun i => q i (u i)) (fun i _ => (q i).apply_ne_top _)

/-- Tensorization of `1 + chiSquare` over finite independent products:
`1 + χ²(pi p ‖ pi q) = ∏ i, (1 + χ²(p i ‖ q i))`. -/
theorem one_add_chiSquare_pi [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p q : ∀ i, PMF (α i)) (h : ∀ i, (p i).support ⊆ (q i).support) :
    1 + chiSquare (pi p) (pi q) = ∏ i, (1 + chiSquare (p i) (q i)) := by
  have hpi : (pi p).support ⊆ (pi q).support := fun u hu =>
    (mem_support_pi_iff _ _).mpr fun i => h i ((mem_support_pi_iff _ _).mp hu i)
  have hE := one_add_echiSquare_pi p q
  have : echiSquare (pi p) (pi q) ≠ ∞ := echiSquare_ne_top_iff.mpr hpi
  have : ∀ i, echiSquare (p i) (q i) ≠ ∞ := fun i => echiSquare_ne_top_iff.mpr (h i)
  ennreal_to_real using hE

/-- Multiplicative tensorization of `1 + echiSquare` for `n` i.i.d. draws, valid even when `n = 0`
or supports are not contained. -/
theorem one_add_echiSquare_iid [Finite α] (p q : PMF α) (n : ℕ) :
    1 + echiSquare (iid p n) (iid q n) = (1 + echiSquare p q) ^ n := by
  rw [iid_eq_pi, iid_eq_pi, one_add_echiSquare_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Tensorization of `1 + chiSquare` for `n` i.i.d. draws:
`1 + χ²(iid p n ‖ iid q n) = (1 + χ²(p ‖ q)) ^ n`. -/
theorem one_add_chiSquare_iid [Finite α] {p q : PMF α} (h : p.support ⊆ q.support) (n : ℕ) :
    1 + chiSquare (iid p n) (iid q n) = (1 + chiSquare p q) ^ n := by
  rw [iid_eq_pi, iid_eq_pi, one_add_chiSquare_pi _ _ (fun _ => h), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Comparison between statistical distance and `χ²` divergence: `4 * (dist p q) ^ 2 ≤ χ²(p ‖ q)`
when `p.support ⊆ q.support`. -/
theorem four_mul_dist_sq_le_chiSquare [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    4 * dist p q ^ 2 ≤ chiSquare p q := by
  have hpt (a : α) : |(p a).toReal - (q a).toReal| =
      (|(p a).toReal - (q a).toReal| / Real.sqrt (q a).toReal) * Real.sqrt (q a).toReal := by
    by_cases ha : q a = 0
    · simp [ha, apply_eq_zero_of_support h ha]
    · exact (div_mul_cancel₀ _
        (Real.sqrt_pos.mpr (ENNReal.toReal_pos ha (q.apply_ne_top a))).ne').symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => |(p a).toReal - (q a).toReal| / Real.sqrt (q a).toReal)
    (fun a => Real.sqrt (q a).toReal)
  simp_rw [← hpt, div_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg, sum_toReal, mul_one,
    ← chiSquare_eq_sum h] at hcs
  exact (show 4 * dist p q ^ 2 = (∑ a, |(p a).toReal - (q a).toReal|) ^ 2 by
    rw [dist_eq]; ring).trans_le hcs

/-- Upper bound on half-`L¹` statistical distance via `χ²`:
`dist p q ≤ √(χ²(p ‖ q)) / 2` when `p.support ⊆ q.support`. -/
theorem dist_le_sqrt_chiSquare_div_two [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt (chiSquare p q) / 2 := by
  have hsq : dist p q ^ 2 ≤ chiSquare p q / 4 := by linarith [four_mul_dist_sq_le_chiSquare h]
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_div (chiSquare_nonneg p q),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hle

/-- Unconditional extended inequality `ENNReal.ofReal (4 * dist p q ^ 2) ≤ echiSquare p q`. -/
theorem ofReal_four_mul_dist_sq_le_echiSquare [Fintype α] (p q : PMF α) :
    ENNReal.ofReal (4 * dist p q ^ 2) ≤ echiSquare p q := by
  by_cases h : p.support ⊆ q.support
  · exact echiSquare_eq_ofReal h ▸ ENNReal.ofReal_le_ofReal (four_mul_dist_sq_le_chiSquare h)
  · simp [echiSquare_eq_top_iff.mpr h]

/-- Upper bound on Mathlib's full-`L¹` total variation distance via `χ²`:
`tvDist p q ≤ √(χ²(p ‖ q))` when `p.support ⊆ q.support`. -/
theorem tvDist_le_sqrt_chiSquare [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} (h : p.support ⊆ q.support) :
    MeasureTheory.tvDist p.toMeasure q.toMeasure ≤ Real.sqrt (chiSquare p q) := by
  let := Fintype.ofFinite α
  linarith [dist_le_sqrt_chiSquare_div_two h, dist_eq_tvDist_toMeasure_div_two p q]

/-- Countable `CloseTo` bound from extended `χ²` divergence without any finiteness assumption:
if `echiSquare p q ≤ ENNReal.ofReal c` with `0 ≤ c`, then
`CloseTo p q (ENNReal.ofReal (Real.sqrt c / 2))`. -/
theorem closeTo_of_echiSquare_le {p q : PMF α} {c : ℝ} (hc : 0 ≤ c)
    (h : echiSquare p q ≤ ENNReal.ofReal c) :
    CloseTo p q (ENNReal.ofReal (Real.sqrt c / 2)) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, echiSquare_eq_zero_iff] at h
    exact h ▸ (CloseTo.refl _).mono zero_le
  set lam : ℝ := Real.sqrt c
  have hlam : 0 < lam := Real.sqrt_pos.mpr hcpos
  have hlam_sq : lam ^ 2 = c := Real.sq_sqrt hc
  have hpt (a : α) :
      ENNReal.ofReal |(p a).toReal - (q a).toReal| ≤
        (ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a) / ENNReal.ofReal (2 * lam) +
          ENNReal.ofReal (lam / 2) * q a := by
    rcases eq_or_ne (q a) 0 with hqa | hqa
    · rcases eq_or_ne (p a) 0 with hpa | hpa
      · simp [hqa, hpa]
      · rw [echiTerm_eq_top hpa hqa, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add]
        exact le_top
    · have hqpos : 0 < (q a).toReal := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hreal : |(p a).toReal - (q a).toReal| ≤
          (((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal) / (2 * lam) +
            (lam / 2) * (q a).toReal := by
        rw [← sub_nonneg, show (((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal) / (2 * lam) +
            (lam / 2) * (q a).toReal - |(p a).toReal - (q a).toReal| =
            (|(p a).toReal - (q a).toReal| - lam * (q a).toReal) ^ 2 / (2 * lam * (q a).toReal) by
          conv_rhs => rw [sub_sq, sq_abs]
          field_simp [hqpos.ne', hlam.ne']
          ring]
        positivity
      have hqa_top := q.apply_ne_top a
      ennreal_to_real using hreal
  rw [closeTo_iff_tsum_tsub_le]
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp ?_
  calc
    2 * ∑' a, (p a - q a)
        = ∑' a, ENNReal.ofReal |(p a).toReal - (q a).toReal| := two_mul_tsum_tsub p q
    _ ≤ ∑' a, ((ENNReal.ofReal (((p a).toReal - (q a).toReal) ^ 2) / q a) /
            ENNReal.ofReal (2 * lam) + ENNReal.ofReal (lam / 2) * q a) := tsum_le_tsum hpt
    _ = echiSquare p q / ENNReal.ofReal (2 * lam) + ENNReal.ofReal (lam / 2) := by
          rw [tsum_add, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
          simp_rw [div_eq_mul_inv (b := ENNReal.ofReal (2 * lam)), ENNReal.tsum_mul_right,
            echiSquare]
    _ ≤ ENNReal.ofReal c / ENNReal.ofReal (2 * lam) + ENNReal.ofReal (lam / 2) := by gcongr
    _ = 2 * ENNReal.ofReal (lam / 2) := by
          have : c / (2 * lam) + lam / 2 = 2 * (lam / 2) := by
            field_simp [hlam.ne']; linarith [hlam_sq]
          ennreal_to_real using this

/-- Unconditional data processing inequality for extended `χ²` divergence under a Markov kernel,
specialized from `efDiv_bind_le`. -/
theorem echiSquare_bind_le (p q : PMF α) (kernel : α → PMF β) :
    echiSquare (p.bind kernel) (q.bind kernel) ≤ echiSquare p q := by
  rw [echiSquare_eq_efDiv, echiSquare_eq_efDiv]
  exact efDiv_bind_le isFDivGen_chiSquareGen p q kernel

/-- Data processing inequality for `χ²` divergence under a Markov kernel (real-valued). -/
theorem chiSquare_bind_le [Finite α] {p q : PMF α} (h : p.support ⊆ q.support)
    (kernel : α → PMF β) :
    chiSquare (p.bind kernel) (q.bind kernel) ≤ chiSquare p q :=
  ENNReal.toReal_mono (echiSquare_ne_top_iff.mpr h) (echiSquare_bind_le p q kernel)

/-- Data processing inequality for `χ²` divergence under a deterministic map. -/
theorem chiSquare_map_le [Finite α] {p q : PMF α} (h : p.support ⊆ q.support)
    (f : α → β) :
    chiSquare (p.map f) (q.map f) ≤ chiSquare p q := by
  simpa only [PMF.map, Function.comp_def] using chiSquare_bind_le h (fun a => PMF.pure (f a))

/-- Unconditional data processing inequality for extended `χ²` divergence under a
deterministic map. -/
theorem echiSquare_map_le (p q : PMF α) (f : α → β) :
    echiSquare (p.map f) (q.map f) ≤ echiSquare p q := by
  simpa only [PMF.map, Function.comp_def] using echiSquare_bind_le p q (fun a => PMF.pure (f a))

/-- **Mixture second-moment identity** (Ingster / Le Cam):
for a mixture `μ.bind K` and reference distribution `q` with `(K t).support ⊆ q.support` for all
`t ∈ μ.support`,
`1 + χ²(μ.bind K ‖ q) =
  ∑ t, ∑ t', (μ t).toReal * (μ t').toReal *
    ∑ a, (K t a).toReal * (K t' a).toReal / (q a).toReal`. -/
theorem one_add_chiSquare_bind_eq [Fintype θ] [Fintype α] (μ : PMF θ) (K : θ → PMF α)
    (q : PMF α) (h : ∀ t ∈ μ.support, (K t).support ⊆ q.support) :
    1 + chiSquare (μ.bind K) q =
      ∑ t, ∑ t', (μ t).toReal * (μ t').toReal *
        ∑ a, (K t a).toReal * (K t' a).toReal / (q a).toReal := by
  rw [one_add_chiSquare_eq_sum ((forall_mem_support_bind (P := (· ∈ q.support))).mpr h)]
  sum_ring [bind_apply_toReal]

/-- Product mixture second-moment identity:
`1 + χ²(μ.bind (fun t => pi (K t)) ‖ pi q)` expressed via products of coordinate second moments. -/
theorem one_add_chiSquare_bind_pi_eq [Fintype θ] [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : PMF θ) (K : θ → ∀ i, PMF (α i)) (q : ∀ i, PMF (α i))
    (h : ∀ t ∈ μ.support, ∀ i, (K t i).support ⊆ (q i).support) :
    1 + chiSquare (μ.bind (fun t => pi (K t))) (pi q) =
      ∑ t, ∑ t', (μ t).toReal * (μ t').toReal *
        ∏ i, ∑ a, (K t i a).toReal * (K t' i a).toReal / (q i a).toReal := by
  classical
  have hsup : ∀ t ∈ μ.support, (pi (K t)).support ⊆ (pi q).support := fun t ht u hu => by
    rw [mem_support_pi_iff] at hu ⊢
    exact fun i => h t ht i (hu i)
  rw [one_add_chiSquare_bind_eq μ (fun t => pi (K t)) (pi q) hsup]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => congrArg _ ?_
  simp_rw [pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact (Fintype.prod_sum fun i a => (K t i a).toReal * (K t' i a).toReal / (q i a).toReal).symm

/-- `n`-fold i.i.d. mixture second-moment identity:
`1 + χ²(μ.bind (fun t => iid (K t) n) ‖ iid q n) =
  ∑ t, ∑ t', μ(t) μ(t') (∑ a, K(t, a) K(t', a) / q(a)) ^ n`. -/
theorem one_add_chiSquare_bind_iid_eq [Fintype θ] [Fintype α] (μ : PMF θ) (K : θ → PMF α)
    (q : PMF α) (n : ℕ) (h : ∀ t ∈ μ.support, (K t).support ⊆ q.support) :
    1 + chiSquare (μ.bind (fun t => iid (K t) n)) (iid q n) =
      ∑ t, ∑ t', (μ t).toReal * (μ t').toReal *
        (∑ a, (K t a).toReal * (K t' a).toReal / (q a).toReal) ^ n := by
  simp_rw [iid_eq_pi]
  rw [one_add_chiSquare_bind_pi_eq μ (fun t _ => K t) (fun _ => q) (fun t ht _ => h t ht)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma support_toReal_pos {p q : PMF α} (h : p.support ⊆ q.support) {a : α}
    (hpa : p a ≠ 0) : 0 < (p a).toReal ∧ 0 < (q a).toReal :=
  ⟨ENNReal.toReal_pos hpa (p.apply_ne_top a),
    ENNReal.toReal_pos
      (fun ha => (PMF.apply_eq_zero_iff q a).mp ha (h ((PMF.mem_support_iff p a).mpr hpa)))
      (q.apply_ne_top a)⟩

/-- The Bhattacharyya coefficient bounds the exponential of minus half the KL divergence. -/
theorem exp_neg_half_sum_mul_log_div_le_bhattacharyya [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    Real.exp (-(∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2) ≤
      bhattacharyya p q := by
  have hj := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset α)) (w := fun a => (p a).toReal)
    (p := fun a => -Real.log ((p a).toReal / (q a).toReal) / 2)
    (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal p) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [show (∑ a, (p a).toReal * (-Real.log ((p a).toReal / (q a).toReal) / 2)) =
      -(∑ a, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2 by sum_ring] at hj
  rw [bhattacharyya_eq_sum]
  refine hj.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  by_cases hpa : p a = 0
  · simp [hpa]
  · obtain ⟨hp, hq⟩ := support_toReal_pos h hpa
    real_log

/-- Comparison between squared Hellinger distance and KL divergence (natural log), derived via
`efDiv_mono_gen`: `2 * hellingerSq p q ≤ (klDiv p.toMeasure q.toMeasure).toReal` when
`p.support ⊆ q.support`. -/
theorem two_mul_hellingerSq_le_toReal_klDiv [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (h : p.support ⊆ q.support) :
    2 * hellingerSq p q ≤ (klDiv p.toMeasure q.toMeasure).toReal := by
  have hle := efDiv_mono_gen (f := hellingerSqGen) (g := klFun) (recF := 1 / 2) (recG := ⊤)
    (c := 1 / 2) (by norm_num) (fun _ ht => by linarith [two_mul_hellingerSqGen_le_klFun ht])
    (le_top.trans_eq
      (ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne').symm) p q
  rw [← ofReal_hellingerSq_eq_efDiv, ← klDiv_toMeasure_eq_efDiv] at hle
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (klDiv_toMeasure_ne_top_iff.mpr h)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hellingerSq_nonneg p q),
    ENNReal.toReal_ofReal (by norm_num)] at h2
  linarith

/-- KL divergence is bounded by `log (1 + χ²)`:
`(klDiv p.toMeasure q.toMeasure).toReal ≤ Real.log (1 + chiSquare p q)`. -/
theorem toReal_klDiv_le_log_one_add_chiSquare [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p q : PMF α} (h : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal ≤ Real.log (1 + chiSquare p q) := by
  let := Fintype.ofFinite α
  rw [toReal_klDiv_toMeasure h]
  set c : ℝ := 1 + chiSquare p q
  have hcpos : 0 < c := by linarith [chiSquare_nonneg p q]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => show
      (p a).toReal * Real.log ((p a).toReal / (q a).toReal) - (p a).toReal * Real.log c ≤
        (p a).toReal ^ 2 / (q a).toReal / c - (p a).toReal by
    by_cases hpa : p a = 0
    · simp [hpa]
    · obtain ⟨hppos, hqpos⟩ := support_toReal_pos h hpa
      have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hppos hqpos) hcpos)
      rw [Real.log_div (div_pos hppos hqpos).ne' hcpos.ne'] at hlog
      nlinarith [mul_le_mul_of_nonneg_left hlog hppos.le,
        show (p a).toReal * ((p a).toReal / (q a).toReal / c) =
          (p a).toReal ^ 2 / (q a).toReal / c by ring]
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul, ← Finset.sum_div,
    ← one_add_chiSquare_eq_sum h] at hsum
  rw [div_self hcpos.ne', sub_self] at hsum
  linarith

/-- KL divergence (natural log) is at most Pearson `χ²` divergence:
`(klDiv p.toMeasure q.toMeasure).toReal ≤ chiSquare p q`. -/
theorem toReal_klDiv_le_chiSquare [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} (h : p.support ⊆ q.support) :
    (klDiv p.toMeasure q.toMeasure).toReal ≤ chiSquare p q :=
  (toReal_klDiv_le_log_one_add_chiSquare h).trans
    ((Real.log_le_sub_one_of_pos (by linarith [chiSquare_nonneg p q])).trans_eq (by ring))

/-- Comparison between squared Hellinger distance and `χ²` divergence:
`2 * hellingerSq p q ≤ chiSquare p q` when `p.support ⊆ q.support`. -/
theorem two_mul_hellingerSq_le_chiSquare [Finite α] {p q : PMF α} (h : p.support ⊆ q.support) :
    2 * hellingerSq p q ≤ chiSquare p q := by
  let _ : MeasurableSpace α := ⊤
  exact (two_mul_hellingerSq_le_toReal_klDiv h).trans (toReal_klDiv_le_chiSquare h)

end Cslib.Probability.PMF
