/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Tactic.LinarithCast
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LT Codes: Ideal and Robust Soliton Distributions

This module formalizes the degree distributions of Luby Transform (LT) codes [Luby2002].

## Main definitions

* `idealSoliton`, `idealSolitonPMF`: Ideal Soliton weights and `PMF` on `Finset.Icc 1 K`.
* `ltReleaseProb`, `ltCoverageProb`: single-step release and cumulative coverage kernels.
* `robustSolitonTau`, `robustSolitonNorm`, `robustSoliton`, `robustSolitonPMF`: Robust Soliton
  augmentation `τ`, normalization `β`, weights, and `PMF` on `Finset.Icc 1 K` with free `R, δ : ℝ`.

## Main results

* `release_kernel_eq`: binomial rewrite of the single-term LT release kernel.
* `idealSoliton_nonneg`, `sum_idealSoliton_eq_one`, `idealSolitonPMF_apply`,
  `idealSolitonPMF_toReal`, `expectedDegree_idealSoliton_eq`, `expectedDegree_idealSoliton`,
  `idealSoliton_release_prob_eq`, `ltCoverageProb_eq_sum_release`, `idealSoliton_cov_sum_eq`:
  Ideal Soliton normalization, `PMF` evaluation, logarithmic expected degree, exact `1 / K`
  release identity, and exact cumulative coverage sum.
* `robustSolitonTau_nonneg`, `one_le_robustSolitonNorm`, `robustSoliton_nonneg`,
  `sum_robustSoliton_eq_one`, `robustSolitonPMF_apply`, `robustSolitonPMF_toReal`,
  `robustSoliton_overhead_le`, `expectedDegree_robustSoliton_le`,
  `expectedDegree_robustSoliton_le_log`: Robust Soliton nonnegativity, unit-mass normalization,
  `PMF` evaluation, overhead upper bound, and logarithmic expected degree bounds.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal

/-! ### Binomial Release-Kernel Identity -/

/-- Real-valued single-term LT release kernel rewrite:
`L * C(K - L - 1, d - 2) / C(K, d) = (d * (d - 1) / K) * (C(K - d, L - 1) / C(K - 1, L))`. -/
theorem release_kernel_eq {K L d : ℕ} (hL : 1 ≤ L) (hd : 2 ≤ d) (hdL : d + L ≤ K + 1) :
    ((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ) =
      ((d : ℝ) * ((d : ℝ) - 1) / (K : ℝ)) *
        (((K - d).choose (L - 1) : ℝ) / ((K - 1).choose L : ℝ)) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, K = m + d' + L' + 2 := ⟨K - d' - L' - 2, by omega⟩
  have hch {n k : ℕ} (h : k ≤ n) :
      (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  rw [hch (by omega : d' + 2 - 2 ≤ m + d' + L' + 2 - (L' + 1) - 1),
    hch (by omega : d' + 2 ≤ m + d' + L' + 2),
    hch (by omega : L' + 1 - 1 ≤ m + d' + L' + 2 - (d' + 2)),
    hch (by omega : L' + 1 ≤ m + d' + L' + 2 - 1),
    show m + d' + L' + 2 - (L' + 1) - 1 = m + d' by omega, show d' + 2 - 2 = d' by omega,
    show m + d' + L' + 2 - (d' + 2) = m + L' by omega, show L' + 1 - 1 = L' by omega,
    show m + d' + L' + 2 - 1 = m + d' + L' + 1 by omega,
    show m + d' - d' = m by omega, show m + L' - L' = m by omega,
    show m + d' + L' + 1 - (L' + 1) = m + d' by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-! ### Ideal Soliton Distribution -/

/-- The **Ideal Soliton Distribution** `ρ(d)` on `K` input symbols [Luby2002]:
`ρ(1) = 1 / K`, `ρ(d) = 1 / (d * (d - 1))` for `2 ≤ d ≤ K`, and `0` otherwise. -/
@[expose] noncomputable def idealSoliton (K d : ℕ) : ℝ :=
  if d = 1 ∧ 1 ≤ K then (1 : ℝ) / (K : ℝ)
  else if 2 ≤ d ∧ d ≤ K then (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1))
  else 0

/-- Every weight of the Ideal Soliton distribution is nonnegative. -/
theorem idealSoliton_nonneg (K d : ℕ) : 0 ≤ idealSoliton K d := by
  unfold idealSoliton
  split_ifs with _ h2
  · positivity
  · exact div_nonneg zero_le_one (by cast_nlinarith [h2.1])
  · exact le_rfl

/-- The Ideal Soliton distribution sums to `1` over `1 ≤ d ≤ K`. -/
theorem sum_idealSoliton_eq_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, idealSoliton K d = 1 := by
  have htele : ∑ d ∈ Finset.Icc 2 K, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) = 1 - 1 / (K : ℝ) := by
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hm0]
      ring
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hK, Finset.sum_insert (by simp),
    show (1 : ℕ) + 1 = 2 from rfl,
    show idealSoliton K 1 = 1 / (K : ℝ) by simp [idealSoliton, hK],
    Finset.sum_congr rfl (g := fun d : ℕ => 1 / ((d : ℝ) * ((d : ℝ) - 1))) fun d hd => by
      have h2 := Finset.mem_Icc.mp hd
      simp only [idealSoliton, show d ≠ 1 by omega, false_and, ↓reduceIte, h2.1, h2.2, and_self],
    htele]
  ring

/-- Verification proof that nonnegative weights `w` summing to `1` on `Icc 1 K` yield unit `PMF`
mass. -/
private theorem pmfOfIcc_sum_eq {K : ℕ} (w : ℕ → ℝ) (hw0 : ∀ d, 0 ≤ w d)
    (hw1 : ∑ d ∈ Finset.Icc 1 K, w d = 1) :
    ∑ d : Finset.Icc 1 K, ENNReal.ofReal (w d.val) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => hw0 d.val, Finset.sum_coe_sort, hw1,
    ENNReal.ofReal_one]

/-- The Ideal Soliton distribution as a `PMF` on `Finset.Icc 1 K`. -/
@[expose] noncomputable def idealSolitonPMF {K : ℕ} (hK : 1 ≤ K) : PMF (Finset.Icc 1 K) :=
  PMF.ofFintype (fun d => ENNReal.ofReal (idealSoliton K d.val))
    (by exact pmfOfIcc_sum_eq (idealSoliton K) (idealSoliton_nonneg K) (sum_idealSoliton_eq_one hK))

@[simp] theorem idealSolitonPMF_apply {K : ℕ} (hK : 1 ≤ K) (d : Finset.Icc 1 K) :
    idealSolitonPMF hK d = ENNReal.ofReal (idealSoliton K d.val) := by
  rw [idealSolitonPMF, PMF.ofFintype_apply]

theorem idealSolitonPMF_toReal {K : ℕ} (hK : 1 ≤ K) (d : Finset.Icc 1 K) :
    (idealSolitonPMF hK d).toReal = idealSoliton K d.val := by
  rw [idealSolitonPMF_apply, ENNReal.toReal_ofReal (idealSoliton_nonneg K d.val)]

/-- Exact expected degree under the Ideal Soliton distribution: `E[d] = 1 / K + H_{K - 1}`. -/
theorem expectedDegree_idealSoliton_eq {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * idealSoliton K d =
      (1 : ℝ) / (K : ℝ) + (harmonic (K - 1) : ℝ) := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hK, Finset.sum_insert (by simp),
    show (1 : ℕ) + 1 = 2 from rfl,
    show ((1 : ℕ) : ℝ) * idealSoliton K 1 = 1 / (K : ℝ) by simp [idealSoliton, hK],
    Finset.sum_congr rfl (g := fun d : ℕ => 1 / ((d : ℝ) - 1)) fun d hd => by
      have h2 := Finset.mem_Icc.mp hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [idealSoliton, show d ≠ 1 by omega, false_and, ↓reduceIte, h2.1, h2.2, and_self]
      field_simp [hd0]]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  clear hK
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]
    push_cast
    ring

/-- Expected degree bound for the Ideal Soliton distribution: `E[d] ≤ 1 + log K`. -/
theorem expectedDegree_idealSoliton {K : ℕ} (hK : 1 ≤ K) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * idealSoliton K d ≤ 1 + Real.log (K : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [expectedDegree_idealSoliton_eq hK, Nat.add_sub_cancel]
  simpa only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div,
    add_comm] using harmonic_le_one_add_log (m + 1)

/-- Single-step release probability under degree weights `w : ℕ → ℝ` when `L` input symbols
remain unprocessed (`1 ≤ L ≤ K - 1`). -/
@[expose] noncomputable def ltReleaseProb (K : ℕ) (w : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 (K - L + 1),
    w d * (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))

/-- Reversed hockey-stick identity over `Finset.Icc a b`:
`∑ x ∈ Icc a b, ((M - x).choose s : ℝ) = ((M - a + 1).choose (s + 1) : ℝ)` when `M - b = s`. -/
private theorem sum_Icc_sub_choose {M a b s : ℕ} (ha : a ≤ b) (hb : b ≤ M) (hMs : M - b = s) :
    ∑ x ∈ Finset.Icc a b, (((M - x).choose s : ℕ) : ℝ) =
      (((M - a + 1).choose (s + 1) : ℕ) : ℝ) := by
  rw [← Nat.cast_sum, ← Nat.sum_Icc_choose (M - a) s]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k generalizing a with
  | zero => simp [← hMs]
  | succ k ih =>
    rw [show a + (k + 1) = a + 1 + k by omega] at hMs hb ⊢
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : a ≤ a + 1 + k),
      Finset.sum_insert (by simp), ih (by omega) hb hMs,
      show M - a = M - (a + 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), add_comm]

/-- Exact Ideal Soliton single-step release identity [Luby2002]:
for every `1 ≤ L ≤ K - 1`, the release probability under `idealSoliton K` equals `1 / K`. -/
theorem idealSoliton_release_prob_eq {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    ltReleaseProb K (idealSoliton K) L = (1 : ℝ) / (K : ℝ) := by
  trans ((1 : ℝ) / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
      ∑ d ∈ Finset.Icc 2 (K - L + 1), (((K - d).choose (L - 1) : ℕ) : ℝ)
  · rw [ltReleaseProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h2 := Finset.mem_Icc.mp hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : (d : ℝ) - 1 ≠ 0 := by cast_linarith [h2.1]
    rw [release_kernel_eq hL h2.1 (by omega)]
    simp only [idealSoliton, show d ≠ 1 by omega, false_and, ↓reduceIte, h2.1,
      show d ≤ K by omega, and_self]
    field_simp [hd0, hd1]
  · rw [sum_Icc_sub_choose (M := K) (a := 2) (b := K - L + 1) (s := L - 1)
        (by omega) (by omega) (by omega),
      show K - 2 + 1 = K - 1 by omega, show L - 1 + 1 = L by omega]
    have hc : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hc]

/-- Cumulative coverage probability of a fixed input symbol under weights `w` when `L` input
symbols remain unprocessed. -/
@[expose] noncomputable def ltCoverageProb (K : ℕ) (w : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (K - L + 1),
    w d * (((K - L).choose (d - 1) : ℝ) / (K.choose d : ℝ))

/-- Exact telescoping link between `ltCoverageProb` and `ltReleaseProb`:
`ltCoverageProb K w L = w 1 / K + ∑_{m=L}^{K-1} ltReleaseProb K w m / m`. -/
theorem ltCoverageProb_eq_sum_release {K L : ℕ} (w : ℕ → ℝ) (hL : 1 ≤ L) (hLK : L ≤ K) :
    ltCoverageProb K w L =
      w 1 / (K : ℝ) + ∑ m ∈ Finset.Icc L (K - 1), ltReleaseProb K w m / (m : ℝ) := by
  rw [ltCoverageProb, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ K - L + 1),
    Finset.sum_insert (by simp), show (1 : ℕ) + 1 = 2 from rfl, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, one_div, ← div_eq_mul_inv]
  congr 1
  trans ∑ m ∈ Finset.Icc L (K - 1), ∑ d ∈ Finset.Icc 2 (K - L + 1),
      w d * (((K - m - 1).choose (d - 2) : ℝ) / (K.choose d : ℝ))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_Icc.mp hd
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : K - d + 1 ≤ K - 1))
        fun m hm hnot => by
          simp only [Finset.mem_Icc] at hm hnot
          simp [Nat.choose_eq_zero_of_lt (by omega : K - m - 1 < d - 2)],
      ← Finset.mul_sum, ← Finset.sum_div]
    simp only [Nat.sub_right_comm _ _ 1]
    rw [sum_Icc_sub_choose (M := K - 1) (a := L) (b := K - d + 1) (s := d - 2)
        (by omega) (by omega) (by omega),
      show K - 1 - L + 1 = K - L by omega, show d - 2 + 1 = d - 1 by omega]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.mp hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ltReleaseProb, Finset.sum_div,
      ← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : K - m + 1 ≤ K - L + 1))
        fun d hd hnot => by
          simp only [Finset.mem_Icc] at hd hnot
          simp [Nat.choose_eq_zero_of_lt (by omega : K - m - 1 < d - 2)]]
    exact Finset.sum_congr rfl fun d _ => by field_simp [hm0]

/-- Exact Ideal Soliton cumulative coverage sum:
`K * ltCoverageProb K (idealSoliton K) L = ∑_{m = L}^K 1 / m`. -/
theorem idealSoliton_cov_sum_eq {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    (K : ℝ) * ltCoverageProb K (idealSoliton K) L =
      ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [ltCoverageProb_eq_sum_release (idealSoliton (K' + 1)) hL hLK, Nat.add_sub_cancel,
    Finset.sum_Icc_succ_top hLK, add_comm (∑ m ∈ Finset.Icc L K', _), mul_add, Finset.mul_sum]
  congr 1
  · simp only [idealSoliton, Nat.le_add_left, and_self, ↓reduceIte]
    field_simp
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.mp hm
    rw [idealSoliton_release_prob_eq (by omega) (by omega)]
    field_simp

/-! ### Robust Soliton Distribution -/

/-- The Robust Soliton augmentation `τ(d)` with free real parameters `R, δ : ℝ`:
`τ(d) = R / (d * K)` for `1 ≤ d ≤ K` with `d < ⌊K / R⌋₊`, `R * log (R / δ) / K` at the spike
degree `M = ⌊K / R⌋₊` when `1 ≤ M ≤ K`, and `0` otherwise. Unlike [Luby2002]—which sets
`R = c * log (K / δ) * √K` with `K / R` treated as an integer—this parameterized variant allows
arbitrary positive reals `R, δ` and drops the spike from `robustSolitonNorm` (while keeping
`τ(d) = 0` for `d > K`) when `⌊K / R⌋₊ ∉ Finset.Icc 1 K` (i.e., for `K ≥ 1` and `R > 0`, when
`R > K` or `R ≤ K / (K + 1)`, while `R ≤ 0` gives `⌊K / R⌋₊ = 0`). -/
@[expose] noncomputable def robustSolitonTau (K : ℕ) (R δ : ℝ) (d : ℕ) : ℝ :=
  if K = 0 ∨ K < d then 0
  else if 1 ≤ d ∧ d < ⌊(K : ℝ) / R⌋₊ then R / ((d : ℝ) * (K : ℝ))
  else if d = ⌊(K : ℝ) / R⌋₊ ∧ 1 ≤ d then R * Real.log (R / δ) / (K : ℝ)
  else 0

/-- The Robust Soliton normalization constant `β = 1 + ∑_{d=1}^K τ(d)` (omitting the spike at
`⌊K / R⌋₊` when `⌊K / R⌋₊ ∉ Finset.Icc 1 K`). -/
@[expose] noncomputable def robustSolitonNorm (K : ℕ) (R δ : ℝ) : ℝ :=
  1 + ∑ d ∈ Finset.Icc 1 K, robustSolitonTau K R δ d

/-- The **Robust Soliton Distribution** `μ(d) = (ρ(d) + τ(d)) / β` for free positive reals
`R, δ : ℝ` [Luby2002]. -/
@[expose] noncomputable def robustSoliton (K : ℕ) (R δ : ℝ) (d : ℕ) : ℝ :=
  (idealSoliton K d + robustSolitonTau K R δ d) / robustSolitonNorm K R δ

/-- Nonnegativity of `τ(d)` whenever `0 < δ < R`. -/
theorem robustSolitonTau_nonneg {K : ℕ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (d : ℕ) :
    0 ≤ robustSolitonTau K R δ d := by
  have hR : 0 < R := hδ.trans hδR
  have hlog : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  unfold robustSolitonTau
  split_ifs <;> positivity

/-- `β ≥ 1` whenever `0 < δ < R`. -/
theorem one_le_robustSolitonNorm {K : ℕ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    1 ≤ robustSolitonNorm K R δ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => robustSolitonTau_nonneg hδ hδR d)

/-- Nonnegativity of `robustSoliton K R δ d`. -/
theorem robustSoliton_nonneg {K : ℕ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (d : ℕ) :
    0 ≤ robustSoliton K R δ d := by
  have hβ : 0 < robustSolitonNorm K R δ := by linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  exact div_nonneg (add_nonneg (idealSoliton_nonneg K d) (robustSolitonTau_nonneg hδ hδR d)) hβ.le

/-- The Robust Soliton distribution sums to `1` over `1 ≤ d ≤ K`. -/
theorem sum_robustSoliton_eq_one {K : ℕ} {R δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) :
    ∑ d ∈ Finset.Icc 1 K, robustSoliton K R δ d = 1 := by
  have hβ : robustSolitonNorm K R δ ≠ 0 := by
    linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  unfold robustSoliton
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_idealSoliton_eq_one hK,
    ← robustSolitonNorm, div_self hβ]

/-- The Robust Soliton distribution as a `PMF` on `Finset.Icc 1 K`. -/
@[expose] noncomputable def robustSolitonPMF {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) : PMF (Finset.Icc 1 K) :=
  PMF.ofFintype (fun d => ENNReal.ofReal (robustSoliton K R δ d.val))
    (by
      exact pmfOfIcc_sum_eq (robustSoliton K R δ) (robustSoliton_nonneg hδ hδR)
        (sum_robustSoliton_eq_one hK hδ hδR))

@[simp] theorem robustSolitonPMF_apply {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (d : Finset.Icc 1 K) :
    robustSolitonPMF hK hδ hδR d = ENNReal.ofReal (robustSoliton K R δ d.val) := by
  rw [robustSolitonPMF, PMF.ofFintype_apply]

theorem robustSolitonPMF_toReal {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (d : Finset.Icc 1 K) :
    (robustSolitonPMF hK hδ hδR d).toReal = robustSoliton K R δ d.val := by
  rw [robustSolitonPMF_apply, ENNReal.toReal_ofReal (robustSoliton_nonneg hδ hδR d.val)]

/-- Pointwise split of `robustSolitonTau` on `d ∈ Icc 1 K` into body and spike terms. -/
private theorem robustSolitonTau_eq_add {K d : ℕ} {R δ : ℝ} (hd : d ∈ Finset.Icc 1 K) :
    robustSolitonTau K R δ d =
      (if d < ⌊(K : ℝ) / R⌋₊ then R / ((d : ℝ) * (K : ℝ)) else 0) +
      (if d = ⌊(K : ℝ) / R⌋₊ then R * Real.log (R / δ) / (K : ℝ) else 0) := by
  rcases Finset.mem_Icc.mp hd with ⟨hd1, hdK⟩
  unfold robustSolitonTau
  split_ifs <;> (first | omega | ring)

/-- **Robust Soliton Overhead Bound**:
`β ≤ 1 + (R / K) * (1 + log (K / R) + log (R / δ))` whenever `0 < δ < R ≤ K`. -/
theorem robustSoliton_overhead_le {K : ℕ} {R δ : ℝ}
    (hδ : 0 < δ) (hδR : δ < R) (hRK : R ≤ (K : ℝ)) :
    robustSolitonNorm K R δ ≤
      1 + (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R) + Real.log (R / δ)) := by
  unfold robustSolitonNorm
  set M := ⌊(K : ℝ) / R⌋₊
  have hR : 0 < R := hδ.trans hδR
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast (one_le_div hR).mpr hRK)
  have hlogRd : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  rw [Finset.sum_congr rfl fun d hd => robustSolitonTau_eq_add hd, Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.sum_ite_eq']
  have hsub : (Finset.Icc 1 K).filter (· < M) ⊆ Finset.Icc 1 M := fun d hd => by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    omega
  have hbody : ∑ d ∈ (Finset.Icc 1 K).filter (· < M), R / ((d : ℝ) * (K : ℝ)) ≤
      (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R)) := calc
    _ ≤ ∑ d ∈ Finset.Icc 1 M, R / ((d : ℝ) * (K : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (R / (K : ℝ)) * (harmonic M : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by
          rw [Rat.cast_inv, Rat.cast_natCast]
          ring
    _ ≤ (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R)) := by
        gcongr
        linarith [harmonic_le_one_add_log M,
          Real.log_le_log (Nat.cast_pos.mpr hM1) (Nat.floor_le (by positivity : 0 ≤ (K : ℝ) / R))]
  have hsp : (if M ∈ Finset.Icc 1 K then R * Real.log (R / δ) / (K : ℝ) else 0) ≤
      R * Real.log (R / δ) / (K : ℝ) := by split_ifs <;> (first | exact le_rfl | positivity)
  linarith [show (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R) + Real.log (R / δ)) =
    (R / (K : ℝ)) * (1 + Real.log ((K : ℝ) / R)) + R * Real.log (R / δ) / (K : ℝ) by ring]

/-- **Expected Degree Bound for Robust Soliton**:
`E_μ[d] ≤ 2 + log K + log (R / δ)` for all `1 ≤ K` and `0 < δ < R`. -/
theorem expectedDegree_robustSoliton_le {K : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤
      2 + Real.log (K : ℝ) + Real.log (R / δ) := by
  set M := ⌊(K : ℝ) / R⌋₊
  have hR : 0 < R := hδ.trans hδR
  have hlogRd : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).mpr hδR)
  have hMR : (M : ℝ) * R / (K : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hK)]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hR.le).trans_eq
      (div_mul_cancel₀ _ hR.ne')
  have htau : ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSolitonTau K R δ d ≤ 1 + Real.log (R / δ) := by
    rw [Finset.sum_congr rfl fun d hd => by
        rw [robustSolitonTau_eq_add hd, mul_add, mul_ite, mul_ite, mul_zero],
      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq']
    have hbody :
        ∑ d ∈ (Finset.Icc 1 K).filter (· < M), (d : ℝ) * (R / ((d : ℝ) * (K : ℝ))) ≤ 1 := by
      rw [Finset.sum_congr rfl (g := fun _ => R / (K : ℝ)) fun d hd => by
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
        fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc']
      exact hMR
    have hsp : (if M ∈ Finset.Icc 1 K then (M : ℝ) * (R * Real.log (R / δ) / (K : ℝ)) else 0) ≤
        Real.log (R / δ) := by
      split_ifs
      · rw [show (M : ℝ) * (R * Real.log (R / δ) / (K : ℝ)) =
          ((M : ℝ) * R / (K : ℝ)) * Real.log (R / δ) by ring]
        nlinarith
      · positivity
    linarith
  calc ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d
      ≤ ∑ d ∈ Finset.Icc 1 K, ((d : ℝ) * idealSoliton K d + (d : ℝ) * robustSolitonTau K R δ d) :=
        Finset.sum_le_sum fun d _ => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (div_le_self (add_nonneg (idealSoliton_nonneg K d) (robustSolitonTau_nonneg hδ hδR d))
              (one_le_robustSolitonNorm hδ hδR))
            (Nat.cast_nonneg d)
    _ ≤ 2 + Real.log (K : ℝ) + Real.log (R / δ) := by
        rw [Finset.sum_add_distrib]
        linarith [expectedDegree_idealSoliton hK]

/-- Explicit `O(log (K / δ))` expected degree bound: `E_μ[d] ≤ 2 + 2 * log (K / δ)`
whenever `0 < δ ≤ 1` and `δ < R ≤ K`. -/
theorem expectedDegree_robustSoliton_le_log {K : ℕ} {R δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδR : δ < R) (hRK : R ≤ (K : ℝ)) :
    ∑ d ∈ Finset.Icc 1 K, (d : ℝ) * robustSoliton K R δ d ≤
      2 + 2 * Real.log ((K : ℝ) / δ) := by
  have hR0 : 0 < R := hδ.trans hδR
  have hK0 : (0 : ℝ) < (K : ℝ) := hR0.trans_le hRK
  have h1 : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) / δ) :=
    Real.log_le_log hK0 ((le_div_iff₀ hδ).mpr (by nlinarith))
  have h2 : Real.log (R / δ) ≤ Real.log ((K : ℝ) / δ) :=
    Real.log_le_log (div_pos hR0 hδ) (div_le_div_of_nonneg_right hRK hδ.le)
  linarith [expectedDegree_robustSoliton_le (Nat.cast_pos.mp hK0) hδ hδR]

end Cslib.Code.LTCodes
