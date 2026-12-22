/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.DenseRowRecipes
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Exact
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowFns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The bins of a matrix

The entries of a matrix are divided into bins by their sizes, one for every rate. The bins and a
tail of small entries add up to the matrix.

## Main definitions

* `binFn`: the entry function of a bin.
* `binTail`: the tail of an entry.

## Main results

* `sum_binFn`: the bins and the tail add up to the entry.
* `binFn_zero`, `binFn_mem`: the support and the range of a bin.
* `exists_bin_rowFunction`: the bins are row functions, with one set of constants.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 5.2, (5.6)–(5.9) (preprint, not peer reviewed). The source has a bin for every rate; here
  the bins stop at a rate and the rest of an entry is its tail.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.RowCompression
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

private theorem cutoff_mem (t : ℝ) : cutoff t ∈ Set.Icc 0 1 :=
  ⟨polynomialSwitch4_nonneg _ _ _, polynomialSwitch4_le_one _ _ _⟩

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- A bound of the entries of all matrices of the hierarchy. -/
@[expose] noncomputable def entryCap : ℝ := HP.k + 1

theorem one_le_entryCap : 1 ≤ entryCap HP := by
  unfold entryCap
  linarith [(Nat.cast_nonneg HP.k : (0 : ℝ) ≤ HP.k)]

/-- The entry function of the bin `k`, with the weight `route` of the entry. -/
@[expose] noncomputable def binFn (k : ℕ) (route : ℝ → ℝ) (d : ℝ) : ℝ :=
  boundedRoutedBinCutoff cutoff rate (entryCap HP) k route d

/-- The tail of an entry below the rate `n`. -/
@[expose] noncomputable def binTail (n : ℕ) (route : ℝ → ℝ) (w : ℝ) : ℝ :=
  w * (1 - cutoff (w / rate n)) * route w

private theorem rate_mul_binFn {w : ℝ} (h0 : 0 ≤ w) (hw : w ≤ entryCap HP) (k : ℕ) (route : ℝ → ℝ) :
    rate k * binFn HP k route (w / rate k) = w * binWeight cutoff rate k w * route w := by
  have hk := rate_pos k
  rw [← mul_routedBinCutoff (χ := cutoff) (b := rate) hk.ne' w, binFn, boundedRoutedBinCutoff]
  have hd : 0 ≤ w / rate k := by positivity
  split_ifs with h h'
  · subst h
    have h1 : rate 0 = 1 := by simp [rate]
    rw [h1, div_one, max_eq_right h0, min_eq_right hw]
  · exact (not_lt.2 hd h').elim
  · rfl

/-- **The bins and the tail add up to the entry.** -/
theorem sum_binFn {w : ℝ} (h0 : 0 ≤ w) (hw : w ≤ entryCap HP) (n : ℕ) (route : ℝ → ℝ) :
    ∑ k ∈ range (n + 1), rate k * binFn HP k route (w / rate k) + binTail n route w =
      w * route w := by
  simp only [rate_mul_binFn HP h0 hw]
  rw [← sum_mul, ← mul_sum, sum_range_binWeight, binTail]
  ring

theorem binTail_mem {w : ℝ} (h0 : 0 ≤ w) (n : ℕ) {route : ℝ → ℝ}
    (hr : ∀ w, route w ∈ Set.Icc 0 1) :
    binTail n route w ∈ Set.Icc 0 (rate n) ∧ binTail n route w ≤ w := by
  have hn := rate_pos n
  obtain ⟨h1, h2⟩ := cutoff_mem (w / rate n)
  obtain ⟨h3, h4⟩ := hr w
  have hle : binTail n route w ≤ w := by
    unfold binTail
    exact (mul_le_of_le_one_right (mul_nonneg h0 (by linarith)) h4).trans
      (mul_le_of_le_one_right h0 (by linarith))
  refine ⟨⟨mul_nonneg (mul_nonneg h0 (by linarith)) h3, ?_⟩, hle⟩
  rcases le_or_gt w (rate n) with h | h
  · exact hle.trans h
  · rw [binTail, cutoff_of_one_le ((one_le_div hn).2 h.le)]
    simpa using hn.le

/-- **The bins of a half-integer entry** `n / 2 ≤ 1`, as in the first matrix: the entry one lies
in the bin zero with value one, and the entry one half lies in the bin one with value eight. -/
theorem binFn_half (k n : ℕ) (hn : n ≤ 2) :
    binFn HP k (fun _ => 1) (((n : ℝ) / 2) / rate k) =
      if k = 0 ∧ n = 2 then 1 else if k = 1 ∧ n = 1 then 8 else 0 := by
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hcap : (n : ℝ) / 2 ≤ entryCap HP := by linarith [one_le_entryCap HP]
  have hr (j : ℕ) : rate j = ((16 : ℝ) ^ j)⁻¹ := by rw [rate_eq_source_grid, inv_pow]
  have hone {w : ℝ} (j : ℕ) (hw : 1 ≤ w * 16 ^ j) : cutoff (w / rate j) = 1 := by
    rw [hr, div_inv_eq_mul]
    exact cutoff_of_one_le hw
  have hpow (j : ℕ) : (16 : ℝ) ≤ 16 ^ (j + 1) := le_self_pow₀ (by norm_num) (by omega)
  apply mul_left_cancel₀ (rate_pos k).ne'
  rw [rate_mul_binFn HP (by positivity) hcap, mul_one]
  interval_cases n
  · simp
  · rcases k with _ | _ | k
    · have h := cutoff_of_le_half (le_refl (1 / 2 : ℝ))
      simp only [one_div] at h
      simp [binWeight, hr, h]
    · have h := cutoff_of_le_half (le_refl (1 / 2 : ℝ))
      rw [binWeight, hone 1 (by norm_num), zero_add, hr, pow_zero, inv_one, div_one,
        Nat.cast_one, h, hr]
      norm_num
    · rw [binWeight, hone (k + 2) (by linarith [hpow (k + 1)]),
        hone (k + 1) (by linarith [hpow k])]
      simp
  · rcases k with _ | k
    · simp [binWeight, hr, cutoff_of_one_le (le_refl (1 : ℝ))]
    · rw [binWeight, hone (k + 1) (by linarith [hpow k]),
        hone k (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))]
      simp

/-- The support of a bin. -/
theorem binFn_zero (k : ℕ) (route : ℝ → ℝ) {d : ℝ} (hd : d ≤ 1 / 2) : binFn HP k route d = 0 :=
  boundedRoutedBinCutoff_eq_zero (by linarith [one_le_entryCap HP]) (fun _ => cutoff_of_le_half)
    rate_pos rate_antitone hd k route

/-- The entries of a bin are bounded. -/
theorem binFn_mem (k : ℕ) {route : ℝ → ℝ} (hr : ∀ w, route w ∈ Set.Icc 0 1) (d : ℝ) :
    binFn HP k route d ∈ Set.Icc 0 (max (entryCap HP) 16) :=
  boundedRoutedBinCutoff_mem_Icc (by linarith [one_le_entryCap HP])
    (le_max_of_le_right (by norm_num)) (le_max_left _ _)
    (monotone_polynomialSwitch4 (by norm_num)) (fun _ => cutoff_of_le_half)
    (fun _ => cutoff_of_one_le) cutoff_mem rate_pos rate_antitone
    (fun i => (adjacent_rate_ratio i).le.trans (le_max_right _ _)) route hr k d

/-- The weight of the copies of symbol `j` of an entry of stage `l`. -/
@[expose] noncomputable def copyRoute (l : ℕ) (j : Fin (HP.m + 1)) (w : ℝ) : ℝ :=
  copyFraction (HP.copyCutoff (rate l)) HP.m w j

theorem copyRoute_mem (l : ℕ) (j : Fin (HP.m + 1)) (w : ℝ) :
    copyRoute HP l j w ∈ Set.Icc 0 1 := by
  have h : HP.copyCutoff (rate l) w = HP.χ (w / rate l) := HP.copyCutoff_apply (rate l) w
  exact ⟨copyFraction_nonneg (h.symm ▸ HP.χ_nonneg _) (h.symm ▸ HP.χ_le_one _) j,
    copyFraction_le_one (h.symm ▸ HP.χ_nonneg _) (h.symm ▸ HP.χ_le_one _) j⟩

/-- **The bins are row functions with one set of constants**, for the bins of the copies of stage
`l` and the exponents `k` with `l ≤ k + pad`, and for the plain bins. -/
theorem exists_bin_rowFunction {ζ : ℝ} (hζ : 0 < ζ) (pad : ℕ) : ∃ L : ℝ,
    (∀ l k (j : Fin (HP.m + 1)), l ≤ k + pad → RowFunction
      (entryOutput HP (binFn HP k (copyRoute HP l j)) ζ) (1 / 2) HP.η₂ HP.η
      (max (entryCap HP) 16) (2 * (1 + max (entryCap HP) 16)) L) ∧
    ∀ k, RowFunction (entryOutput HP (binFn HP k fun _ => 1) ζ) (1 / 2) HP.η₂ HP.η
      (max (entryCap HP) 16) (2 * (1 + max (entryCap HP) 16)) L := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_polynomialSwitch4_root (1 / 2) 1
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzWith_one_sub_polynomialSwitch4_root (1 / 2) 1
  obtain ⟨⟨K₃, hK₃⟩, _⟩ := HP.cutoff_roots HP.χ (by simp)
  set K : ℝ := max (max K₁ K₂) K₃
  have hK : 0 ≤ K := le_max_of_le_right K₃.coe_nonneg
  have hmono {c : NNReal} (hc : (c : ℝ) ≤ K) {f : ℝ → ℝ} (hf : LipschitzWith c f) (s t : ℝ) :
      |f s - f t| ≤ K * |s - t| := by
    have := hf.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  have h₁ := hmono ((le_max_left _ _).trans (le_max_left _ _)) hK₁
  have h₂ := hmono ((le_max_right _ _).trans (le_max_left _ _)) hK₂
  have h₃ := hmono (le_max_right _ _) hK₃
  have hcap : 1 / 2 ≤ entryCap HP := by linarith [one_le_entryCap HP]
  obtain ⟨L₁, hL₁⟩ := exists_copyBin_rowFunction HP (χ := cutoff) (cap := entryCap HP) (q := 16)
    (K := K) (Λ := 16 ^ pad) hζ hcap (by norm_num) hK (by positivity)
    (fun t => (cutoff_mem t).1) (fun t => (cutoff_mem t).2) (fun _ => cutoff_of_le_half)
    (fun _ => cutoff_of_one_le) h₁ h₂ h₃
  obtain ⟨Lρ, hLρ, hr⟩ := exists_entryOutput_rowFunction HP
  have hentry (k : ℕ) := boundedRoutedBinCutoff_rowEntry (χ := cutoff) (route := fun _ => 1)
    (b := rate) (cap := entryCap HP) (q := 16) (K := K) (Kr := 0) k hcap (by norm_num) rate_pos
    rate_succ (fun t => (cutoff_mem t).1) (fun t => (cutoff_mem t).2)
    (fun _ => cutoff_of_le_half) (fun _ => cutoff_of_one_le) hK h₁ h₂ (fun _ => zero_le_one)
    (fun _ => le_rfl) le_rfl (fun s t => by simp)
  have hmargin : 3 * HP.η₂ < 1 / 2 := by
    linarith [threshold_margin HP, HP.θ_lt_θ₂, HP.θ₂_lt]
  have hplain (k : ℕ) := hr (hentry k) hmargin (hcap.trans (le_max_left _ _)) hζ
  set L₂ : ℝ := 2 * ((1 + max (entryCap HP) 16) * (2 * K + 0) + 2) +
    4 * (1 + max (entryCap HP) 16) / ζ + 2 * (1 + max (entryCap HP) 16) * Lρ
  have hweak {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ L L' : ℝ} (h : RowFunction H e g η₀ T R₀ L)
      (hLL : L ≤ L') : RowFunction H e g η₀ T R₀ L' :=
    ⟨h.flat_pos, h.flat_lt, h.margin, h.entry_le, h.nonneg, h.entry_zero, h.gate_zero, h.gate_flat,
      h.saturates, fun x v q x' v' q' => (h.root_dist x v q x' v' q').trans
        (mul_le_mul_of_nonneg_right hLL (by positivity)), h.root_le⟩
  refine ⟨max L₁ L₂, fun l k j hl => ?_, fun k => hweak (hplain k) (le_max_right _ _)⟩
  have hcut : HP.copyCutoff (rate l) = fun t => HP.χ (t / rate l) :=
    funext fun t => HP.copyCutoff_apply (rate l) t
  have hroute : copyRoute HP l j = fun w =>
      copyFraction (fun t => HP.χ (t / rate l)) HP.m w j :=
    funext fun w => by rw [copyRoute, hcut]
  rw [hroute]
  refine hweak (hL₁ rate (rate l) k j (rate_pos l) rate_pos rate_succ ?_) (le_max_left _ _)
  rw [rate_eq_source_grid, rate_eq_source_grid]
  calc (16 : ℝ)⁻¹ ^ k = 16 ^ pad * 16⁻¹ ^ (k + pad) := by
        rw [pow_add, mul_left_comm, ← mul_pow]
        norm_num
    _ ≤ 16 ^ pad * 16⁻¹ ^ l := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl) (by positivity)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
