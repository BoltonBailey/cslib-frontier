/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential and linear bit-space budget for Hopcroft–Paul–Valiant Word-RAM simulation

Elementary envelope `hpvGTilde`, recursive frame-unit potential `hpvPhi`, and computable integer
bound `hpvBudgetMax` giving the unconditional linear bit-space envelope for all `t` with `n ≤ t n`.

## Main definitions

* `Cslib.WordRAM.HPV.hpvGTilde`: envelope (`x / 8` on `(-∞, 256]`, `x / log₂ x` on `[256, ∞)`).
* `Cslib.WordRAM.HPV.hpvPhi`: exact recursive frame-unit potential `Φ(E)`.
* `Cslib.WordRAM.HPV.hpvBudgetMax`: computable integer upper bound on `hpvPhi`.

## Main results

* `Cslib.WordRAM.HPV.hpvPhi_mono`, `Cslib.WordRAM.HPV.hpvPhi_split`: monotonicity and Case 1 /
  Case 2 recurrence dichotomy for `hpvPhi`.
* `Cslib.WordRAM.HPV.hpvPhi_le_hpvBudgetMax`, `Cslib.WordRAM.HPV.div_log2_succ_mul_log2_le`,
  `Cslib.WordRAM.HPV.hpvBudgetMax_mul_unit_le`: linear bit-space collapse for all `n ≤ t n`.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
-/

@[expose] public section

namespace Cslib.WordRAM.HPV

/-- Piecewise increasing envelope (`x / 8` on `(-∞, 256]`, `x / log₂ x` on `[256, ∞)`). -/
noncomputable def hpvGTilde (x : ℝ) : ℝ := if x ≤ 256 then x / 8 else x / Real.logb 2 x
private lemma logb_two_256 : Real.logb 2 256 = 8 := by
  simpa [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num] using Real.logb_two_pow 8

private lemma logb_two_512 : Real.logb 2 512 = 9 := by
  simpa [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num] using Real.logb_two_pow 9

private lemma hpvGTilde_of_le {x : ℝ} (hx : x ≤ 256) : hpvGTilde x = x / 8 := by
  simp only [hpvGTilde, hx, ↓reduceIte]

private lemma hpvGTilde_of_ge {x : ℝ} (hx : 256 ≤ x) : hpvGTilde x = x / Real.logb 2 x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [hpvGTilde, logb_two_256]
  · simp [hpvGTilde, hlt.not_ge]

/-- `hpvGTilde` is monotone on `ℝ`. -/
theorem hpvGTilde_mono {x y : ℝ} (hxy : x ≤ y) : hpvGTilde x ≤ hpvGTilde y := by
  have hm : ∀ {a b : ℝ}, 256 ≤ a → a ≤ b → a / Real.logb 2 a ≤ b / Real.logb 2 b := fun ha hab =>
    Real.div_logb_monoOn one_lt_two (Real.exp_one_lt_three.le.trans (by linarith))
      (Real.exp_one_lt_three.le.trans (by linarith)) hab
  unfold hpvGTilde
  split_ifs with hx hy hy
  · linarith
  · exact ((by linarith : x / 8 ≤ 256 / 8).trans_eq (by rw [logb_two_256])).trans
      (hm le_rfl (by linarith))
  · linarith
  · exact hm (by linarith) hxy

private lemma hpvGTilde_half_gap {E : ℕ} (hE512 : 512 ≤ E) :
    (7 / 16 : ℝ) * ((E : ℝ) / Real.logb 2 E) ≤ hpvGTilde E - hpvGTilde (E / 2 : ℕ) ∧
      56 ≤ (E : ℝ) / Real.logb 2 E := by
  set x : ℝ := Real.logb 2 E
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ x := logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  have hghalf : hpvGTilde (E / 2 : ℕ) ≤ (E : ℝ) / 2 / (x - 1) := by
    have h1 := hpvGTilde_mono
      (by cast_linarith [Nat.mul_div_le E 2] : ((E / 2 : ℕ) : ℝ) ≤ (E : ℝ) / 2)
    rwa [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ (E : ℝ) / 2),
      Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one one_lt_two] at h1
  have hgE : hpvGTilde E = (E : ℝ) / x := hpvGTilde_of_ge (by linarith)
  have hgap : (E : ℝ) / 2 / (x - 1) ≤ (9 / 16 * (E : ℝ)) / x :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  have hm := hpvGTilde_mono hEr
  rw [hpvGTilde_of_ge (by norm_num), logb_two_512, hgE] at hm
  exact ⟨by linarith [mul_div_assoc (9 / 16 : ℝ) (E : ℝ) x], by linarith⟩

/-! ### Exact recursive budget potential `hpvPhi` and computable bound `hpvBudgetMax` -/

/-- Exact Hopcroft–Paul–Valiant Word-RAM frame-unit potential `Φ(E)` (`2, 1, 2`). -/
noncomputable def hpvPhi : ℕ → ℕ
  | 0 => 2
  | E + 1 => Nat.floor (96 * hpvGTilde (E + 1 : ℕ)) - 3

/-- Formula for `hpvPhi E` when `1 ≤ E`. -/
theorem hpvPhi_pos {E : ℕ} (hE : 1 ≤ E) : hpvPhi E = Nat.floor (96 * hpvGTilde E) - 3 := by
  rcases E with _ | E <;> [omega; rfl]

private lemma hpvPhi_one : hpvPhi 1 = 9 := by
  rw [hpvPhi_pos le_rfl, Nat.cast_one, hpvGTilde_of_le (by norm_num)]
  norm_num

/-- `hpvPhi` is monotone in `E`. -/
theorem hpvPhi_mono {E₁ E₂ : ℕ} (h : E₁ ≤ E₂) : hpvPhi E₁ ≤ hpvPhi E₂ := by
  have hpos : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → hpvPhi a ≤ hpvPhi b := fun ha hab => by
    rw [hpvPhi_pos ha, hpvPhi_pos (ha.trans hab)]
    exact Nat.sub_le_sub_right (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (hpvGTilde_mono (by exact_mod_cast hab)) (by norm_num))) _
  rcases E₁ with _ | E₁
  · rcases E₂ with _ | E₂
    · exact le_rfl
    · exact (hpvPhi_one.symm ▸ (by decide : 2 ≤ 9)).trans (hpos le_rfl (Nat.succ_pos _))
  · exact hpos (Nat.succ_pos _) h

private lemma hpvPhi_real_bounds {E : ℕ} (hE : 1 ≤ E) :
    96 * hpvGTilde E - 4 < (hpvPhi E : ℝ) ∧ (hpvPhi E : ℝ) ≤ 96 * hpvGTilde E - 3 := by
  have hA1 : 3 ≤ Nat.floor (96 * hpvGTilde E) := by
    have := hpvPhi_mono hE
    rw [hpvPhi_one, hpvPhi_pos hE] at this
    omega
  rw [hpvPhi_pos hE, Nat.cast_sub hA1]
  have hnn : 0 ≤ hpvGTilde E :=
    (by simp [hpvGTilde] : (0 : ℝ) = hpvGTilde 0) ▸ hpvGTilde_mono (Nat.cast_nonneg E)
  exact ⟨by cast_linarith [Nat.sub_one_lt_floor (96 * hpvGTilde E)],
    by cast_linarith [Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 96) hnn)]⟩

private lemma hpvPhi_half_step {E d : ℕ} (hE2 : 2 ≤ E)
    (h : (d : ℝ) < 96 * (hpvGTilde E - hpvGTilde (E / 2 : ℕ))) :
    d + hpvPhi (E / 2) ≤ hpvPhi E :=
  Nat.lt_succ_iff.mp (by
    exact_mod_cast (by
      cast_linarith [(hpvPhi_real_bounds (by omega : 1 ≤ E)).1,
        (hpvPhi_real_bounds (by omega : 1 ≤ E / 2)).2] :
      ((d + hpvPhi (E / 2) : ℕ) : ℝ) < ((hpvPhi E + 1 : ℕ) : ℝ)))

private lemma hpvPhi_split_small {E M : ℕ} (hE1 : 1 ≤ E) (hE511 : E ≤ 511) (hM : M ≤ E) :
    M + hpvPhi (E / 2) + 2 ≤ hpvPhi E := by
  rcases eq_or_lt_of_le hE1 with rfl | hE2
  · rw [hpvPhi_one]
    change M + 2 + 2 ≤ 9
    omega
  have hghalf : hpvGTilde (E / 2 : ℕ) ≤ (E : ℝ) / 16 := by
    rw [hpvGTilde_of_le (by exact_mod_cast (by omega : E / 2 ≤ 256))]
    cast_linarith [Nat.mul_div_le E 2]
  have hgE : (E : ℝ) / 9 ≤ hpvGTilde E := by
    unfold hpvGTilde
    split_ifs with h256
    · linarith
    · exact div_le_div_of_nonneg_left (by positivity)
        (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < E)))
        (logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by exact_mod_cast (by omega : E ≤ 512)))
  have := hpvPhi_half_step hE2 (d := M + 2) (by cast_linarith)
  omega

private lemma two_pow_lower_quad (k : ℕ) {a : ℝ} (ha : (k : ℝ) ≤ a) :
    ((2 : ℝ) ^ k) * (1 + (a - k) * (2 / 3) + ((a - k) * (2 / 3)) ^ 2 / 4) ≤ (2 : ℝ) ^ a := by
  have h1 : 1 + (a - k) * (2 / 3) / 2 ≤ Real.exp ((a - k) * Real.log 2 / 2) := by
    nlinarith [Real.log_two_gt_d9, Real.add_one_le_exp ((a - k) * Real.log 2 / 2)]
  have hsq := pow_le_pow_left₀ (by linarith) h1 2
  rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * ((a - k) * Real.log 2 / 2) =
      (a - k) * Real.log 2 by simp only [Nat.cast_ofNat]; ring] at hsq
  have hpow : ((2 : ℝ) ^ k) * Real.exp ((a - k) * Real.log 2) = (2 : ℝ) ^ a := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) a,
      show a * Real.log 2 = (k : ℝ) * Real.log 2 + (a - k) * Real.log 2 by ring,
      Real.exp_add, Real.exp_natCast_mul, Real.exp_log zero_lt_two]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

private lemma hpvGTilde_le_div_sub_one_of_gt_half {E : ℕ} (hE512 : 512 ≤ E) {y : ℝ}
    (hy : (E : ℝ) / 2 < y) :
    hpvGTilde y ≤ y / (Real.logb 2 E - 1) := by
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ Real.logb 2 E :=
    logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  rw [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ y)]
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity : (0 : ℝ) < (E : ℝ) / 2) hy.le
  rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one one_lt_two] at hlog
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) hlog

private lemma hpvGTilde_le_div_sub_one_add {E : ℕ} (hE512 : 512 ≤ E) {y : ℝ}
    (hy0 : 0 ≤ y) (hy8 : y ≤ (E : ℝ) / 8) :
    hpvGTilde y ≤ 2 * (E : ℝ) / (Real.logb 2 E * (Real.logb 2 E - 1)) +
      y / (Real.logb 2 E - 1) := by
  set x : ℝ := Real.logb 2 E
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ x := logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  have hx1 : 0 < x - 1 := by linarith
  rcases le_or_gt y (16 * (E : ℝ) / (x * (x - 1))) with hy_lo | hy_hi
  · have hle8 : hpvGTilde y ≤ y / 8 := by
      unfold hpvGTilde
      split_ifs with h
      · exact le_rfl
      · exact div_le_div_of_nonneg_left hy0 (by norm_num)
          (logb_two_256 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith))
    have hdiv8 : 16 * (E : ℝ) / (x * (x - 1)) / 8 = 2 * (E : ℝ) / (x * (x - 1)) := by ring
    linarith [div_nonneg hy0 hx1.le]
  have hx11 : 11 < x := by
    have := (div_lt_iff₀ (by positivity : 0 < x * (x - 1))).mp (hy_hi.trans_le hy8)
    have : 128 < x * (x - 1) := by nlinarith
    nlinarith
  have h256 : 256 < y := by
    have hq := two_pow_lower_quad 11 hx11.le
    rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity)] at hq
    norm_num at hq
    exact ((lt_div_iff₀ (by positivity : 0 < x * (x - 1))).mpr (by nlinarith)).trans hy_hi
  rw [hpvGTilde_of_ge h256.le]
  set t : ℝ := (E : ℝ) / y
  have hlogt_half : Real.logb 2 t ≤ x / 2 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    have hq := two_pow_lower_quad 5 (by linarith : ((5 : ℕ) : ℝ) ≤ x / 2)
    have hmul := (div_lt_iff₀ (by positivity : 0 < x * (x - 1))).mp hy_hi
    norm_num at hq
    nlinarith [div_mul_cancel₀ (E : ℝ) (by positivity : y ≠ 0)]
  have hlogt_sub : Real.logb 2 t - 1 ≤ t := by
    rw [← Real.logb_self_eq_one one_lt_two, ← Real.logb_div (by positivity) (by norm_num),
      Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    have ht0 : 0 ≤ t := by positivity
    nlinarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < t / 2), Real.log_two_gt_d9]
  have hlogy : Real.logb 2 t = x - Real.logb 2 y :=
    Real.logb_div (by positivity) (by positivity)
  have hyt : y * (Real.logb 2 t - 1) ≤ E :=
    (mul_le_mul_of_nonneg_left hlogt_sub hy0).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hcore : y * (Real.logb 2 t - 1) * x ≤ 2 * E * Real.logb 2 y := by nlinarith
  rw [← sub_le_iff_le_add, div_sub_div _ _ (by linarith) hx1.ne',
    div_le_div_iff₀ (mul_pos (by linarith) hx1) (by positivity),
    show y * (x - 1) - Real.logb 2 y * y = y * (Real.logb 2 t - 1) by nlinarith]
  nlinarith [mul_le_mul_of_nonneg_right hcore hx1.le]

private lemma hpvGTilde_add_le_of_large {E E₁ E₂ : ℕ} (hE512 : 512 ≤ E)
    (hsum_lt : ((E₁ + E₂ : ℕ) : ℝ) < (E : ℝ) * (1 - 3 / Real.logb 2 E)) :
    hpvGTilde E₁ + hpvGTilde E₂ ≤ hpvGTilde E := by
  set x : ℝ := Real.logb 2 E
  have hEr : (512 : ℝ) ≤ E := by exact_mod_cast hE512
  have hx9 : 9 ≤ x := logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) hEr
  have hgt_div : ∀ {y : ℝ}, (E : ℝ) / 8 ≤ y → hpvGTilde y ≤ y / (x - 3) := fun {y} hy => by
    unfold hpvGTilde
    split_ifs with h256
    · have hx11 : x ≤ 11 := (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).mpr
        (by linarith [show (2 : ℝ) ^ (11 : ℝ) = 2048 by norm_num])
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    · have hlog8 : Real.logb 2 ((E : ℝ) / 8) = x - 3 := by
        rw [Real.logb_div (by positivity) (by norm_num),
          show Real.logb 2 8 = 3 by
            simpa [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num] using Real.logb_two_pow 3]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith)
        (hlog8 ▸ Real.logb_le_logb_of_le one_lt_two (by linarith) hy)
  have hsum_x : ((E₁ : ℝ) + E₂) * x < (E : ℝ) * (x - 3) := by
    have := mul_lt_mul_of_pos_right (by exact_mod_cast hsum_lt : (E₁ : ℝ) + E₂ < E * (1 - 3 / x))
      (by linarith : 0 < x)
    rwa [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)] at this
  rw [hpvGTilde_of_ge (by linarith : (256 : ℝ) ≤ E)]
  have hasym : ∀ {a b : ℕ}, ((a : ℝ) + b) * x < (E : ℝ) * (x - 3) → (b : ℝ) ≤ (E : ℝ) / 8 →
      hpvGTilde a + hpvGTilde b ≤ (E : ℝ) / x := fun {a b} hab hb => by
    rcases le_or_gt (a : ℝ) ((E : ℝ) / 2) with ha_le | ha_gt
    · have ha' := (hpvGTilde_mono ha_le).trans (hgt_div (by linarith))
      have hb' := (hpvGTilde_mono hb).trans (hgt_div le_rfl)
      have hcomb : ((E : ℝ) / 2 + (E : ℝ) / 8) / (x - 3) ≤ (E : ℝ) / x :=
        (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
      linarith [add_div ((E : ℝ) / 2) ((E : ℝ) / 8) (x - 3)]
    · have h1 : ((a : ℝ) + b) / (x - 1) ≤ (E : ℝ) * (x - 3) / (x * (x - 1)) :=
        (div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))).mpr (by nlinarith)
      have h2 : (E : ℝ) * (x - 3) / (x * (x - 1)) + 2 * (E : ℝ) / (x * (x - 1)) = (E : ℝ) / x := by
        rw [← add_div, show (E : ℝ) * (x - 3) + 2 * (E : ℝ) = (E : ℝ) * (x - 1) by ring,
          mul_div_mul_right _ _ (by linarith)]
      linarith [hpvGTilde_le_div_sub_one_of_gt_half hE512 ha_gt,
        hpvGTilde_le_div_sub_one_add hE512 (Nat.cast_nonneg b) hb, add_div (a : ℝ) (b : ℝ) (x - 1)]
  rcases le_or_gt (E₁ : ℝ) ((E : ℝ) / 8) with h1s | h1l
  · rw [add_comm]
    exact hasym (by linarith) h1s
  rcases le_or_gt (E₂ : ℝ) ((E : ℝ) / 8) with h2s | h2l
  · exact hasym hsum_x h2s
  have h1 : ((E₁ : ℝ) + E₂) / (x - 3) ≤ (E : ℝ) / x :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  linarith [hgt_div h1l.le, hgt_div h2l.le, add_div (E₁ : ℝ) (E₂ : ℝ) (x - 3)]

private lemma hpvPhi_add_four_le_of_large {E E' : ℕ} (hE512 : 512 ≤ E)
    (hE'_lt : (E' : ℝ) < (E : ℝ) * (1 - 3 / Real.logb 2 E)) :
    hpvPhi E' + 4 ≤ hpvPhi E := by
  rcases Nat.eq_zero_or_pos E' with rfl | hE'
  · have := hpvPhi_mono (by omega : 1 ≤ E)
    rw [hpvPhi_one] at this
    change 2 + 4 ≤ hpvPhi E
    omega
  set x : ℝ := Real.logb 2 E
  have hx9 : 9 ≤ x :=
    logb_two_512 ▸ Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hE512)
  have hgap : hpvGTilde E' + 1 ≤ hpvGTilde E := by
    rcases le_or_gt (E' : ℝ) ((E : ℝ) / 2) with hle | hgt
    · have hle' : E' ≤ E / 2 :=
        (Nat.le_div_iff_mul_le zero_lt_two).mpr (by exact_mod_cast (by linarith : (E' : ℝ) * 2 ≤ E))
      linarith [hpvGTilde_mono (by exact_mod_cast hle' : (E' : ℝ) ≤ ((E / 2 : ℕ) : ℝ)),
        (hpvGTilde_half_gap hE512).1, (hpvGTilde_half_gap hE512).2]
    · have hq := two_pow_lower_quad 9 hx9
      rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity)] at hq
      norm_num at hq
      have hEx : (E' : ℝ) * x < (E : ℝ) * (x - 3) := by
        have := mul_lt_mul_of_pos_right hE'_lt (by linarith : 0 < x)
        rwa [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)] at this
      have hdiv : ((E' : ℝ) + (x - 1)) / (x - 1) ≤ (E : ℝ) / x :=
        (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
      rw [add_div, div_self (by linarith)] at hdiv
      rw [hpvGTilde_of_ge (x := E) (by exact_mod_cast (by omega : 256 ≤ E))]
      linarith [hpvGTilde_le_div_sub_one_of_gt_half hE512 hgt]
  exact Nat.lt_succ_iff.mp (by
    exact_mod_cast (by
      cast_linarith [(hpvPhi_real_bounds hE').2, (hpvPhi_real_bounds (by omega : 1 ≤ E)).1] :
      ((hpvPhi E' + 4 : ℕ) : ℝ) < ((hpvPhi E + 1 : ℕ) : ℝ)))

/-- **Case 1 / Case 2 recurrence dichotomy for `hpvPhi`:** for any 3-way split
`E₁ + E₂ + M ≤ E` with `1 ≤ E`, either Case 1 fits
(`M + hpvPhi (E / 2) + 2 ≤ hpvPhi E`) or Case 2 fits (`hpvPhi E₁ + hpvPhi E₂ + 2 ≤ hpvPhi E`). -/
theorem hpvPhi_split {E E₁ E₂ M : ℕ} (hE1 : 1 ≤ E) (hsum : E₁ + E₂ + M ≤ E) :
    M + hpvPhi (E / 2) + 2 ≤ hpvPhi E ∨ hpvPhi E₁ + hpvPhi E₂ + 2 ≤ hpvPhi E := by
  rcases le_or_gt E 511 with hE511 | hE512
  · exact Or.inl (hpvPhi_split_small hE1 hE511 (by omega))
  set x : ℝ := Real.logb 2 E
  obtain ⟨hgap, hEx⟩ := hpvGTilde_half_gap (by omega : 512 ≤ E)
  by_cases hM : (M : ℝ) ≤ 3 * (E : ℝ) / x
  · left
    have := hpvPhi_half_step (by omega : 2 ≤ E) (d := M + 2) (by
      rw [mul_div_assoc] at hM
      cast_linarith)
    omega
  right
  have hsum_lt : ((E₁ + E₂ : ℕ) : ℝ) < (E : ℝ) * (1 - 3 / x) := by
    have hring : (E : ℝ) * (1 - 3 / x) = (E : ℝ) - 3 * (E : ℝ) / x := by ring
    cast_linarith
  rcases Nat.eq_zero_or_pos E₁ with rfl | hE₁
  · have := hpvPhi_add_four_le_of_large (E := E) (by omega) (by simpa only [zero_add] using hsum_lt)
    change 2 + hpvPhi E₂ + 2 ≤ hpvPhi E
    omega
  rcases Nat.eq_zero_or_pos E₂ with rfl | hE₂
  · have := hpvPhi_add_four_le_of_large (E := E) (by omega) (by simpa only [add_zero] using hsum_lt)
    change hpvPhi E₁ + 2 + 2 ≤ hpvPhi E
    omega
  have hg_sum := hpvGTilde_add_le_of_large (by omega) hsum_lt
  exact Nat.lt_succ_iff.mp (by
    exact_mod_cast (by
      cast_linarith [(hpvPhi_real_bounds hE₁).2, (hpvPhi_real_bounds hE₂).2,
        (hpvPhi_real_bounds (by omega : 1 ≤ E)).1] :
      ((hpvPhi E₁ + hpvPhi E₂ + 2 : ℕ) : ℝ) < ((hpvPhi E + 1 : ℕ) : ℝ)))

/-- Pure integer upper bound on `hpvPhi T`, computable in `O(log T)` space. -/
def hpvBudgetMax (T : ℕ) : ℕ := 192 * (T / (Nat.log2 T + 1)) + 3074

/-- `hpvPhi E` is bounded above by `hpvBudgetMax T` for `E ≤ T`. -/
theorem hpvPhi_le_hpvBudgetMax {E T : ℕ} (hET : E ≤ T) : hpvPhi E ≤ hpvBudgetMax T := by
  refine (hpvPhi_mono hET).trans ?_
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp [hpvPhi, hpvBudgetMax]
  have hub := (hpvPhi_real_bounds hTpos).2
  rcases le_or_gt T 256 with hT256 | hT256
  · rw [hpvGTilde_of_le (by exact_mod_cast hT256)] at hub
    have : hpvPhi T ≤ 3072 := by
      exact_mod_cast (by cast_linarith : (hpvPhi T : ℝ) ≤ ((3072 : ℕ) : ℝ))
    simp only [hpvBudgetMax]; omega
  · rw [hpvGTilde_of_ge (by exact_mod_cast hT256.le)] at hub
    have hlog_ge : (Nat.log2 T : ℝ) ≤ Real.logb 2 T := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.log2_self_le (by omega)
    have hlog_pos : 1 ≤ Nat.log2 T := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
    set L := Nat.log2 T
    set q := T / (L + 1)
    have hT_le : T ≤ (2 * q + 1) * L := by
      have hdm : (L + 1) * q + T % (L + 1) = T := Nat.div_add_mod T (L + 1)
      have := Nat.mul_le_mul_right q (by omega : L + 1 ≤ 2 * L)
      nlinarith [Nat.mod_lt T (by omega : 0 < L + 1)]
    have hdiv_r : (T : ℝ) / Real.logb 2 T ≤ ((2 * q + 1 : ℕ) : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hlog_pos) hlog_ge).trans
        ((div_le_iff₀ (by exact_mod_cast hlog_pos)).mpr (by exact_mod_cast hT_le))
    have : hpvPhi T ≤ 96 * (2 * q + 1) := by
      exact_mod_cast (by cast_linarith : (hpvPhi T : ℝ) ≤ ((96 * (2 * q + 1) : ℕ) : ℝ))
    simp only [hpvBudgetMax, q, L] at *; omega

/-- Pure-`ℕ` early-halt absorption: `(T / (log₂ T + 1)) * (log₂ n + 1) ≤ 3 * T + n`. -/
theorem div_log2_succ_mul_log2_le (T n : ℕ) :
    (T / (Nat.log2 T + 1)) * (Nat.log2 n + 1) ≤ 3 * T + n := by
  rcases le_or_gt (Nat.log2 n) (2 * (Nat.log2 T + 1)) with hle | hgt
  · have := Nat.mul_le_mul_left (T / (Nat.log2 T + 1))
      (by omega : Nat.log2 n + 1 ≤ 3 * (Nat.log2 T + 1))
    nlinarith [Nat.div_mul_le_self T (Nat.log2 T + 1)]
  set m := Nat.log2 n
  have hn_ne : n ≠ 0 := fun h0 => by simp [m, h0] at hgt
  have hm_le : m + 1 ≤ 2 ^ (m - (Nat.log2 T + 1)) :=
    (show m + 1 ≤ 2 ^ (m / 2 + 1) by
      have := @Nat.lt_two_pow_self (m / 2)
      rw [pow_succ]
      omega).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hprod : T * (m + 1) ≤ 2 ^ m :=
    (Nat.mul_le_mul Nat.lt_log2_self.le hm_le).trans_eq
      (by rw [← pow_add, Nat.add_sub_cancel' (by omega)])
  exact ((Nat.mul_le_mul_right _ (Nat.div_le_self T _)).trans
    (hprod.trans (Nat.log2_self_le hn_ne))).trans (Nat.le_add_left _ _)

/-- **Linear bit-space collapse:** for `n ≤ t n` and `T ≤ 2 * (c * t n + c) + 2`,
`hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + C) ≤ K * t n + K`. -/
theorem hpvBudgetMax_mul_unit_le (k c C : ℕ) :
    ∃ K : ℕ, ∀ (t : ℕ → ℕ) (n T : ℕ), n ≤ t n → T ≤ 2 * (c * t n + c) + 2 →
      hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + C) ≤ K * t n + K := by
  set U := k + 3 + C
  refine ⟨3266 * U * (6 * c + 7), fun t n T hnt hT => ?_⟩
  have hlogT2 : Nat.log2 (T + 2) ≤ Nat.log2 T + 2 := by
    have hlt : T < 2 ^ (Nat.log2 T + 1) := Nat.lt_log2_self
    have h2 : 2 ≤ 2 ^ (Nat.log2 T + 1) := Nat.le_self_pow (by omega) 2
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : T + 2 ≠ 0)
      (by simp only [pow_succ]; omega : T + 2 < 2 ^ (Nat.log2 T + 3))
    rw [Nat.log2_eq_log_two]
    omega
  have hpart1 : (T / (Nat.log2 T + 1)) * (k * (Nat.log2 n + 1) + Nat.log2 (T + 2) + C) ≤
      U * (3 * T + n) := by
    have := Nat.mul_le_mul_left k (div_log2_succ_mul_log2_le T n)
    have := Nat.mul_le_mul_left (T / (Nat.log2 T + 1))
      (by omega : Nat.log2 (T + 2) + C ≤ (Nat.log2 T + 1) + (1 + C))
    have := Nat.mul_le_mul_left (1 + C) (Nat.div_le_self T (Nat.log2 T + 1))
    dsimp only [U]
    nlinarith [Nat.div_mul_le_self T (Nat.log2 T + 1)]
  have hpart2 : k * (Nat.log2 n + 1) + Nat.log2 (T + 2) + C ≤ U * (3 * T + n + 1) := by
    dsimp only [U]
    nlinarith [Nat.log2_le_self n, Nat.log2_le_self T]
  rw [hpvBudgetMax, logWidth, ← Nat.log2_eq_log_two]
  nlinarith [Nat.mul_le_mul_left (3266 * U)
    (by nlinarith : 3 * T + n + 1 ≤ (6 * c + 7) * t n + (6 * c + 7))]

end Cslib.WordRAM.HPV
