/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.FilterCapacity
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArithmeticGeometricMean
import CslibFrontier.Foundations.Analysis.ExtremalLength.BaseBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.AGMAsymptotics
import CslibFrontier.Tactic.LinarithCast

/-!
# The capacity of the two-slit ring and the sharp minimum-order bound for filters

The two-slit ring with plates `[0, κ ^ 2]` and `[1, ∞]` has capacity

  `twoSlitCap (κ ^ 2) = agmModulus κ = 2 * agm 1 κ / agm 1 κ'`,   `κ' = sqrt (1 - κ ^ 2)`,

for `0 ≤ κ < 1` (`Cslib.ForMathlib.Complex.twoSlitCap_sq_eq_agmModulus`; both sides are `0` at
`κ = 0`). Through Gauss's formula `K(κ) = π / (2 agm 1 κ')` [DLMF, eq. 19.8.5][DLMF], which is not
formalized here, the right side is `2 K(κ) / K'(κ)`. No elliptic integral is defined in the
library.

Combined with the reduction of a filter to two-slit rings
(`Cslib.ForMathlib.Complex.twoSlitCap_le_mul_of_meetsGainSpec`), this gives the sharp form of the
minimum-order bound of #10482, milestone 6
(`Cslib.ForMathlib.Complex.agmModulus_div_le_of_meetsGainSpec`): a real-rational transfer function
`P / Q` meeting the gain specification with band edges `wp`, `ws`, passband ratio `L` and stopband
ratio `M` has

  `agmModulus k / agmModulus k₁ ≤ deg Q`,   `k = wp / ws`,   `k₁ = sqrt ((L - 1) / (M - 1))`.

Such a `P / Q` is proper (`Cslib.ForMathlib.Complex.MeetsGainSpec.natDegree_le`) and has `wp < ws`,
so `deg Q` is its order.

Under Gauss's formula this is the classical degree bound `d ≥ K(k) K'(k₁) / (K'(k) K(k₁))` for
elliptic filters, here proved for every real-rational `H` and without a stability hypothesis.
That the bound is attained (Zolotarev, Cauer) is not proved here.

## Proof

Write `C κ = twoSlitCap (κ ^ 2)`, `up t = 2 sqrt t / (1 + t)` and `down κ = (1 - κ') / (1 + κ')`,
so that `up (down κ) = κ`. The Landen step holds in one direction, `C (up t) ≤ 2 C t`
(`Complex.twoSlitCap_le_two_mul`), and the AGM modulus satisfies the exact equation
`agmModulus (up t) = 2 agmModulus t` (`Cslib.ForMathlib.NNReal.agmModulus_landen_up`). So the ratio
`C / agmModulus` does not increase along `up`:

* **lower bound:** `C κ ≥ C (upⁿ κ) / 2ⁿ`, and the semicircle bound at `upⁿ κ → 1` divided by
  `agmModulus (upⁿ κ) = 2ⁿ agmModulus κ` tends to `1`
  (`Cslib.ForMathlib.NNReal.tendsto_semicircle_div_agmModulus`);
* **upper bound:** `C κ ≤ 2ᵐ C (downᵐ κ) = 2ᵐ C (up t)` with `t = downᵐ⁺¹ κ → 0`, and the annulus
  bound for `C (up t)` divided by `agmModulus (up t) = agmModulus κ / 2ᵐ` tends to `1`
  (`Cslib.ForMathlib.NNReal.tendsto_annulus_div_agmModulus`).

The iterates converge geometrically: `1 - up t ≤ (1 - t) ^ 2` and `down κ ≤ κ ^ 2`.

## Main results

* `Cslib.ForMathlib.Complex.twoSlitCap_sq_eq_agmModulus`: `twoSlitCap (κ ^ 2) = agmModulus κ` for
  `κ < 1`.
* `Cslib.ForMathlib.Complex.agmModulus_div_le_of_meetsGainSpec`: the minimum-order bound in
  `agmModulus` form.

## References

* [DLMF, section 19.8][DLMF]
-/

public section

open Set Filter Topology Real Polynomial Complex
open scoped ENNReal NNReal
open Cslib.ForMathlib.NNReal (agmModulus agmModulus_pos agmModulus_landen_up agmModulus_landen_down
  tendsto_annulus_div_agmModulus tendsto_semicircle_div_agmModulus)

namespace Cslib.ForMathlib.Complex

/-- The ascending Landen modulus `2 sqrt t / (1 + t)`. -/
private noncomputable def landenUp (t : ℝ≥0) : ℝ≥0 := 2 * NNReal.sqrt t / (1 + t)

/-- The descending Landen modulus `(1 - κ') / (1 + κ')`, `κ' = sqrt (1 - κ ^ 2)`. -/
private noncomputable def landenDown (κ : ℝ≥0) : ℝ≥0 :=
  (1 - NNReal.sqrt (1 - κ ^ 2)) / (1 + NNReal.sqrt (1 - κ ^ 2))

/-- The square of the ascending modulus is the inner plate `4 t / (1 + t) ^ 2` of a Landen step. -/
private theorem coe_landenUp_sq (t : ℝ≥0) : (landenUp t : ℝ) ^ 2 = 4 * t / (1 + t) ^ 2 := by
  simp only [landenUp, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, Real.coe_sqrt,
    NNReal.coe_ofNat, NNReal.coe_one, div_pow, mul_pow]
  rw [Real.sq_sqrt (NNReal.coe_nonneg t)]
  ring

/-- For `0 < t < 1`, the ascending modulus lies in `(0, 1)` and `1 - up t ≤ (1 - t) ^ 2`. -/
private theorem landenUp_bounds {t : ℝ≥0} (h0 : 0 < t) (h1 : t < 1) :
    0 < landenUp t ∧ landenUp t < 1 ∧ 1 - (landenUp t : ℝ) ≤ (1 - t) ^ 2 := by
  have hs0 : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h0)
  have hs1 : √(t : ℝ) < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact_mod_cast h1)
  have hu : (landenUp t : ℝ) = 2 * √(t : ℝ) / (1 + √(t : ℝ) ^ 2) := by
    simp [landenUp]
  have ht : (t : ℝ) = √(t : ℝ) ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  set s := √(t : ℝ)
  refine ⟨NNReal.coe_pos.mp (by rw [hu]; positivity), ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, hu, NNReal.coe_one, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hs1)]
  · rw [hu, ht, show 1 - 2 * s / (1 + s ^ 2) = (1 - s) ^ 2 / (1 + s ^ 2) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (1 - s)) (show 0 ≤ (1 + s) ^ 2 * (1 + s ^ 2) - 1 by
      nlinarith)]

/-- For `0 < κ < 1`, the descending modulus lies in `(0, κ ^ 2]` and `up (down κ) = κ`. -/
private theorem landenDown_bounds {κ : ℝ≥0} (h0 : 0 < κ) (h1 : κ < 1) :
    0 < landenDown κ ∧ (landenDown κ : ℝ) ≤ κ ^ 2 ∧ landenUp (landenDown κ) = κ := by
  have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ zero_le h1.le
  set c : ℝ := ((NNReal.sqrt (1 - κ ^ 2) : ℝ≥0) : ℝ) with hc
  have hc2 : c ^ 2 = 1 - (κ : ℝ) ^ 2 := by
    rw [hc, Real.coe_sqrt, Real.sq_sqrt (NNReal.coe_nonneg _), NNReal.coe_sub hκ2]
    push_cast; ring
  have hc0 : 0 ≤ c := NNReal.coe_nonneg _
  have hc1 : c < 1 := by cast_nlinarith only [hc2, h0]
  have hd : (landenDown κ : ℝ) = (1 - c) / (1 + c) := by
    rw [landenDown, NNReal.coe_div, NNReal.coe_sub (NNReal.sqrt_le_one.mpr tsub_le_self),
      NNReal.coe_add, NNReal.coe_one]
  have hdsq : (landenDown κ : ℝ) = ((κ : ℝ) / (1 + c)) ^ 2 := by
    rw [hd, div_pow, eq_div_iff (by positivity), show (κ : ℝ) ^ 2 = (1 - c) * (1 + c) by
      nlinarith]
    field_simp
  refine ⟨NNReal.coe_pos.mp (by rw [hd]; exact div_pos (by linarith) (by linarith)), ?_, ?_⟩
  · rw [hdsq]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (NNReal.coe_nonneg κ) (by linarith)) 2
  · apply NNReal.eq
    have hsq : √(landenDown κ : ℝ) = κ / (1 + c) := by
      rw [hdsq, Real.sqrt_sq (by positivity)]
    rw [landenUp, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, Real.coe_sqrt, hsq, hd,
      NNReal.coe_ofNat, NNReal.coe_one]
    field_simp
    ring

/-- The Landen step in the modulus: `C (up t) ≤ 2 C t` for `C κ = twoSlitCap (κ ^ 2)`. -/
private theorem twoSlitCap_landenUp_le {t : ℝ≥0} (h0 : 0 < t) (h1 : t < 1) :
    twoSlitCap ((landenUp t : ℝ) ^ 2) ≤ 2 * twoSlitCap ((t : ℝ) ^ 2) := by
  rw [coe_landenUp_sq]
  exact twoSlitCap_le_two_mul (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- The ascending iterates stay in `(0, 1)` and approach `1` geometrically, and along them the
capacity grows by at most `2ⁿ` while `agmModulus` grows by exactly `2ⁿ`. -/
private theorem landenUp_iterate {κ : ℝ≥0} (h0 : 0 < κ) (h1 : κ < 1) (n : ℕ) :
    0 < landenUp^[n] κ ∧ landenUp^[n] κ < 1 ∧ 1 - (landenUp^[n] κ : ℝ) ≤ (1 - κ) ^ 2 ^ n ∧
      twoSlitCap ((landenUp^[n] κ : ℝ) ^ 2) ≤ 2 ^ n * twoSlitCap ((κ : ℝ) ^ 2) ∧
      agmModulus (landenUp^[n] κ) = 2 ^ n * agmModulus κ := by
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    obtain ⟨hp, hl, hr, hC, hA⟩ := ih
    obtain ⟨hp', hl', hr'⟩ := landenUp_bounds hp hl
    have h1' : (0 : ℝ) ≤ 1 - landenUp^[n] κ := sub_nonneg.mpr (by exact_mod_cast hl.le)
    rw [Function.iterate_succ_apply']
    refine ⟨hp', hl', hr'.trans ?_, (twoSlitCap_landenUp_le hp hl).trans ?_, ?_⟩
    · rw [pow_succ 2 n, pow_mul]
      exact pow_le_pow_left₀ h1' hr 2
    · rw [pow_succ (2 : ℝ≥0∞) n, mul_comm _ (2 : ℝ≥0∞), mul_assoc]
      gcongr
    · rw [show landenUp (landenUp^[n] κ) = 2 * NNReal.sqrt (landenUp^[n] κ) /
          (1 + landenUp^[n] κ) from rfl, agmModulus_landen_up hl.le, hA, pow_succ]
      ring

/-- The descending iterates stay in `(0, 1)` and approach `0` geometrically, and the capacity at
`κ` is at most `2ᵐ` times the capacity at `downᵐ κ`, while `agmModulus κ` is exactly `2ᵐ` times
`agmModulus (downᵐ κ)`. -/
private theorem landenDown_iterate {κ : ℝ≥0} (h0 : 0 < κ) (h1 : κ < 1) (m : ℕ) :
    0 < landenDown^[m] κ ∧ landenDown^[m] κ < 1 ∧ (landenDown^[m] κ : ℝ) ≤ κ ^ 2 ^ m ∧
      twoSlitCap ((κ : ℝ) ^ 2) ≤ 2 ^ m * twoSlitCap ((landenDown^[m] κ : ℝ) ^ 2) ∧
      agmModulus κ = 2 ^ m * agmModulus (landenDown^[m] κ) := by
  induction m with
  | zero => simp [h0, h1]
  | succ m ih =>
    obtain ⟨hp, hl, hr, hC, hA⟩ := ih
    obtain ⟨hp', hr', hud⟩ := landenDown_bounds hp hl
    have hl' : landenDown (landenDown^[m] κ) < 1 := by
      have : (landenDown (landenDown^[m] κ) : ℝ) < 1 :=
        hr'.trans_lt (pow_lt_one₀ (NNReal.coe_nonneg _) (by exact_mod_cast hl) two_ne_zero)
      exact_mod_cast this
    rw [Function.iterate_succ_apply']
    refine ⟨hp', hl', hr'.trans ?_, hC.trans ?_, ?_⟩
    · rw [pow_succ 2 m, pow_mul]
      exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hr 2
    · have h := twoSlitCap_landenUp_le hp' hl'
      rw [hud] at h
      rw [pow_succ (2 : ℝ≥0∞) m, mul_assoc]
      gcongr
    · have h := agmModulus_landen_down (κ := landenDown^[m] κ) hl.le
      rw [← landenDown] at h
      rw [hA, h, pow_succ, mul_assoc, mul_div_cancel₀ _ two_ne_zero]

/-- The annulus bound at the end of a descending chain of length `m`:
`C κ ≤ 2ᵐ * (2 π / log (1 / downᵐ⁺¹ κ))`. -/
private theorem twoSlitCap_le_ofReal_annulus {κ : ℝ≥0} (h0 : 0 < κ) (h1 : κ < 1) (m : ℕ) :
    twoSlitCap ((κ : ℝ) ^ 2) ≤ ENNReal.ofReal
      (2 ^ m * (2 * π / Real.log (1 / (landenDown^[m + 1] κ : ℝ)))) := by
  obtain ⟨-, -, -, hC, -⟩ := landenDown_iterate h0 h1 m
  obtain ⟨hp, hl, -⟩ := landenDown_iterate h0 h1 (m + 1)
  have hud := (landenDown_bounds (landenDown_iterate h0 h1 m).1
    (landenDown_iterate h0 h1 m).2.1).2.2
  rw [Function.iterate_succ_apply'] at hp hl ⊢
  have h := condenserCap_twoSlit_le (t := (landenDown (landenDown^[m] κ) : ℝ))
    (by exact_mod_cast hp) (by exact_mod_cast hl)
  rw [← coe_landenUp_sq, hud] at h
  refine hC.trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- The upper half of the identification: `2ᵐ circ (downᵐ⁺¹ κ) → agmModulus κ`. -/
private theorem toReal_twoSlitCap_le_agmModulus {κ : ℝ≥0} (h0 : 0 < κ) (h1 : κ < 1) :
    (twoSlitCap ((κ : ℝ) ^ 2)).toReal ≤ agmModulus κ := by
  have hlog : ∀ m : ℕ, 0 ≤ Real.log (1 / (landenDown^[m + 1] κ : ℝ)) := fun m => by
    obtain ⟨hp, hl, -⟩ := landenDown_iterate h0 h1 (m + 1)
    exact Real.log_nonneg ((one_le_div (by exact_mod_cast hp)).mpr (by exact_mod_cast hl.le))
  have ht : Tendsto (fun m : ℕ => landenDown^[m + 1] κ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m =>
      (landenDown_iterate h0 h1 (m + 1)).1⟩
    refine NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg κ)
        (by exact_mod_cast h1)).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp
        (tendsto_add_atTop_nat 1)) (fun m => NNReal.coe_nonneg _)
      fun m => (landenDown_iterate h0 h1 (m + 1)).2.2.1)
  have hlim := (tendsto_annulus_div_agmModulus.comp ht).mul_const (agmModulus κ : ℝ)
  rw [one_mul] at hlim
  refine ge_of_tendsto' (hlim.congr (f₂ := fun m : ℕ =>
    2 ^ m * (2 * π / Real.log (1 / (landenDown^[m + 1] κ : ℝ)))) fun m => ?_)
    fun m => ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (div_nonneg (by positivity) (hlog m)))
      (twoSlitCap_le_ofReal_annulus h0 h1 m)
  obtain ⟨hp, hl, -, -, hA⟩ := landenDown_iterate h0 h1 m
  have hud := (landenDown_bounds hp hl).2.2
  have hpos : (0 : ℝ) < agmModulus (landenDown^[m] κ) := by
    exact_mod_cast agmModulus_pos hp hl
  simp only [Function.comp_apply, Function.iterate_succ_apply']
  rw [show 2 * NNReal.sqrt (landenDown (landenDown^[m] κ)) /
      (1 + landenDown (landenDown^[m] κ)) = landenUp (landenDown (landenDown^[m] κ)) from rfl,
    hud, hA]
  push_cast
  field_simp

/-- The lower half of the identification: `semi ((upⁿ κ) ^ 2) / 2ⁿ → agmModulus κ`. -/
private theorem agmModulus_le_toReal_twoSlitCap {κ : ℝ≥0} (h0 : 0 < κ) (h1 : κ < 1) :
    (agmModulus κ : ℝ) ≤ (twoSlitCap ((κ : ℝ) ^ 2)).toReal := by
  have hfin : twoSlitCap ((κ : ℝ) ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (twoSlitCap_le_ofReal_annulus h0 h1 0)
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast h0
  have hκ1 : (κ : ℝ) < 1 := by exact_mod_cast h1
  have hy : Tendsto (fun n : ℕ => landenUp^[n] κ ^ 2) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      pow_lt_one₀ zero_le (landenUp_iterate h0 h1 n).2.1 two_ne_zero⟩
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hκ1.le)
      (sub_lt_self 1 hκ0)).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hr : Tendsto (fun n : ℕ => (landenUp^[n] κ : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hz.const_sub 1)
        tendsto_const_nhds (fun n => ?_) fun n => ?_
      · have := (landenUp_iterate h0 h1 n).2.2.1
        linarith
      · exact_mod_cast (landenUp_iterate h0 h1 n).2.1.le
    refine NNReal.tendsto_coe.mp ?_
    simpa using hr.pow 2
  have hlim := (tendsto_semicircle_div_agmModulus.comp hy).mul_const (agmModulus κ : ℝ)
  rw [one_mul] at hlim
  refine le_of_tendsto' (hlim.congr (f₂ := fun n : ℕ => 2 / π * Real.log
    ((1 + ((landenUp^[n] κ ^ 2 : ℝ≥0) : ℝ)) / (1 - ((landenUp^[n] κ ^ 2 : ℝ≥0) : ℝ))) / 2 ^ n)
    fun n => ?_) fun n => ?_
  · obtain ⟨-, -, -, -, hA⟩ := landenUp_iterate h0 h1 n
    have hA0 : (0 : ℝ) < agmModulus κ := by exact_mod_cast agmModulus_pos h0 h1
    simp only [Function.comp_apply, NNReal.sqrt_sq, hA]
    push_cast
    field_simp
  · obtain ⟨hp, hl, -, hC, -⟩ := landenUp_iterate h0 h1 n
    have hs1 : ((landenUp^[n] κ ^ 2 : ℝ≥0) : ℝ) < 1 := by
      exact_mod_cast pow_lt_one₀ zero_le hl two_ne_zero
    have hb : ENNReal.ofReal (2 / π * Real.log ((1 + ((landenUp^[n] κ ^ 2 : ℝ≥0) : ℝ)) /
        (1 - ((landenUp^[n] κ ^ 2 : ℝ≥0) : ℝ)))) ≤ twoSlitCap ((landenUp^[n] κ : ℝ) ^ 2) := by
      have := ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit (NNReal.coe_nonneg _) hs1
      push_cast at this ⊢
      exact this
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    exact ENNReal.div_le_of_le_mul (by rw [mul_comm (twoSlitCap _)]; exact hb.trans hC)

/-- The degenerate two-slit ring with inner plate `{0}` has capacity `0`: it is at most
`2 π / log (1 / t)` for every `0 < t < 1`. -/
private theorem twoSlitCap_zero : twoSlitCap 0 = 0 := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * π / n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (2 * π))
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := condenserCap_twoSlit_le (Real.exp_pos (-n))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Nat.cast_pos.mpr hn)))
  rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp] at h
  exact (twoSlitCap_mono (by positivity)).trans h

/-- **The capacity of the two-slit ring is the AGM modulus.** For `0 ≤ κ < 1`, the condenser with
plates `[0, κ ^ 2]` and `[1, ∞]` on the real axis has capacity
`agmModulus κ = 2 * agm 1 κ / agm 1 (sqrt (1 - κ ^ 2))`, which is `2 K(κ) / K'(κ)` under Gauss's
formula [DLMF, eq. 19.8.5][DLMF] (not formalized here). At `κ = 0` both sides are `0`. -/
theorem twoSlitCap_sq_eq_agmModulus {κ : ℝ≥0} (h1 : κ < 1) :
    twoSlitCap ((κ : ℝ) ^ 2) = (agmModulus κ : ℝ≥0∞) := by
  rcases eq_zero_or_pos κ with rfl | h0
  · simp [twoSlitCap_zero, agmModulus, NNReal.agm_zero_right]
  have hfin : twoSlitCap ((κ : ℝ) ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (twoSlitCap_le_ofReal_annulus h0 h1 0)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal]
  exact congrArg ENNReal.ofReal (le_antisymm (toReal_twoSlitCap_le_agmModulus h0 h1)
    (agmModulus_le_toReal_twoSlitCap h0 h1))

/-- **Minimum-order bound for filters** (#10482, milestone 6). If a real-rational `P / Q` meets
the gain specification with reference level `c > 0`, band edges `0 ≤ wp` and `ws`, passband ratio
`L > 1` and stopband ratio `M > L`, then

  `agmModulus k / agmModulus k₁ ≤ deg Q`,   `k = wp / ws`,   `k₁ = sqrt ((L - 1) / (M - 1))`.

The specification forces `wp < ws` and `deg P ≤ deg Q` (`MeetsGainSpec.natDegree_le`), so `deg Q`
is the order of the filter. With `L = 1 + ε ^ 2` and `M = A ^ 2`, `k₁ = ε / sqrt (A ^ 2 - 1)`.
Under Gauss's formula `agmModulus κ = 2 K(κ) / K'(κ)` [DLMF, eq. 19.8.5][DLMF] this is the
classical degree bound `deg Q ≥ K(k) K'(k₁) / (K'(k) K(k₁))` of elliptic filters; the elliptic
integral `K` is not defined in the library, so the bound is stated with `agmModulus`. It holds for
every real-rational transfer function, stable or not. That elliptic filters attain it (Zolotarev,
Cauer) is not proved here. -/
theorem agmModulus_div_le_of_meetsGainSpec {P Q : ℝ[X]} {wp ws L M c : ℝ}
    (h : MeetsGainSpec P Q wp ws L M c) (hc : 0 < c) (hwp : 0 ≤ wp) (hL : 1 < L) (hLM : L < M) :
    (agmModulus (wp / ws).toNNReal : ℝ) /
      agmModulus (NNReal.sqrt ((L - 1) / (M - 1)).toNNReal) ≤ Q.natDegree := by
  have hws : wp < ws := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨-, h1, h2⟩ := h.pass (max 0 ws) ⟨le_max_left _ _, max_le hwp hle⟩
    have h3 := (h.stop (max 0 ws) (le_max_right _ _)).2
    have := div_lt_div_of_pos_left hc (by linarith) hLM
    linarith
  have hws0 : 0 < ws := hwp.trans_lt hws
  have hk : (((wp / ws).toNNReal : ℝ)) = wp / ws := Real.coe_toNNReal _ (div_nonneg hwp hws0.le)
  have hr0 : 0 < (L - 1) / (M - 1) := div_pos (by linarith) (by linarith)
  have hr1 : (L - 1) / (M - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hk1 : ((NNReal.sqrt ((L - 1) / (M - 1)).toNNReal : ℝ)) ^ 2 = (L - 1) / (M - 1) := by
    rw [Real.coe_sqrt, Real.sq_sqrt (NNReal.coe_nonneg _), Real.coe_toNNReal _ hr0.le]
  have h1 : (wp / ws).toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, hk, NNReal.coe_one, div_lt_one hws0]
    exact hws
  have h0' : 0 < NNReal.sqrt ((L - 1) / (M - 1)).toNNReal :=
    NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr hr0)
  have h1' : NNReal.sqrt ((L - 1) / (M - 1)).toNNReal < 1 := by
    rw [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0.le,
      NNReal.coe_one]
    exact hr1
  have hcap := twoSlitCap_le_mul_of_meetsGainSpec h hc hwp (by linarith) hLM le_rfl
  rw [← hk, ← hk1, twoSlitCap_sq_eq_agmModulus h1, twoSlitCap_sq_eq_agmModulus h1'] at hcap
  have hle : agmModulus (wp / ws).toNNReal ≤
      (Q.natDegree : ℝ≥0) * agmModulus (NNReal.sqrt ((L - 1) / (M - 1)).toNNReal) := by
    exact_mod_cast hcap
  rw [div_le_iff₀ (by exact_mod_cast agmModulus_pos h0' h1')]
  exact_mod_cast hle

end Cslib.ForMathlib.Complex
