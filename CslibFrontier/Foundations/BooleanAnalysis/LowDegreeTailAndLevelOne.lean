/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tight `(q - 1)` Low-Degree Tail, Sharp `[-1, 1]` Level-1 Inequality, and Non-Vacuity Thresholds

This module strengthens the low-degree tail and Level-`k` / Level-1 inequalities on the Boolean
cube `ι → Bool` beyond the indicator-only bounds in
`CslibFrontier.Foundations.BooleanAnalysis.LevelK`, the constant-16 `[-1, 1]` bound in
`CslibFrontier.Foundations.BooleanAnalysis.LevelOneInequality`, and the `√(2 e) ^ k`-threshold
tail bound in `CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments`:

1. **Tight `(q - 1)` Bonami tail**: choosing `q = 1 + t ^ (2 / k) / e` instead of
   `q = t ^ (2 / k) / e` avoids the `log (q - 1) ≤ log q` loss in `LowDegreeMoments`, gaining an
   exact factor `e ^ (-k / 2)` and widening the valid threshold from `√(2 e) ^ k` to `e ^ (k / 2)`.
2. **Exact optimal-`q` Bonami-vs-Chebyshev threshold**: for `k ≥ 1` and `t > 0`, the direct
   Bonami–Markov tail `(√(q - 1) ^ k / t) ^ q` beats Chebyshev `t ^ (-2)` for some `q ≥ 2` if and
   only if `t ^ (2 / k) > e ^ 2`.
3. **`[-1, 1]`-valued Level-`k` and sharp Level-1 inequalities**: Small-Set Expansion and the
   Level-`k` inequalities extend from `{0, 1}`-indicators to all `[-1, 1]`-valued functions with
   `α = 𝔼 |f|`. The sharp `2 α² ln (1 / α)` Level-1 bound ([ODonnell2014];
   [ImpagliazzoMooreRussell2014] for `{0, 1}`-indicators) extends to `[0, 1]`-valued functions,
   while a literal `2 α² ln (1 / α)` extension to `[-1, 1]` fails on `Fin 3 → Bool`
   (`α = 1/4`, `W¹ = 3/16`); decomposing `f = f⁺ - f⁻` and applying binary-entropy concavity gives
   the sharp `[-1, 1]`-valued Level-1 bound `W¹[f] ≤ 2 α² ln (2 / α)`.
4. **Exact optimal-`ρ` Level-`k` non-vacuity threshold**: for `k ≥ 1` and `0 < α < 1`,
   `inf_{ρ ∈ (0, 1]} α ^ (2 / (1 + ρ)) / ρ ^ k < α` holds if and only if `α < e ^ (-2 k)`.

## Main results

* `Cslib.BitString.dens_le_rpow_of_lowDegree`: direct Bonami–Markov tail `(√(q - 1) ^ k / t) ^ q`
  for `q ≥ 2`.
* `Cslib.BitString.dens_le_exp_neg_half_mul_exp_neg_mul_rpow`: tight `(q - 1)` Bonami low-degree
  tail bound `e ^ (-k / 2) exp (-(k / (2 e)) t ^ (2 / k))` for `k ≥ 1` and `t ≥ e ^ (k / 2)`.
* `Cslib.BitString.exists_bonami_tail_lt_chebyshev_iff`: exact Bonami-vs-Chebyshev threshold
  `t ^ (2 / k) > e ^ 2`.
* `Cslib.BitString.noiseStability_le_expect_abs_rpow_of_abs_le_one`: `[-1, 1]`-valued Small-Set
  Expansion `Stab_ρ[f] ≤ (𝔼 |f|) ^ (2 / (1 + ρ))`.
* `Cslib.BitString.sum_filter_card_le_fourierCoeff_sq_le_log_pow_of_abs_le_one`: Level-`k`
  inequalities for `[-1, 1]`-valued functions.
* `Cslib.BitString.levelWeight_one_le_of_mem_Icc`: sharp Level-1 inequality
  `W¹[g] ≤ 2 (𝔼 g)² ln (1 / 𝔼 g)` for `[0, 1]`-valued functions.
* `Cslib.BitString.levelWeight_one_le_two_mul_sq_mul_log_two_div`: sharp `[-1, 1]`-valued Level-1
  inequality `W¹[f] ≤ 2 (𝔼 |f|)² ln (2 / 𝔼 |f|)`.
* `Cslib.BitString.exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3`:
  counterexample on `Fin 3 → Bool` refuting a literal `2 (𝔼 |f|)² ln (1 / 𝔼 |f|)` Level-1 bound
  on `[-1, 1]`.
* `Cslib.BitString.exists_levelK_rpow_lt_self_iff`: exact optimal-`ρ` Level-`k` non-vacuity
  threshold `α < e ^ (-2 k)`.

## References

* [R. Impagliazzo, C. Moore, A. Russell, *An Entropic Proof of Chang's
  Inequality*][ImpagliazzoMooreRussell2014]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real Filter
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Direct Bonami–Markov tail and tight `(q - 1)` tail bound -/

/-- **Direct Bonami–Markov tail bound**: for any `f ∈ lowDegree ℝ ι k` with `‖f‖_2 > 0`,
every `q ≥ 2`, and every `t > 0`, `Pr[|f| ≥ t ‖f‖_2] ≤ (√(q - 1) ^ k / t) ^ q`. -/
theorem dens_le_rpow_of_lowDegree {k : ℕ} {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k)
    (hf0 : 0 < lpNorm 2 f) {q t : ℝ} (hq : 2 ≤ q) (ht : 0 < t) :
    (dens {x | t * lpNorm 2 f ≤ |f x|} : ℝ) ≤ (√(q - 1) ^ k / t) ^ q := by
  classical
  set N := lpNorm 2 f
  have hqpos : 0 < q := by linarith
  have hmain : (t * N) ^ q * (dens ({x | t * N ≤ |f x|} : Finset (ι → Bool)) : ℝ) ≤
      (√(q - 1) ^ k * N) ^ q :=
    calc (t * N) ^ q * (dens ({x | t * N ≤ |f x|} : Finset (ι → Bool)) : ℝ)
        ≤ (t * N) ^ q * (dens ({x | (t * N) ^ q ≤ |f x| ^ q} : Finset (ι → Bool)) : ℝ) :=
          mul_le_mul_of_nonneg_left (mod_cast dens_le_dens fun x hx => mem_filter.2 ⟨mem_univ x,
            Real.rpow_le_rpow (by positivity) (mem_filter.1 hx).2 hqpos.le⟩) (by positivity)
      _ ≤ 𝔼 x, |f x| ^ q := Fintype.mul_dens_filter_le_expect (fun _ => by positivity)
          ((t * N) ^ q) (f := fun x => |f x| ^ q)
      _ = lpNorm q f ^ q := (lpNorm_rpow hqpos.ne' f).symm
      _ ≤ (√(q - 1) ^ k * N) ^ q :=
          Real.rpow_le_rpow (lpNorm_nonneg _ _) (lpNorm_le_sqrt_pow_mul_lpNorm_two hq hf) hqpos.le
  rw [Real.mul_rpow ht.le hf0.le, Real.mul_rpow (by positivity) hf0.le] at hmain
  rw [Real.div_rpow (by positivity) ht.le, le_div_iff₀ (by positivity)]
  nlinarith [Real.rpow_pos_of_pos hf0 q]

/-- **Tight `(q - 1)` Bonami low-degree tail bound**: for `k ≥ 1`, `f ∈ lowDegree ℝ ι k` with
`‖f‖_2 > 0`, and `t ≥ e ^ (k / 2)`,
`Pr[|f| ≥ t ‖f‖_2] ≤ e ^ (-k / 2) exp (-(k / (2 e)) t ^ (2 / k))`.
Upgrades `dens_le_exp_neg_mul_rpow` by the factor `e ^ (-k / 2)` and widens the threshold from
`√(2 e) ^ k` to `e ^ (k / 2)`. -/
theorem dens_le_exp_neg_half_mul_exp_neg_mul_rpow {k : ℕ} (hk : 0 < k) {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) (hf0 : 0 < lpNorm 2 f) {t : ℝ} (ht : Real.exp (k / 2 : ℝ) ≤ t) :
    (dens {x | t * lpNorm 2 f ≤ |f x|} : ℝ) ≤
      Real.exp (-(k / 2 : ℝ)) * Real.exp (-(k / (2 * Real.exp 1) * t ^ (2 / k : ℝ))) := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  set s := t ^ (2 / k : ℝ)
  have hs_ge_e : Real.exp 1 ≤ s := by real_log [s, ht]
  have hq2 : 2 ≤ 1 + s / Real.exp 1 := by linarith [(one_le_div (Real.exp_pos 1)).2 hs_ge_e]
  refine (dens_le_rpow_of_lowDegree hf hf0 hq2 ht0).trans ?_
  rw [add_sub_cancel_left]
  real_log [s]

/-! ### Exact optimal-`q` Bonami-vs-Chebyshev threshold -/

/-- For all `t > 1`, `2 (t - 1) / (t + 1) < log t`. -/
private theorem two_mul_sub_div_add_lt_log {t : ℝ} (ht : 1 < t) :
    2 * (t - 1) / (t + 1) < Real.log t := by
  let g : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hstrict : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun x hx => ?_
    · exact (Real.continuousOn_log.mono fun x hx =>
        ne_of_gt (by linarith [Set.mem_Ici.1 hx])).sub
        ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
          (continuousOn_id.add continuousOn_const) fun x hx =>
          ne_of_gt (show 0 < x + 1 by linarith [Set.mem_Ici.1 hx]))
    · rw [interior_Ici] at hx
      have hx1 : 1 < x := Set.mem_Ioi.1 hx
      have hd : HasDerivAt g ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
        convert (Real.hasDerivAt_log (by linarith)).sub
          ((((hasDerivAt_id' x).sub_const 1).const_mul 2).div
            ((hasDerivAt_id' x).add_const 1) (by linarith)) using 1
        field_simp
        ring
      rw [hd.deriv]
      exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have h0 := hstrict (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht
  simp only [g, Real.log_one, sub_self, mul_zero, zero_div] at h0
  linarith

/-- **Exact Bonami-vs-Chebyshev threshold**: for `k ≥ 1` and `t > 0`, the optimal-`q` Bonami–Markov
tail `(√(q - 1) ^ k / t) ^ q` beats Chebyshev `t ^ (-2)` for some `q ≥ 2` if and only if
`t ^ (2 / k) > e ^ 2`. -/
theorem exists_bonami_tail_lt_chebyshev_iff {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    (∃ q : ℝ, 2 ≤ q ∧ (√(q - 1) ^ k / t) ^ q < t ^ (-2 : ℝ)) ↔
      Real.exp 2 < t ^ (2 / k : ℝ) := by
  set v := t ^ (2 / k : ℝ)
  have hiff (q : ℝ) (hq : 2 ≤ q) :
      (√(q - 1) ^ k / t) ^ q < t ^ (-2 : ℝ) ↔
        q * Real.log (q - 1) < (q - 2) * Real.log v := by
    have hq1 : 0 < q - 1 := by linarith
    constructor <;> intro h <;> real_log [v, h]
  constructor
  · rintro ⟨q, hq, hlt⟩
    rw [hiff q hq] at hlt
    rcases hq.eq_or_lt with rfl | hqgt
    · norm_num at hlt
    · have hlog := (div_lt_iff₀ (by linarith)).1
        (two_mul_sub_div_add_lt_log (by linarith : 1 < q - 1))
      have h2lt : 2 < Real.log v := by nlinarith
      real_log [v, h2lt]
  · intro hv
    have h2lt : 2 < Real.log v := by real_log [v, hv]
    refine ⟨2 + (Real.log v - 2) / 2, by linarith, (hiff _ (by linarith)).2 ?_⟩
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + (Real.log v - 2) / 2 - 1)
    nlinarith

/-! ### `[-1, 1]`-valued Level-`k` and sharp Level-1 inequalities -/

/-- For any `[-1, 1]`-valued function `f` and `0 ≤ ρ ≤ 1`,
`Stab_ρ[f] ≤ (𝔼 |f|) ^ (2 / (1 + ρ))`. -/
theorem noiseStability_le_expect_abs_rpow_of_abs_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    noiseStability ρ f ≤ (𝔼 x, |f x|) ^ (2 / (1 + ρ)) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  refine (noiseStability_le_lpNorm_sq hρ hρ' f).trans ?_
  rw [lpNorm, ← Real.rpow_two, ← Real.rpow_mul (expect_abs_rpow_nonneg _ _), inv_mul_eq_div]
  refine Real.rpow_le_rpow (expect_abs_rpow_nonneg _ _)
    (expect_le_expect fun x _ => ?_) (by positivity)
  rcases (abs_nonneg (f x)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow h1ρ.ne']
  · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hf x) (by linarith)).trans_eq (Real.rpow_one _)

/-- **Level-`k` Inequalities for `[-1, 1]`-valued functions**: if `|f x| ≤ 1` everywhere,
`0 < 𝔼 |f|`, and `1 ≤ k ≤ 2 ln (1 / 𝔼 |f|)`, then
`W^{≤k}[f] ≤ (2 e / k · ln (1 / 𝔼 |f|)) ^ k (𝔼 |f|)²` [ODonnell2014]. -/
theorem sum_filter_card_le_fourierCoeff_sq_le_log_pow_of_abs_le_one {k : ℕ} (hk : 0 < k)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (hα₀ : 0 < 𝔼 x, |f x|)
    (hkα : (k : ℝ) ≤ 2 * Real.log (𝔼 x, |f x|)⁻¹) :
    ∑ S with #S ≤ k, fourierCoeff f S ^ 2 ≤
      (2 * Real.exp 1 / k * Real.log (𝔼 x, |f x|)⁻¹) ^ k * (𝔼 x, |f x|) ^ 2 := by
  set α := 𝔼 x, |f x|
  set L := Real.log α⁻¹
  have hkr : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hL : 0 < L := by linarith
  have hα₁ : α < 1 := (Real.log_neg_iff hα₀).1 (neg_pos.1 (Real.log_inv α ▸ hL))
  set ρ := (k : ℝ) / (2 * L)
  have hρ₀ : 0 < ρ := by positivity
  have hρ₁ : ρ ≤ 1 := (div_le_one (by positivity)).2 hkα
  have hW := (pow_mul_sum_filter_card_le_le_noiseStability hρ₀.le hρ₁ k f).trans
    (noiseStability_le_expect_abs_rpow_of_abs_le_one hρ₀.le hρ₁ hf)
  have hlogα : Real.log α ≠ 0 := (Real.log_neg hα₀ hα₁).ne
  have hexp : α ^ (2 / (1 + ρ)) ≤ α ^ 2 * Real.exp k :=
    (Real.rpow_le_rpow_of_exponent_ge (z := 2 * (1 - ρ)) hα₀ hα₁.le
      ((le_div_iff₀ (by linarith)).2 (by nlinarith))).trans_eq (by real_log [ρ, L])
  refine ((le_div_iff₀ (pow_pos hρ₀ k)).2 ((mul_comm _ _).trans_le (hW.trans hexp))).trans_eq ?_
  real_log [ρ]

/-- **Sharp Level-1 Inequality for `[0, 1]`-valued functions**: if `0 ≤ g x ≤ 1` everywhere, then
`W¹[g] ≤ 2 (𝔼 g)² ln (1 / 𝔼 g)` (extending the sharp `{0, 1}`-indicator bound of
[ODonnell2014] and [ImpagliazzoMooreRussell2014] to `[0, 1]`). -/
theorem levelWeight_one_le_of_mem_Icc {g : (ι → Bool) → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∀ x, g x ≤ 1) :
    levelWeight 1 g ≤ 2 * (𝔼 x, g x) ^ 2 * Real.log (𝔼 x, g x)⁻¹ := by
  set α := 𝔼 x, g x
  have hbound {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
      levelWeight 1 g ≤ (α ^ (2 / (1 + ρ)) - α ^ 2) / ρ := by
    have hW : α ^ 2 + ρ * levelWeight 1 g ≤ noiseStability ρ g := by
      rw [noiseStability_eq_sum, levelWeight, mul_sum, sum_filter,
        show α ^ 2 = ∑ S : Finset ι, if S = ∅ then fourierCoeff g S ^ 2 else 0 by
          simp [α, fourierCoeff_empty], ← sum_add_distrib]
      refine sum_le_sum fun S _ => ?_
      by_cases h0 : S = ∅
      · simp only [h0, ↓reduceIte, card_empty, zero_ne_one, add_zero, pow_zero, one_mul, le_refl]
      · by_cases h1 : #S = 1
        · simp only [h0, h1, ↓reduceIte, zero_add, pow_one, le_refl]
        · simp only [h0, h1, ↓reduceIte, add_zero]
          positivity
    have hstab := noiseStability_le_expect_abs_rpow_of_abs_le_one hρ.le hρ'
      fun x => (abs_of_nonneg (hg0 x)).trans_le (hg1 x)
    rw [show (𝔼 x, |g x|) = α from expect_congr rfl fun x _ => abs_of_nonneg (hg0 x)] at hstab
    rw [le_div_iff₀ hρ, mul_comm]
    linarith
  have hα0 : 0 ≤ α := expect_nonneg fun x _ => hg0 x
  rcases hα0.eq_or_lt with hα | hα
  · have h := hbound zero_lt_one le_rfl
    rw [← hα] at h ⊢
    simpa using h
  have hd : HasDerivAt (fun ρ : ℝ => α ^ (2 / (1 + ρ))) (2 * α ^ 2 * Real.log α⁻¹) 0 := by
    convert ((hasDerivAt_const 0 (2 : ℝ)).div ((hasDerivAt_id' (0 : ℝ)).const_add 1)
      (by norm_num)).const_rpow hα using 1
    rw [Real.log_inv]
    norm_num
    ring
  have hlim := hd.tendsto_slope_zero_right
  simp only [zero_add, add_zero, smul_eq_mul, div_one, Real.rpow_two] at hlim
  exact ge_of_tendsto hlim <| Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun ρ hρ => by
    simpa only [div_eq_inv_mul] using hbound hρ.1 hρ.2

/-- **Sharp Level-1 Inequality for `[-1, 1]`-valued functions**: for every
`f : (ι → Bool) → ℝ` with `|f x| ≤ 1` everywhere, `W¹[f] ≤ 2 (𝔼 |f|)² ln (2 / 𝔼 |f|)`. Extends
the sharp `{0, 1}`-indicator bound `2 α² ln (1 / α)` ([ODonnell2014];
[ImpagliazzoMooreRussell2014]) to `[-1, 1]`-valued functions by decomposing `f = f⁺ - f⁻` and
applying binary-entropy concavity, replacing `ln (1 / α)` (which fails on `[-1, 1]`, see
`exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3`) with the sharp
`ln (2 / α)`. -/
theorem levelWeight_one_le_two_mul_sq_mul_log_two_div {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) :
    levelWeight 1 f ≤ 2 * (𝔼 x, |f x|) ^ 2 * Real.log (2 / 𝔼 x, |f x|) := by
  let p := fun x => (f x)⁺
  let m := fun x => (f x)⁻
  have hsub : f = fun x => p x - m x := funext fun x => (posPart_sub_negPart (f x)).symm
  have hWp := levelWeight_one_le_of_mem_Icc (g := p) (fun _ => posPart_nonneg _)
    fun x => sup_le ((le_abs_self _).trans (hf x)) zero_le_one
  have hWm := levelWeight_one_le_of_mem_Icc (g := m) (fun _ => negPart_nonneg _)
    fun x => sup_le ((neg_le_abs _).trans (hf x)) zero_le_one
  set a := 𝔼 x, p x
  set b := 𝔼 x, m x
  rw [show (𝔼 x, |f x|) = a + b from
    (expect_congr rfl fun x _ => (posPart_add_negPart (f x)).symm).trans (expect_add_distrib ..)]
  have h0 {u : (ι → Bool) → ℝ} (hu : levelWeight 1 u ≤ 0) (i : ι) : fourierCoeff u {i} = 0 := by
    nlinarith [single_le_sum (f := fun j => fourierCoeff u {j} ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i), levelWeight_one u]
  have hlog {x : ℝ} (hx : 0 ≤ x) : 2 * x ^ 2 * Real.log x⁻¹ ≤ 2 * x ^ 2 * Real.log (2 / x) :=
    hx.eq_or_lt.elim (fun h => by simp [← h]) fun hx =>
      mul_le_mul_of_nonneg_left (by real_log) (by positivity)
  rcases (show 0 ≤ a from expect_nonneg fun _ _ => posPart_nonneg _).eq_or_lt with ha' | ha
  · simp only [← ha', zero_add] at hWp ⊢
    exact le_trans (by simpa [hsub, levelWeight_one, fourierCoeff_sub, h0 (by simpa using hWp)]
      using hWm) (hlog (expect_nonneg fun _ _ => negPart_nonneg _))
  rcases (show 0 ≤ b from expect_nonneg fun _ _ => negPart_nonneg _).eq_or_lt with hb' | hb
  · simp only [← hb', add_zero] at hWm ⊢
    exact le_trans (by simpa [hsub, levelWeight_one, fourierCoeff_sub, h0 (by simpa using hWm)]
      using hWp) (hlog ha.le)
  have htri : a * b * levelWeight 1 f ≤ (a + b) * (b * levelWeight 1 p + a * levelWeight 1 m) := by
    simp only [hsub, levelWeight_one, fourierCoeff_sub, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (b * fourierCoeff p {i} + a * fourierCoeff m {i})]
  have hstep {x : ℝ} (hx : 0 < x) : x * (Real.log x⁻¹ - Real.log (2 / (a + b))) ≤ (a + b) / 2 - x :=
    (mul_le_mul_of_nonneg_left ((by real_log : Real.log x⁻¹ - Real.log (2 / (a + b)) =
      Real.log ((a + b) / (2 * x))).trans_le (Real.log_le_sub_one_of_pos (by positivity)))
      hx.le).trans_eq (by field_simp)
  exact le_of_mul_le_mul_left (htri.trans <| (mul_le_mul_of_nonneg_left
    ((show b * levelWeight 1 p + a * levelWeight 1 m ≤
        2 * a * b * (a * Real.log a⁻¹ + b * Real.log b⁻¹) by nlinarith).trans
      (mul_le_mul_of_nonneg_left (show a * Real.log a⁻¹ + b * Real.log b⁻¹ ≤
        (a + b) * Real.log (2 / (a + b)) by linarith [hstep ha, hstep hb]) (by positivity)))
    (by positivity)).trans_eq (by ring)) (mul_pos ha hb)

/-- **Refutation of a literal `2 α² ln (1 / α)` Level-1 bound on `[-1, 1]`**: refutes extending
the `{0, 1}`-indicator bound `2 α² ln (1 / α)` [ODonnell2014] verbatim to `[-1, 1]`-valued
functions on `Fin 3 → Bool`. The antipodal indicator of `{000, 111}` satisfies `|f x| ≤ 1`,
`α = 𝔼 |f| = 1/4`, and `W¹[f] = 3/16 > 2 α² ln (1 / α)`. -/
theorem exists_abs_le_one_levelWeight_one_gt_two_mul_sq_mul_log_inv_fin3 :
    ∃ f : (Fin 3 → Bool) → ℝ, (∀ x, |f x| ≤ 1) ∧
      (𝔼 x, |f x|) = 1 / 4 ∧
      2 * (𝔼 x, |f x|) ^ 2 * Real.log (𝔼 x, |f x|)⁻¹ < levelWeight 1 f := by
  let f : (Fin 3 → Bool) → ℤ := fun x =>
    if x = fun _ => false then 1 else if x = fun _ => true then -1 else 0
  have hα : (𝔼 x, |(f x : ℝ)|) = 1 / 4 := by
    rw [Fintype.expect_eq_sum_div_card,
      show (∑ x : Fin 3 → Bool, |(f x : ℝ)|) = 2 by
        exact_mod_cast (by decide : ∑ x : Fin 3 → Bool, |f x| = 2)]
    norm_num
  have hfc (i : Fin 3) : fourierCoeff (fun x => (f x : ℝ)) {i} = 1 / 4 := by
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
    simp only [chi_singleton, signVal_eq_neg_one_pow,
      show (∑ x : Fin 3 → Bool, (f x : ℝ) * (-1) ^ (x i).toNat) = 2 by
        exact_mod_cast (by decide : ∀ i : Fin 3,
          ∑ x : Fin 3 → Bool, f x * (-1) ^ (x i).toNat = 2) i]
    norm_num
  refine ⟨fun x => (f x : ℝ), fun x => ?_, hα, ?_⟩
  · dsimp only
    exact_mod_cast (by decide : ∀ x, |f x| ≤ 1) x
  rw [hα, levelWeight_one]
  simp only [hfc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  real_log [Real.log_two_lt_d9]

/-! ### Exact optimal-`ρ` Level-`k` non-vacuity threshold -/

/-- **Exact optimal-`ρ` Level-`k` non-vacuity threshold**: for `k ≥ 1` and `0 < α < 1`,
`inf_{ρ ∈ (0, 1]} α ^ (2 / (1 + ρ)) / ρ ^ k < α` holds if and only if `α < e ^ (-2 k)`. -/
theorem exists_levelK_rpow_lt_self_iff {k : ℕ} (hk : 0 < k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ α ^ (2 / (1 + ρ)) / ρ ^ k < α) ↔
      α < Real.exp (-(2 * k : ℝ)) := by
  set L := Real.log α⁻¹
  have hL : 0 < L := Real.log_pos ((one_lt_inv₀ hα0).2 hα1)
  have hiff {ρ : ℝ} (hρ0 : 0 < ρ) :
      α ^ (2 / (1 + ρ)) / ρ ^ k < α ↔ (k : ℝ) * (-Real.log ρ) < (1 - ρ) / (1 + ρ) * L := by
    have h1ρ : 0 < 1 + ρ := by linarith
    constructor <;> intro h <;> real_log [L, h]
  constructor
  · rintro ⟨ρ, hρ0, hρ1, hlt⟩
    rw [hiff hρ0] at hlt
    rcases hρ1.eq_or_lt with rfl | hρlt
    · norm_num at hlt
    · have hlog := two_mul_sub_div_add_lt_log ((one_lt_inv₀ hρ0).2 hρlt)
      rw [Real.log_inv, show 2 * (ρ⁻¹ - 1) / (ρ⁻¹ + 1) = 2 * ((1 - ρ) / (1 + ρ)) by
        field_simp] at hlog
      have h2kL : 2 * (k : ℝ) < L := by
        nlinarith [div_pos (sub_pos.2 hρlt) (by linarith : 0 < 1 + ρ)]
      real_log [L, h2kL]
  · intro hlt
    have h2kL : 2 * (k : ℝ) < L := by real_log [L, hlt]
    set ρ := L / (2 * (L - k))
    have hρ0 : 0 < ρ := div_pos hL (by linarith)
    have hρ1 : ρ < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨ρ, hρ0, hρ1.le, (hiff hρ0).2 ?_⟩
    have hlog : -Real.log ρ ≤ ρ⁻¹ - 1 := by
      simpa [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.2 hρ0)
    have hLk : 0 < L - k := by linarith
    have h3 : 0 < 3 * L - 2 * k := by linarith
    have hdiff : (1 - ρ) / (1 + ρ) * L - k * (ρ⁻¹ - 1) =
        (L - 2 * k) ^ 2 * (L - k) / (L * (3 * L - 2 * k)) := by
      rw [eq_div_iff (by positivity)]
      dsimp only [ρ]
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_pos.2 hk).le,
      div_pos (mul_pos (sq_pos_of_pos (by linarith : 0 < L - 2 * k)) hLk) (mul_pos hL h3)]

end Cslib.BitString
