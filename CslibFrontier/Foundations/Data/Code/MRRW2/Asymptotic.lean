/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MRRW
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Code.MRRW2.Finite
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.RealLog

/-!
# Asymptotic second MRRW rate bound and strict separation from MRRW1

This module derives the asymptotic second McEliece–Rodemich–Rumsey–Welch rate upper bound
`Cslib.Code.mrrw2Rate` from the finite Hahn-polynomial bound `Cslib.Code.mrrw2_code_card_le`,
proves `Cslib.Code.eventually_rate_le_mrrw2`, and proves the strict separation
`Cslib.Code.mrrw2Rate_lt_mrrw1Rate` below `Cslib.Code.mrrw1Rate` on `(0, 1 / 4]`.

## Main definitions

* `Cslib.Code.mrrw2Transform`: auxiliary binary entropy transform `g(x) = H((1 - √(1 - x)) / 2)`.
* `Cslib.Code.mrrw2ParamRate`: two-parameter MRRW2 rate expression
  `1 + g(u²) - g(u² + 2 δ u + 2 δ)`.
* `Cslib.Code.mrrw2Rate`: the second MRRW asymptotic rate bound `R₂(δ)`.

## Main results

* `Cslib.Code.mrrw2Rate_le_mrrw1Rate`: `mrrw2Rate δ ≤ mrrw1Rate δ` for `δ ≤ 1 / 2`.
* `Cslib.Code.eventually_rate_le_mrrw2Param`, `Cslib.Code.eventually_rate_le_mrrw2`: asymptotic
  second MRRW rate upper bounds along families of binary codes.
* `Cslib.Code.mrrw2Rate_lt_mrrw1Rate`: strict separation `mrrw2Rate δ < mrrw1Rate δ` on
  `(0, 1 / 4]`.

## References

* [R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte--MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

public section

namespace Cslib.Code

open Finset Filter

section AsymptoticMRRW2

/-- The MRRW2 auxiliary entropy transform
`g(x) = binEntropy ((1 - √(1 - x)) / 2) / log 2` for `x ∈ [0, 1]`. -/
@[expose] noncomputable def mrrw2Transform (x : ℝ) : ℝ :=
  Real.binEntropy ((1 - Real.sqrt (1 - x)) / 2) / Real.log 2

/-- The two-parameter MRRW2 asymptotic rate expression
`1 + g(u ^ 2) - g(u ^ 2 + 2 * δ * u + 2 * δ)` [McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def mrrw2ParamRate (δ u : ℝ) : ℝ :=
  1 + mrrw2Transform (u ^ 2) - mrrw2Transform (u ^ 2 + 2 * δ * u + 2 * δ)

/-- **The second McEliece–Rodemich–Rumsey–Welch asymptotic rate bound**
`R₂(δ) = inf_{u ∈ [0, 1 - 2 δ]} (1 + g(u²) - g(u² + 2 δ u + 2 δ))`
[McElieceRodemichRumseyWelch1977]. -/
@[expose] noncomputable def mrrw2Rate (δ : ℝ) : ℝ :=
  sInf (mrrw2ParamRate δ '' Set.Icc 0 (1 - 2 * δ))

@[simp]
theorem mrrw2Transform_zero : mrrw2Transform 0 = 0 := by
  simp [mrrw2Transform]

@[simp]
theorem mrrw2Transform_one : mrrw2Transform 1 = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp [mrrw2Transform, one_div, Real.binEntropy_two_inv, div_self hlog2]

theorem mrrw2Transform_nonneg {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ mrrw2Transform x := by
  have hs0 : 0 ≤ Real.sqrt (1 - x) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  exact div_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith)) (Real.log_pos one_lt_two).le

scoped grind_pattern mrrw2Transform_nonneg => mrrw2Transform x

theorem mrrw2Transform_le_one (x : ℝ) : mrrw2Transform x ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

scoped grind_pattern mrrw2Transform_le_one => mrrw2Transform x

private lemma continuous_mrrw2Transform : Continuous mrrw2Transform := by
  unfold mrrw2Transform
  fun_prop

private lemma continuous_mrrw2ParamRate_left (u : ℝ) :
    Continuous fun δ => mrrw2ParamRate δ u := by
  unfold mrrw2ParamRate
  have hc := continuous_mrrw2Transform
  fun_prop

private lemma continuous_mrrw2ParamRate_right (δ : ℝ) : Continuous (mrrw2ParamRate δ) := by
  unfold mrrw2ParamRate
  have hc := continuous_mrrw2Transform
  fun_prop

private lemma sqrt_one_sub_one_sub_two_mul_sq (δ : ℝ) :
    Real.sqrt (1 - (1 - 2 * δ) ^ 2) = 2 * Real.sqrt (δ * (1 - δ)) := by
  rw [show 1 - (1 - 2 * δ) ^ 2 = (2 : ℝ) ^ 2 * (δ * (1 - δ)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

@[simp, scoped grind =]
theorem mrrw2ParamRate_zero (u : ℝ) : mrrw2ParamRate 0 u = 1 := by
  simp [mrrw2ParamRate]

theorem mrrw2ParamRate_endpt (δ : ℝ) : mrrw2ParamRate δ (1 - 2 * δ) = mrrw1Rate δ := by
  have hsq : (1 - 2 * δ) ^ 2 + 2 * δ * (1 - 2 * δ) + 2 * δ = 1 := by ring
  rw [mrrw2ParamRate, hsq, mrrw2Transform_one, add_sub_cancel_left, mrrw2Transform, mrrw1Rate,
    sqrt_one_sub_one_sub_two_mul_sq]
  congr 2
  ring

theorem mrrw2ParamRate_nonneg (δ u : ℝ) : 0 ≤ mrrw2ParamRate δ u := by
  have _ : 0 ≤ u ^ 2 := sq_nonneg u
  grind [mrrw2ParamRate]

scoped grind_pattern mrrw2ParamRate_nonneg => mrrw2ParamRate δ u

theorem mrrw2Rate_nonneg {δ : ℝ} (hδ : δ ≤ 1 / 2) : 0 ≤ mrrw2Rate δ := by
  refine le_csInf ((Set.nonempty_Icc.mpr (by linarith)).image _) ?_
  rintro _ ⟨u, -, rfl⟩
  grind

@[simp]
theorem mrrw2Rate_zero : mrrw2Rate 0 = 1 := by
  refine le_antisymm
    (csInf_le ⟨0, fun _ ⟨u, _, hu⟩ => hu ▸ by grind⟩ ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩)
    (le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) fun _ ⟨u, _, hu⟩ => by grind)

theorem mrrw2Rate_half : mrrw2Rate (1 / 2) = 0 := by
  have h0 : mrrw2ParamRate (1 / 2) 0 = 0 := by
    have h := mrrw2ParamRate_endpt (1 / 2)
    have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, mrrw1Rate, hsq, sub_self,
      Real.binEntropy_zero, zero_div] at h
    exact h
  exact le_antisymm
    (csInf_le ⟨0, fun _ ⟨u, _, hu⟩ => hu ▸ by grind⟩ ⟨0, ⟨le_rfl, by norm_num⟩, h0⟩)
    (mrrw2Rate_nonneg le_rfl)

/-- For every `δ ≤ 1 / 2`, `mrrw2Rate δ ≤ mrrw1Rate δ` (attained at the endpoint
`u = 1 - 2 * δ`). -/
theorem mrrw2Rate_le_mrrw1Rate {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    mrrw2Rate δ ≤ mrrw1Rate δ :=
  csInf_le ⟨0, fun _ ⟨u, _, hu⟩ => hu ▸ by grind⟩
    ⟨1 - 2 * δ, ⟨by linarith, le_rfl⟩, mrrw2ParamRate_endpt δ⟩

private lemma sqrt_div_self {x : ℝ} (hx : 0 < x) : Real.sqrt x / x = (Real.sqrt x)⁻¹ := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  field_simp
  exact Real.sq_sqrt hx.le

private lemma tendsto_floor_mul_div {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun s => (⌊c * (n s : ℝ)⌋₊ : ℝ) / (n s : ℝ)) l (nhds c) := by
  have hinv := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := c)).sub hinv) tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_pos : (0 : ℝ) < n s := Nat.cast_pos.mpr hs1
    have hlt := Nat.sub_one_lt_floor (c * (n s : ℝ))
    rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hn_pos]
    linarith
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hn_pos : (0 : ℝ) < n s := Nat.cast_pos.mpr hs1
    exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg hc hn_pos.le))

private lemma tendsto_sqrt_natCast_atTop {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) : Tendsto (fun s => Real.sqrt (n s : ℝ)) l atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)

private lemma tendsto_floor_sqrt_atTop {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) : Tendsto (fun s => ⌊Real.sqrt (n s : ℝ)⌋₊) l atTop :=
  tendsto_atTop.mpr fun K =>
    ((tendsto_sqrt_natCast_atTop hn).eventually_ge_atTop K).mono fun _ hs => Nat.le_floor hs

private lemma tendsto_floor_sqrt_div_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun s => (⌊Real.sqrt (n s : ℝ)⌋₊ : ℝ) / (n s : ℝ)) l (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_sqrt_natCast_atTop hn))
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hn.eventually_ge_atTop 1] with s hs1
  have hn_pos : (0 : ℝ) < n s := Nat.cast_pos.mpr hs1
  exact (div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) hn_pos.le).trans_eq
    (sqrt_div_self hn_pos)

private lemma tendsto_logb_quad_div_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun s => Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / (n s : ℝ)) l (nhds 0) := by
  have hnR : Tendsto (fun s => (n s : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hn.eventually_ge_atTop 1, hnR.eventually_gt_atTop (6 / ε),
    hnR.eventually (Real.eventually_logb_le_mul_rpow one_lt_two one_pos
      (by positivity : 0 < ε / 4))] with s hs1 hbig hlog
  have hn_ge : (1 : ℝ) ≤ n s := Nat.one_le_cast.mpr hs1
  have hnn : 0 ≤ Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / (n s : ℝ) :=
    div_nonneg (Real.logb_nonneg one_lt_two (by nlinarith)) (by linarith)
  have hup : Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) ≤ 3 + 2 * Real.logb 2 (n s : ℝ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by nlinarith : 4 * (n s : ℝ) * ((n s : ℝ) + 1) ≤ (2 : ℝ) ^ 3 * (n s : ℝ) ^ 2)).trans_eq <| by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
  rw [Real.rpow_one] at hlog
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ (by linarith)]
  have h6 : 6 < (n s : ℝ) * ε := (div_lt_iff₀ hε).mp hbig
  linarith

/-- Normalized Hahn window upper bound in fractional coordinates `(α, β, μ, ν, ρ)` representing
`(w / n, t / n, m / n, 1 / n, 1 / m)`. -/
private noncomputable def hahnWindowNorm (α β μ ν ρ : ℝ) : ℝ :=
  (1 + ν) * (α - (β - μ) + ν) * (1 - α - (β - μ) + ν) / (1 - 2 * β) ^ 2 -
    2 * (1 - ρ) *
      ((α - β) * (1 - α - β) * Real.sqrt ((β - μ + ν) * (1 + ν - β)) /
        (1 + ν - 2 * (β - μ)) ^ 2)

private lemma tendsto_hahnWindowNorm {σ : Type*} {l : Filter σ} {a b c d e : σ → ℝ}
    {α β : ℝ} (hβ : 1 - 2 * β ≠ 0) (ha : Tendsto a l (nhds α)) (hb : Tendsto b l (nhds β))
    (hc : Tendsto c l (nhds 0)) (hd : Tendsto d l (nhds 0)) (he : Tendsto e l (nhds 0)) :
    Tendsto (fun s => hahnWindowNorm (a s) (b s) (c s) (d s) (e s)) l
      (nhds (hahnWindowNorm α β 0 0 0)) := by
  unfold hahnWindowNorm
  have hden : (1 - 2 * β) ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hden' : (1 + 0 - 2 * (β - 0)) ^ 2 ≠ 0 := by simpa using hden
  exact ((((tendsto_const_nhds.add hd).mul ((ha.sub (hb.sub hc)).add hd)).mul
    (((tendsto_const_nhds.sub ha).sub (hb.sub hc)).add hd)).div
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hb)).pow 2) hden).sub
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub he)).mul
      ((((ha.sub hb).mul ((tendsto_const_nhds.sub ha).sub hb)).mul
        ((Real.continuous_sqrt.tendsto _).comp
          (((hb.sub hc).add hd).mul ((tendsto_const_nhds.add hd).sub hb)))).div
        (((tendsto_const_nhds.add hd).sub (tendsto_const_nhds.mul (hb.sub hc))).pow 2) hden'))

private lemma hahnSmallestRoot_div_le {n w t m : ℕ}
    (hm1 : 1 ≤ m) (hmt : m ≤ t) (htw : t < w) (h2w : 2 * w ≤ n) :
    hahnSmallestRoot n w t ≤
      hahnWindowNorm ((w : ℝ) / n) ((t : ℝ) / n) ((m : ℝ) / n) (1 / n) (1 / m) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmtR : (m : ℝ) ≤ t := Nat.cast_le.mpr hmt
  have h2t : (2 * t : ℝ) < n := by exact_mod_cast (by omega : 2 * t < n)
  have hnt2 : (0 : ℝ) < (n : ℝ) - 2 * t := by linarith
  have hntm : (0 : ℝ) < (n : ℝ) + 1 - 2 * ((t : ℝ) - m) := by linarith
  have hsq : Real.sqrt (((t : ℝ) / n - m / n + 1 / n) * (1 + 1 / n - t / n)) =
      Real.sqrt (((t : ℝ) - m + 1) * ((n : ℝ) + 1 - t)) / (n : ℝ) := by
    rw [show ((t : ℝ) / n - m / n + 1 / n) * (1 + 1 / n - t / n) =
        ((t : ℝ) - m + 1) * ((n : ℝ) + 1 - t) / (n : ℝ) ^ 2 by field_simp,
      Real.sqrt_div (mul_nonneg (by linarith) (by linarith)), Real.sqrt_sq hn_pos.le]
  refine (hahnSmallestRoot_le_window hm1 hmt htw h2w).trans_eq ?_
  unfold hahnWindowNorm
  rw [hsq, show 1 - 2 * ((t : ℝ) / n) = ((n : ℝ) - 2 * t) / n by field_simp,
    show 1 + 1 / (n : ℝ) - 2 * ((t : ℝ) / n - (m : ℝ) / n) =
      ((n : ℝ) + 1 - 2 * ((t : ℝ) - m)) / n by field_simp]
  field_simp

private lemma code_card_to_rate_le {C_card n w t : ℕ} {β : ℝ} (hn1 : 1 ≤ n)
    (hC_pos : 0 < C_card) (hw_le : w ≤ n) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    (ht_le : (t : ℝ) ≤ β * (n : ℝ))
    (hmrrw2 : (C_card : ℝ) * (n.choose w : ℝ) ≤
      (2 : ℝ) ^ n * (4 * (n : ℝ) * (n.choose t : ℝ))) :
    Real.logb 2 (C_card : ℝ) / (n : ℝ) ≤
      1 + Real.binEntropy β / Real.log 2 -
        Real.binEntropy ((w : ℝ) / (n : ℝ)) / Real.log 2 +
        Real.logb 2 (4 * (n : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hC_real : (0 : ℝ) < C_card := Nat.cast_pos.mpr hC_pos
  have hchoose_w := exp_mul_binEntropy_le_succ_mul_choose hw_le
  have hchoose_t : (n.choose t : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy β) :=
    (Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))).trans
      (sum_choose_le_exp_mul_binEntropy hβ0 hβ ht_le)
  have hcard_mul :
      (C_card : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy ((w : ℝ) / (n : ℝ))) ≤
        (2 : ℝ) ^ n * (4 * (n : ℝ) * ((n : ℝ) + 1)) * Real.exp ((n : ℝ) * Real.binEntropy β) := by
    have h1 := mul_le_mul_of_nonneg_left hchoose_w (Nat.cast_nonneg C_card)
    have h2 := mul_le_mul_of_nonneg_right
      (hmrrw2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hchoose_t (by positivity)) (by positivity)))
      (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    linarith
  simp only [Real.logb]
  real_log [hcard_mul]

private lemma mrrw2Param_step_rate_le {ι : Type*} [Fintype ι] {C : Finset (ι → Bool)}
    {δ α β rate_cap : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1 / 2) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ * (Fintype.card ι : ℝ) ≤ hammingDist x y)
    (hs1 : 1 ≤ Fintype.card ι) (hm1 : 1 ≤ ⌊Real.sqrt (Fintype.card ι : ℝ)⌋₊)
    (hmt : 0 < (⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) -
      (⌊Real.sqrt (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ))
    (htw : 0 < (⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) -
      (⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ))
    (hcondR : 0 < (⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) *
        (1 - (⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ)) -
      ((⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) + 1 / (Fintype.card ι : ℝ)) *
        (1 - (⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ)))
    (hwin_lt : 2 * hahnWindowNorm
      ((⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ))
      ((⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ))
      ((⌊Real.sqrt (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ))
      (1 / (Fintype.card ι : ℝ)) (1 / (⌊Real.sqrt (Fintype.card ι : ℝ)⌋₊ : ℝ)) < δ)
    (hrate_lt : 1 + Real.binEntropy β / Real.log 2 -
      Real.binEntropy ((⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ)) / Real.log 2 +
      Real.logb 2 (4 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1)) / (Fintype.card ι : ℝ) <
      rate_cap)
    (hrate_nonneg : 0 ≤ rate_cap) :
    rate (C : Set (ι → Bool)) ≤ rate_cap := by
  classical
  set n := Fintype.card ι
  set w := ⌊α * (n : ℝ)⌋₊
  set t := ⌊β * (n : ℝ)⌋₊
  set m := ⌊Real.sqrt (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hs1
  have hmt_nat : m ≤ t := by
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn_pos).mp (sub_pos.mp hmt)).le
  have htw_nat : t < w := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp (sub_pos.mp htw)
  have h2w_nat : 2 * w ≤ n := by
    exact_mod_cast (by nlinarith [Nat.floor_le (show 0 ≤ α * n by positivity)] : 2 * (w : ℝ) ≤ n)
  have hcond_nat : (t + 1) * (n - t) ≤ w * (n - w) := by
    have hmul := mul_le_mul_of_nonneg_right (sub_pos.mp hcondR).le (sq_nonneg (n : ℝ))
    have hsub : ((t + 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) ≤ (w : ℝ) * ((n - w : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      field_simp at hmul
      linarith
    exact_mod_cast hsub
  have hr_le_δ : 2 * hahnSmallestRoot n w t ≤ δ * n :=
    (mul_le_mul_of_nonneg_left (hahnSmallestRoot_div_le hm1 hmt_nat htw_nat h2w_nat)
      zero_le_two).trans ((mul_assoc (2 : ℝ) _ (n : ℝ)).symm ▸
        mul_le_mul_of_nonneg_right hwin_lt.le hn_pos.le)
  rcases Nat.eq_zero_or_pos C.card with hC0 | hC_pos
  · simpa [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, hC0] using hrate_nonneg
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let φ : (ι → Bool) → (Fin n → Bool) := fun c => c ∘ e.symm
  have hφ_inj : Function.Injective φ := fun a b hab =>
    funext fun i => by simpa [φ] using congrFun hab (e i)
  have hC'd : ∀ x ∈ C.image φ, ∀ y ∈ C.image φ, x ≠ y →
      2 * hahnSmallestRoot n w t ≤ (hammingDist x y : ℝ) := by
    rintro _ hx _ hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hhd : hammingDist (φ a) (φ b) = hammingDist a b :=
      Finset.card_bij (fun i _ => e.symm i) (fun _ hi => by simpa [φ] using hi)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun j hj => ⟨e j, by simpa [φ] using hj, e.symm_apply_apply j⟩)
    rw [hhd]
    exact hr_le_δ.trans (hC a ha b hb fun h => hxy (congrArg φ h))
  have hmrrw2 := mrrw2_code_card_le (hm1.trans hmt_nat) htw_nat h2w_nat hcond_nat (C.image φ) hC'd
  rw [Finset.card_image_of_injective C hφ_inj] at hmrrw2
  have hrate_s := code_card_to_rate_le hs1 hC_pos (by omega) hβ_pos.le hβ_lt.le
    (Nat.floor_le (by positivity)) hmrrw2
  simpa only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool,
    Nat.cast_ofNat] using hrate_s.trans hrate_lt.le

private lemma tendsto_one_div_natCast_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) : Tendsto (fun s => (1 : ℝ) / n s) l (nhds 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)

private lemma half_one_sub_sqrt_mul {z : ℝ} (hz : z ≤ 1) :
    ((1 - Real.sqrt (1 - z)) / 2) * (1 - (1 - Real.sqrt (1 - z)) / 2) = z / 4 := by
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hz)
  nlinarith

private lemma hahnWindowNorm_limit_eq {α β u δ' : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hβ : β * (1 - β) = u ^ 2 / 4) (hα : α * (1 - α) = (u ^ 2 + 2 * δ' * u + 2 * δ') / 4) :
    2 * hahnWindowNorm α β 0 0 0 = δ' := by
  unfold hahnWindowNorm
  have hsq : Real.sqrt (β * (1 - β)) = u / 2 := by
    rw [hβ, show u ^ 2 / 4 = (u / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hden : (1 - 2 * β) ^ 2 = 1 - u ^ 2 := by nlinarith
  have hnum : (α - β) * (1 - α - β) = δ' * (u + 1) / 2 := by nlinarith
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  simp only [sub_zero, add_zero, mul_one, one_mul]
  rw [hsq, hden, hnum]
  field_simp
  ring

private lemma eventually_rate_le_mrrw2Param_Ioo {σ : Type*} {ιs : σ → Type*}
    [∀ s, Fintype (ιs s)] {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ u : ℝ}
    (hδ0 : 0 < δ) (hu0 : 0 < u) (hu : u < 1 - 2 * δ)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw2ParamRate δ u + ε := by
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.tendsto_nhds_nhds.mp
    ((continuous_mrrw2ParamRate_left u).tendsto δ) (ε / 2) (half_pos hε)
  set δ' : ℝ := max (δ / 2) (δ - η₁ / 2)
  have hδ'_pos : 0 < δ' := lt_max_of_lt_left (half_pos hδ0)
  have hδ'_lt : δ' < δ := max_lt (half_lt_self hδ0) (sub_lt_self _ (half_pos hη₁_pos))
  have hc := abs_lt.mp (Real.dist_eq _ _ ▸ hη₁ (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hδ'_lt)]
    linarith [le_max_right (δ / 2) (δ - η₁ / 2)]))
  set x : ℝ := u ^ 2 with hx_def
  set y : ℝ := u ^ 2 + 2 * δ' * u + 2 * δ' with hy_def
  have hxy : x < y := by nlinarith
  have h1y_pos : 0 < 1 - y := by
    nlinarith [mul_pos (show 0 < 1 - 2 * δ' - u by linarith) (show 0 < 1 + u by linarith)]
  set β : ℝ := (1 - Real.sqrt (1 - x)) / 2 with hβ_def
  set α : ℝ := (1 - Real.sqrt (1 - y)) / 2 with hα_def
  have hβ_pos : 0 < β := by
    linarith [(Real.sqrt_lt_sqrt (by linarith) (by nlinarith : 1 - x < 1)).trans_eq Real.sqrt_one]
  have hβα : β < α := by linarith [Real.sqrt_lt_sqrt h1y_pos.le (by linarith : 1 - y < 1 - x)]
  have hα_lt : α < 1 / 2 := by linarith [Real.sqrt_pos.mpr h1y_pos]
  have hβ_prod : β * (1 - β) = x / 4 := half_one_sub_sqrt_mul (by linarith)
  have hα_prod : α * (1 - α) = y / 4 := half_one_sub_sqrt_mul (by linarith)
  have hw_lim := tendsto_floor_mul_div hn (hβ_pos.trans hβα).le
  have ht_lim := tendsto_floor_mul_div hn hβ_pos.le
  have hm_lim := tendsto_floor_sqrt_atTop hn
  have hmn_lim := tendsto_floor_sqrt_div_zero hn
  have h1n_lim := tendsto_one_div_natCast_zero hn
  have hwin_lim := hahnWindowNorm_limit_eq hu0 (by linarith) hβ_prod hα_prod ▸
    tendsto_const_nhds.mul (tendsto_hahnWindowNorm (by linarith only [hβα, hα_lt]) hw_lim ht_lim
      hmn_lim h1n_lim (tendsto_one_div_natCast_zero hm_lim))
  have hcond_lim := (hw_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim)).sub
    ((ht_lim.add h1n_lim).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim))
  have hrate_lim := (tendsto_const_nhds (x := 1 + Real.binEntropy β / Real.log 2)).sub
    (((Real.binEntropy_continuous.tendsto α).comp hw_lim).div_const (Real.log 2)) |>.add
    (tendsto_logb_quad_div_zero hn)
  have hrate_pt : 1 + Real.binEntropy β / Real.log 2 - Real.binEntropy α / Real.log 2 + 0 <
      mrrw2ParamRate δ u + ε := by
    have hclose : mrrw2ParamRate δ' u < mrrw2ParamRate δ u + ε / 2 := by linarith [hc.2]
    rw [mrrw2ParamRate, mrrw2Transform, mrrw2Transform] at hclose
    linarith
  filter_upwards [hn.eventually_ge_atTop 1, hm_lim.eventually_ge_atTop 1,
      (tendsto_order.1 (ht_lim.sub hmn_lim)).1 0 (by linarith),
      (tendsto_order.1 (hw_lim.sub ht_lim)).1 0 (sub_pos.mpr hβα),
      (tendsto_order.1 hcond_lim).1 0 (by linarith [hα_prod, hβ_prod, hxy]),
      (tendsto_order.1 hwin_lim).2 δ hδ'_lt,
      (tendsto_order.1 hrate_lim).2 (mrrw2ParamRate δ u + ε) hrate_pt]
    with s hs1 hm1 hmt htw hcondR hwin_lt hrate_lt
  exact mrrw2Param_step_rate_le (hβ_pos.trans hβα) hα_lt hβ_pos (hβα.trans hα_lt) (hC s)
    hs1 hm1 hmt htw hcondR hwin_lt hrate_lt (add_nonneg (mrrw2ParamRate_nonneg δ u) hε.le)

/-- For every fixed parameter `u ∈ [0, 1 - 2 δ]` and family of binary codes
`C s : Finset (ιs s → Bool)` whose block lengths tend to infinity and whose relative minimum
distances are at least `δ ∈ [0, 1 / 2]`, `rate (C s) ≤ mrrw2ParamRate δ u + ε` holds eventually
along `l` for every `ε > 0`. -/
theorem eventually_rate_le_mrrw2Param {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ u : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hu0 : 0 ≤ u) (hu : u ≤ 1 - 2 * δ)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw2ParamRate δ u + ε := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simpa [mrrw1Rate, one_div, Real.binEntropy_two_inv,
      div_self (Real.log_pos one_lt_two).ne'] using
      eventually_rate_le_mrrw1 le_rfl (by norm_num) hC hn hε
  rcases hu.eq_or_lt with rfl | hu_lt
  · rw [mrrw2ParamRate_endpt]
    exact eventually_rate_le_mrrw1 hδ_pos.le hδ hC hn hε
  rcases hu0.eq_or_lt with rfl | hu_pos
  · obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp
      ((continuous_mrrw2ParamRate_right δ).tendsto 0) (ε / 2) (half_pos hε)
    set u' : ℝ := min (η / 2) ((1 - 2 * δ) / 2)
    have hu'_pos : 0 < u' := lt_min (half_pos hη_pos) (by linarith)
    have hu'_lt : u' < 1 - 2 * δ := (min_le_right _ _).trans_lt (by linarith)
    have hc := abs_lt.mp (Real.dist_eq _ _ ▸ hη (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu'_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hη_pos)))
    filter_upwards
      [eventually_rate_le_mrrw2Param_Ioo hδ_pos hu'_pos hu'_lt hC hn (half_pos hε)] with s hs
    linarith
  exact eventually_rate_le_mrrw2Param_Ioo hδ_pos hu_pos hu_lt hC hn hε

/-- **The asymptotic second MRRW bound** [McElieceRodemichRumseyWelch1977]: for every family of
binary codes `C s : Finset (ιs s → Bool)` whose block lengths `|ιs s|` tend to infinity along a
filter `l` and whose relative minimum distances are at least `δ ∈ [0, 1 / 2]`,
`rate (C s) ≤ mrrw2Rate δ + ε` holds eventually along `l` for every `ε > 0`. -/
theorem eventually_rate_le_mrrw2 {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw2Rate δ + ε := by
  have hne : (Set.Icc (0 : ℝ) (1 - 2 * δ)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨_, ⟨u, ⟨hu0, hu⟩, rfl⟩, hu_lt⟩ :=
    exists_lt_of_csInf_lt (hne.image (mrrw2ParamRate δ)) (lt_add_of_pos_right _ (half_pos hε))
  change mrrw2ParamRate δ u < mrrw2Rate δ + ε / 2 at hu_lt
  filter_upwards [eventually_rate_le_mrrw2Param hδ0 hδ hu0 hu hC hn (half_pos hε)] with s hs
  exact hs.trans (by linarith)

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b x : ℝ}
    (h0 : f 0 = 0) (hx : x ∈ Set.Icc 0 b)
    (hcont : ∀ t ∈ Set.Icc 0 b, ContinuousAt f t)
    (hderiv : ∀ c ∈ Set.Ioo 0 b, HasDerivAt f (f' c) c)
    (hnn : ∀ c ∈ Set.Ioo 0 b, 0 ≤ f' c) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht => (hcont t ht).continuousWithinAt)
      (fun c hc => by
        rw [interior_Icc] at hc
        exact (hderiv c hc).differentiableAt.differentiableWithinAt)
      (fun c hc => by
        rw [interior_Icc] at hc
        rw [(hderiv c hc).deriv]
        exact hnn c hc)
  simpa [h0] using hmono ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1

private lemma hasDerivAt_log_one_add_sub_one_sub {c : ℝ} (hc1 : c ≠ -1) (hc2 : c ≠ 1) :
    HasDerivAt (fun t => Real.log (1 + t) - Real.log (1 - t)) (2 / (1 - c ^ 2)) c := by
  have h1c : 1 + c ≠ 0 := by
    intro h
    apply hc1
    linarith
  have hc1' : 1 - c ≠ 0 := sub_ne_zero.mpr hc2.symm
  have hd1 := ((hasDerivAt_const c (1 : ℝ)).fun_add (hasDerivAt_id c)).log h1c
  have hd2 := ((hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id c)).log hc1'
  have heq : (0 + 1) / (1 + c) - (0 - 1) / (1 - c) = 2 / (1 - c ^ 2) := by
    have : 1 - c ^ 2 ≠ 0 := by
      rw [show 1 - c ^ 2 = (1 + c) * (1 - c) by ring]
      exact mul_ne_zero h1c hc1'
    field_simp
    ring
  exact heq ▸ hd1.fun_sub hd2

private lemma log_one_add_div_sub_ge_poly {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) ≤ Real.log ((1 + x) / (1 - x)) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  rw [Real.log_div (by linarith) (by linarith)]
  have hnn := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5))
    (f' := fun c => 2 / (1 - c ^ 2) - 2 * (1 + c ^ 2 + c ^ 4)) (b := x) (x := x)
    (by simp) ⟨hx_pos.le, le_rfl⟩
    (fun t ht => by
      have h1 : 1 + t ≠ 0 := by linarith [ht.1]
      have h2 : 1 - t ≠ 0 := by linarith [ht.2]
      fun_prop (disch := assumption))
    (fun c hc => by
      have hp := (((hasDerivAt_id c).fun_add ((hasDerivAt_pow 3 c).div_const 3)).fun_add
        ((hasDerivAt_pow 5 c).div_const 5)).const_mul 2
      have hpeq : (2 : ℝ) * (1 + ↑(3 : ℕ) * c ^ 2 / 3 + ↑(5 : ℕ) * c ^ 4 / 5) =
          2 * (1 + c ^ 2 + c ^ 4) := by
        push_cast
        ring
      exact (hasDerivAt_log_one_add_sub_one_sub (by linarith [hc.1]) (by linarith [hc.2])).fun_sub
        (hpeq ▸ hp))
    (fun c hc => by
      have hc1 : 0 < 1 - c ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ hc.1.le).mpr (hc.2.trans hx1))
      have heq : 2 / (1 - c ^ 2) - 2 * (1 + c ^ 2 + c ^ 4) = 2 * c ^ 6 / (1 - c ^ 2) := by
        field_simp
        ring
      rw [heq]
      positivity)
  linarith

private lemma log_one_add_div_sub_gt_two_div {s : ℝ} (hs0 : 0 < s) (hs2 : s ^ 2 ≤ 1 / 3) :
    2 * s / (1 - s ^ 4) < Real.log ((1 + s) / (1 - s)) := by
  have hs1 : s < 1 := (sq_lt_one_iff₀ hs0.le).mp (hs2.trans_lt (by norm_num))
  have hs4_pos : 0 < 1 - s ^ 4 := by nlinarith
  have hpoly_gt : 2 * s / (1 - s ^ 4) < 2 * (s + s ^ 3 / 3 + s ^ 5 / 5) := by
    rw [div_lt_iff₀ hs4_pos]
    have hdiff : 2 * (s + s ^ 3 / 3 + s ^ 5 / 5) * (1 - s ^ 4) - 2 * s =
        2 * s * s ^ 2 * (1 / 3 - 4 / 5 * s ^ 2 - 1 / 3 * (s ^ 2) ^ 2 - 1 / 5 * (s ^ 2) ^ 3) := by
      ring
    have hu2 : (s ^ 2) ^ 2 ≤ 1 / 9 := by nlinarith
    have hu3 : (s ^ 2) ^ 3 ≤ 1 / 27 := by nlinarith
    nlinarith [sq_pos_of_pos hs0]
  exact hpoly_gt.trans_le (log_one_add_div_sub_ge_poly hs0.le hs1)

private lemma mrrw2_boundary_slope_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    1 - δ <
      Real.log ((1 + 2 * Real.sqrt (δ * (1 - δ))) / (1 - 2 * Real.sqrt (δ * (1 - δ)))) *
        (1 - 2 * δ) / (4 * Real.sqrt (δ * (1 - δ))) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  set s : ℝ := Real.sqrt (δ / (1 - δ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hδ0 h1δ_pos)
  have hs_sq : s ^ 2 = δ / (1 - δ) := Real.sq_sqrt (by positivity)
  have hs2_le : s ^ 2 ≤ 1 / 3 := by
    rw [hs_sq, div_le_iff₀ h1δ_pos]
    linarith
  have h1s2_pos : 0 < 1 + s ^ 2 := by positivity
  have hs2_pos : 0 < 1 - s ^ 2 := by linarith
  have h1δ_eq : 1 - δ = 1 / (1 + s ^ 2) := by
    field_simp at hs_sq ⊢
    linarith
  have hsqrt_eq : Real.sqrt (δ * (1 - δ)) = s / (1 + s ^ 2) := by
    have hsq : δ * (1 - δ) = (s / (1 + s ^ 2)) ^ 2 := by
      field_simp at hs_sq ⊢
      nlinarith only [hs_sq]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hlog_eq :
      Real.log ((1 + 2 * Real.sqrt (δ * (1 - δ))) / (1 - 2 * Real.sqrt (δ * (1 - δ)))) =
        2 * Real.log ((1 + s) / (1 - s)) := by
    rw [hsqrt_eq,
      show 1 + 2 * (s / (1 + s ^ 2)) = (1 + s) ^ 2 / (1 + s ^ 2) by
        field_simp
        ring,
      show 1 - 2 * (s / (1 + s ^ 2)) = (1 - s) ^ 2 / (1 + s ^ 2) by
        field_simp
        ring,
      div_div_div_cancel_right₀ h1s2_pos.ne', ← div_pow, Real.log_pow, Nat.cast_ofNat]
  have hlt := log_one_add_div_sub_gt_two_div hs_pos hs2_le
  have hs4_pos : 0 < 1 - s ^ 4 := by nlinarith only [hs_pos, hs2_le]
  rw [hlog_eq, hsqrt_eq, h1δ_eq, show 1 - 2 * δ = (1 - s ^ 2) / (1 + s ^ 2) by
    field_simp at h1δ_eq ⊢
    linarith]
  field_simp at hlt ⊢
  nlinarith only [hlt, hs2_pos, h1s2_pos]

private lemma log_ratio_le_two_div {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 t) :
    Real.log (1 + s) - Real.log (1 - s) ≤ 2 * s / (1 - t ^ 2) := by
  have h1t2_pos : 0 < 1 - t ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ ht_pos.le).mpr ht_lt)
  have hnn := nonneg_of_hasDerivAt_nonneg
    (f := fun u => 2 * u / (1 - t ^ 2) - (Real.log (1 + u) - Real.log (1 - u)))
    (f' := fun c => 2 * 1 / (1 - t ^ 2) - 2 / (1 - c ^ 2)) (b := t) (x := s)
    (by simp) hs
    (fun v hv => by
      have h1 : 1 + v ≠ 0 := by linarith [hv.1]
      have h2 : 1 - v ≠ 0 := by linarith [hv.2]
      fun_prop (disch := assumption))
    (fun c hc => (((hasDerivAt_id c).const_mul 2).div_const (1 - t ^ 2)).fun_sub
      (hasDerivAt_log_one_add_sub_one_sub (by linarith [hc.1]) (by linarith [hc.2])))
    (fun c hc => by
      rw [mul_one, sub_nonneg]
      exact div_le_div_of_nonneg_left zero_le_two h1t2_pos
        (sub_le_sub_left (pow_le_pow_left₀ hc.1.le hc.2.le 2) 1))
  linarith

private lemma neg_binEntropy_sub_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    1 - mrrw2Transform (1 - y) ≤ y / (2 * (1 - y) * Real.log 2) := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t : ℝ := Real.sqrt y
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hy_pos
  have ht_sq : t ^ 2 = y := Real.sq_sqrt hy0
  have ht_lt : t < 1 := by rwa [← sq_lt_one_iff₀ ht_pos.le, ht_sq]
  have hψ_nn := nonneg_of_hasDerivAt_nonneg
    (f := fun s => s ^ 2 / (1 - t ^ 2) - ((1 - s) * Real.log (1 - s) + (1 + s) * Real.log (1 + s)))
    (f' := fun c => 2 * c / (1 - t ^ 2) - (Real.log (1 + c) - Real.log (1 - c)))
    (b := t) (x := t) (by simp) ⟨ht_pos.le, le_rfl⟩
    (fun s hs => by
      have h1 : 1 - s ≠ 0 := by linarith [hs.2]
      have h2 : 1 + s ≠ 0 := by linarith [hs.1]
      fun_prop (disch := assumption))
    (fun c hc => by
      have h1 : 1 - c ≠ 0 := by linarith [hc.2]
      have h2 : 1 + c ≠ 0 := by linarith [hc.1]
      have ha1 := (hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id c)
      have ha2 := (hasDerivAt_const c (1 : ℝ)).fun_add (hasDerivAt_id c)
      have hd := (by simpa using (hasDerivAt_pow 2 c).div_const (1 - t ^ 2) :
          HasDerivAt (fun v : ℝ => v ^ 2 / (1 - t ^ 2)) (2 * c / (1 - t ^ 2)) c).fun_sub
        ((ha1.fun_mul (ha1.log h1)).fun_add (ha2.fun_mul (ha2.log h2)))
      have heq : 2 * c / (1 - t ^ 2) -
          (((0 - 1) * Real.log (1 - c) + (1 - c) * ((0 - 1) / (1 - c))) +
            ((0 + 1) * Real.log (1 + c) + (1 + c) * ((0 + 1) / (1 + c)))) =
          2 * c / (1 - t ^ 2) - (Real.log (1 + c) - Real.log (1 - c)) := by
        rw [mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h2]
        ring
      exact heq ▸ hd)
    (fun c hc => sub_nonneg.mpr (log_ratio_le_two_div ht_pos ht_lt ⟨hc.1.le, hc.2.le⟩))
  have hmrrw_eq : mrrw2Transform (1 - y) =
      1 - ((1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t)) / (2 * Real.log 2) := by
    rw [mrrw2Transform, show 1 - (1 - y) = y by ring]
    change Real.binEntropy ((1 - t) / 2) / Real.log 2 = _
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
      show 1 - (1 - t) / 2 = (1 + t) / 2 by ring]
    dsimp only
    rw [Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) two_ne_zero]
    field_simp
    ring
  rw [hmrrw_eq, sub_sub_cancel, ← ht_sq]
  have h1t2 : 0 < 1 - t ^ 2 := sub_pos.mpr (by nlinarith)
  field_simp at hψ_nn ⊢
  linarith

private lemma mrrw2_binEntropy_lower_bound {δ η : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_u₀ : η ≤ (1 - 2 * δ) / 4) :
    Real.log ((1 + 2 * Real.sqrt (δ * (1 - δ))) / (1 - 2 * Real.sqrt (δ * (1 - δ)))) *
        (2 * (1 - 2 * δ) - η) /
        (2 * (Real.sqrt (1 - (1 - 2 * δ - η) ^ 2) + 2 * Real.sqrt (δ * (1 - δ)))) *
        η / Real.log 2 <
      mrrw1Rate δ - mrrw2Transform ((1 - 2 * δ - η) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u₀ : ℝ := 1 - 2 * δ with hu₀_def
  set u : ℝ := u₀ - η with hu_def
  set r : ℝ := 2 * Real.sqrt (δ * (1 - δ)) with hr_def
  have hr_pos : 0 < r := mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hδ0 (by linarith)))
  have hr_eq_sqrt : Real.sqrt (1 - u₀ ^ 2) = r := sqrt_one_sub_one_sub_two_mul_sq δ
  have hr_sq_u₀ : 1 - u₀ ^ 2 = r ^ 2 := by
    rw [← hr_eq_sqrt, Real.sq_sqrt (by nlinarith only [hδ0, hδ, hu₀_def])]
  have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith only [hδ0, hδ, hη_pos, hη_u₀, hu₀_def, hu_def]
  set p : ℝ := (1 - Real.sqrt (1 - u ^ 2)) / 2 with hp_def
  set p₀ : ℝ := (1 - r) / 2 with hp₀_def
  have hsqrt_u_gt : r < Real.sqrt (1 - u ^ 2) :=
    hr_eq_sqrt ▸ Real.sqrt_lt_sqrt (by nlinarith only [hδ0, hδ, hu₀_def])
      (by nlinarith only [hδ0, hδ, hη_pos, hη_u₀, hu₀_def, hu_def])
  have hsqrt_u_lt : Real.sqrt (1 - u ^ 2) < 1 :=
    (Real.sqrt_lt_sqrt h1u2_pos.le
      (by nlinarith only [hδ0, hδ, hη_pos, hη_u₀, hu₀_def, hu_def])).trans_eq Real.sqrt_one
  have hp_lt_p₀ : p < p₀ := by linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.binEntropy
    (fun q => Real.log (1 - q) - Real.log q) hp_lt_p₀ Real.binEntropy_continuous.continuousOn
    (fun q hq => Real.hasDerivAt_binEntropy (by linarith [hq.1]) (by linarith [hq.2]))
  have hbin_diff_gt : (Real.log (1 - p₀) - Real.log p₀) * (p₀ - p) <
      Real.binEntropy p₀ - Real.binEntropy p := by
    have h1 := Real.log_lt_log (by linarith) (sub_lt_sub_left hξ.2 1)
    have h2 := Real.log_lt_log (by linarith [hξ.1]) hξ.2
    exact (lt_div_iff₀ (sub_pos.mpr hp_lt_p₀)).mp (by linarith)
  have hr_lt : r < 1 := by
    rw [← sq_lt_one_iff₀ hr_pos.le, ← hr_sq_u₀]
    linarith [sq_pos_of_pos (show 0 < u₀ by linarith)]
  have hlogp₀ : Real.log (1 - p₀) - Real.log p₀ = Real.log ((1 + r) / (1 - r)) := by
    rw [show 1 - p₀ = (1 + r) / 2 by linarith, hp₀_def,
      ← Real.log_div (by linarith) (by linarith), div_div_div_cancel_right₀ two_ne_zero]
  have hpdiff_eq : p₀ - p = (2 * u₀ - η) * η / (2 * (Real.sqrt (1 - u ^ 2) + r)) := by
    have : Real.sqrt (1 - u ^ 2) + r ≠ 0 := by linarith
    rw [show p₀ - p = (Real.sqrt (1 - u ^ 2) - r) / 2 by linarith]
    field_simp
    nlinarith only [Real.sq_sqrt h1u2_pos.le, hr_sq_u₀, hu_def]
  have hdiv := div_lt_div_of_pos_right hbin_diff_gt hlog2
  rw [hlogp₀, hpdiff_eq, sub_div, show Real.binEntropy p₀ / Real.log 2 = mrrw1Rate δ by
    rw [mrrw1Rate]
    congr 2
    linarith] at hdiv
  simpa only [mrrw2Transform, p, u, u₀, r] using
    (show Real.log ((1 + r) / (1 - r)) * (2 * u₀ - η) / (2 * (Real.sqrt (1 - u ^ 2) + r)) * η /
        Real.log 2 = _ by ring).trans_lt hdiv

/-- For every `δ ∈ (0, 1 / 4]`, the second MRRW rate bound is strictly smaller than the first MRRW
rate bound: `mrrw2Rate δ < mrrw1Rate δ` [McElieceRodemichRumseyWelch1977]. -/
theorem mrrw2Rate_lt_mrrw1Rate {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    mrrw2Rate δ < mrrw1Rate δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u₀ : ℝ := 1 - 2 * δ with hu₀_def
  set r : ℝ := 2 * Real.sqrt (δ * (1 - δ)) with hr_def
  have hr_pos : 0 < r := mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hδ0 (by linarith)))
  have hr_eq_sqrt : Real.sqrt (1 - u₀ ^ 2) = r := sqrt_one_sub_one_sub_two_mul_sq δ
  let A : ℝ → ℝ := fun η =>
    Real.log ((1 + r) / (1 - r)) * (2 * u₀ - η) / (2 * (Real.sqrt (1 - (u₀ - η) ^ 2) + r))
  let B : ℝ → ℝ := fun η => (1 - δ) / (1 - (2 * (1 - δ) - η) * η)
  have hAB0 : B 0 < A 0 := by
    have hslope := mrrw2_boundary_slope_lt hδ0 hδ
    dsimp only [A, B]
    simp only [sub_zero, mul_zero, div_one, hr_eq_sqrt, u₀, r]
    exact hslope.trans_eq (by ring)
  have hdiff_cont : ContinuousAt (fun η => A η - B η) 0 := by
    have hdenA : 2 * (Real.sqrt (1 - (u₀ - 0) ^ 2) + r) ≠ 0 := by
      rw [sub_zero, hr_eq_sqrt]
      linarith
    have hdenB : 1 - (2 * (1 - δ) - 0) * 0 ≠ 0 := by norm_num
    dsimp only [A, B]
    fun_prop (disch := assumption)
  obtain ⟨γ, hγ_pos, hγ⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_order.1 hdiff_cont).1 0 (sub_pos.mpr hAB0))
  set η : ℝ := min (u₀ / 4) (min (1 / 8) (γ / 2))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by norm_num) (half_pos hγ_pos))
  have hBA : B η < A η := sub_pos.mp <| hγ <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hγ_pos))
  set u : ℝ := u₀ - η with hu_def
  have hη_u₀ : η ≤ u₀ / 4 := min_le_left _ _
  have hη_oct : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  set y : ℝ := (2 * (1 - δ) - η) * η with hy_def
  have hy_pos : 0 < y := mul_pos (by linarith) hη_pos
  have hy_lt : y < 1 := by nlinarith only [hδ0, hδ, hη_pos, hη_oct, hy_def]
  have hB_bound : 1 - mrrw2Transform (u ^ 2 + 2 * δ * u + 2 * δ) ≤ B η * η / Real.log 2 := by
    rw [show u ^ 2 + 2 * δ * u + 2 * δ = 1 - y by
      rw [hu_def, hu₀_def, hy_def]
      ring]
    refine (neg_binEntropy_sub_bound hy_pos.le hy_lt).trans ?_
    have h1y : 0 < 1 - y := sub_pos.mpr hy_lt
    dsimp only [B]
    rw [← hy_def]
    field_simp
    nlinarith only [hη_pos, hy_def]
  have hA_bound := mrrw2_binEntropy_lower_bound hδ0 hδ hη_pos hη_u₀
  have hAB_scaled := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hBA hη_pos) hlog2
  have hinf_le : mrrw2Rate δ ≤ mrrw2ParamRate δ u :=
    csInf_le ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ by grind⟩ ⟨u, ⟨by linarith, by linarith⟩, rfl⟩
  rw [mrrw2ParamRate] at hinf_le
  linarith

end AsymptoticMRRW2

end Cslib.Code
