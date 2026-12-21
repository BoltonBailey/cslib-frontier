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
  simp [mrrw2Transform, one_div, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

theorem mrrw2Transform_nonneg {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ mrrw2Transform x :=
  div_nonneg (Real.binEntropy_nonneg
    (by linarith [Real.sqrt_le_one.mpr (by linarith : 1 - x ≤ 1)])
    (by linarith [Real.sqrt_nonneg (1 - x)])) (Real.log_pos one_lt_two).le

scoped grind_pattern mrrw2Transform_nonneg => mrrw2Transform x

theorem mrrw2Transform_le_one (x : ℝ) : mrrw2Transform x ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).mpr Real.binEntropy_le_log_two

scoped grind_pattern mrrw2Transform_le_one => mrrw2Transform x

private lemma sqrt_one_sub_one_sub_two_mul_sq (δ : ℝ) :
    Real.sqrt (1 - (1 - 2 * δ) ^ 2) = 2 * Real.sqrt (δ * (1 - δ)) := by
  rw [show 1 - (1 - 2 * δ) ^ 2 = (2 : ℝ) ^ 2 * (δ * (1 - δ)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

@[simp, scoped grind =]
theorem mrrw2ParamRate_zero (u : ℝ) : mrrw2ParamRate 0 u = 1 := by
  simp [mrrw2ParamRate]

theorem mrrw2ParamRate_endpt (δ : ℝ) : mrrw2ParamRate δ (1 - 2 * δ) = mrrw1Rate δ := by
  rw [mrrw2ParamRate, show (1 - 2 * δ) ^ 2 + 2 * δ * (1 - 2 * δ) + 2 * δ = 1 by ring,
    mrrw2Transform_one, add_sub_cancel_left, mrrw2Transform, mrrw1Rate,
    sqrt_one_sub_one_sub_two_mul_sq]
  congr 2
  ring

theorem mrrw2ParamRate_nonneg (δ u : ℝ) : 0 ≤ mrrw2ParamRate δ u := by
  have _ : 0 ≤ u ^ 2 := sq_nonneg u
  grind [mrrw2ParamRate]

scoped grind_pattern mrrw2ParamRate_nonneg => mrrw2ParamRate δ u

theorem mrrw2Rate_nonneg {δ : ℝ} (hδ : δ ≤ 1 / 2) : 0 ≤ mrrw2Rate δ :=
  le_csInf ((Set.nonempty_Icc.mpr (by linarith)).image _) fun _ ⟨u, _, hu⟩ => hu ▸ by grind

@[simp]
theorem mrrw2Rate_zero : mrrw2Rate 0 = 1 := by
  refine le_antisymm
    (csInf_le ⟨0, fun _ ⟨u, _, hu⟩ => hu ▸ by grind⟩ ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩)
    (le_csInf ((Set.nonempty_Icc.mpr (by norm_num)).image _) fun _ ⟨u, _, hu⟩ => by grind)

theorem mrrw2Rate_half : mrrw2Rate (1 / 2) = 0 := by
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨u, _, hu⟩ => hu ▸ by grind⟩
    ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩) (mrrw2Rate_nonneg le_rfl)
  rw [show (0 : ℝ) = 1 - 2 * (1 / 2) by norm_num, mrrw2ParamRate_endpt, mrrw1Rate,
    show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For every `δ ≤ 1 / 2`, `mrrw2Rate δ ≤ mrrw1Rate δ` (attained at the endpoint
`u = 1 - 2 * δ`). -/
theorem mrrw2Rate_le_mrrw1Rate {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    mrrw2Rate δ ≤ mrrw1Rate δ :=
  csInf_le ⟨0, fun _ ⟨u, _, hu⟩ => hu ▸ by grind⟩
    ⟨1 - 2 * δ, ⟨by linarith, le_rfl⟩, mrrw2ParamRate_endpt δ⟩

private lemma tendsto_one_div_natCast_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) : Tendsto (fun s => (1 : ℝ) / n s) l (nhds 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)

private lemma tendsto_floor_mul_div {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun s => (⌊c * (n s : ℝ)⌋₊ : ℝ) / (n s : ℝ)) l (nhds c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := c)).sub (tendsto_one_div_natCast_zero hn))
    tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [hn.eventually_ge_atTop 1] with s hs1
  · have hn_pos : (0 : ℝ) < n s := Nat.cast_pos.mpr hs1
    rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hn_pos]
    linarith [Nat.sub_one_lt_floor (c * (n s : ℝ))]
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hs1)).mpr (Nat.floor_le (by positivity))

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
  refine (div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) hn_pos.le).trans_eq ?_
  dsimp only [Function.comp_def]
  field_simp
  exact Real.sq_sqrt hn_pos.le

private lemma tendsto_logb_quad_div_zero {σ : Type*} {l : Filter σ} {n : σ → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun s => Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) / (n s : ℝ)) l (nhds 0) := by
  have hnR : Tendsto (fun s => (n s : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnR) ?_ ?_
  · filter_upwards [hnR.eventually_ge_atTop 1] with s hs1
    exact div_nonneg (Real.logb_nonneg one_lt_two (by nlinarith)) (by linarith)
  · filter_upwards [hnR.eventually_ge_atTop 1,
      hnR.eventually (Real.eventually_mul_log_add_le_rpow (2 / Real.log 2) 3
        (by norm_num : (0 : ℝ) < 1 / 2))] with s hs1 hdom
    have hle : Real.logb 2 (4 * (n s : ℝ) * ((n s : ℝ) + 1)) ≤
        2 / Real.log 2 * Real.log (n s : ℝ) + 3 := by
      simp only [Real.logb]
      real_log [show (4 * (n s : ℝ) * ((n s : ℝ) + 1)) ≤ (2 : ℝ) ^ 3 * (n s : ℝ) ^ 2 by nlinarith]
    refine (div_le_div_of_nonneg_right (hle.trans hdom) (by linarith)).trans_eq ?_
    rw [← Real.rpow_sub_one (by linarith)]
    norm_num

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
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => hahnWindowNorm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (α, β, 0, 0, 0) := by
    unfold hahnWindowNorm
    fun_prop (disch := simp [hβ])
  exact hcont.tendsto.comp
    (ha.prodMk_nhds (hb.prodMk_nhds (hc.prodMk_nhds (hd.prodMk_nhds he))))

private lemma hahnSmallestRoot_div_le {n w t m : ℕ}
    (hm1 : 1 ≤ m) (hmt : m ≤ t) (htw : t < w) (h2w : 2 * w ≤ n) :
    hahnSmallestRoot n w t ≤
      hahnWindowNorm ((w : ℝ) / n) ((t : ℝ) / n) ((m : ℝ) / n) (1 / n) (1 / m) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmtR : (m : ℝ) ≤ t := Nat.cast_le.mpr hmt
  have h2t : (2 * t : ℝ) < n := by exact_mod_cast (by omega : 2 * t < n)
  have hnt2 : (n : ℝ) - 2 * t ≠ 0 := by linarith
  have hntm : (n : ℝ) + 1 - 2 * ((t : ℝ) - m) ≠ 0 := by linarith
  refine (hahnSmallestRoot_le_window hm1 hmt htw h2w).trans_eq ?_
  rw [hahnWindowNorm,
    show ((t : ℝ) / n - m / n + 1 / n) * (1 + 1 / n - t / n) =
      ((t : ℝ) - m + 1) * ((n : ℝ) + 1 - t) / (n : ℝ) ^ 2 by field_simp,
    Real.sqrt_div (mul_nonneg (by linarith) (by linarith)), Real.sqrt_sq hn_pos.le,
    show 1 - 2 * ((t : ℝ) / n) = ((n : ℝ) - 2 * t) / n by field_simp,
    show 1 + 1 / (n : ℝ) - 2 * ((t : ℝ) / n - (m : ℝ) / n) =
      ((n : ℝ) + 1 - 2 * ((t : ℝ) - m)) / n by field_simp]
  field_simp [hnt2, hntm]

private lemma code_card_to_rate_le {C_card n w t : ℕ} {β : ℝ} (hn1 : 1 ≤ n)
    (hC_pos : 0 < C_card) (hw_le : w ≤ n) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    (ht_le : (t : ℝ) ≤ β * (n : ℝ))
    (hmrrw2 : (C_card : ℝ) * (n.choose w : ℝ) ≤
      (2 : ℝ) ^ n * (4 * (n : ℝ) * (n.choose t : ℝ))) :
    Real.logb 2 (C_card : ℝ) / (n : ℝ) ≤
      1 + Real.binEntropy β / Real.log 2 -
        Real.binEntropy ((w : ℝ) / (n : ℝ)) / Real.log 2 +
        Real.logb 2 (4 * (n : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) := by
  have _ : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have _ : (0 : ℝ) < C_card := Nat.cast_pos.mpr hC_pos
  have hchoose_t : (n.choose t : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy β) :=
    (Finset.single_le_sum (f := fun j => (n.choose j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self t))).trans
      (sum_choose_le_exp_mul_binEntropy hβ0 hβ ht_le)
  have hcard_mul : (C_card : ℝ) * Real.exp ((n : ℝ) * Real.binEntropy ((w : ℝ) / (n : ℝ))) ≤
      (2 : ℝ) ^ n * (4 * (n : ℝ) * ((n : ℝ) + 1)) * Real.exp ((n : ℝ) * Real.binEntropy β) := by
    nlinarith [mul_le_mul_of_nonneg_left (exp_mul_binEntropy_le_succ_mul_choose hw_le)
        (Nat.cast_nonneg C_card),
      mul_le_mul_of_nonneg_left hchoose_t
        (show (0 : ℝ) ≤ (2 : ℝ) ^ n * (4 * n) * (n + 1) by positivity),
      mul_le_mul_of_nonneg_right hmrrw2 (show (0 : ℝ) ≤ n + 1 by positivity)]
  simp only [Real.logb]
  real_log [hcard_mul]

private lemma mrrw2Param_step_rate_le {ι : Type*} [Fintype ι] {C : Finset (ι → Bool)}
    {δ α β rate_cap : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1 / 2) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ * (Fintype.card ι : ℝ) ≤ hammingDist x y)
    (hs1 : 1 ≤ Fintype.card ι) (hm1 : 1 ≤ ⌊Real.sqrt (Fintype.card ι : ℝ)⌋₊)
    (hmt : (⌊Real.sqrt (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) <
      (⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ))
    (htw : (⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) <
      (⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ))
    (hcondR : ((⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) +
          1 / (Fintype.card ι : ℝ)) *
        (1 - (⌊β * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ)) <
      (⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ) *
        (1 - (⌊α * (Fintype.card ι : ℝ)⌋₊ : ℝ) / (Fintype.card ι : ℝ)))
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
  have hmt_nat : m ≤ t := by exact_mod_cast ((div_lt_div_iff_of_pos_right hn_pos).mp hmt).le
  have htw_nat : t < w := by exact_mod_cast (div_lt_div_iff_of_pos_right hn_pos).mp htw
  have h2w_nat : 2 * w ≤ n := by
    exact_mod_cast (by nlinarith [Nat.floor_le (show 0 ≤ α * n by positivity)] : 2 * (w : ℝ) ≤ n)
  have hcond_nat : (t + 1) * (n - t) ≤ w * (n - w) := by
    have hmul := mul_le_mul_of_nonneg_right hcondR.le (sq_nonneg (n : ℝ))
    field_simp at hmul
    rify [show t ≤ n by omega, show w ≤ n by omega]
    linarith
  rcases Nat.eq_zero_or_pos C.card with hC0 | hC_pos
  · simpa [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, hC0] using hrate_nonneg
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let φ : (ι → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hmrrw2 := mrrw2_code_card_le (hm1.trans hmt_nat) htw_nat h2w_nat hcond_nat (C.image φ)
    (Finset.forall_mem_image.mpr fun a ha => Finset.forall_mem_image.mpr fun b hb hxy => by
      rw [show hammingDist (φ a) (φ b) = hammingDist a b from
        Finset.card_equiv e.symm (by simp [φ])]
      exact ((mul_le_mul_of_nonneg_left (hahnSmallestRoot_div_le hm1 hmt_nat htw_nat h2w_nat)
        zero_le_two).trans ((mul_assoc (2 : ℝ) _ (n : ℝ)).symm ▸
          mul_le_mul_of_nonneg_right hwin_lt.le hn_pos.le)).trans
        (hC a ha b hb (mt (congrArg φ) hxy)))
  rw [Finset.card_image_of_injective C φ.injective] at hmrrw2
  simpa only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset, Fintype.card_bool,
    Nat.cast_ofNat] using (code_card_to_rate_le hs1 hC_pos (by omega) hβ_pos.le hβ_lt.le
      (Nat.floor_le (by positivity)) hmrrw2).trans hrate_lt.le

private lemma exists_Ioo_zero_lt {f : ℝ → ℝ} {b c : ℝ} (hb : 0 < b) (hf : ContinuousAt f 0)
    (h0 : f 0 < c) : ∃ t ∈ Set.Ioo 0 b, f t < c :=
  ((Filter.eventually_iff.mpr (Ioo_mem_nhdsGT hb)).and
    (hf.continuousWithinAt.eventually (gt_mem_nhds h0))).exists

private lemma half_one_sub_sqrt_mul {z : ℝ} (hz : z ≤ 1) :
    ((1 - Real.sqrt (1 - z)) / 2) * (1 - (1 - Real.sqrt (1 - z)) / 2) = z / 4 := by
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hz)]

private lemma hahnWindowNorm_limit_eq {α β u δ' : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hβ : β * (1 - β) = u ^ 2 / 4) (hα : α * (1 - α) = (u ^ 2 + 2 * δ' * u + 2 * δ') / 4) :
    2 * hahnWindowNorm α β 0 0 0 = δ' := by
  unfold hahnWindowNorm
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  simp only [sub_zero, add_zero, mul_one, one_mul]
  rw [show Real.sqrt (β * (1 - β)) = u / 2 by
      rw [hβ, show u ^ 2 / 4 = (u / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)],
    show (1 - 2 * β) ^ 2 = 1 - u ^ 2 by nlinarith,
    show (α - β) * (1 - α - β) = δ' * (u + 1) / 2 by nlinarith]
  field_simp
  ring

private lemma eventually_rate_le_mrrw2Param_Ioo {σ : Type*} {ιs : σ → Type*}
    [∀ s, Fintype (ιs s)] {l : Filter σ} {C : ∀ s, Finset (ιs s → Bool)} {δ u : ℝ}
    (hδ0 : 0 < δ) (hu0 : 0 < u) (hu : u < 1 - 2 * δ)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * (Fintype.card (ιs s) : ℝ) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → Bool)) ≤ mrrw2ParamRate δ u + ε := by
  obtain ⟨η, ⟨hη0, hηδ⟩, hclose⟩ := exists_Ioo_zero_lt (f := fun t => mrrw2ParamRate (δ - t) u)
    (c := mrrw2ParamRate δ u + ε / 2) hδ0 (by unfold mrrw2ParamRate mrrw2Transform; fun_prop)
    (by simpa using half_pos hε)
  set δ' : ℝ := δ - η
  set x : ℝ := u ^ 2 with hx_def
  set y : ℝ := u ^ 2 + 2 * δ' * u + 2 * δ' with hy_def
  have h1y_pos : 0 < 1 - y := by
    nlinarith [mul_pos (show 0 < 1 - 2 * δ' - u by linarith) (show 0 < 1 + u by linarith)]
  set β : ℝ := (1 - Real.sqrt (1 - x)) / 2 with hβ_def
  set α : ℝ := (1 - Real.sqrt (1 - y)) / 2 with hα_def
  have hβ_pos : 0 < β := by
    linarith [(Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith : 1 - x < 1)).trans_eq Real.sqrt_one]
  have hβα : β < α := by linarith [Real.sqrt_lt_sqrt h1y_pos.le (by nlinarith : 1 - y < 1 - x)]
  have hα_lt : α < 1 / 2 := by linarith [Real.sqrt_pos.mpr h1y_pos]
  have hβ_prod : β * (1 - β) = x / 4 := half_one_sub_sqrt_mul (by nlinarith)
  have hα_prod : α * (1 - α) = y / 4 := half_one_sub_sqrt_mul (by linarith)
  have hw_lim := tendsto_floor_mul_div hn (hβ_pos.trans hβα).le
  have ht_lim := tendsto_floor_mul_div hn hβ_pos.le
  have hm_lim := tendsto_floor_sqrt_atTop hn
  filter_upwards [hn.eventually_ge_atTop 1, hm_lim.eventually_ge_atTop 1,
      (tendsto_floor_sqrt_div_zero hn).eventually_lt ht_lim hβ_pos, ht_lim.eventually_lt hw_lim hβα,
      ((ht_lim.add (tendsto_one_div_natCast_zero hn)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim)).eventually_lt
        (hw_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim))
        (by nlinarith [hα_prod, hβ_prod]),
      (hahnWindowNorm_limit_eq hu0 (by linarith) hβ_prod hα_prod ▸
        tendsto_const_nhds.mul (tendsto_hahnWindowNorm (by linarith only [hβα, hα_lt]) hw_lim ht_lim
          (tendsto_floor_sqrt_div_zero hn) (tendsto_one_div_natCast_zero hn)
          (tendsto_one_div_natCast_zero hm_lim))).eventually_lt_const (sub_lt_self δ hη0),
      (((tendsto_const_nhds (x := 1 + Real.binEntropy β / Real.log 2)).sub
        (((Real.binEntropy_continuous.tendsto α).comp hw_lim).div_const (Real.log 2))).add
        (tendsto_logb_quad_div_zero hn)).eventually_lt_const (u := mrrw2ParamRate δ u + ε) (by
        rw [mrrw2ParamRate, mrrw2Transform, mrrw2Transform] at hclose
        linarith)]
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
  · obtain ⟨u', ⟨hu'_pos, hu'_lt⟩, hclose⟩ := exists_Ioo_zero_lt (f := mrrw2ParamRate δ)
      (b := 1 - 2 * δ) (c := mrrw2ParamRate δ 0 + ε / 2) (by linarith)
      (by unfold mrrw2ParamRate mrrw2Transform; fun_prop) (lt_add_of_pos_right _ (half_pos hε))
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
  obtain ⟨_, ⟨u, ⟨hu0, hu⟩, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt
    ((Set.nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ 1 - 2 * δ)).image (mrrw2ParamRate δ))
    (lt_add_of_pos_right _ (half_pos hε))
  filter_upwards [eventually_rate_le_mrrw2Param hδ0 hδ hu0 hu hC hn (half_pos hε)] with s hs
  rw [mrrw2Rate]
  linarith

private lemma log_one_add_div_sub_gt_two_div {s : ℝ} (hs0 : 0 < s) (hs2 : s ^ 2 ≤ 1 / 3) :
    2 * s / (1 - s ^ 4) < Real.log ((1 + s) / (1 - s)) := by
  have hs1 : s < 1 := (sq_lt_one_iff₀ hs0.le).mp (hs2.trans_lt (by norm_num))
  have hmono : StrictMonoOn
      (fun t => Real.log (1 + t) - Real.log (1 - t) - (2 * t + 2 / 3 * t ^ 3 + 2 / 5 * t ^ 5))
      (Set.Icc 0 s) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      (fun t ht => by
        have _ : 1 + t ≠ 0 := by linarith [ht.1]
        have _ : 1 - t ≠ 0 := by linarith [ht.2]
        fun_prop (disch := assumption))
      (fun c hc => by
        rw [interior_Icc] at hc
        have h1 : 0 < 1 + c := by linarith [hc.1]
        have h2 : 0 < 1 - c := by linarith [hc.2]
        rw [((((((hasDerivAt_const c (1 : ℝ)).fun_add (hasDerivAt_id' c)).log h1.ne').fun_sub
          (((hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id' c)).log h2.ne')).fun_sub
          ((((hasDerivAt_id' c).const_mul 2).fun_add
            ((hasDerivAt_pow 3 c).const_mul (2 / 3))).fun_add
            ((hasDerivAt_pow 5 c).const_mul (2 / 5)))).congr_deriv (by
          push_cast
          field_simp
          ring : _ = 2 * c ^ 6 / ((1 + c) * (1 - c)))).deriv]
        have _ : 0 < c := hc.1
        positivity)
  have h0 := hmono ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0
  norm_num at h0
  rw [Real.log_div (by linarith) (by linarith)]
  refine ((div_lt_iff₀ (by nlinarith : 0 < 1 - s ^ 4)).mpr ?_).trans h0
  have hs4 : s ^ 4 ≤ 1 / 9 := by nlinarith
  have hs6 : s ^ 6 ≤ 1 / 27 := by nlinarith [sq_nonneg s]
  linarith [mul_pos (pow_pos hs0 3) (show 0 < 5 - 12 * s ^ 2 - 5 * s ^ 4 - 3 * s ^ 6 by linarith)]

private lemma mrrw2_boundary_slope_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    1 - δ <
      Real.log ((1 + 2 * Real.sqrt (δ * (1 - δ))) / (1 - 2 * Real.sqrt (δ * (1 - δ)))) *
        (1 - 2 * δ) / (4 * Real.sqrt (δ * (1 - δ))) := by
  set s : ℝ := Real.sqrt (δ / (1 - δ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hδ0 (by linarith))
  have hs_mul : s ^ 2 * (1 - δ) = δ :=
    (eq_div_iff (by linarith)).mp (Real.sq_sqrt (div_nonneg hδ0.le (by linarith)))
  have h1s2_pos : 0 < 1 + s ^ 2 := by positivity
  have hs2_le : s ^ 2 ≤ 1 / 3 := by nlinarith
  have hsqrt_eq : Real.sqrt (δ * (1 - δ)) = s / (1 + s ^ 2) :=
    (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).mpr <| by
      field_simp
      nlinarith [hs_mul]
  have hlt := log_one_add_div_sub_gt_two_div hs_pos hs2_le
  have _ : 0 < 1 - s ^ 4 := by nlinarith only [hs_pos, hs2_le]
  rw [hsqrt_eq,
    show 1 + 2 * (s / (1 + s ^ 2)) = (1 + s) ^ 2 / (1 + s ^ 2) by
      field_simp
      ring,
    show 1 - 2 * (s / (1 + s ^ 2)) = (1 - s) ^ 2 / (1 + s ^ 2) by
      field_simp
      ring,
    div_div_div_cancel_right₀ h1s2_pos.ne', ← div_pow, Real.log_pow, Nat.cast_ofNat,
    show 1 - δ = 1 / (1 + s ^ 2) from (eq_div_iff h1s2_pos.ne').mpr (by linarith),
    show 1 - 2 * δ = (1 - s ^ 2) / (1 + s ^ 2) from (eq_div_iff h1s2_pos.ne').mpr (by linarith)]
  field_simp at hlt ⊢
  nlinarith only [hlt, hs2_le, h1s2_pos]

private lemma hasDerivAt_binEntropy_half_sub_sqrt {η d : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f (2 * d) η) (h0 : 0 < f η) (h1 : f η < 1) :
    HasDerivAt (fun x => Real.binEntropy ((1 - Real.sqrt (f x)) / 2))
      (-(Real.log ((1 + Real.sqrt (f η)) / (1 - Real.sqrt (f η))) * d /
        (2 * Real.sqrt (f η)))) η := by
  have hs0 : 0 < Real.sqrt (f η) := Real.sqrt_pos.mpr h0
  have hs1 : Real.sqrt (f η) < 1 := (Real.sqrt_lt_sqrt h0.le h1).trans_eq Real.sqrt_one
  refine ((Real.hasDerivAt_binEntropy (p := (1 - Real.sqrt (f η)) / 2) (by linarith)
    (by linarith)).comp η
    (((hasDerivAt_const η 1).fun_sub (hf.sqrt h0.ne')).div_const 2)).congr_deriv ?_
  rw [show 1 - (1 - Real.sqrt (f η)) / 2 = (1 + Real.sqrt (f η)) / 2 by ring,
    ← Real.log_div (by linarith) (by linarith), div_div_div_cancel_right₀ two_ne_zero]
  ring

/-- For every `δ ∈ (0, 1 / 4]`, the second MRRW rate bound is strictly smaller than the first MRRW
rate bound: `mrrw2Rate δ < mrrw1Rate δ` [McElieceRodemichRumseyWelch1977]. -/
theorem mrrw2Rate_lt_mrrw1Rate {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    mrrw2Rate δ < mrrw1Rate δ := by
  set u₀ : ℝ := 1 - 2 * δ with hu₀_def
  set r : ℝ := 2 * Real.sqrt (δ * (1 - δ))
  have hr_pos : 0 < r := mul_pos zero_lt_two (Real.sqrt_pos.mpr (by nlinarith))
  have hr_eq : Real.sqrt (1 - u₀ ^ 2) = r := sqrt_one_sub_one_sub_two_mul_sq δ
  have h1r : 0 < 1 - r := by nlinarith [Real.sq_sqrt (show 0 ≤ δ * (1 - δ) by nlinarith)]
  let F : ℝ → ℝ := fun η => Real.binEntropy ((1 - Real.sqrt (1 - (u₀ - η) ^ 2)) / 2) -
    Real.binEntropy ((1 - Real.sqrt ((2 * (1 - δ) - η) * η)) / 2)
  let Ψ : ℝ → ℝ := fun η => (1 - δ - η) / (1 - Real.sqrt ((2 * (1 - δ) - η) * η)) -
    Real.log ((1 + Real.sqrt (1 - (u₀ - η) ^ 2)) / (1 - Real.sqrt (1 - (u₀ - η) ^ 2))) *
      (u₀ - η) / (2 * Real.sqrt (1 - (u₀ - η) ^ 2))
  have hΨ_cont : ContinuousAt Ψ 0 := by
    unfold Ψ
    fun_prop (disch :=
      simp only [sub_zero, mul_zero, Real.sqrt_zero, hr_eq]
      positivity)
  have hΨ0 : Ψ 0 < 0 := by
    simpa only [Ψ, sub_zero, mul_zero, Real.sqrt_zero, hr_eq, div_one, sub_neg, u₀, r,
      show 2 * (2 * Real.sqrt (δ * (1 - δ))) = 4 * Real.sqrt (δ * (1 - δ)) by ring] using
      mrrw2_boundary_slope_lt hδ0 hδ
  obtain ⟨γ, hγ, hγ_neg⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hΨ_cont.continuousWithinAt.eventually (gt_mem_nhds hΨ0))
  set ε : ℝ := min (1 / 4) γ
  have hε0 : 0 < ε := lt_min (by norm_num) hγ
  have hanti : StrictAntiOn F (Set.Icc 0 ε) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 ε) (by
      unfold F
      fun_prop) fun η hη => by
      rw [interior_Icc] at hη
      have hη0 : 0 < η := hη.1
      have hηq : η < 1 / 4 := lt_of_lt_of_le hη.2 (min_le_left _ _)
      have hf1 : HasDerivAt (fun x => 1 - (u₀ - x) ^ 2) (2 * (u₀ - η)) η := by
        simpa using (hasDerivAt_const η 1).fun_sub
          (((hasDerivAt_const η u₀).fun_sub (hasDerivAt_id' η)).fun_pow 2)
      have hf2 : HasDerivAt (fun x => (2 * (1 - δ) - x) * x) (2 * (1 - δ - η)) η :=
        (((hasDerivAt_const η (2 * (1 - δ))).fun_sub (hasDerivAt_id' η)).fun_mul
          (hasDerivAt_id' η)).congr_deriv (by ring)
      rw [((hasDerivAt_binEntropy_half_sub_sqrt hf1 (by nlinarith) (by nlinarith)).fun_sub
        (hasDerivAt_binEntropy_half_sub_sqrt hf2 (by nlinarith) (by nlinarith))).deriv]
      set t : ℝ := Real.sqrt ((2 * (1 - δ) - η) * η)
      have ht0 : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
      have h1t : 0 < 1 - t :=
        sub_pos.mpr ((Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)).trans_eq Real.sqrt_one)
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + t) h1t)
      have hlog : Real.log ((1 + t) / (1 - t)) * (1 - δ - η) / (2 * t) ≤ (1 - δ - η) / (1 - t) := by
        field_simp at h1 ⊢
        nlinarith
      have hΨη : Ψ η < 0 := hγ_neg ⟨hη0, lt_of_lt_of_le hη.2 (min_le_right _ _)⟩
      linarith
  refine (csInf_le ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ by grind⟩ ⟨u₀ - ε,
    ⟨by linarith [min_le_left (1 / 4 : ℝ) γ], by linarith⟩, rfl⟩ : mrrw2Rate δ ≤ _).trans_lt ?_
  have hF_eq (η : ℝ) : mrrw2ParamRate δ (u₀ - η) = 1 + F η / Real.log 2 := by
    simp only [mrrw2ParamRate, mrrw2Transform, F,
      show 1 - ((u₀ - η) ^ 2 + 2 * δ * (u₀ - η) + 2 * δ) = (2 * (1 - δ) - η) * η by
        rw [hu₀_def]
        ring]
    ring
  rw [hF_eq ε, ← mrrw2ParamRate_endpt δ, ← hu₀_def, ← sub_zero u₀, hF_eq 0]
  exact add_lt_add_of_le_of_lt le_rfl
    (div_lt_div_of_pos_right (hanti ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0)
      (Real.log_pos one_lt_two))

end AsymptoticMRRW2

end Cslib.Code
