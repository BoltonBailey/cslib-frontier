/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests for Csiszár f-divergences)

import CslibFrontier.Probability.FDivergence
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Renyi
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Csiszár `f`-divergence boundary tests

Concrete checked witnesses exercising:
* disjoint point masses (`p = δ_true`, `q = δ_false`) evaluating `efDivTerm` directly on the
  off-support boundary for finite vs infinite `recTop` (`jensenShannonGen` and `klFun`);
* partial off-support boundaries (`Bernoulli(1/2)` vs `δ_false`) across finite-`recTop` and
  infinite-`recTop` divergences (`tvGen`, `chiSquareGen`, `klFun`, and `renyiDiv 2`);
* standard specialization boundaries (`IsStdFDivGen`, `fDivZeroLim`, `fDivRecSlope`, `stdFDiv`),
  contrasting the upward-jump generator at `0` (`efDiv fJump 0 = 1` vs `stdFDiv fJump = 0` via
  `f(0⁺) = 0`) and the zero generator (`efDiv 0 1 = 1` vs `stdFDiv 0 = 0`), plus exact boundary
  limits and strict-convexity-at-`1` definiteness on `hockeyStickGen 1` and `tvGen`;
* **signed convex generators** (`t ↦ t * Real.log t` taking negative value at `t = 1/2`, and
  `t ↦ 1 - t` with negative asymptotic slope `f'(∞) = -1` cancelling `f(0⁺) = 1` on disjoint
  supports): genuine Gibbs nonnegativity `0 ≤ stdFDiv`, literal signed-term cancellation via
  `stdFDiv_eq_sum`, and affine-shift invariance `stdFDiv (t * log t) = stdFDiv klFun`;
* **`f(0⁺) = +∞` generators** (reverse KL `t - 1 - log t`, signed reverse KL `-log t`, and
  reverse `χ²` `(t - 1)² / t`): infinite right limit `fDivZeroLim = ⊤`, perspective duality
  `stdFDiv f* p q = stdFDiv f q p`, concrete partial off-support blowup at `p = δ_false` vs
  `q = Bernoulli(1/2)` (where forward KL is finite while reverse KL and reverse `χ²` are `⊤`),
  and a finite mutually absolutely continuous witness for `-log t` at `p = Bernoulli(3/4)` vs
  `q = Bernoulli(1/2)` (strictly negative `true` summand, finite positive total
  `(1/2) * log (4/3) < ⊤`, and affine-shift equality with reverse KL).
-/

set_option linter.privateModule false

section

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal unitInterval

private noncomputable def coinRat (a b : ℕ) (h : a ≤ b) (hb : 0 < b) : PMF Bool :=
  coin ⟨(a : ℝ) / b, by positivity, (div_le_one (by exact_mod_cast hb)).mpr
    (by exact_mod_cast h)⟩

private lemma coinRat_apply_true (a b : ℕ) (h : a ≤ b) (hb : 0 < b) :
    (coinRat a b h hb true).toReal = (a : ℝ) / b := by
  simp [coinRat, coin_apply_toReal]

private lemma coinRat_apply_false (a b : ℕ) (h : a ≤ b) (hb : 0 < b) :
    (coinRat a b h hb false).toReal = 1 - (a : ℝ) / b := by
  simp [coinRat, coin_apply_toReal]

private lemma coinRat_apply_ne_zero_of_toReal_pos {p : PMF Bool} {x : Bool}
    (h : 0 < (p x).toReal) : p x ≠ 0 := fun h0 => by
  rw [h0, ENNReal.toReal_zero] at h
  exact lt_irrefl 0 h

private lemma pmf_apply_coe_ereal (p : PMF Bool) (x : Bool) :
    (p x : EReal) = ((p x).toReal : EReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top x)]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

private lemma isStdFDivGen_klFun : IsStdFDivGen InformationTheory.klFun :=
  ⟨isFDivGen_klFun.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0),
    InformationTheory.klFun_one⟩

private lemma fDivZeroLim_klFun : fDivZeroLim InformationTheory.klFun = 1 := by
  refine fDivZeroLim_eq_of_tendsto isStdFDivGen_klFun.convexOn ?_
  rw [show (1 : EReal) = ((InformationTheory.klFun 0 : ℝ) : EReal) by
    simp [InformationTheory.klFun]]
  exact EReal.tendsto_coe.mpr
    ((InformationTheory.continuous_klFun.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

private lemma fDivRecSlope_klFun : fDivRecSlope InformationTheory.klFun = ⊤ := by
  refine fDivRecSlope_eq_of_tendsto isStdFDivGen_klFun.convexOn ?_
  rw [EReal.tendsto_nhds_top_iff_real]
  intro b
  have hlim : Filter.Tendsto (fun t : ℝ => Real.log t - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    hlim.eventually_gt_atTop b] with t ht hgt
  have hle : Real.log t - 1 ≤ InformationTheory.klFun t / t := by
    rw [InformationTheory.klFun_apply]
    have hdiv : (t * Real.log t + 1 - t) / t = Real.log t - 1 + 1 / t := by
      field_simp [ht.ne']
      ring
    rw [hdiv]
    linarith [one_div_pos.mpr ht]
  exact EReal.coe_lt_coe_iff.mpr (hgt.trans_le hle)

private lemma isStdFDivGen_chiSquareGen : IsStdFDivGen chiSquareGen :=
  ⟨isFDivGen_chiSquareGen.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0),
    by simp [chiSquareGen]⟩

private lemma fDivZeroLim_chiSquareGen : fDivZeroLim chiSquareGen = 1 := by
  refine fDivZeroLim_eq_of_tendsto isStdFDivGen_chiSquareGen.convexOn ?_
  rw [show (1 : EReal) = ((chiSquareGen 0 : ℝ) : EReal) by norm_num [chiSquareGen]]
  exact EReal.tendsto_coe.mpr
    ((((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds)

private lemma fDivRecSlope_chiSquareGen : fDivRecSlope chiSquareGen = ⊤ := by
  refine fDivRecSlope_eq_of_tendsto isStdFDivGen_chiSquareGen.convexOn ?_
  rw [EReal.tendsto_nhds_top_iff_real]
  intro b
  filter_upwards [Filter.eventually_gt_atTop (max 1 (b + 2))] with t ht
  have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
  have htb : b + 2 < t := (le_max_right _ _).trans_lt ht
  have hle : t - 2 ≤ chiSquareGen t / t := by
    dsimp only [chiSquareGen]
    have hdiv : (t - 1) ^ 2 / t = t - 2 + 1 / t := by
      field_simp [(by linarith : t ≠ 0)]
      ring
    rw [hdiv]
    linarith [one_div_pos.mpr (by linarith : 0 < t)]
  exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma fDivZeroLim_of_eq_on_Ioi {f g : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hg : ConvexOn ℝ (Set.Ioi 0) g) (heq : ∀ t, 0 < t → f t = g t) :
    fDivZeroLim f = fDivZeroLim g :=
  fDivZeroLim_eq_of_tendsto hf <|
    (tendsto_fDivZeroLim hg).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by simp [heq t ht])

private lemma fDivRecSlope_of_eq_on_Ioi {f g : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hg : ConvexOn ℝ (Set.Ioi 0) g) (heq : ∀ t, 0 < t → f t = g t) :
    fDivRecSlope f = fDivRecSlope g :=
  fDivRecSlope_eq_of_tendsto hf <|
    (tendsto_fDivRecSlope hg).congr'
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => by simp [heq t ht])

private lemma stdFDiv_pure_false_coinHalf_eq_top {f : ℝ → ℝ} (hz : fDivZeroLim f = ⊤) :
    stdFDiv f (PMF.pure false) (coinRat 1 2 (by decide) (by decide)) = ⊤ := by
  let p := PMF.pure false
  let q := coinRat 1 2 (by decide) (by decide)
  have hqt : (q true).toReal = 1 / 2 := by
    rw [coinRat_apply_true]
    norm_num
  have hqf : (q false).toReal = 1 / 2 := by
    rw [coinRat_apply_false]
    norm_num
  have hqt_ne : q true ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
  have hqf_ne : q false ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
  have hqt_pos : (0 : EReal) < (q true : EReal) :=
    EReal.coe_ennreal_pos.mpr (pos_iff_ne_zero.mpr hqt_ne)
  rw [stdFDiv_eq_sum, Fintype.sum_bool]
  change stdFDivTerm f (p true) (q true) + stdFDivTerm f (p false) (q false) = ⊤
  have hpt0 : p true = 0 := by simp [p]
  have hpf1 : p false = 1 := by simp [p]
  rw [hpt0, hpf1, stdFDivTerm_zero_left f hqt_ne, hz, EReal.mul_top_of_pos hqt_pos,
    stdFDivTerm_of_ne_zero f one_ne_zero hqf_ne, pmf_apply_coe_ereal q false, ← EReal.coe_mul,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Disjoint point masses (`p = δ_true`, `q = δ_false`): directly evaluates `efDivTerm` on the
off-support atom `true` for finite (`jensenShannonGen`, `recTop = 1/2`) and infinite
(`InformationTheory.klFun`, `recTop = ⊤`) recession slopes. -/
example :
    efDiv jensenShannonGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 ∧
      jensenShannon (PMF.pure true) (PMF.pure false) = 1 ∧
      efDiv InformationTheory.klFun ⊤ (PMF.pure true) (PMF.pure false) = ⊤ := by
  have hjs_ef : efDiv jensenShannonGen (1 / 2) (PMF.pure true) (PMF.pure false) = 1 := by
    have hjs0 : jensenShannonGen 0 = 1 / 2 := by
      simp only [jensenShannonGen, zero_mul, zero_add, div_one]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2]
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      efDivTerm_zero_right, mul_one, efDivTerm_of_ne_zero _ _ one_ne_zero, ENNReal.toReal_zero,
      zero_div, hjs0, one_mul]
    ennreal_to_real
    norm_num
  have hjs : jensenShannon (PMF.pure true) (PMF.pure false) = 1 := by
    have h := ofReal_jensenShannon_eq_efDiv (PMF.pure true) (PMF.pure false)
    rw [hjs_ef, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (jensenShannon_nonneg _ _) zero_le_one).mp h
  have hkl : efDiv InformationTheory.klFun ⊤ (PMF.pure true) (PMF.pure false) = ⊤ := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp
  exact ⟨hjs_ef, hjs, hkl⟩

/-- Partial off-support boundary (`p = Bernoulli(1/2)`, `q = δ_false`): `true` has `p true = 1/2`
and `q true = 0` while `false` is shared. Finite-`recTop` total variation remains finite (`1/2`),
whereas infinite-`recTop` `χ²`, KL, and `renyiDiv 2` evaluate to `⊤`. -/
example :
    let p := coinRat 1 2 (by decide) (by decide)
    let q := PMF.pure false
    efDiv tvGen (1 / 2) p q = 1 / 2 ∧
      efDiv chiSquareGen ⊤ p q = ⊤ ∧
      efDiv InformationTheory.klFun ⊤ p q = ⊤ ∧
      renyiDiv 2 p q = ⊤ := by
  intro p q
  have hpt : (p true).toReal = 1 / 2 := by
    rw [coinRat_apply_true]
    norm_num
  have hpf : (p false).toReal = 1 / 2 := by
    rw [coinRat_apply_false]
    norm_num
  have hpt_enn : p true = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top true), hpt]
    ennreal_to_real
  have hpf_enn : p false = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top false), hpf]
    ennreal_to_real
  have hpt_ne0 : p true ≠ 0 := by
    rw [hpt_enn]
    norm_num
  have htv : efDiv tvGen (1 / 2) p q = 1 / 2 := by
    rw [efDiv_tvGen_eq_tsum_tsub, tsum_fintype, Fintype.sum_bool, hpt_enn, hpf_enn]
    have hle1 : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr one_le_two
    simp [q, tsub_eq_zero_of_le hle1]
  have hchi : efDiv chiSquareGen ⊤ p q = ⊤ := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [q, hpt_ne0]
  have hkl : efDiv InformationTheory.klFun ⊤ p q = ⊤ := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [q, hpt_ne0]
  have hr_two : renyiDiv 2 p q = ⊤ := by
    rw [renyiDiv_eq_top_iff, renyiMoment_eq_efDiv one_lt_two, efDiv_eq_tsum,
      tsum_fintype, Fintype.sum_bool]
    simp [q, hpt_ne0]
  exact ⟨htv, hchi, hkl, hr_two⟩

/-- Support-boundary contrast at `0`: an upward jump `fJump 0 = 1`, `fJump t = 0` (`t ≠ 0`) gives
`efDiv fJump 0 δ_true δ_false = 1`, whereas `stdFDiv` uses the continuous extension `f(0⁺) = 0`
(`fDivZeroLim fJump = 0`) and gives `stdFDiv fJump δ_true δ_false = 0`. -/
example :
    let fJump : ℝ → ℝ := fun t => if t = 0 then 1 else 0
    IsFDivGen fJump 0 ∧
      efDiv fJump 0 (PMF.pure true) (PMF.pure false) = 1 ∧
      IsStdFDivGen fJump ∧
      fDivZeroLim fJump = 0 ∧
      stdFDiv fJump (PMF.pure true) (PMF.pure false) = 0 := by
  intro fJump
  have hjump_gen : IsFDivGen fJump 0 := by
    rw [← ENNReal.ofReal_zero]
    refine IsFDivGen.of_sub_le le_rfl ?_ (fun t _ => by dsimp [fJump]; split_ifs <;> norm_num) ?_
    · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [fJump, smul_eq_mul]
      by_cases hsum : a * x + b * y = 0
      · simp only [hsum, ↓reduceIte]
        have hax : a * x = 0 := by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
        have hby : b * y = 0 := by nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
        by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
        · simp [hx0, hy0, hab]
        · have hb0 : b = 0 := (mul_eq_zero.mp hby).resolve_right hy0
          simp [hx0, hy0, hb0, show a = 1 by linarith]
        · have ha0 : a = 0 := (mul_eq_zero.mp hax).resolve_right hx0
          simp [hx0, hy0, ha0, show b = 1 by linarith]
        · have ha0 : a = 0 := (mul_eq_zero.mp hax).resolve_right hx0
          have hb0 : b = 0 := (mul_eq_zero.mp hby).resolve_right hy0
          linarith
      · simp only [hsum, ↓reduceIte]
        positivity
    · intro t h ht hh
      dsimp only [fJump]
      by_cases hth : t + h = 0
      · simp [show t = 0 by linarith, show h = 0 by linarith]
      · simp only [hth, ↓reduceIte]
        split_ifs <;> norm_num
  have hjump_ef : efDiv fJump 0 (PMF.pure true) (PMF.pure false) = 1 := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [fJump, efDivTerm_of_ne_zero _ _ one_ne_zero]
  have hjump_std : IsStdFDivGen fJump :=
    ⟨hjump_gen.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0), by simp [fJump]⟩
  have hjump_zlim : fDivZeroLim fJump = 0 :=
    fDivZeroLim_eq_of_tendsto hjump_std.convexOn <| tendsto_const_nhds.congr' <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by simp [fJump, ne_of_gt ht]
  have hjump_rlim : fDivRecSlope fJump = 0 :=
    fDivRecSlope_eq_of_tendsto hjump_std.convexOn <| tendsto_const_nhds.congr' <|
      (Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => by simp [fJump, ne_of_gt ht]
  have hjump_std_val : stdFDiv fJump (PMF.pure true) (PMF.pure false) = 0 := by
    have hdisj : Disjoint (PMF.pure true).support (PMF.pure false).support := by
      simp [PMF.support_pure]
    rw [stdFDiv_of_disjoint hjump_std hdisj, hjump_zlim, hjump_rlim, add_zero]
  exact ⟨hjump_gen, hjump_ef, hjump_std, hjump_zlim, hjump_std_val⟩

/-- Support-boundary contrast at `∞`: the zero generator allows caller-chosen `recTop = 1` in
`efDiv`, giving `efDiv 0 1 δ_true δ_false = 1`, whereas `stdFDiv` fixes `fDivRecSlope 0 = 0`
and gives `stdFDiv 0 δ_true δ_false = 0`. -/
example :
    let fZero : ℝ → ℝ := fun _ => 0
    IsStdFDivGen fZero ∧
      fDivRecSlope fZero = 0 ∧
      stdFDiv fZero (PMF.pure true) (PMF.pure false) = 0 ∧
      efDiv fZero 1 (PMF.pure true) (PMF.pure false) = 1 := by
  intro fZero
  have hzero_std : IsStdFDivGen fZero := ⟨convexOn_const 0 (convex_Ioi 0), rfl⟩
  have hzero_zlim : fDivZeroLim fZero = 0 :=
    fDivZeroLim_eq_of_tendsto hzero_std.convexOn (by simp [fZero])
  have hzero_slope : fDivRecSlope fZero = 0 :=
    fDivRecSlope_eq_of_tendsto hzero_std.convexOn (by simp [fZero])
  have hdisj : Disjoint (PMF.pure true).support (PMF.pure false).support := by
    simp [PMF.support_pure]
  have hzero_std_val : stdFDiv fZero (PMF.pure true) (PMF.pure false) = 0 := by
    rw [stdFDiv_of_disjoint hzero_std hdisj, hzero_zlim, hzero_slope, add_zero]
  have hzero_ef1 : efDiv fZero 1 (PMF.pure true) (PMF.pure false) = 1 := by
    rw [efDiv_eq_tsum, tsum_fintype, Fintype.sum_bool]
    simp [fZero, efDivTerm_of_ne_zero _ _ one_ne_zero]
  exact ⟨hzero_std, hzero_slope, hzero_std_val, hzero_ef1⟩

/-- Standard generators at finite and infinite asymptotic slopes (`tvGen` with slope `1/2` and
bridge `stdFDiv_eq_coe_efDiv`, plus `InformationTheory.klFun` with slope `⊤`). -/
example :
    IsStdFDivGen tvGen ∧ fDivRecSlope tvGen = ((1 / 2 : ℝ) : EReal) ∧
      (∀ p q : PMF Bool, stdFDiv tvGen p q = (efDiv tvGen (1 / 2) p q : EReal)) ∧
      IsStdFDivGen InformationTheory.klFun ∧ fDivRecSlope InformationTheory.klFun = ⊤ := by
  have htv_std : IsStdFDivGen tvGen :=
    ⟨isFDivGen_tvGen.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0), by simp [tvGen]⟩
  have htv_slope : fDivRecSlope tvGen = ((1 / 2 : ℝ) : EReal) := by
    refine fDivRecSlope_eq_of_tendsto htv_std.convexOn (EReal.tendsto_coe.mpr ?_)
    have hlim : Filter.Tendsto (fun t : ℝ => (1 - 1 / t) / 2) Filter.atTop (nhds (1 / 2)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => 1 - 1 / t) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      simpa only [sub_zero] using h1.div_const 2
    refine hlim.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => ?_)
    have hpos : 0 < t := by linarith
    simp only [tvGen, abs_of_pos (sub_pos.mpr ht)]
    field_simp [hpos.ne']
  have htv_bridge : ∀ p q : PMF Bool, stdFDiv tvGen p q = (efDiv tvGen (1 / 2) p q : EReal) := by
    intro p q
    have hcont : Filter.Tendsto tvGen (nhdsWithin 0 (Set.Ioi 0)) (nhds (tvGen 0)) :=
      (((continuous_id.sub continuous_const).abs.div_const 2).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    rw [stdFDiv_eq_coe_efDiv htv_std isFDivGen_tvGen.nonneg hcont p q, htv_slope]
    have h12 : (((1 / 2 : ℝ) : EReal)).toENNReal = (1 / 2 : ℝ≥0∞) := by
      have hcoe : ((1 / 2 : ℝ) : EReal) = ((1 / 2 : ℝ≥0∞) : EReal) := by
        have h : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by ennreal_to_real
        rw [h, EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)]
      rw [hcoe, EReal.toENNReal_coe]
    rw [h12]
  exact ⟨htv_std, htv_slope, htv_bridge, isStdFDivGen_klFun, fDivRecSlope_klFun⟩

/-- Strict-convexity-at-`1` definiteness on the one-sided generator `hockeyStickGen 1` (which
vanishes identically on `[0, 1]`), with exact asymptotic slope `1`. -/
example :
    IsStdFDivGen (hockeyStickGen 1) ∧ fDivRecSlope (hockeyStickGen 1) = 1 ∧
      (∀ p q : PMF Bool, stdFDiv (hockeyStickGen 1) p q = 0 ↔ p = q) := by
  have hhs_std : IsStdFDivGen (hockeyStickGen 1) :=
    ⟨(isFDivGen_hockeyStickGen 1).convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0),
      by simp [hockeyStickGen]⟩
  have hhs_slope : fDivRecSlope (hockeyStickGen 1) = 1 := by
    refine fDivRecSlope_eq_of_tendsto hhs_std.convexOn ?_
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl]
    refine EReal.tendsto_coe.mpr ?_
    have hlim : Filter.Tendsto (fun t : ℝ => 1 - 1 / t) Filter.atTop (nhds (1 : ℝ)) := by
      have h1 : Filter.Tendsto (fun t : ℝ => 1 - 1 / t) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      simpa only [sub_zero] using h1
    refine hlim.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun t ht => ?_)
    have hpos : 0 < t := by linarith
    simp only [hockeyStickGen, max_eq_left (sub_nonneg.mpr ht.le)]
    field_simp [hpos.ne']
  have hhs_def : ∀ p q : PMF Bool, stdFDiv (hockeyStickGen 1) p q = 0 ↔ p = q := fun p q => by
    refine stdFDiv_eq_zero_iff hhs_std (fun s t a b _ _ hne ha hb hab hcomb => ?_) p q
    simp only [hockeyStickGen, sub_self, max_self]
    by_cases hgt : 1 < s ∨ 1 < t
    · rcases hgt with hs | ht
      · have h1 : 0 < a * max (s - 1) 0 := mul_pos ha (lt_max_of_lt_left (sub_pos.mpr hs))
        have h2 : 0 ≤ b * max (t - 1) 0 := mul_nonneg hb.le (le_max_right _ _)
        linarith
      · have h1 : 0 ≤ a * max (s - 1) 0 := mul_nonneg ha.le (le_max_right _ _)
        have h2 : 0 < b * max (t - 1) 0 := mul_pos hb (lt_max_of_lt_left (sub_pos.mpr ht))
        linarith
    · push Not at hgt
      exfalso
      rcases lt_or_eq_of_le hgt.1 with hs | rfl
      · nlinarith
      · rcases lt_or_eq_of_le hgt.2 with ht | rfl
        · nlinarith
        · exact hne rfl
  exact ⟨hhs_std, hhs_slope, hhs_def⟩

/-- **Signed convex generator `fKL(t) = t * log t`**: takes a strictly negative value at
`t = 1/2` (`-(1/2) * log 2 < 0`) and has a strictly negative `true` summand at `Bernoulli(1/4)`
vs `Bernoulli(1/2)`, yet satisfies `IsStdFDivGen fKL`, `fDivZeroLim fKL = 0`,
`fDivRecSlope fKL = ⊤`, genuine Gibbs nonnegativity `0 ≤ stdFDiv fKL p q`, and affine-shift
equality with `InformationTheory.klFun`. -/
example :
    let fKL : ℝ → ℝ := fun t => t * Real.log t
    let p := coinRat 1 4 (by decide) (by decide)
    let q := coinRat 1 2 (by decide) (by decide)
    fKL (1 / 2) < 0 ∧
      IsStdFDivGen fKL ∧
      fDivZeroLim fKL = 0 ∧
      fDivRecSlope fKL = ⊤ ∧
      0 ≤ stdFDiv fKL p q ∧
      stdFDivTerm fKL (p true) (q true) < 0 ∧
      stdFDiv fKL p q = stdFDiv InformationTheory.klFun p q := by
  intro fKL p q
  have hfKL_neg : fKL (1 / 2) < 0 := by
    have hlog : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    dsimp only [fKL]
    nlinarith
  have hfKL_eq : fKL = fun t => InformationTheory.klFun t + 1 * (t - 1) := by
    funext t
    simp [fKL, InformationTheory.klFun]
  have hfKL_std : IsStdFDivGen fKL := hfKL_eq ▸ isStdFDivGen_klFun.add_linear 1
  have hfKL_zlim : fDivZeroLim fKL = 0 := by
    refine fDivZeroLim_eq_of_tendsto hfKL_std.convexOn ?_
    rw [show (0 : EReal) = ((0 * Real.log 0 : ℝ) : EReal) by simp]
    exact EReal.tendsto_coe.mpr
      ((Real.continuous_mul_log.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  have hfKL_rlim : fDivRecSlope fKL = ⊤ := by
    refine fDivRecSlope_eq_of_tendsto hfKL_std.convexOn ?_
    rw [EReal.tendsto_nhds_top_iff_real]
    intro b
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop b] with t ht hgt
    have heq : fKL t / t = Real.log t := by
      dsimp only [fKL]
      field_simp [ht.ne']
    rw [heq]
    exact EReal.coe_lt_coe_iff.mpr hgt
  have hterm_neg : stdFDivTerm fKL (p true) (q true) < 0 := by
    have hpt : (p true).toReal = 1 / 4 := by
      rw [coinRat_apply_true]
      norm_num
    have hqt : (q true).toReal = 1 / 2 := by
      rw [coinRat_apply_true]
      norm_num
    have hpt_ne : p true ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
    have hqt_ne : q true ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
    rw [stdFDivTerm_of_ne_zero fKL hpt_ne hqt_ne, pmf_apply_coe_ereal q true, hpt, hqt,
      show ((1 / 4 : ℝ) / (1 / 2)) = 1 / 2 by norm_num, ← EReal.coe_mul, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    nlinarith
  have hfKL_agree : stdFDiv fKL p q = stdFDiv InformationTheory.klFun p q := by
    rw [hfKL_eq, stdFDiv_add_linear isStdFDivGen_klFun 1 p q]
  exact ⟨hfKL_neg, hfKL_std, hfKL_zlim, hfKL_rlim, stdFDiv_nonneg hfKL_std p q, hterm_neg,
    hfKL_agree⟩

/-- **Negative asymptotic slope cancellation**: `fLin(t) = 1 - t` has `fDivZeroLim fLin = 1` and
strictly negative asymptotic slope `fDivRecSlope fLin = -1`, giving exact cancellation
`1 + (-1) = 0` on disjoint supports `δ_true` vs `δ_false`. -/
example :
    let fLin : ℝ → ℝ := fun t => 1 - t
    IsStdFDivGen fLin ∧
      fDivZeroLim fLin = 1 ∧
      fDivRecSlope fLin = -1 ∧
      stdFDiv fLin (PMF.pure true) (PMF.pure false) = 0 := by
  intro fLin
  have hfLin_eq : fLin = fun t => (fun _ => (0 : ℝ)) t + (-1) * (t - 1) := by
    funext t
    dsimp only [fLin]
    ring
  have hzero_std : IsStdFDivGen (fun _ : ℝ => (0 : ℝ)) := ⟨convexOn_const 0 (convex_Ioi 0), rfl⟩
  have hfLin_std : IsStdFDivGen fLin := hfLin_eq ▸ hzero_std.add_linear (-1)
  have hfLin_zlim : fDivZeroLim fLin = 1 := by
    refine fDivZeroLim_eq_of_tendsto hfLin_std.convexOn ?_
    rw [show (1 : EReal) = ((1 - 0 : ℝ) : EReal) by norm_num]
    exact EReal.tendsto_coe.mpr
      (((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  have hfLin_rlim : fDivRecSlope fLin = -1 := by
    refine fDivRecSlope_eq_of_tendsto hfLin_std.convexOn ?_
    rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl]
    refine EReal.tendsto_coe.mpr ?_
    have hlim : Filter.Tendsto (fun t : ℝ => 1 / t - 1) Filter.atTop (nhds (0 - 1)) :=
      (tendsto_const_nhds.div_atTop Filter.tendsto_id).sub tendsto_const_nhds
    rw [zero_sub] at hlim
    refine hlim.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
    dsimp only [fLin]
    field_simp [ht.ne']
  have hdisj : Disjoint (PMF.pure true).support (PMF.pure false).support := by
    simp [PMF.support_pure]
  have hfLin_disj : stdFDiv fLin (PMF.pure true) (PMF.pure false) = 0 := by
    rw [stdFDiv_of_disjoint hfLin_std hdisj, hfLin_zlim, hfLin_rlim, ← EReal.coe_one,
      ← EReal.coe_neg, ← EReal.coe_add]
    norm_num
  exact ⟨hfLin_std, hfLin_zlim, hfLin_rlim, hfLin_disj⟩

private noncomputable def revKLGen (t : ℝ) : ℝ := t - 1 - Real.log t

private noncomputable def negLogGen (t : ℝ) : ℝ := -Real.log t

private lemma revKLGen_persp (t : ℝ) (ht : 0 < t) :
    revKLGen t = t * InformationTheory.klFun (1 / t) := by
  simp only [revKLGen, InformationTheory.klFun, one_div, Real.log_inv]
  field_simp [ht.ne']
  ring

private lemma isStdFDivGen_revKLGen : IsStdFDivGen revKLGen :=
  ⟨isStdFDivGen_klFun.perspective.convexOn.congr fun t ht => (revKLGen_persp t ht).symm,
    by simp [revKLGen]⟩

private lemma negLogGen_eq_add_linear :
    negLogGen = fun t => revKLGen t + (-1) * (t - 1) := by
  funext t
  dsimp only [negLogGen, revKLGen]
  ring

private lemma isStdFDivGen_negLogGen : IsStdFDivGen negLogGen :=
  negLogGen_eq_add_linear ▸ isStdFDivGen_revKLGen.add_linear (-1)

/-- **`f(0⁺) = +∞` reverse KL and signed `-log` generators (off-support blowup)**: both
`revKLGen(t) = t - 1 - log t` and signed `negLogGen(t) = -log t` (negative at `t = 2`) satisfy
`IsStdFDivGen` with `fDivZeroLim = ⊤` and blow up to `⊤` at `δ_false` vs `Bernoulli(1/2)`
(where `p true = 0 < q true = 1/2`), while forward KL remains finite. -/
example :
    let p := PMF.pure false
    let q := coinRat 1 2 (by decide) (by decide)
    IsStdFDivGen revKLGen ∧
      fDivZeroLim revKLGen = ⊤ ∧
      fDivRecSlope revKLGen = 1 ∧
      IsStdFDivGen negLogGen ∧
      negLogGen 2 < 0 ∧
      fDivZeroLim negLogGen = ⊤ ∧
      fDivRecSlope negLogGen = 0 ∧
      stdFDiv negLogGen p q = ⊤ ∧
      stdFDiv revKLGen p q = ⊤ ∧
      stdFDiv InformationTheory.klFun p q ≠ ⊤ := by
  intro p q
  have hrevKL_zlim : fDivZeroLim revKLGen = ⊤ := by
    rw [fDivZeroLim_of_eq_on_Ioi isStdFDivGen_revKLGen.convexOn
      isStdFDivGen_klFun.perspective.convexOn revKLGen_persp,
      fDivZeroLim_perspective isStdFDivGen_klFun, fDivRecSlope_klFun]
  have hrevKL_rlim : fDivRecSlope revKLGen = 1 := by
    rw [fDivRecSlope_of_eq_on_Ioi isStdFDivGen_revKLGen.convexOn
      isStdFDivGen_klFun.perspective.convexOn revKLGen_persp,
      fDivRecSlope_perspective isStdFDivGen_klFun, fDivZeroLim_klFun]
  have hnegLog_2 : negLogGen 2 < 0 := by
    dsimp only [negLogGen]
    linarith [Real.log_pos one_lt_two]
  have hnegLog_zlim : fDivZeroLim negLogGen = ⊤ := by
    rw [negLogGen_eq_add_linear, fDivZeroLim_add_linear, hrevKL_zlim, EReal.top_sub_coe]
  have hnegLog_rlim : fDivRecSlope negLogGen = 0 := by
    rw [negLogGen_eq_add_linear, fDivRecSlope_add_linear, hrevKL_rlim, ← EReal.coe_one,
      ← EReal.coe_add]
    norm_num
  have hkl_fin : stdFDiv InformationTheory.klFun p q ≠ ⊤ := by
    have hqt : (q true).toReal = 1 / 2 := by
      rw [coinRat_apply_true]
      norm_num
    have hqf : (q false).toReal = 1 / 2 := by
      rw [coinRat_apply_false]
      norm_num
    have hqt_ne : q true ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
    have hqf_ne : q false ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
    rw [stdFDiv_eq_sum, Fintype.sum_bool]
    have hpt0 : p true = 0 := by simp [p]
    have hpf1 : p false = 1 := by simp [p]
    rw [hpt0, hpf1, stdFDivTerm_zero_left _ hqt_ne, fDivZeroLim_klFun, mul_one,
      pmf_apply_coe_ereal q true, stdFDivTerm_of_ne_zero _ one_ne_zero hqf_ne,
      pmf_apply_coe_ereal q false, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  exact ⟨isStdFDivGen_revKLGen, hrevKL_zlim, hrevKL_rlim, isStdFDivGen_negLogGen, hnegLog_2,
    hnegLog_zlim, hnegLog_rlim, stdFDiv_pure_false_coinHalf_eq_top hnegLog_zlim,
    stdFDiv_pure_false_coinHalf_eq_top hrevKL_zlim, hkl_fin⟩

/-- **Finite signed `-log` witness on mutually absolutely continuous distributions**: for
`p = Bernoulli(3/4)` and `q = Bernoulli(1/2)`, `p true / q true = 3/2 > 1` gives a strictly
negative `true` summand (`stdFDivTerm negLogGen (p true) (q true) < 0`), yet the summed divergence
is finite (`(1/2) * log (4/3) < ⊤`), strictly positive (`0 < stdFDiv negLogGen p q`), satisfies
`0 ≤ stdFDiv negLogGen p q`, and equals `stdFDiv revKLGen p q` by affine invariance. -/
example :
    let p := coinRat 3 4 (by decide) (by decide)
    let q := coinRat 1 2 (by decide) (by decide)
    stdFDivTerm negLogGen (p true) (q true) < 0 ∧
      0 ≤ stdFDiv negLogGen p q ∧
      0 < stdFDiv negLogGen p q ∧
      stdFDiv negLogGen p q < ⊤ ∧
      stdFDiv negLogGen p q = stdFDiv revKLGen p q ∧
      stdFDiv negLogGen p q = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : EReal) := by
  intro p q
  have hpt : (p true).toReal = 3 / 4 := by
    rw [coinRat_apply_true]
    norm_num
  have hpf : (p false).toReal = 1 / 4 := by
    rw [coinRat_apply_false]
    norm_num
  have hqt : (q true).toReal = 1 / 2 := by
    rw [coinRat_apply_true]
    norm_num
  have hqf : (q false).toReal = 1 / 2 := by
    rw [coinRat_apply_false]
    norm_num
  have hpt_ne : p true ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
  have hpf_ne : p false ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
  have hqt_ne : q true ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
  have hqf_ne : q false ≠ 0 := coinRat_apply_ne_zero_of_toReal_pos (by linarith)
  have hterm_neg : stdFDivTerm negLogGen (p true) (q true) < 0 := by
    rw [stdFDivTerm_of_ne_zero negLogGen hpt_ne hqt_ne, pmf_apply_coe_ereal q true, hpt, hqt,
      show ((3 / 4 : ℝ) / (1 / 2)) = 3 / 2 by norm_num, ← EReal.coe_mul, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    dsimp only [negLogGen]
    have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    nlinarith
  have hval : stdFDiv negLogGen p q = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : EReal) := by
    rw [stdFDiv_eq_sum, Fintype.sum_bool, stdFDivTerm_of_ne_zero negLogGen hpt_ne hqt_ne,
      stdFDivTerm_of_ne_zero negLogGen hpf_ne hqf_ne, pmf_apply_coe_ereal q true,
      pmf_apply_coe_ereal q false, hpt, hpf, hqt, hqf, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1
    dsimp only [negLogGen]
    rw [show ((3 / 4 : ℝ) / (1 / 2)) = 3 / 2 by norm_num,
      show ((1 / 4 : ℝ) / (1 / 2)) = 1 / 2 by norm_num]
    have hmul : Real.log (3 / 2) + Real.log (1 / 2) = Real.log (3 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hinv : Real.log (4 / 3) = -Real.log (3 / 4) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hpos : 0 < stdFDiv negLogGen p q := by
    rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hfin : stdFDiv negLogGen p q < ⊤ := hval ▸ EReal.coe_lt_top _
  have hagree : stdFDiv negLogGen p q = stdFDiv revKLGen p q := by
    rw [negLogGen_eq_add_linear, stdFDiv_add_linear isStdFDivGen_revKLGen (-1) p q]
  exact ⟨hterm_neg, stdFDiv_nonneg isStdFDivGen_negLogGen p q, hpos, hfin, hagree, hval⟩

/-- **`f(0⁺) = +∞` reverse `χ²` generator and perspective duality**: `revChiSqGen(t) = (t - 1)² / t`
has `fDivZeroLim = ⊤`, `fDivRecSlope = 1`, blows up at `δ_false` vs `Bernoulli(1/2)`, and satisfies
exact perspective duality `stdFDiv revChiSqGen q p = stdFDiv chiSquareGen p q`. -/
example :
    let revChiSqGen : ℝ → ℝ := fun t => (t - 1) ^ 2 / t
    let p := PMF.pure false
    let q := coinRat 1 2 (by decide) (by decide)
    IsStdFDivGen revChiSqGen ∧
      fDivZeroLim revChiSqGen = ⊤ ∧
      fDivRecSlope revChiSqGen = 1 ∧
      stdFDiv revChiSqGen p q = ⊤ ∧
      stdFDiv revChiSqGen q p = stdFDiv chiSquareGen p q := by
  intro revChiSqGen p q
  have hrevChi_persp : ∀ t, 0 < t → revChiSqGen t = t * chiSquareGen (1 / t) := fun t ht => by
    simp only [revChiSqGen, chiSquareGen]
    field_simp [ht.ne']
    ring
  have hrevChi_std : IsStdFDivGen revChiSqGen :=
    ⟨isStdFDivGen_chiSquareGen.perspective.convexOn.congr fun t ht => (hrevChi_persp t ht).symm,
      by simp [revChiSqGen]⟩
  have hrevChi_zlim : fDivZeroLim revChiSqGen = ⊤ := by
    rw [fDivZeroLim_of_eq_on_Ioi hrevChi_std.convexOn
      isStdFDivGen_chiSquareGen.perspective.convexOn hrevChi_persp,
      fDivZeroLim_perspective isStdFDivGen_chiSquareGen, fDivRecSlope_chiSquareGen]
  have hrevChi_rlim : fDivRecSlope revChiSqGen = 1 := by
    rw [fDivRecSlope_of_eq_on_Ioi hrevChi_std.convexOn
      isStdFDivGen_chiSquareGen.perspective.convexOn hrevChi_persp,
      fDivRecSlope_perspective isStdFDivGen_chiSquareGen, fDivZeroLim_chiSquareGen]
  have hrevChi_dual : stdFDiv revChiSqGen q p = stdFDiv chiSquareGen p q := by
    have hsame : stdFDiv revChiSqGen q p =
        stdFDiv (fun t => t * chiSquareGen (1 / t)) q p := by
      have hterm_eq (x : Bool) :
          stdFDivTerm revChiSqGen (q x) (p x) =
            stdFDivTerm (fun t => t * chiSquareGen (1 / t)) (q x) (p x) := by
        rcases eq_or_ne (p x) 0 with hpx | hpx
        · rcases eq_or_ne (q x) 0 with hqx | hqx
          · simp [hpx, hqx]
          · rw [hpx, stdFDivTerm_zero_right _ hqx, stdFDivTerm_zero_right _ hqx,
              hrevChi_rlim, fDivRecSlope_perspective isStdFDivGen_chiSquareGen,
              fDivZeroLim_chiSquareGen]
        · rcases eq_or_ne (q x) 0 with hqx | hqx
          · rw [hqx, stdFDivTerm_zero_left _ hpx, stdFDivTerm_zero_left _ hpx,
              hrevChi_zlim, fDivZeroLim_perspective isStdFDivGen_chiSquareGen,
              fDivRecSlope_chiSquareGen]
          · rw [stdFDivTerm_of_ne_zero _ hqx hpx, stdFDivTerm_of_ne_zero _ hqx hpx,
              hrevChi_persp _ (div_pos (ENNReal.toReal_pos hqx (q.apply_ne_top x))
                (ENNReal.toReal_pos hpx (p.apply_ne_top x)))]
      rw [stdFDiv_eq_sum, stdFDiv_eq_sum]
      exact Finset.sum_congr rfl fun x _ => hterm_eq x
    rw [hsame, stdFDiv_perspective isStdFDivGen_chiSquareGen]
  exact ⟨hrevChi_std, hrevChi_zlim, hrevChi_rlim,
    stdFDiv_pure_false_coinHalf_eq_top hrevChi_zlim, hrevChi_dual⟩

end
