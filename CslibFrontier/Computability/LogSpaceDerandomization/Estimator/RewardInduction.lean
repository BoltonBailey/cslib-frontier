/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorInduction
import CslibFrontier.Computability.LogSpaceDerandomization.RawProductMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski

/-!
# The induction step for rewards

The reward of a stage is that of the preceding stage at the vertex, and a correction times it at
the midpoints, with the weight of the copy.

## Main results

* `reward_step`: the induction step.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open Cslib.ForMathlib.Finset (abs_sum_pow_four_le)
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P} {p : EstimatorParams} {Cb : ℝ} {M : ℕ}
  {E : ℕ → Estimates P HP}

/-- The true line of a reward. -/
private noncomputable def rewardLine (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (v : VecTask P)
    (q : Bool × Fin (HP.m + 1)) : Environment P 3 → ZMod P → ℝ :=
  v.line (fun τ => τ.truth B) (fun v _ => v.truth B e₀)
    (fun _ _ => B.detMax P (v.stage - 1) HP.k) q

open Classical in
private theorem vecMean_const (F : RowFrame P 3) (D : ZMod P) (c : ℝ) (x : ZMod P) :
    vecMean F D (fun _ _ => c) x = c := by
  unfold vecMean
  refine expect_const (M := ℝ) ?_ c
  obtain ⟨A, hA⟩ := F.smask_nonempty D x
  exact ⟨fun _ => A, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2⟩⟩

open Classical in
/-- The mean of a narrow table over the environments that retain the source only. -/
private theorem midScale_mul_mean (F : RowFrame P 3) (D : ZMod P)
    (T : Environment P 3 → ZMod P → ZMod P → ℝ) (hT : ∀ σ x z, ¬F.Y D F.a σ z → T σ x z = 0)
    (x z : ZMod P) : midScale P F.a * 𝔼 σ ∈ ({σ | F.X D σ x} : Finset (Environment P 3)), T σ x z =
      rate F.a * conditionalTableMean (F.X D) (F.Y D F.a) T x z := by
  have h := mean_mask_change F D (a := 0) (k := F.a) (t := F.a) (by omega) T hT x z
  have hset : ({σ | F.X D σ x ∧ F.Y D 0 σ z} : Finset (Environment P 3)) =
      ({σ | F.X D σ x} : Finset (Environment P 3)) :=
    filter_congr fun σ _ => and_iff_left (retainedMask_zero _ _ _ _ _)
  have h0 : rate 0 = 1 := by simp [rate]
  have hd : gridMass P 0 = 1 := by
    have hP : (P : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : P.Prime).ne_zero
    simp [gridMass, side, hP]
  have hscale : lineScale P 0 F.a = midScale P F.a := by
    rw [lineScale, midScale, h0, hd, max_eq_right (Nat.zero_le _), div_one, mul_one_div]
  rw [hscale, h0, div_one] at h
  unfold conditionalTableMean at h
  rw [hset] at h
  exact h

/-- **The reward as a sum of means.** -/
private theorem rewardVec_eq_sum {v : VecTask P} (hk : v.kind = .reward) {l : ℕ}
    (hl : v.stage = l + 1) (hb : copyBase P HP ≠ 0) (hf : B.Fits Hz (l + 1)) (hu : l + 1 ≤ v.u)
    (x : ZMod P) :
    rewardVec B e₀ (l + 1) x = ∑ q : Bool × Fin (HP.m + 1),
      vecMean v.frame (copyBase P HP) (rewardLine B e₀ v q) x := by
  classical
  have hl' : v.stage - 1 = l := by omega
  have hf' : B.Fits Hz l := hf.mono (Nat.le_succ l)
  set i := HierarchyBase.symbol HP x
  set x' := HierarchyBase.parent HP x
  set w := detectorWeight HP.κ (B.detMax P l HP.k) i x'
  have hother (q : Bool × Fin (HP.m + 1)) (hq : i ≠ q.2) :
      vecMean v.frame (copyBase P HP) (rewardLine B e₀ v q) x = 0 := by
    have h : ∀ σ, rewardLine B e₀ v q σ x = 0 := fun σ => by
      simp only [rewardLine, VecTask.line, hk]
      exact ite_eq_right hq
    unfold vecMean
    exact expect_eq_zero fun σ _ => h σ
  have hsame : vecMean v.frame (copyBase P HP) (rewardLine B e₀ v (false, i)) x =
      w * rewardVec B e₀ l x' := by
    have h : ∀ σ, rewardLine B e₀ v (false, i) σ x = w * rewardVec B e₀ l x' := fun σ => by
      simp only [rewardLine, VecTask.line, hk, VecTask.same, VecTask.truth, hl']
      exact ite_eq_left rfl
    have hv := vecMean_const v.frame (copyBase P HP) (w * rewardVec B e₀ l x') x
    unfold vecMean at hv ⊢
    rw [expect_congr rfl fun σ _ => h σ]
    exact hv
  -- the correction
  let τ : RowTask P HP := v.corr i
  have hτa : τ.frame.a = l := hl'
  have hτs : τ.stage = l := hl'
  have hm : τ.detectors = some HP.k := rfl
  have hfits : B.Fits Hz τ.stage := hτs ▸ hf'
  have hlaw := narrowLaw (τ := τ) (B := B) (Hz := Hz) hfits k_sub_valid hm (by rw [hτa, hτs])
  have hval (z : ZMod P) : rate l * HP.toHierarchyParams.atomCutoff (τ.matrix B x' z / rate l) *
      HP.γ (B.detMax P l HP.k z) = B.corrE P l HP.k x' z := by
    simpa only [hτs] using narrow_value_corr_last (τ := τ) (B := B) (Hz := Hz) hfits rfl x' z
  have hmean (z : ZMod P) : midScale P l *
      𝔼 σ ∈ ({σ | τ.frame.X (copyBase P HP) σ x'} : Finset (Environment P 3)), τ.truth B σ x' z =
        B.corrE P l HP.k x' z := by
    have hshape : Shape τ (τ.truth B) := shape_truth B τ
    have h := midScale_mul_mean τ.frame (copyBase P HP) (τ.truth B)
      (fun σ x z hz => hshape.off σ x z rfl hz) x' z
    have hn := mean_narrowTruth τ.frame hb (Hz := Hz) (by rw [hτa]; exact hf'.le_exponent)
      (by rw [hτa]; change l ≤ v.u; omega) hlaw x' z
    have hrate : rate τ.frame.a = rate l := by rw [hτa]
    rw [hrate] at h hn
    rw [← hval z]
    have hmid : midScale P τ.frame.a = midScale P l := by rw [hτa]
    rw [hmid] at h
    refine h.trans ?_
    refine (congrArg (rate l * ·) hn).trans ?_
    rw [hτs, mul_assoc]
  have hX (σ : Environment P 3) : v.frame.X (copyBase P HP) σ x ↔
      τ.frame.X (copyBase P HP) σ x' :=
    (retainedMask_parent (HP := HP) v.role v.u v.ss σ x).symm
  have hcorr : vecMean v.frame (copyBase P HP) (rewardLine B e₀ v (true, i)) x =
      w * ∑ z, B.corrE P l HP.k x' z * rewardVec B e₀ l z := by
    have hline : ∀ σ, rewardLine B e₀ v (true, i) σ x =
        w * (midScale P l * ∑ z, τ.truth B σ x' z * rewardVec B e₀ l z) := fun σ => by
      have hshape : Shape τ (τ.truth B) := shape_truth B τ
      have hsub : ∑ z ∈ ({z | (v.corrFrame i).Y (copyBase P HP) (v.stage - 1) σ z} :
          Finset (ZMod P)), τ.truth B σ x' z * rewardVec B e₀ l z =
          ∑ z, τ.truth B σ x' z * rewardVec B e₀ l z := by
        refine sum_subset (subset_univ _) fun z _ hz => ?_
        rw [hshape.off σ x' z rfl fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩), zero_mul]
      rw [← hsub]
      simp only [rewardLine, VecTask.line, hk, VecTask.next, VecTask.truth]
      rw [ite_eq_left rfl, hl']
      rfl
    unfold vecMean
    rw [filter_congr fun σ _ => hX σ, expect_congr rfl fun σ _ => hline σ, ← mul_expect,
      ← mul_expect, expect_sum_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← hmean z, ← expect_mul, mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hj => hother (true, j) (Ne.symm hj),
    sum_eq_single_of_mem i (mem_univ _) fun j _ hj => hother (false, j) (Ne.symm hj), hsame, hcorr]
  rw [rewardVec]
  ring

/-! ### Errors -/

open Classical in
/-- The vertices with a symbol, by their parents. -/
private theorem vertexNormPow_symbol_le {u : ℝ} (hu : 0 ≤ u) (i : Fin (HP.m + 1)) (t : Fin 3)
    (k : ℕ) (ss : List (ZMod P)) (f : Environment P 3 → ZMod P → ℝ)
    {g : Environment P 3 → ZMod P → ℝ}
    (hg : ∀ σ x, |g σ x| ≤ if HierarchyBase.symbol HP x = i then
      |f σ (HierarchyBase.parent HP x)| else 0) :
    vertexNormPow 4 P u (retainedMask t (side P k) (copyBase P HP) ss) g ≤
      vertexNormPow 4 P u
        (retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss)) f := by
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => ?_)
    (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) hu))
  let S : Finset (ZMod P) := {x | retainedMask t (side P k) (copyBase P HP) ss σ x}
  calc ∑ x ∈ S, |g σ x| ^ 4 ≤ ∑ x ∈ S, if HierarchyBase.symbol HP x = i then
        |f σ (HierarchyBase.parent HP x)| ^ 4 else 0 := sum_le_sum fun x _ => by
        refine (pow_le_pow_left₀ (abs_nonneg _) (hg σ x) 4).trans (le_of_eq ?_)
        split_ifs <;> simp
    _ = _ := (sum_filter _ _).symm
    _ ≤ _ := sum_parent_le i t k ss σ (fun x => |f σ x| ^ 4) fun _ => by positivity

open Classical in
/-- The error of a product of a narrow table and a vector. -/
private theorem vertexNormPow_tableVec_le {F : RowFrame P 3} {D : ZMod P} {l : ℕ}
    {T T' : Environment P 3 → ZMod P → ZMod P → ℝ} {τ : RowTask P HP} (hτ : τ.frame = F)
    (hD : D = copyBase P HP) (hl : F.a = l) (hn : τ.detectors.isSome = true)
    (hT : Shape τ T) (hT' : Shape τ T') {W : ZMod P → ℝ} {W' : Environment P 3 → ZMod P → ℝ}
    (hW : ∀ z, W z ∈ Set.Icc 0 1) {e e' : ℝ} (he : 0 ≤ e) (he' : 0 ≤ e')
    (hd : rootDistPow 4 P (rate F.u) (F.X D) (F.Y D l) T T' ≤ e ^ 4)
    (hd' : vertexNormPow 4 P (rate l) (F.Y D l) (fun σ z => W z - W' σ z) ≤ e' ^ 4) :
    vertexNormPow 4 P (rate F.u) (F.X D) (fun σ x =>
      midScale P l * ∑ z ∈ ({z | F.Y D l σ z} : Finset (ZMod P)), T σ x z * W z -
        midScale P l * ∑ z ∈ ({z | F.Y D l σ z} : Finset (ZMod P)), T' σ x z * W' σ z) ≤
      (2 * HP.K * (subConst HP * e) +
        tableCap HP * HP.K * HP.incomingCap * ((2 : ℝ) ^ ((F.u : ℝ) - l) * e')) ^ 4 := by
  subst hτ hD hl
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hu := rate_pos τ.frame.u
  have hl0 := rate_pos τ.frame.a
  have hNu : (0 : ℝ) ≤ P * rate τ.frame.u := by positivity
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hs0 := subConst_nonneg (HP := HP)
  have hK1 : (1 : ℝ) ≤ HP.K := by exact_mod_cast FourthRootHierarchyParams.NormalizedRow.rank_pos HP
  have hKc1 : (1 : ℝ) ≤ HP.incomingCap := by exact_mod_cast HP.incomingCap_pos
  obtain ⟨hmid0, hmid1⟩ := midScale_mem (P := P) τ.frame.a
  set X := τ.frame.X (copyBase P HP)
  set Y := τ.frame.Y (copyBase P HP) τ.frame.a
  let f (σ : Environment P 3) (x : ZMod P) : ℝ :=
    ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), |T σ x z - T' σ x z|
  let g (σ : Environment P 3) (x : ZMod P) : ℝ :=
    ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), T' σ x z * |W z - W' σ z|
  -- the pointwise bound
  have hpoint (σ x) : |midScale P τ.frame.a * ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), T σ x z * W z -
      midScale P τ.frame.a * ∑ z ∈ ({z | Y σ z} : Finset (ZMod P)), T' σ x z * W' σ z| ≤
      |f σ x + g σ x| := by
    have hf0 : 0 ≤ f σ x := sum_nonneg fun _ _ => abs_nonneg _
    have hg0 : 0 ≤ g σ x := sum_nonneg fun z _ => mul_nonneg (hT'.mem σ x z).1 (abs_nonneg _)
    rw [← mul_sub, abs_mul, abs_of_nonneg hmid0, abs_of_nonneg (add_nonneg hf0 hg0),
      ← sum_sub_distrib]
    refine (mul_le_of_le_one_left (abs_nonneg _) hmid1).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    dsimp only [f, g]
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [show T σ x z * W z - T' σ x z * W' σ z =
      (T σ x z - T' σ x z) * W z + T' σ x z * (W z - W' σ z) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hW z).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hW z).2
    · rw [abs_mul, abs_of_nonneg (hT'.mem σ x z).1]
  -- the difference of the tables
  have hf : vertexNormPow 4 P (rate τ.frame.u) X f ≤ (2 * HP.K * (subConst HP * e)) ^ 4 := by
    have hrow := rowNormPow_sub_shape_le hT hT' hu.le hd
    have h3 : ((2 * HP.K : ℕ) : ℝ) ^ 3 ≤ ((2 * HP.K : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by push_cast; linarith) (by norm_num)
    calc _ ≤ ((2 * HP.K : ℕ) : ℝ) ^ 3 * rowNormPow 4 P (rate τ.frame.u) X Y
          (fun σ x y => T σ x y - T' σ x y) := by
          unfold vertexNormPow rowNormPow
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNu)
          rw [mul_expect]
          refine expect_le_expect fun σ _ => ?_
          rw [mul_sum]
          refine sum_le_sum fun x _ => ?_
          let S : Finset (ZMod P) := {z | Y σ z}
          let d (z : ZMod P) := |T σ x z - T' σ x z|
          have hcard : #{z ∈ S | d z ≠ 0} ≤ 2 * HP.K := by
            refine le_trans (card_le_card fun z hz => ?_) ((card_union_le _ _).trans
              ((add_le_add (hT.row σ x) (hT'.row σ x)).trans_eq (two_mul _).symm))
            obtain ⟨hz₁, hz₂⟩ := mem_filter.1 hz
            by_cases h0 : T σ x z = 0
            · refine mem_union_right _ (mem_filter.2 ⟨hz₁, fun h => hz₂ ?_⟩)
              simp [d, h0, h]
            · exact mem_union_left _ (mem_filter.2 ⟨hz₁, h0⟩)
          change |∑ z ∈ S, d z| ^ 4 ≤ ((2 * HP.K : ℕ) : ℝ) ^ 3 * ∑ z ∈ S, d z ^ 4
          rw [← sum_filter_ne_zero S]
          refine (abs_sum_pow_four_le _ d hcard).trans ?_
          simp only [d, abs_abs]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ ((2 * HP.K : ℕ) : ℝ) ^ 4 * (subConst HP * e) ^ 4 :=
          mul_le_mul h3 hrow (rowNormPow_nonneg hNu _) (by positivity)
      _ = _ := by push_cast; ring
  -- the difference of the vectors
  have hg : vertexNormPow 4 P (rate τ.frame.u) X g ≤
      (tableCap HP * HP.K * HP.incomingCap *
        ((2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.frame.a) * e')) ^ 4 := by
    have hprod := rowNormPow_product_le (X := X) (Z := Y) (Y := fun _ y => y = (0 : ZMod P))
      (B := fun σ z _ => |W z - W' σ z|) hP hu hl0
      (fun σ x z => (abs_of_nonneg (hT'.mem σ x z).1).trans_le (hT'.mem σ x z).2)
      (fun σ x _ => hT'.row σ x) (fun σ z _ => hT'.col σ z hn)
    have hscale : vertexNormPow 4 P (rate τ.frame.u) X g ≤
        (HP.K : ℝ) ^ 3 * tableCap HP ^ 4 * (HP.incomingCap * (rate τ.frame.a / rate τ.frame.u *
          vertexNormPow 4 P (rate τ.frame.a) Y fun σ z => W z - W' σ z)) := by
      simpa only [rowNormPow, vertexNormPow, g, filter_eq', mem_univ, ite_true, sum_singleton,
        abs_abs, mul_assoc] using hprod
    refine hscale.trans ?_
    rw [rate_div_eq_pow]
    have h3 : (HP.K : ℝ) ^ 3 ≤ (HP.K : ℝ) ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    have h4 : (HP.incomingCap : ℝ) ≤ (HP.incomingCap : ℝ) ^ 4 := le_self_pow₀ hKc1 (by decide)
    calc _ ≤ (HP.K : ℝ) ^ 4 * tableCap HP ^ 4 * ((HP.incomingCap : ℝ) ^ 4 *
          (((2 : ℝ) ^ ((τ.frame.u : ℝ) - τ.frame.a)) ^ 4 * e' ^ 4)) := by
          have hv0 := vertexNormPow_nonneg (s := 4) (X := Y)
            (mul_nonneg hP.le hl0.le) (fun σ z => W z - W' σ z)
          gcongr
      _ = _ := by ring
  have hsum := vertexNormPow_add_le_pow_add (X := X) (N := P) (u := rate τ.frame.u) (by decide) hNu
    f g (by positivity) (by positivity) hf hg
  refine le_trans ?_ hsum
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
    (inv_nonneg.2 hNu)
  exact pow_le_pow_left₀ (abs_nonneg _) (hpoint σ x) 4

/-! ### The step -/

section Step

variable (p Cb) in
/-- The error of the weights of a reward. -/
private noncomputable def weightErr (Lκ : ℝ) (v : VecTask P) (i : Fin (HP.m + 1)) (m : ℕ) : ℝ :=
  4 * Lκ * ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) *
    (Cb * allowance p.A m ((sourceDetector (v.corrFrame i) (v.stage - 1) i').rank HP.k)
      (v.stage - 1) (v.stage - 1))

variable (p Cb) in
/-- The error of a line of a reward. -/
private noncomputable def rewardErr (Lκ : ℝ) (v : VecTask P) (q : Bool × Fin (HP.m + 1))
    (m : ℕ) : ℝ :=
  if q.1 then HP.K * tableCap HP * weightErr p Cb Lκ v q.2 m +
    (2 * HP.K * (subConst HP * (Cb * allowance p.A m (v.corr q.2 : RowTask P HP).rank
        (v.stage - 1) v.u)) +
      tableCap HP * HP.K * HP.incomingCap * ((2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) *
        (Cb * allowance p.A m (v.next.rank HP.k) (v.stage - 1) (v.stage - 1))))
  else weightErr p Cb Lκ v q.2 m +
    Cb * allowance p.A m ((v.same q.2).rank HP.k) (v.stage - 1) v.u

variable {v : VecTask P} {l : ℕ}

/-- The children of a reward are ready. -/
private theorem ready_reward (h : v.Ready p B Hz M) (hl : v.stage = l + 1) {m : ℕ} (hm : m ≤ M)
    (i : Fin (HP.m + 1)) : (v.corr i : RowTask P HP).Ready p B Hz m ∧
      (v.same i).Ready p B Hz m ∧ v.next.Ready p B Hz m := by
  have hu := h.u_le
  have hs := h.stage_le_u
  have hf : B.Fits Hz (v.stage - 1) := h.fits.mono (Nat.sub_le _ _)
  refine ⟨⟨⟨h.base_ne, h.roof_le, ?_, ?_, hf, ?_, k_sub_valid, ?_, fun _ => rfl⟩, ?_, ?_,
    fun hb => by simp [RowKind.isBin, VecTask.corr] at hb, fun _ => rfl⟩,
    ⟨h.base_ne, h.roof_le, hf, ?_, ?_, fun j hj => by simp [VecTask.same] at hj⟩,
    ⟨h.base_ne, h.roof_le, hf, le_rfl, ?_, fun j hj => by simp [VecTask.next] at hj⟩⟩
  · change v.stage - 1 ≤ _; omega
  · change v.u ≤ _; omega
  · change v.stage - 1 ≤ _; omega
  · change v.stage - 1 ≤ v.u; omega
  · change 8 * v.u + m ≤ _; omega
  · change 8 * (v.stage - 1) + m ≤ _; omega
  · change v.stage - 1 ≤ v.u; omega
  · change 8 * v.u + m ≤ _; omega
  · change 8 * (v.stage - 1) + m ≤ _; omega

/-- The ranks of the children of a reward. -/
private theorem rank_reward (hk : v.kind = .reward) (hl : v.stage = l + 1) (i : Fin (HP.m + 1)) :
    (v.corr i : RowTask P HP).rank + 1 ≤ v.rank HP.k ∧ (v.same i).rank HP.k + 1 ≤ v.rank HP.k ∧
      v.next.rank HP.k + 1 ≤ v.rank HP.k ∧ ∀ i' < HP.k,
        (sourceDetector (v.corrFrame i) (v.stage - 1) i').rank HP.k + 1 ≤ v.rank HP.k := by
  have hkp := HP.k_pos
  have hl' : v.stage - 1 = l := by omega
  have h : stageLag HP.k * (l + 1) = stageLag HP.k * l + stageLag HP.k := Nat.mul_succ _ _
  refine ⟨?_, ?_, ?_, fun i' hi' => ?_⟩ <;>
    simp only [RowTask.rank, VecTask.rank, VecKind.rank, VecTask.corr, VecTask.same, VecTask.next,
      sourceDetector, RowKind.depth, hk, hl, Nat.add_sub_cancel, h, Bool.false_eq_true,
      ↓reduceIte] <;> unfold stageLag <;> omega

private theorem abs_weighted_sub_le {w w' v v' C : ℝ} (hw : w' ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 C) :
    |w * v - w' * v'| ≤ C * |w - w'| + |v - v'| := by
  have h := abs_sum_mul_sub_mul_le ({()} : Finset Unit) (fun _ => w') (fun _ => w)
    (fun _ => v') (fun _ => v) (CA := 1) (CB := C)
    (fun _ _ => by simpa only [abs_of_nonneg hw.1] using hw.2)
    (fun _ _ => by simpa only [abs_of_nonneg hv.1] using hv.2)
  simpa only [sum_singleton, one_mul, abs_sub_comm (w' * v') (w * v),
    abs_sub_comm w' w, abs_sub_comm v' v, add_comm, mul_comm C] using h

open Classical in
/-- Lift a weighted difference on parent vertices to vertices carrying symbol `i`. -/
private theorem vertexNormPow_weighted_symbol_le {u C eW eS : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C)
    (heW : 0 ≤ eW) (heS : 0 ≤ eS) (i : Fin (HP.m + 1)) (t : Fin 3) (k : ℕ) (ss : List (ZMod P))
    {w w' S S' : Environment P 3 → ZMod P → ℝ} (hw' : ∀ σ x, w' σ x ∈ Set.Icc 0 1)
    (hS : ∀ σ x, S σ x ∈ Set.Icc 0 C)
    (hdw : vertexNormPow 4 P u
      (retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss))
      (fun σ x => w σ x - w' σ x) ≤ eW ^ 4)
    (hdS : vertexNormPow 4 P u
      (retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss))
      (fun σ x => S σ x - S' σ x) ≤ eS ^ 4) :
    vertexNormPow 4 P u (retainedMask t (side P k) (copyBase P HP) ss) (fun σ x =>
      (if HierarchyBase.symbol HP x = i then w σ (HierarchyBase.parent HP x) *
        S σ (HierarchyBase.parent HP x) else 0) -
      (if HierarchyBase.symbol HP x = i then w' σ (HierarchyBase.parent HP x) *
        S' σ (HierarchyBase.parent HP x) else 0)) ≤ (C * eW + eS) ^ 4 := by
  have hNu : (0 : ℝ) ≤ P * u := mul_nonneg (Nat.cast_nonneg _) hu
  have hdw' : vertexNormPow 4 P u
      (retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss))
      (fun σ x => |C * (w σ x - w' σ x)|) ≤ (C * eW) ^ 4 := by
    have h : vertexNormPow 4 P u
        (retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss))
        (fun σ x => C * (w σ x - w' σ x)) ≤ (C * eW) ^ 4 := by
      rw [vertexNormPow_const_mul, abs_of_nonneg hC, mul_pow]
      exact mul_le_mul_of_nonneg_left hdw (pow_nonneg hC 4)
    simpa only [vertexNormPow, abs_abs] using h
  have hdS' : vertexNormPow 4 P u
      (retainedMask t (side P k) (copyBase P HP) ((i.val : ZMod P) :: ss))
      (fun σ x => |S σ x - S' σ x|) ≤ eS ^ 4 := by
    simpa only [vertexNormPow, abs_abs] using hdS
  have hsum := vertexNormPow_add_le_pow_add (by decide) hNu _ _ (mul_nonneg hC heW) heS hdw' hdS'
  refine (vertexNormPow_symbol_le (HP := HP) hu i t k ss
    (fun σ x => |C * (w σ x - w' σ x)| + |S σ x - S' σ x|) fun σ x => ?_).trans hsum
  split_ifs
  · rw [abs_of_nonneg (add_nonneg (abs_nonneg (C * (w σ _ - w' σ _)))
        (abs_nonneg (S σ _ - S' σ _))), abs_mul, abs_of_nonneg hC]
    exact abs_weighted_sub_le (hw' σ _) (hS σ _)
  · simp

open Classical in
/-- **The error of a line of a reward.** -/
private theorem rewardLine_error {Lκ : NNReal}
    (hκ : LipschitzWith Lκ fun t => HP.κ t ^ (4⁻¹ : ℝ))
    (hCb : 0 ≤ Cb) (hready : v.Ready p B Hz M) (hk : v.kind = .reward) (hl : v.stage = l + 1)
    (hW : ∀ z, rewardVec B e₀ l z ∈ Set.Icc 0 1) {m : ℕ} (hm : m ≤ M)
    (hE : Trusted p B e₀ Hz Cb m (E m)) (hshape : (E m).Shaped) (q : Bool × Fin (HP.m + 1)) :
    0 ≤ rewardErr p Cb Lκ v q m ∧
    vertexNormPow 4 P (rate v.u) (v.frame.X (copyBase P HP)) (fun σ x =>
      rewardLine B e₀ v q σ x - v.line (E m).row (E m).vec (v.weights (E m).vec) q σ x) ≤
        rewardErr p Cb Lκ v q m ^ 4 := by
  obtain ⟨b, i⟩ := q
  have hl' : v.stage - 1 = l := by omega
  obtain ⟨hcorr, hsame, hnext⟩ := ready_reward hready hl hm i
  have hal (r a u : ℕ) := allowance_pos p.A m r a u
  let Û := v.weights (HP := HP) (E m).vec i
  have hwe0 : 0 ≤ weightErr p Cb Lκ v i m := mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (mul_nonneg hCb (hal _ _ _).le))
  have hdw : vertexNormPow 4 P (rate v.u)
      (retainedMask v.role (side P v.u) (copyBase P HP) ((i.val : ZMod P) :: v.ss))
      (fun σ x => detectorWeight HP.κ (B.detMax P (v.stage - 1) HP.k) i x -
        detectorWeight HP.κ (Û σ) i x) ≤ weightErr p Cb Lκ v i m ^ 4 :=
    vertexNormPow_sourceDetector_max_le (HP := HP) (Hz := Hz) hready.base_ne hready.roof_le
      (hready.fits.mono (Nat.sub_le _ _)) ((Nat.sub_le _ _).trans hready.stage_le_u)
      (by have := hready.u_le; have := hready.stage_le_u; omega) hE (v.corrFrame i) (fun σ x =>
        abs_detectorWeight_comp_sub_le (f := id)
          (abs_sub_le_four_mul_root_lipschitz (fun t => ⟨HP.κ_nonneg t, HP.κ_le_one t⟩) hκ)
          (B.detMax P (v.stage - 1) HP.k) (Û σ) i x)
  cases b with
  | false =>
    have he0 : 0 ≤ Cb * allowance p.A m ((v.same i).rank HP.k) (v.stage - 1) v.u :=
      mul_nonneg hCb (hal _ _ _).le
    have htr : (v.same i).truth B e₀ = rewardVec B e₀ l := by
      simp only [VecTask.truth, VecTask.same, hl']
    simp only [rewardErr, Bool.false_eq_true, ↓reduceIte, rewardLine, VecTask.line, hk, htr]
    refine ⟨add_nonneg hwe0 he0, ?_⟩
    have h := vertexNormPow_weighted_symbol_le (HP := HP) (rate_pos v.u).le
      zero_le_one hwe0 he0 i v.role v.u v.ss
      (w := fun _ => detectorWeight HP.κ (B.detMax P (v.stage - 1) HP.k) i)
      (w' := fun σ => detectorWeight HP.κ (Û σ) i) (S := fun _ => rewardVec B e₀ l)
      (S' := (E m).vec (v.same i)) (fun _ x => detectorWeight_mem _ i x) (fun _ => hW) hdw (by
        have h := hE.vec (v.same i) hsame
        rw [htr] at h
        exact h)
    rwa [one_mul] at h
  | true =>
    have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
    have hs0 := subConst_nonneg (HP := HP)
    have hK0 : (0 : ℝ) ≤ HP.K * tableCap HP := mul_nonneg (Nat.cast_nonneg _) hcap
    set e₁ := Cb * allowance p.A m (v.corr i : RowTask P HP).rank (v.stage - 1) v.u
    set e₂ := Cb * allowance p.A m (v.next.rank HP.k) (v.stage - 1) (v.stage - 1)
    have he₁ : 0 ≤ e₁ := mul_nonneg hCb (hal _ _ _).le
    have he₂ : 0 ≤ e₂ := mul_nonneg hCb (hal _ _ _).le
    set eS := 2 * HP.K * (subConst HP * e₁) +
      tableCap HP * HP.K * HP.incomingCap * ((2 : ℝ) ^ ((v.u : ℝ) - (v.stage - 1 : ℕ)) * e₂)
    have heS : 0 ≤ eS := by positivity
    let τ : RowTask P HP := v.corr i
    have hT : Shape τ (τ.truth B) := shape_truth B τ
    have htr : v.next.truth B e₀ = rewardVec B e₀ l := by
      simp only [VecTask.truth, VecTask.next, hl']
    let S (σ : Environment P 3) (x : ZMod P) : ℝ := midScale P (v.stage - 1) *
      ∑ z ∈ ({z | (v.corrFrame i).Y (copyBase P HP) (v.stage - 1) σ z} : Finset (ZMod P)),
        τ.truth B σ x z * rewardVec B e₀ l z
    let S' (σ : Environment P 3) (x : ZMod P) : ℝ := midScale P (v.stage - 1) *
      ∑ z ∈ ({z | (v.corrFrame i).Y (copyBase P HP) (v.stage - 1) σ z} : Finset (ZMod P)),
        (E m).row τ σ x z * (E m).vec v.next σ z
    have hSmem (σ x) : S σ x ∈ Set.Icc 0 (HP.K * tableCap HP) := by
      have h := productTable_mem (l := v.stage - 1) (K := HP.K)
        (Z := (v.corrFrame i).Y (copyBase P HP) (v.stage - 1)) (F := τ.truth B)
        (B := fun _ z _ => rewardVec B e₀ l z) (C := tableCap HP) (C' := 1) hT.mem
        (fun _ z _ => hW z) hT.row σ x x
      rwa [mul_one] at h
    have hSerr := vertexNormPow_tableVec_le (F := v.corrFrame i) (D := copyBase P HP)
      (l := v.stage - 1) (τ := τ) rfl rfl rfl rfl hT (hshape.row τ) hW he₁ he₂ (hE.row τ hcorr) (by
        have h := hE.vec v.next hnext
        rw [htr] at h
        exact h)
    simp only [rewardErr, ↓reduceIte, rewardLine, VecTask.line, hk, htr]
    refine ⟨add_nonneg (mul_nonneg hK0 hwe0) heS, ?_⟩
    exact vertexNormPow_weighted_symbol_le (HP := HP) (rate_pos v.u).le hK0 hwe0 heS i v.role v.u
      v.ss (w := fun _ => detectorWeight HP.κ (B.detMax P (v.stage - 1) HP.k) i)
      (w' := fun σ => detectorWeight HP.κ (Û σ) i) (S := S) (S' := S')
      (fun _ x => detectorWeight_mem _ i x) hSmem hdw hSerr

variable (HP) in
/-- The constant of the errors of the lines of a reward. -/
@[expose] noncomputable def rewardConst (Lκ : ℝ) : ℝ :=
  (HP.K * tableCap HP + 1) * (4 * (Lκ * HP.k)) + 2 * HP.K * subConst HP +
    tableCap HP * HP.K * HP.incomingCap + 1

theorem rewardConst_nonneg {Lκ : ℝ} (hLκ : 0 ≤ Lκ) : 0 ≤ rewardConst HP Lκ := by
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hs0 := subConst_nonneg (HP := HP)
  unfold rewardConst
  positivity

/-- The payment of the lines of a reward. -/
private theorem pays_rewardLine {Lκ : ℝ} (hLκ : 0 ≤ Lκ) (hCb : 0 ≤ Cb) (hk : v.kind = .reward)
    (hl : v.stage = l + 1) (hlu : v.stage ≤ v.u) (q : Bool × Fin (HP.m + 1)) :
    Pays M 0 (rewardConst HP Lκ * payUnit p.A Cb M (v.rank HP.k) v.stage v.u)
      (rewardErr p Cb Lκ v q) := by
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have hs0 := subConst_nonneg (HP := HP)
  let unit := payUnit p.A Cb M (v.rank HP.k) v.stage v.u
  have hunit : 0 ≤ unit := payUnit_nonneg hCb
  obtain ⟨b, i⟩ := q
  obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := rank_reward hk hl i
  have hsub : v.stage - 1 ≤ v.stage := Nat.sub_le _ _
  have hpw : Pays M 0 (4 * (Lκ * (HP.k * unit))) (weightErr p Cb Lκ v i) := by
    have hsum := pays_sourceDetector_sum (HP := HP) (A := p.A) (M := M) (r := v.rank HP.k)
      (a := v.stage) (k := v.stage) (u := v.u) (l := v.stage - 1) (pad := 0) hCb (v.corrFrame i)
      hr₄ (hsub.trans hlu) (by omega)
    simp only [lineOffset, sub_self, mul_zero, pow_zero, one_mul] at hsum
    have h := hsum.mul (by positivity : (0 : ℝ) ≤ 4 * Lκ)
    rwa [mul_assoc 4 Lκ] at h
  have hone {r : ℕ} (hr : r + 1 ≤ v.rank HP.k) : Pays M 0 (unit) fun m =>
      Cb * allowance p.A m r (v.stage - 1) v.u := by
    have h := pays_child_zero (A := p.A) (a := v.stage) (M := M) hCb hr (le_refl v.u) hsub
    simpa only [sub_self, Real.rpow_zero, one_mul] using h
  cases b with
  | false =>
    have h := hpw.add (hone hr₂)
    refine Pays.mono (E := rewardErr p Cb Lκ v (false, i)) (δ := 4 * (Lκ * (HP.k *
      unit)) + unit) ?_ ?_
    · intro m hm
      have h' := h m hm
      simpa only [rewardErr, Bool.false_eq_true, ↓reduceIte] using h'
    · have h₁ : 0 ≤ HP.K * tableCap HP * (4 * (Lκ * HP.k)) + 2 * HP.K * subConst HP +
          tableCap HP * HP.K * HP.incomingCap := by positivity
      unfold rewardConst
      nlinarith [mul_nonneg h₁ hunit]
  | true =>
    have hp₂ := pays_child_zero (A := p.A) (a := v.stage) (M := M) hCb hr₃ (hsub.trans hlu) hsub
    have h := (hpw.mul (mul_nonneg (Nat.cast_nonneg HP.K) hcap)).add
      ((((hone hr₁).mul hs0).mul (by positivity : (0 : ℝ) ≤ 2 * HP.K)).add
        (hp₂.mul (by positivity : (0 : ℝ) ≤ tableCap HP * HP.K * HP.incomingCap)))
    refine Pays.mono (E := rewardErr p Cb Lκ v (true, i)) (δ := HP.K * tableCap HP *
      (4 * (Lκ * (HP.k * unit))) + (2 * HP.K * (subConst HP *
        unit) + tableCap HP * HP.K * HP.incomingCap * unit)) ?_ ?_
    · intro m hm
      have h' := h m hm
      simpa only [rewardErr, ↓reduceIte] using h'
    · have h₁ : 0 ≤ 4 * (Lκ * HP.k) + 1 := by positivity
      unfold rewardConst
      nlinarith [mul_nonneg h₁ hunit]

/-- The estimate of a reward of a later stage. -/
private theorem vecEst_reward (hk : v.kind = .reward) (hl : v.stage = l + 1) :
    vecEst p e₀ E M v = fun σ x => if Open p.A M (v.rank HP.k) v.stage v.u then
      vecEstimate v.frame (copyBase P HP) p.walk M (v.lineCount (HP := HP))
        (fun q m => v.line (E m).row (E m).vec (v.weights (E m).vec) q) σ x else 0 := by
  funext σ x
  obtain ⟨r, u, ss, s, κ⟩ := v
  subst hk hl
  rfl

open Classical in
/-- **The induction step for rewards.** -/
theorem reward_step {pad : ℕ} {ζ η : ℝ} (hyp : StepHyp pad ζ η p B e₀ Hz Cb M E) {Lκ : NNReal}
    (hκ : LipschitzWith Lκ fun t => HP.κ t ^ (4⁻¹ : ℝ))
    (hCb4 : (16 : ℝ) ≤ Cb ^ 4)
    (hA : 30 * (2 * (HP.m + 1) * rewardConst HP Lκ) ≤ (2 : ℝ) ^ p.A)
    (hready : v.Ready p B Hz M) (hk : v.kind = .reward)
    (hW : ∀ l ≤ v.stage, ∀ z, rewardVec B e₀ l z ∈ Set.Icc 0 1) :
    vertexNormPow 4 P (rate v.u) (v.frame.X (copyBase P HP))
      (fun σ x => v.truth B e₀ x - vecEst p e₀ E M v σ x) ≤
        (Cb * allowance p.A M (v.rank HP.k) v.stage v.u) ^ 4 := by
  have hCb0 := hyp.nonneg
  have hLκ : (0 : ℝ) ≤ Lκ := Lκ.coe_nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hal := allowance_pos p.A M (v.rank HP.k) v.stage v.u
  have htruth : v.truth B e₀ = rewardVec B e₀ v.stage := by rw [VecTask.truth, hk]
  rw [htruth]
  rcases hs : v.stage with _ | l
  · have hest : vecEst p e₀ E M v = fun _ x => e₀ x := by
      funext σ x
      simp only [vecEst, hk, hs, hyp.pos.ne', ↓reduceIte]
    rw [hest]
    simp only [rewardVec, sub_self, vertexNormPow, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero, expect_const_zero, mul_zero]
    rw [hs] at hal
    positivity
  · have hest := vecEst_reward (p := p) (e₀ := e₀) (E := E) (M := M) hk hs
    rw [hest, ← hs]
    have hW1 := hW v.stage le_rfl
    by_cases hopen : Open p.A M (v.rank HP.k) v.stage v.u
    swap
    · simp only [hopen, ↓reduceIte, sub_zero]
      exact vec_closed_le hCb0 hCb4 hready hopen hW1
    simp only [hopen, ↓reduceIte]
    have hfits : B.Fits Hz (l + 1) := hs ▸ hready.fits
    have hrc := rewardConst_nonneg (HP := HP) hLκ
    have h := vecEstimate_vertexNormPow_le (I := Bool × Fin (HP.m + 1)) v.frame (copyBase P HP)
      (M := M) hyp.walk (N := P)
      (δ := rewardConst HP Lκ * payUnit p.A Cb M (v.rank HP.k) v.stage v.u) hP
      (mul_nonneg hrc (payUnit_nonneg hCb0)) univ (rewardLine B e₀ v)
      (fun q m => v.line (E m).row (E m).vec (v.weights (E m).vec) q) (rewardErr p Cb Lκ v)
      (rewardVec B e₀ v.stage) hW1 (fun q _ σ x => by
        simp only [VecTask.line, hk, hyp.vec_zero, Pi.zero_apply]
        split_ifs <;> simp)
      (fun x => by
        rw [hs]
        exact rewardVec_eq_sum (Hz := Hz) hk hs hready.base_ne hfits
          (by have := hready.stage_le_u; omega) x)
      (fun q _ m hm => rewardLine_error hκ hCb0 hready hk hs (hW l (by omega)) hm.le
        (hyp.trusted m (hm.lt hyp.pos)) (hyp.shaped m) q)
      (fun q _ => pays_rewardLine hLκ hCb0 hk hs hready.stage_le_u q)
    have hcount : v.lineCount (HP := HP) = univ := by rw [VecTask.lineCount, hk]
    rw [hcount]
    refine h.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hrc (payUnit_nonneg hCb0)))) ?_ 4)
    have hcard : (#(univ : Finset (Bool × Fin (HP.m + 1))) : ℝ) = 2 * (HP.m + 1) := by
      simp
    rw [hcard, ← mul_assoc, ← mul_assoc, mul_assoc 30]
    exact mul_payUnit_le hCb0 hA

end Step

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
