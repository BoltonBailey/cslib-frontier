/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Trusted
import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyChannelTransport
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.GateError
import Mathlib.Tactic.Positivity

/-!
# The induction step for detectors

A detector is the conditional mean of the trials that its scores give.

## Main results

* `detVec_eq_vecMean`: a detector as a mean over the environments that retain the vertex.
* `detector_step`: the induction step.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P} {p : EstimatorParams} {Cb : ℝ} {M : ℕ}
  {E : ℕ → Estimates P HP}

open Classical in
/-- **A detector** is the mean of the trials of its scores over the environments that retain the
vertex. -/
theorem detVec_eq_vecMean (hD : copyBase P HP ≠ 0) (v : VecTask P) (hu : v.u = v.stage) {i : ℕ}
    (x : ZMod P) : B.detVec P v.stage i x = vecMean v.frame (copyBase P HP) (fun σ x =>
      kthLargest HP.J {z | v.scoreFrame.X (copyBase P HP) σ z}
        fun z => (v.score i).truth B σ z x) x := by
  let F : RowFrame P 3 := { v.scoreFrame with u := 0 }
  let f (A A' : FrameChannel P 4 1) : ℝ := detectorTrial HP.ϕ HP.ρ HP.J HP.K (rate v.stage)
    (B.pilotIn P v.stage i) {z | v.scoreFrame.smask (copyBase P HP) A z}
      {w | v.scoreFrame.mask (copyBase P HP) v.stage A' w} x
  have hfull (A : FrameChannel P 4 1) : F.smask (copyBase P HP) A 0 := by
    have h : side P 0 = P := by simp [side]
    change frameRetains P 4 (side P 0) A _
    rw [h]
    exact full_retains _ _
  have hset : ({σ | v.frame.X (copyBase P HP) σ x} : Finset (Environment P 3)) =
      ({σ | F.X (copyBase P HP) σ 0 ∧ F.Y (copyBase P HP) v.stage σ x} :
        Finset (Environment P 3)) := by
    refine filter_congr fun σ _ => ?_
    have h : v.frame.X (copyBase P HP) σ x ↔ F.Y (copyBase P HP) v.stage σ x := by
      change retainedMask v.role (side P v.u) _ v.ss σ x ↔ _
      rw [hu]
      exact Iff.rfl
    rw [h]
    exact (and_iff_right (hfull (σ F.source))).symm
  have hmean := expect_pair F (copyBase P HP) v.stage f 0 x
  have hcan := columnDetector_equiv (v.scoreFrame.smask (copyBase P HP))
    (v.scoreFrame.mask (copyBase P HP) v.stage) (Equiv.refl _)
    (FrameChannel.affineSubstEquiv (CopyPadding.identifier (copyBase P HP) v.ss 0)
      (pow_ne_zero v.ss.length hD)) (frameMask P v.stage) (frameMask P v.stage)
    (fun A z => Iff.rfl) (fun A z => frameRetains_identifier hD _ _ A z) HP.ϕ HP.ρ HP.J HP.K
    (rate v.stage) (B.pilotIn P v.stage i)
  have hdet : B.detVec P v.stage i x = columnDetector (v.scoreFrame.smask (copyBase P HP))
      (v.scoreFrame.mask (copyBase P HP) v.stage) HP.ϕ HP.ρ HP.J HP.K (rate v.stage)
        (B.pilotIn P v.stage i) x := by
    rw [hcan]
    rfl
  have huniv : ({A | F.smask (copyBase P HP) A 0} : Finset (FrameChannel P 4 1)) = univ :=
    filter_true_of_mem fun A _ => hfull A
  rw [huniv, expect_product' univ _ f] at hmean
  rw [hdet, vecMean, hset]
  refine Eq.trans ?_ hmean.symm
  rfl

/-- The scores of a detector are ready. -/
private theorem ready_score {v : VecTask P} (h : v.Ready p B Hz M) {i : ℕ}
    (hi : v.kind = .detector i) {m : ℕ} (hm : m ≤ M) : (v.score i).Ready p B Hz m := by
  obtain ⟨hik, huv⟩ := h.detector i hi
  have hu := h.u_le
  refine ⟨⟨h.base_ne, h.roof_le, ?_, ?_, h.fits, ?_, hik, le_rfl, fun _ => rfl⟩, ?_, ?_,
    fun hb => by simp [RowKind.isBin, VecTask.score] at hb, fun _ => rfl⟩
  · change v.stage ≤ _; omega
  · change v.stage ≤ _; omega
  · change v.stage ≤ _; omega
  · change 8 * v.stage + m ≤ _; omega
  · change 8 * v.stage + m ≤ _; omega

omit [Fact P.Prime] in
private theorem rank_score (v : VecTask P) {i : ℕ} (hi : v.kind = .detector i) :
    (v.score i : RowTask P HP).rank + 1 ≤ v.rank HP.k := by
  simp only [RowTask.rank, VecTask.rank, VecKind.rank, VecTask.score, RowKind.depth, hi,
    Bool.false_eq_true, ↓reduceIte]
  omega

variable (HP) in
/-- The Lipschitz constant of a fourth power on the tables. -/
@[expose] noncomputable def subConst : ℝ := 4 * tableCap HP ^ ((3 : ℝ) / 4)

theorem subConst_nonneg : 0 ≤ subConst HP := by
  have : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  unfold subConst
  positivity

open Classical in
/-- The error of a table, from its root distance. -/
theorem rowNormPow_sub_shape_le {τ : RowTask P HP} {T T' : Environment P 3 → ZMod P → ZMod P → ℝ}
    (hT : Shape τ T) (hT' : Shape τ T') {u e : ℝ} (hu : 0 ≤ u)
    {X Y : Environment P 3 → ZMod P → Prop}
    (he : rootDistPow 4 P u X Y T T' ≤ e ^ 4) :
    rowNormPow 4 P u X Y (fun σ x y => T σ x y - T' σ x y) ≤ (subConst HP * e) ^ 4 := by
  have h := rowNormPow_sub_le_rootDistPow (s := 4) (N := P) (u := u) (X := X) (Y := Y)
    (C := tableCap HP) (by decide) (mul_nonneg (Nat.cast_nonneg _) hu)
    (fun σ x y _ _ => hT.mem σ x y) (fun σ x y _ _ => hT'.mem σ x y)
  have hc4 : ((4 : ℕ) : ℝ) * tableCap HP ^ ((((4 : ℕ) : ℝ) - 1) / ((4 : ℕ) : ℝ)) =
      subConst HP := by unfold subConst; norm_num
  rw [hc4] at h
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left he (pow_nonneg subConst_nonneg 4))

open Classical in
/-- The trials of the scores of a detector. -/
private noncomputable def trials (v : VecTask P)
    (T : Environment P 3 → ZMod P → ZMod P → ℝ) (σ : Environment P 3) (x : ZMod P) : ℝ :=
  kthLargest HP.J {z | v.scoreFrame.X (copyBase P HP) σ z} fun z => T σ z x

open Classical in
/-- The error of the trials, from that of the scores. -/
private theorem trials_error {v : VecTask P} (huv : v.u = v.stage) {i : ℕ}
    {T T' : Environment P 3 → ZMod P → ZMod P → ℝ} (hT : Shape (v.score i : RowTask P HP) T)
    (hT' : Shape (v.score i : RowTask P HP) T') {e : ℝ}
    (he : rootDistPow 4 P (rate v.stage) (v.scoreFrame.X (copyBase P HP))
      (v.scoreFrame.Y (copyBase P HP) v.stage) T T' ≤ e ^ 4) :
    vertexNormPow 4 P (rate v.u) (v.frame.X (copyBase P HP))
      (fun σ x => trials (HP := HP) v T σ x - trials (HP := HP) v T' σ x) ≤
        (subConst HP * e) ^ 4 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hsub := rowNormPow_sub_shape_le hT hT' (rate_pos v.stage).le he
  have hgate := vertexNormPow_gate_le (s := 4) (N := P) (u := rate v.stage) (f := rate v.stage)
    (X := v.scoreFrame.X (copyBase P HP)) (Y := v.scoreFrame.Y (copyBase P HP) v.stage)
    (by decide) hP (rate_pos _) (rate_pos _) HP.J_pos (L := 1) zero_le_one (τ := id)
    (fun a b => by simp) T T'
  rw [div_self (rate_pos v.stage).ne', one_mul, one_pow, one_mul] at hgate
  have hX : v.frame.X (copyBase P HP) = v.scoreFrame.Y (copyBase P HP) v.stage := by
    change retainedMask v.role (side P v.u) _ v.ss = retainedMask v.role (side P v.stage) _ v.ss
    rw [huv]
  rw [huv, hX]
  exact hgate.trans hsub

open Classical in
theorem detVec_mem (l i : ℕ) (x : ZMod P) : B.detVec P l i x ∈ Set.Icc 0 1 := by
  unfold HierarchyBase.detVec HierarchyBase.detect
  exact ⟨columnDetector_nonneg, columnDetector_le_one HP.ϕ_nonneg HP.ϕ_le_one HP.ρ_le_one⟩

/-- The estimate of a detector. -/
private theorem vecEst_detector {v : VecTask P} {i : ℕ} (hi : v.kind = .detector i) :
    vecEst p e₀ E M v = fun σ x => if Open p.A M (v.rank HP.k) v.stage v.u then
      vecEstimate v.frame (copyBase P HP) p.walk M (v.lineCount (HP := HP))
        (fun q m => v.line (E m).row (E m).vec (v.weights (E m).vec) q) σ x else 0 := by
  funext σ x
  obtain ⟨r, u, ss, l, κ⟩ := v
  subst hi
  rfl

open Classical in
/-- **The induction step for detectors.** -/
theorem detector_step {pad : ℕ} {ζ η : ℝ} (hyp : StepHyp pad ζ η p B e₀ Hz Cb M E)
    (hCb4 : (16 : ℝ) ≤ Cb ^ 4) (hA : 30 * subConst HP ≤ (2 : ℝ) ^ p.A)
    {v : VecTask P} (hready : v.Ready p B Hz M) {i : ℕ} (hi : v.kind = .detector i) :
    vertexNormPow 4 P (rate v.u) (v.frame.X (copyBase P HP))
      (fun σ x => v.truth B e₀ x - vecEst p e₀ E M v σ x) ≤
        (Cb * allowance p.A M (v.rank HP.k) v.stage v.u) ^ 4 := by
  have hCb0 := hyp.nonneg
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  obtain ⟨hik, huv⟩ := hready.detector i hi
  have htruth : v.truth B e₀ = B.detVec P v.stage i := by rw [VecTask.truth, hi]
  have hunit := detVec_mem (P := P) (B := B) v.stage i
  have hest := vecEst_detector (p := p) (e₀ := e₀) (E := E) (M := M) hi
  rw [htruth, hest]
  by_cases hopen : Open p.A M (v.rank HP.k) v.stage v.u
  swap
  · simp only [hopen, ↓reduceIte, sub_zero]
    exact vec_closed_le hCb0 hCb4 hready hopen hunit
  simp only [hopen, ↓reduceIte]
  have hcount : v.lineCount (HP := HP) = {(false, 0)} := by rw [VecTask.lineCount, hi]
  have hT : Shape (v.score i) ((v.score i : RowTask P HP).truth B) := shape_truth B _
  have hline (m : ℕ) : v.line (E m).row (E m).vec (v.weights (E m).vec)
      (false, (0 : Fin (HP.m + 1))) = trials (HP := HP) v ((E m).row (v.score i)) := by
    funext σ x
    simp only [VecTask.line, hi]
    rfl
  let er (m : ℕ) : ℝ := subConst HP * ((2 : ℝ) ^ ((v.u : ℝ) - v.stage) *
    (Cb * allowance p.A m (v.score i : RowTask P HP).rank v.stage v.stage))
  have hpay : Pays M 0 (subConst HP * payUnit p.A Cb M (v.rank HP.k) v.stage v.u) er :=
    (pays_child_zero hCb0 (rank_score v hi) huv.ge le_rfl).mul subConst_nonneg
  have herr (m : ℕ) (hm : m < M) : 0 ≤ er m ∧ vertexNormPow 4 P (rate v.frame.u)
      (v.frame.X (copyBase P HP)) (fun σ x => trials (HP := HP) v ((v.score i).truth B) σ x -
        trials (HP := HP) v ((E m).row (v.score i)) σ x) ≤ er m ^ 4 := by
    have hal := allowance_pos p.A m (v.score i : RowTask P HP).rank v.stage v.stage
    have hs0 := subConst_nonneg (HP := HP)
    refine ⟨by positivity, ?_⟩
    have hexp : (2 : ℝ) ^ ((v.u : ℝ) - v.stage) = 1 := by rw [huv, sub_self, Real.rpow_zero]
    have her : er m = subConst HP *
        (Cb * allowance p.A m (v.score i : RowTask P HP).rank v.stage v.stage) := by
      dsimp only [er]
      rw [hexp, one_mul]
    rw [her]
    exact trials_error huv hT ((hyp.shaped m).row (v.score i))
      ((hyp.trusted m hm).row (v.score i) (ready_score hready hi hm.le))
  have h := vecEstimate_vertexNormPow_le (I := Bool × Fin (HP.m + 1)) v.frame (copyBase P HP)
    (M := M) hyp.walk (N := P) (δ := subConst HP * payUnit p.A Cb M (v.rank HP.k) v.stage v.u) hP
    (mul_nonneg subConst_nonneg (payUnit_nonneg hCb0)) {(false, 0)}
    (fun _ => trials (HP := HP) v ((v.score i).truth B))
    (fun q m => v.line (E m).row (E m).vec (v.weights (E m).vec) q) (fun _ => er)
    (B.detVec P v.stage i) hunit (fun q hq σ x => by
      rw [mem_singleton] at hq
      subst hq
      rw [hline, hyp.row_zero]
      exact le_antisymm (kthLargest_le le_rfl fun z _ => le_rfl) kthLargest_nonneg)
    (fun x => by
      rw [sum_singleton]
      exact detVec_eq_vecMean hready.base_ne v huv x)
    (fun q hq m hm => by
      rw [mem_singleton] at hq
      subst hq
      rw [hline]
      exact herr m (hm.lt hyp.pos))
    (fun q _ => hpay)
  rw [hcount]
  refine h.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg subConst_nonneg (payUnit_nonneg hCb0)))) ?_ 4)
  rw [card_singleton, Nat.cast_one, one_mul]
  rw [← mul_assoc]
  exact mul_payUnit_le hCb0 hA

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
