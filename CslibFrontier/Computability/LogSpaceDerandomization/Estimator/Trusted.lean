/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Lines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Minkowski

/-!
# The invariant of the estimates

At every budget, the error of every task is at most a constant times its allowance. Tasks that the
budget does not open need no case distinction: their estimate is zero and their allowance is at
least one.

## Main definitions

* `RowTask.Ready`, `VecTask.Ready`: the tasks of the invariant at a budget.
* `Trusted`: the invariant at a budget.
* `StepHyp`: the hypotheses of the induction step.

## Main results

* `row_closed_le`, `vec_closed_le`: the errors of closed tasks.
* `ready_direct`, `ready_left`, `ready_right`, `ready_copy`, `ready_negative`: the children are
  ready.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {Hz : Horizon P} {p : EstimatorParams}

/-! ### Ready tasks -/

/-- The kinds of bins. -/
@[expose] def RowKind.isBin {S : Type} : RowKind S → Bool
  | .bin => true
  | .copyBin _ => true
  | _ => false

/-- The kinds of scores. -/
@[expose] def RowKind.isScore {S : Type} : RowKind S → Bool
  | .score _ => true
  | _ => false

/-- The row tasks of the invariant at the budget `M`. -/
structure RowTask.Ready (p : EstimatorParams) (B : HierarchyBase HP) (Hz : Horizon P)
    (τ : RowTask P HP) (M : ℕ) : Prop where
  geo : τ.Geo B Hz p.roof
  u_le : 8 * τ.frame.u + M ≤ 8 * p.roof
  t_le : 8 * τ.frame.t + M ≤ 8 * p.roof
  pad : τ.kind.isBin = true → τ.stage ≤ τ.frame.a + p.pad
  score : τ.kind.isScore = true → τ.frame.a = τ.stage

/-- The vector tasks of the invariant at the budget `M`. -/
structure VecTask.Ready (p : EstimatorParams) (B : HierarchyBase HP) (Hz : Horizon P)
    (v : VecTask P) (M : ℕ) : Prop where
  base_ne : copyBase P HP ≠ 0
  roof_le : p.roof ≤ Hz.maxExponent
  fits : B.Fits Hz v.stage
  stage_le_u : v.stage ≤ v.u
  u_le : 8 * v.u + M ≤ 8 * p.roof
  detector : ∀ i, v.kind = .detector i → i < HP.k ∧ v.u = v.stage

open Classical in
/-- **The invariant** at the budget `M`, with the error constant `Cb`. -/
structure Trusted (p : EstimatorParams) (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (Hz : Horizon P)
    (Cb : ℝ) (M : ℕ) (E : Estimates P HP) : Prop where
  row (τ : RowTask P HP) : τ.Ready p B Hz M → rootDistPow 4 P (rate τ.frame.u)
    (τ.frame.X (copyBase P HP)) (τ.frame.Y (copyBase P HP) τ.frame.a) (τ.truth B) (E.row τ) ≤
      (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4
  vec (v : VecTask P) : v.Ready p B Hz M → vertexNormPow 4 P (rate v.u)
    (v.frame.X (copyBase P HP)) (fun σ x => v.truth B e₀ x - E.vec v σ x) ≤
      (Cb * allowance p.A M (v.rank HP.k) v.stage v.u) ^ 4

/-- **The hypotheses of the induction step** at the budget `M`: the constants `pad`, `ζ`, `η` and
the length of the walks of the estimator are fixed, and the estimates at the smaller budgets satisfy
the invariant, have the shape and vanish at budget zero. -/
structure StepHyp (pad : ℕ) (ζ η : ℝ) (p : EstimatorParams) (B : HierarchyBase HP)
    (e₀ : ZMod P → ℝ) (Hz : Horizon P) (Cb : ℝ) (M : ℕ) (E : ℕ → Estimates P HP) : Prop where
  pad_eq : p.pad = pad
  ζ_eq : p.ζ = ζ
  η_eq : p.η = η
  walk : walkContraction 3 ^ (2 * p.walk) ≤ ((2 * 256 : ℝ)⁻¹) ^ 4
  one_le : 1 ≤ Cb
  pos : 0 < M
  trusted : ∀ m < M, Trusted p B e₀ Hz Cb m (E m)
  shaped (m : ℕ) : (E m).Shaped
  row_zero : (E 0).row = 0
  vec_zero : (E 0).vec = 0

theorem StepHyp.nonneg {pad : ℕ} {ζ η : ℝ} {e₀ : ZMod P → ℝ} {Cb : ℝ} {M : ℕ}
    {E : ℕ → Estimates P HP} (h : StepHyp pad ζ η p B e₀ Hz Cb M E) : 0 ≤ Cb :=
  zero_le_one.trans h.one_le

section Children

variable {τ : RowTask P HP} {M : ℕ} (h : τ.Ready p B Hz M)
include h

private theorem admits_add_le {k m : ℕ} (hk : k ≤ p.roof)
    (hm : Admits M (lineOffset τ.frame.a k) m) :
    8 * max τ.frame.a k + m ≤ 8 * p.roof := by
  have ht := h.t_le
  have hat := τ.frame.usage_le
  rcases hm with rfl | hm
  · have := h.geo.a_le
    omega
  · simp only [scaleCutoff, lineOffset] at hm
    omega

theorem ready_direct {k m : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage)
    (hm : Admits M (lineOffset τ.frame.a k) m) : (τ.direct k).Ready p B Hz m := by
  obtain ⟨hk₁, hk₂⟩ := mem_binRange hk
  have hg := h.geo
  have hu := h.u_le
  have := hm.le
  exact ⟨⟨hg.base_ne, hg.roof_le, hk₁, hg.u_le, hg.fits, hg.stage_le, trivial, hg.stage_le_u,
    fun h => by simp [RowTask.detectors, RowTask.direct] at h⟩, by
      change 8 * τ.frame.u + m ≤ _; omega, admits_add_le h hk₁ hm, fun _ => hk₂, fun h => by
      simp [RowKind.isScore, RowTask.direct] at h⟩

theorem ready_left {κ : RowKind (Fin (HP.m + 1))} (hκ : τ.leftKind = some κ) {m : ℕ}
    (hm : m ≤ M) : (τ.left κ).Ready p B Hz m := by
  have hg := h.geo
  have hu := h.u_le
  have hs := hg.stage_le_u
  refine ⟨⟨hg.base_ne, hg.roof_le, hg.stage_le, hg.u_le, hg.fits, hg.stage_le,
    left_valid hg hκ, hs, fun _ => rfl⟩, ?_, ?_, fun hb => ?_, fun _ => rfl⟩
  · change 8 * τ.frame.u + m ≤ _; omega
  · change 8 * τ.stage + m ≤ _; omega
  · change τ.stage ≤ τ.stage + p.pad; omega

theorem ready_right {k m : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage)
    (hm : Admits M (lineOffset τ.frame.a k) m) : (τ.right k).Ready p B Hz m := by
  obtain ⟨hk₁, hk₂⟩ := mem_binRange hk
  have hg := h.geo
  have hu := h.u_le
  have hs := hg.stage_le_u
  have := hm.le
  exact ⟨⟨hg.base_ne, hg.roof_le, hk₁, hg.stage_le, hg.fits, hg.stage_le, trivial, le_rfl,
    fun h => by simp [RowTask.detectors, RowTask.right] at h⟩, by
      change 8 * τ.stage + m ≤ _; omega, admits_add_le h hk₁ hm, fun _ => hk₂, fun h => by
      simp [RowKind.isScore, RowTask.right] at h⟩

theorem ready_copy {k m : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage)
    (hm : Admits M (lineOffset τ.frame.a k) m) (i j : Fin (HP.m + 1)) :
    (τ.copy k i j).Ready p B Hz m := by
  obtain ⟨hk₁, hk₂⟩ := mem_binRange hk
  have hg := h.geo
  have hu := h.u_le
  have hs := hg.stage_le_u
  have hs' := hg.stage_le
  have := hm.le
  refine ⟨⟨hg.base_ne, hg.roof_le, hk₁, hg.u_le, hg.fits.mono (Nat.sub_le _ _), ?_, trivial, ?_,
    fun h => by simp [RowTask.detectors, RowTask.copy] at h⟩, ?_, admits_add_le h hk₁ hm,
    fun _ => ?_, fun h => by simp [RowKind.isScore, RowTask.copy] at h⟩
  · change τ.stage - 1 ≤ _; omega
  · change τ.stage - 1 ≤ τ.frame.u; omega
  · change 8 * τ.frame.u + m ≤ _; omega
  · change τ.stage - 1 ≤ k + p.pad; omega

theorem ready_negative {m : ℕ} (hm : Admits M (lineOffset τ.frame.a τ.stage) m) :
    τ.negative.Ready p B Hz m := by
  have hg := h.geo
  have hu := h.u_le
  have := hm.le
  refine ⟨⟨hg.base_ne, hg.roof_le, hg.stage_le, hg.u_le, hg.fits, hg.stage_le, k_sub_valid,
    hg.stage_le_u, fun _ => rfl⟩, ?_, admits_add_le h hg.stage_le hm, fun hb => ?_, fun _ => rfl⟩
  · change 8 * τ.frame.u + m ≤ _; omega
  · change τ.stage ≤ τ.stage + p.pad; omega

theorem ready_preparation {m : ℕ} (hm : m ≤ M) : τ.preparation.Ready p B Hz m := by
  have hg := h.geo
  have hu := h.u_le
  have ht := h.t_le
  refine ⟨⟨hg.base_ne, hg.roof_le, hg.a_le, hg.u_le, hg.fits, hg.stage_le, hg.valid,
    hg.stage_le_u, hg.narrow⟩, ?_, ?_, h.pad, h.score⟩
  · change 8 * τ.frame.u + m ≤ _; omega
  · change 8 * τ.frame.t + m ≤ _; omega

end Children

/-- The detectors at an endpoint of a stage are ready. -/
theorem ready_detector {l u M m : ℕ} {role : Fin 3} {ss : List (ZMod P)}
    (hb : copyBase P HP ≠ 0) (hr : p.roof ≤ Hz.maxExponent) (hf : B.Fits Hz l) (hl : l ≤ u)
    (hu : 8 * u + M ≤ 8 * p.roof) (hm : m ≤ M) {i : ℕ} (hi : i < HP.k) :
    (⟨role, l, ss, l, .detector i⟩ : VecTask P).Ready p B Hz m where
  base_ne := hb
  roof_le := hr
  fits := hf
  stage_le_u := le_rfl
  u_le := by change 8 * l + m ≤ _; omega
  detector j hj := by
    obtain rfl : i = j := by simpa using hj
    exact ⟨hi, rfl⟩

/-! ### Trivial errors -/

open Classical in
private theorem vertexNormPow_one_le (F : RowFrame P 3) (D : ZMod P) (hu : F.u ≤ Hz.maxExponent) :
    vertexNormPow 4 P (rate F.u) (F.X D) (fun _ _ => 1) ≤ 16 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hu0 := rate_pos F.u
  have hdens (x : ZMod P) : (dens ({σ | F.X D σ x} : Finset (Environment P 3)) : ℝ) =
      gridMass P F.u := by
    have h := density (P := P) F.source (side P F.u) (side_le P _)
      (CopyPadding.identifier D F.ss x)
    unfold gridMass
    rw [← h]
    congr 2
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [vertexNormPow_one_eq_sum_dens, sum_congr rfl fun x _ => hdens x, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  have := gridMass_le Hz hu
  rw [mul_inv, show (P : ℝ)⁻¹ * (rate F.u)⁻¹ * (P * gridMass P F.u) =
    gridMass P F.u / rate F.u by field_simp]
  rwa [div_le_iff₀ hu0]

open Classical in
/-- The error of a zero table. -/
private theorem rootDistPow_zero_le {τ : RowTask P HP} (hu : τ.frame.u ≤ Hz.maxExponent)
    {T : Environment P 3 → ZMod P → ZMod P → ℝ} (hT : Shape τ T) :
    rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.a) T 0 ≤ HP.K * tableCap HP * 16 := by
  classical
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hNu : (0 : ℝ) ≤ P * rate τ.frame.u := mul_nonneg hP.le (rate_pos _).le
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have h := rowNormPow_le_of_card_le (s := 4) (N := P) (u := rate τ.frame.u)
    (X := τ.frame.X (copyBase P HP)) (Y := τ.frame.Y (copyBase P HP) τ.frame.a) (by decide) hNu
    (B := tableCap HP ^ (4⁻¹ : ℝ)) (Real.rpow_nonneg hcap _) (K := HP.K)
    (Z := fun σ x y => T σ x y ^ (4⁻¹ : ℝ)) (fun σ x y => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hT.mem σ x y).1 _)]
      exact Real.rpow_le_rpow (hT.mem σ x y).1 (hT.mem σ x y).2 (by norm_num)) fun σ x _ => by
      refine le_trans (card_le_card fun y hy => ?_) (hT.row σ x)
      obtain ⟨hy₁, hy₂⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hy₁, fun h0 => hy₂ (by rw [h0, Real.zero_rpow (by norm_num)])⟩
  have hpow : (tableCap HP ^ (4⁻¹ : ℝ)) ^ 4 = tableCap HP := by
    have := Real.rpow_inv_natCast_pow hcap (n := 4) (by decide)
    simpa using this
  rw [hpow] at h
  refine (le_of_eq ?_).trans (h.trans (mul_le_mul_of_nonneg_left
    (vertexNormPow_one_le τ.frame _ hu) (by positivity)))
  unfold rootDistPow
  congr 1
  funext σ x y
  simp

open Classical in
/-- The error of a vector in the unit interval. -/
private theorem vertexNormPow_unit_le (F : RowFrame P 3) (D : ZMod P) (hu : F.u ≤ Hz.maxExponent)
    {v : Environment P 3 → ZMod P → ℝ} (hv : ∀ σ x, |v σ x| ≤ 1) :
    vertexNormPow 4 P (rate F.u) (F.X D) v ≤ 16 := by
  classical
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hNu : (0 : ℝ) ≤ P * rate F.u := mul_nonneg hP.le (rate_pos _).le
  refine le_trans ?_ (vertexNormPow_one_le F D hu)
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
    (inv_nonneg.2 hNu)
  exact pow_le_pow_left₀ (abs_nonneg _) ((hv σ x).trans (by simp)) 4

open Classical in
/-- The error of a table of a closed task. -/
theorem row_closed_le {Cb : ℝ} (hCb : 0 ≤ Cb) (hCb4 : HP.K * tableCap HP * 16 ≤ Cb ^ 4)
    {τ : RowTask P HP} {M : ℕ} (h : τ.Ready p B Hz M)
    (hclosed : ¬Open p.A M τ.rank τ.frame.a τ.frame.u) :
    rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.a) (τ.truth B) 0 ≤
        (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4 :=
  (rootDistPow_zero_le (Hz := Hz) (h.geo.u_le.trans h.geo.roof_le) (shape_truth B τ)).trans
    (hCb4.trans (pow_le_pow_left₀ hCb (le_mul_of_one_le_right hCb (one_le_allowance hclosed)) 4))

open Classical in
/-- The error of a vector of a closed task. -/
theorem vec_closed_le {Cb : ℝ} (hCb : 0 ≤ Cb) (hCb4 : 16 ≤ Cb ^ 4) {v : VecTask P} {M : ℕ}
    (h : v.Ready p B Hz M) (hclosed : ¬Open p.A M (v.rank HP.k) v.stage v.u) {w : ZMod P → ℝ}
    (hw : ∀ x, w x ∈ Set.Icc 0 1) :
    vertexNormPow 4 P (rate v.u) (v.frame.X (copyBase P HP)) (fun _ x => w x) ≤
      (Cb * allowance p.A M (v.rank HP.k) v.stage v.u) ^ 4 := by
  refine (vertexNormPow_unit_le (Hz := Hz) v.frame (copyBase P HP) ?_ fun σ x => ?_).trans
    (hCb4.trans (pow_le_pow_left₀ hCb (le_mul_of_one_le_right hCb (one_le_allowance hclosed)) 4))
  · have := h.u_le
    exact le_trans (by change v.u ≤ _; omega) h.roof_le
  · rw [abs_of_nonneg (hw x).1]
    exact (hw x).2

/-! ### Ranks -/

section Ranks

variable (τ : RowTask P HP)

omit [Fact P.Prime] in
theorem rank_preparation (h : τ.prep = false) : τ.preparation.rank + 1 = τ.rank := by
  simp [RowTask.rank, RowTask.preparation, h]

omit [Fact P.Prime] in
theorem rank_direct (h : τ.kind ≠ .bin) (k : ℕ) : (τ.direct k).rank + 1 ≤ τ.rank := by
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> simp only [RowTask.rank, RowTask.direct, RowKind.depth, Bool.false_eq_true,
    ↓reduceIte] <;> first | exact (h rfl).elim | omega

omit [Fact P.Prime] in
theorem rank_right (h : τ.kind ≠ .bin) (k : ℕ) : (τ.right k).rank + 1 ≤ τ.rank :=
  rank_direct τ h k

omit [Fact P.Prime] in
theorem rank_left {κ : RowKind (Fin (HP.m + 1))} (hκ : τ.leftKind = some κ) :
    (τ.left κ).rank + 1 ≤ τ.rank := by
  have hk := HP.k_pos
  obtain ⟨F, l, κ', b⟩ := τ
  rcases κ' with _ | j | (_ | i) | (_ | i) | (_ | i) <;>
    simp only [RowTask.leftKind, RowKind.leftFactor, Option.some.injEq,
        reduceCtorEq] at hκ <;> subst hκ <;>
    simp only [RowTask.rank, RowTask.left, RowKind.depth, Bool.false_eq_true, ↓reduceIte] <;> omega

omit [Fact P.Prime] in
theorem rank_negative {j : Fin (HP.m + 1)} (hj : τ.kind = .copyBin j) :
    τ.negative.rank + 1 ≤ τ.rank := by
  have hk := HP.k_pos
  simp only [RowTask.rank, RowTask.negative, RowKind.depth, hj, Bool.false_eq_true, ↓reduceIte]
  omega

omit [Fact P.Prime] in
theorem rank_copy (hs : τ.stage ≠ 0) (k : ℕ) (i j : Fin (HP.m + 1)) :
    (τ.copy k i j).rank + 1 ≤ τ.rank := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have h : stageLag HP.k * τ.stage = stageLag HP.k * l + stageLag HP.k := by
    rw [hl, Nat.mul_succ]
  have h' : τ.stage - 1 = l := by omega
  simp only [RowTask.rank, RowTask.copy, RowKind.depth, h, h', Bool.false_eq_true, ↓reduceIte]
  unfold stageLag
  omega

omit [Fact P.Prime] in
theorem rank_weight (hs : τ.stage ≠ 0) {i : ℕ} (hi : i < HP.k) (F : RowFrame P 3) :
    (sourceDetector F (τ.stage - 1) i).rank HP.k + 1 ≤ τ.rank := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have h : stageLag HP.k * τ.stage = stageLag HP.k * l + stageLag HP.k := by
    rw [hl, Nat.mul_succ]
  have h' : τ.stage - 1 = l := by omega
  simp only [RowTask.rank, VecTask.rank, VecKind.rank, sourceDetector, h, h']
  unfold stageLag
  omega

omit [Fact P.Prime] in
theorem rank_multiplier {n : ℕ} (hn : τ.detectors = some n) {i : ℕ} (hi : i < n)
    (hv : τ.kind.Valid HP.k) (hb : τ.prep = false) :
    i < HP.k ∧ (terminalDetector τ.frame τ.stage i).rank HP.k + 1 ≤ τ.rank := by
  obtain ⟨F, l, κ, b⟩ := τ
  subst hb
  cases κ with
  | pilotCorr j =>
    obtain rfl : j + 1 = n := by simpa [RowTask.detectors] using hn
    have hj : j < HP.k := hv
    simp only [RowTask.rank, VecTask.rank, VecKind.rank, terminalDetector, RowKind.depth,
      Bool.false_eq_true, ↓reduceIte]
    omega
  | corr j =>
    obtain rfl : HP.k = n := by simpa [RowTask.detectors] using hn
    simp only [RowTask.rank, VecTask.rank, VecKind.rank, terminalDetector, RowKind.depth,
      Bool.false_eq_true, ↓reduceIte]
    omega
  | bin => simp [RowTask.detectors] at hn
  | copyBin j => simp [RowTask.detectors] at hn
  | score j => simp [RowTask.detectors] at hn

omit [Fact P.Prime] in
theorem one_le_rank : 1 ≤ τ.rank := by
  unfold RowTask.rank
  omega

end Ranks

/-! ### Errors of vectors of maxima -/

/-- The difference of the maxima of the true and the estimated detectors is at most the sum of the
differences. -/
private theorem abs_detMax_sub_maxVec_le (v : ℕ → Environment P 3 → ZMod P → ℝ) (l : ℕ)
    (σ : Environment P 3) (x : ZMod P) (n : ℕ) : |B.detMax P l n x - maxVec v n σ x| ≤
      ∑ i ∈ range n, |B.detVec P l i x - v i σ x| := by
  induction n with
  | zero => simp [detMax_zero, maxVec]
  | succ n ih =>
    have hmax : maxVec v (n + 1) σ x = max (maxVec v n σ x) (v n σ x) := by
      rw [maxVec, range_add_one, fold_insert notMem_range_self, max_comm]
      rfl
    rw [sum_range_succ, detMax_succ, hmax]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact ih.trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)

open Classical in
/-- The error of a vector that is Lipschitz in the maximum of the detectors. -/
theorem vertexNormPow_max_le {N u : ℝ} (hNu : 0 ≤ N * u) {X : Environment P 3 → ZMod P → Prop}
    {l n : ℕ} {v : ℕ → Environment P 3 → ZMod P → ℝ} {w : Environment P 3 → ZMod P → ℝ} {Lf : ℝ}
    (hLf : 0 ≤ Lf) (hw : ∀ σ x, |w σ x| ≤ Lf * |B.detMax P l n x - maxVec v n σ x|) {e : ℕ → ℝ}
    (he : ∀ i < n, 0 ≤ e i)
    (hv : ∀ i < n, vertexNormPow 4 N u X (fun σ x => B.detVec P l i x - v i σ x) ≤ e i ^ 4) :
    vertexNormPow 4 N u X w ≤ (Lf * ∑ i ∈ range n, e i) ^ 4 := by
  have hsum := vertexNormPow_sum_le_pow_sum (p := 4) (X := X) (by decide) hNu (range n)
    (fun i σ x => |B.detVec P l i x - v i σ x|) (fun _ => Lf) e (fun _ _ => hLf)
    (fun i hi => he i (mem_range.1 hi)) (fun i hi => by
      simpa only [vertexNormPow, abs_abs] using hv i (mem_range.1 hi))
  rw [← mul_sum] at hsum
  refine le_trans ?_ hsum
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
    (inv_nonneg.2 hNu)
  refine pow_le_pow_left₀ (abs_nonneg _) ((hw σ x).trans ?_) 4
  dsimp only
  rw [← mul_sum, abs_of_nonneg (mul_nonneg hLf (sum_nonneg fun _ _ => abs_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_detMax_sub_maxVec_le _ _ _ _ n) hLf

open Classical in
/-- A narrower mask of the same vertices, at another rate. -/
private theorem vertexNormPow_change {N : ℝ} (hN : 0 < N) {u l : ℕ}
    {X X' : Environment P 3 → ZMod P → Prop}
    (hX : ∀ σ x, X σ x → X' σ x) (v : Environment P 3 → ZMod P → ℝ) {e : ℝ}
    (he : vertexNormPow 4 N (rate l) X' v ≤ e ^ 4) :
    vertexNormPow 4 N (rate u) X v ≤ ((2 : ℝ) ^ ((u : ℝ) - l) * e) ^ 4 := by
  have hu := rate_pos u
  have hl := rate_pos l
  rw [mul_pow, ← rate_div_eq_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  unfold vertexNormPow
  rw [← mul_assoc]
  have hc : rate l / rate u * (N * rate l)⁻¹ = (N * rate u)⁻¹ := by field_simp
  rw [hc]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => ?_) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.2 ⟨mem_univ _,
    hX σ x (mem_filter.1 hx).2⟩) fun _ _ _ => by positivity

open Classical in
/-- The error of a detector of the stage `l`, on the mask of exponent `u`. -/
theorem detector_error {Cb : ℝ} {e₀ : ZMod P → ℝ} {E : Estimates P HP} {l u M m : ℕ}
    (hb : copyBase P HP ≠ 0) (hr : p.roof ≤ Hz.maxExponent) (hf : B.Fits Hz l) (hl : l ≤ u)
    (hu : 8 * u + M ≤ 8 * p.roof) (hm : m ≤ M) (hE : Trusted p B e₀ Hz Cb m E) (role : Fin 3)
    (ss : List (ZMod P)) {i : ℕ} (hi : i < HP.k) :
    vertexNormPow 4 P (rate u) (retainedMask role (side P u) (copyBase P HP) ss)
      (fun σ x => B.detVec P l i x - E.vec ⟨role, l, ss, l, .detector i⟩ σ x) ≤
      ((2 : ℝ) ^ ((u : ℝ) - l) * (Cb * allowance p.A m
        ((⟨role, l, ss, l, .detector i⟩ : VecTask P).rank HP.k) l l)) ^ 4 :=
  vertexNormPow_change (by exact_mod_cast (Fact.out : P.Prime).pos)
    (X' := retainedMask role (side P l) (copyBase P HP) ss)
    (fun _ _ hx => retainedMask_mono hl hx) _
    (hE.vec ⟨role, l, ss, l, .detector i⟩ (ready_detector hb hr hf hl hu hm hi))

omit [Fact P.Prime] in
/-- Any Lipschitz function of the copy weight is Lipschitz in the detector maximum. -/
theorem abs_detectorWeight_comp_sub_le {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ a b, |f (HP.κ a) - f (HP.κ b)| ≤ L * |a - b|)
    (U U' : ZMod P → ℝ) (i : Fin (HP.m + 1)) (x : ZMod P) :
    |f (detectorWeight HP.κ U i x) - f (detectorWeight HP.κ U' i x)| ≤ L * |U x - U' x| := by
  unfold detectorWeight
  split_ifs
  · have hL : 0 ≤ L := by
      have h := (abs_nonneg (f (HP.κ 1) - f (HP.κ 0))).trans (hf 1 0)
      simpa using h
    rw [sub_self, abs_zero]
    exact mul_nonneg hL (abs_nonneg _)
  · exact hf (U x) (U' x)

open Classical in
/-- Error of any function Lipschitz in the maximum of the stage-`l` source detectors. -/
theorem vertexNormPow_sourceDetector_max_le {Cb : ℝ} {e₀ : ZMod P → ℝ} {E : Estimates P HP}
    {l u m : ℕ} (hb : copyBase P HP ≠ 0) (hr : p.roof ≤ Hz.maxExponent)
    (hf : B.Fits Hz l) (hl : l ≤ u) (hu : 8 * l + m ≤ 8 * p.roof)
    (hE : Trusted p B e₀ Hz Cb m E) (F : RowFrame P 3) {w : Environment P 3 → ZMod P → ℝ}
    {Lf : ℝ}
    (hw : ∀ σ x, |w σ x| ≤ Lf * |B.detMax P l HP.k x -
      maxVec (fun i' => E.vec (sourceDetector F l i')) HP.k σ x|) :
    vertexNormPow 4 P (rate u) (retainedMask F.source (side P u) (copyBase P HP) F.ss) w ≤
      (Lf * ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((u : ℝ) - l) *
        (Cb * allowance p.A m ((sourceDetector F l i').rank HP.k) l l)) ^ 4 := by
  by_cases hLf : 0 ≤ Lf
  · have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
    have hCb4 (x : ℝ) : (Cb * x) ^ 4 = (|Cb| * x) ^ 4 := by
      rcases le_or_gt 0 Cb with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; ring
    have hsum : (Lf * ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((u : ℝ) - l) *
        (|Cb| * allowance p.A m ((sourceDetector F l i').rank HP.k) l l)) ^ 4 =
        (Lf * ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((u : ℝ) - l) *
          (Cb * allowance p.A m ((sourceDetector F l i').rank HP.k) l l)) ^ 4 := by
      rcases le_or_gt 0 Cb with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]
        simp only [neg_mul, mul_neg, sum_neg_distrib]
        ring
    refine (vertexNormPow_max_le (mul_nonneg hP.le (rate_pos u).le) hLf hw
      (fun i' _ => mul_nonneg (by positivity) (mul_nonneg (abs_nonneg Cb)
        (allowance_pos _ _ _ _ _).le))
      fun i' hi' => vertexNormPow_change hP
        (X' := retainedMask F.source (side P l) (copyBase P HP) F.ss)
        (fun _ _ hx => retainedMask_mono hl hx) _ <| by
          have hdet := hE.vec ⟨F.source, l, F.ss, l, .detector i'⟩
            (ready_detector hb hr hf le_rfl hu le_rfl hi')
          rwa [hCb4] at hdet).trans_eq hsum
  · have hw0 : w = 0 := funext₂ fun σ x => abs_eq_zero.1 <|
      le_antisymm ((hw σ x).trans
        (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hLf).le (abs_nonneg _))) (abs_nonneg _)
    rw [hw0]
    simp only [vertexNormPow, Pi.zero_apply, abs_zero, zero_pow (by decide : 4 ≠ 0),
      sum_const_zero, expect_const_zero, mul_zero]
    positivity

omit [Fact P.Prime] in
/-- Payment for the sum of stage-`l` source detector errors. -/
theorem pays_sourceDetector_sum {A M r a k u l pad : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (F : RowFrame P 3) (hr : ∀ i' < HP.k, (sourceDetector F l i').rank HP.k + 1 ≤ r)
    (hlu : l ≤ u) (hlk : l ≤ k + pad) :
    Pays M (lineOffset a k) (HP.k * (4 ^ pad * payUnit A Cb M r a u)) fun m =>
      ∑ i' ∈ range HP.k, (2 : ℝ) ^ ((u : ℝ) - l) *
        (Cb * allowance A m ((sourceDetector F l i').rank HP.k) l l) := by
  simpa only [card_range] using
    Pays.sum (range HP.k) fun i' hi' => pays_child hCb (hr i' (mem_range.1 hi')) hlu hlk

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
