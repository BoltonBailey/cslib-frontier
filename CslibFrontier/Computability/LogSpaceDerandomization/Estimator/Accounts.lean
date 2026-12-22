/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MatrixFacts
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Extend
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The accounts of the lines

The true contributions of the lines of a raw row add up to the matrix of the task.

## Main results

* `account_neg`, `account_tail`: the accounts of the negative term and of the tail.
* `sum_account`: the lines of a task add up.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime]

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {B : HierarchyBase HP} {Hz : Horizon P}
  {n d : ℕ}

/-- The geometry of a row task: its stage fits into the field, its source mask is not wider than its
stage, and a narrow task is at the rate of its stage. -/
structure RowTask.Geo (B : HierarchyBase HP) (Hz : Horizon P) (n : ℕ) (τ : RowTask P HP) :
    Prop where
  base_ne : copyBase P HP ≠ 0
  roof_le : n ≤ Hz.maxExponent
  a_le : τ.frame.a ≤ n
  u_le : τ.frame.u ≤ n
  fits : B.Fits Hz τ.stage
  stage_le : τ.stage ≤ n
  valid : τ.kind.Valid HP.k
  stage_le_u : τ.stage ≤ τ.frame.u
  narrow : τ.detectors.isSome = true → τ.frame.a = τ.stage

theorem k_sub_valid : HP.k - 1 < HP.k := Nat.sub_lt HP.k_pos one_pos

private theorem stage_le_rate {l : ℕ} (h : B.Fits Hz l) (x y : ZMod P) :
    B.stage P l x y ≤ entryCap HP * rate l :=
  ((HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)).2.2 x y).trans
    (le_mul_of_one_le_left (rate_pos l).le (one_le_entryCap HP))

theorem stage_le_cap {l : ℕ} (h : B.Fits Hz l) (x y : ZMod P) :
    B.stage P l x y ≤ entryCap HP :=
  ((HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)).2.2 x y).trans ((rate_antitone (Nat.zero_le l)).trans (by
    have h1 : rate 0 = 1 := by simp [rate]
    rw [h1]
    exact one_le_entryCap HP))

/-- The part of an entry in a bin. -/
@[expose] noncomputable def binPart (k : ℕ) (route : ℝ → ℝ) (w : ℝ) : ℝ :=
  rate k * binFn HP k route (w / rate k)

private theorem binPart_nonneg (k : ℕ) {route : ℝ → ℝ} (hr : ∀ w, route w ∈ Set.Icc 0 1) (w : ℝ) :
    0 ≤ binPart (HP := HP) k route w :=
  mul_nonneg (rate_pos k).le (binFn_mem HP k hr _).1

/-- The bins of an entry are at most the entry. -/
theorem binPart_le (k : ℕ) {route : ℝ → ℝ} (hr : ∀ w, route w ∈ Set.Icc 0 1) {w : ℝ}
    (h0 : 0 ≤ w) (hw : w ≤ entryCap HP) : binPart (HP := HP) k route w ≤ w := by
  have hs := sum_binFn HP h0 hw k route
  have htail := (binTail_mem h0 k hr).1.1
  have hle := single_le_sum (f := fun k => binPart (HP := HP) k route w)
    (fun j _ => binPart_nonneg j hr w) (self_mem_range_succ k)
  have hw1 : w * route w ≤ w := mul_le_of_le_one_right h0 (hr w).2
  simp only [binPart] at hle ⊢
  linarith

theorem one_mem (w : ℝ) : (fun _ => 1 : ℝ → ℝ) w ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

omit [Fact P.Prime] in
/-- The left factors are narrow. -/
theorem left_detectors {τ : RowTask P HP} {κ : RowKind (Fin (HP.m + 1))}
    (hκ : τ.leftKind = some κ) :
    ∃ m, (τ.left κ).detectors = some m := by
  obtain ⟨F, l, κ', b⟩ := τ
  rcases κ' with _ | j | (_ | i) | (_ | i) | (_ | i) <;>
    simp only [RowTask.leftKind, RowKind.leftFactor, Option.some.injEq,
        reduceCtorEq] at hκ <;> subst hκ <;>
    exact ⟨_, rfl⟩

/-- The preparations are full where a bin is not zero. -/
private theorem prep_of_bin {k : ℕ} {route : ℝ → ℝ} {d : ℝ} (hd : binFn HP k route d ≠ 0) :
    polynomialPrepCutoff4 HP.θ d = 1 := by
  refine polynomialPrepCutoff4_eq_one HP.θ_pos ?_
  have hd' : 1 / 2 < d := not_le.1 fun hle => hd (binFn_zero HP k _ hle)
  have := HP.θ_lt_θ₂
  have := HP.θ₂_lt
  norm_num at this
  linarith

private theorem denseLaw (k : ℕ) (route : ℝ → ℝ) {G : Matrix (ZMod P) (ZMod P) ℝ}
    (h0 : ∀ x y, 0 ≤ G x y) (h1 : ∀ x, ∑ y, G x y ≤ HP.k) :
    DenseLaw HP.K (binFn HP k route) (polynomialPrepCutoff4 HP.θ) HP.ρ G HP.k :=
  ⟨fun _ hd => prep_of_bin hd, HP.ρ_nonneg, HP.ρ_le_one, ⟨HP.η, HP.η_pos, HP.ρ_one, dense_gate⟩,
    h0, h1⟩

section Account

variable {τ : RowTask P HP} (hg : τ.Geo B Hz n) (E : ℕ → Estimates P HP)
include hg

open Classical in
/-- The account of a bin. -/
private theorem account_direct {k : ℕ} (hk : k ≤ n) (x y : ZMod P) :
    (lineOf B n E τ (.direct k)).account τ.frame (copyBase P HP) x y =
      binPart (HP := HP) k (fun _ => 1) (B.stage P τ.stage x y) / rate τ.frame.a := by
  obtain ⟨h0, h1, _⟩ := matrix_bounds (τ := τ.direct k) hg.fits trivial
  have h := lineScale_mul_mean_mainTruth (τ.childFrame k) hg.base_ne Hz (hk.trans hg.roof_le)
    (a := τ.frame.a) rfl (denseLaw k (fun _ => 1) h0 h1) x y
  rw [RowLine.account]
  simp only [lineOf, one_mul]
  refine Eq.trans h ?_
  rw [binPart, div_mul_eq_mul_div]
  rfl

theorem left_valid {κ : RowKind (Fin (HP.m + 1))} (hκ : τ.leftKind = some κ) :
    κ.Valid HP.k := by
  have hv := hg.valid
  obtain ⟨F, l, κ', b⟩ := τ
  cases κ' with
  | bin => simp [RowTask.leftKind, RowKind.leftFactor] at hκ
  | copyBin j => obtain rfl : RowKind.corr (HP.k - 1) = κ := Option.some.inj hκ
                 exact k_sub_valid
  | pilotCorr i =>
    cases i with
    | zero => simp [RowTask.leftKind, RowKind.leftFactor] at hκ
    | succ i => obtain rfl : RowKind.pilotCorr i = κ := Option.some.inj hκ
                exact Nat.lt_of_succ_lt hv
  | corr i =>
    cases i with
    | zero => simp [RowTask.leftKind, RowKind.leftFactor] at hκ
    | succ i => obtain rfl : RowKind.corr i = κ := Option.some.inj hκ
                exact Nat.lt_of_succ_lt hv
  | score i =>
    cases i with
    | zero => simp [RowTask.leftKind, RowKind.leftFactor] at hκ
    | succ i => obtain rfl : RowKind.pilotCorr i = κ := Option.some.inj hκ
                exact Nat.lt_of_succ_lt hv

open Classical in
/-- The account of a product. -/
private theorem account_product {k : ℕ} (hk : k ≤ n) {κ : RowKind (Fin (HP.m + 1))}
    (hκ : τ.leftKind = some κ) (x y : ZMod P) :
    (lineOf B n E τ (.product k)).account τ.frame (copyBase P HP) x y =
      (∑ z, κ.leftMatrix B τ.stage x z *
        binPart (HP := HP) k (fun _ => 1) (B.stage P τ.stage z y)) /
        rate τ.frame.a := by
  obtain ⟨m, hm⟩ := left_detectors hκ
  have hlaw := narrowLaw (τ := τ.left κ) (B := B) (Hz := Hz) hg.fits (left_valid hg hκ) hm rfl
  obtain ⟨h0, h1, h2⟩ := matrix_bounds (τ := τ.right k) hg.fits trivial
  have htruth : (τ.left κ).truth B = narrowTruth τ.leftFrame (copyBase P HP) HP.K HP.incomingCap
      (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.toHierarchyParams.atomCutoff
      (polynomialPrepCutoff4 HP.θ) HP.ρ (fun y => HP.γ (B.detMax P τ.stage m y))
      ((τ.left κ).matrix B) := by
    cases κ <;>
      simp only [RowTask.detectors, RowTask.left, reduceCtorEq, Option.some.injEq] at hm <;>
      subst hm <;> rfl
  have h := lineScale_mul_mean_product τ.leftFrame (τ.rightFrame k) hg.base_ne (Hz := Hz) rfl
    τ.frame.ne (hg.stage_le.trans hg.roof_le) hg.stage_le_u rfl (hk.trans hg.roof_le)
    (a := τ.frame.a) rfl hlaw (denseLaw k (fun _ => 1) h0 h1) x y
  rw [RowLine.account]
  simp only [lineOf, hκ, one_mul, htruth]
  refine Eq.trans h ?_
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  have hv : rate τ.stage *
      HP.toHierarchyParams.atomCutoff ((τ.left κ).matrix B x z / rate τ.stage) *
      HP.γ (B.detMax P τ.stage m z) = κ.leftMatrix B τ.stage x z :=
    narrow_value (τ := τ.left κ) (Hz := Hz) hg.fits (left_valid hg hκ) hm x z
  refine (congrArg (· * (rate k / rate τ.frame.a *
    binFn HP k (fun _ => 1) (B.stage P τ.stage z y / rate k))) hv).trans ?_
  rw [binPart]
  ring

open Classical in
/-- The account of the negative term. -/
theorem account_neg (x y : ZMod P) :
    (lineOf B n E τ .neg).account τ.frame (copyBase P HP) x y =
      -(B.corrE P τ.stage HP.k x y / rate τ.frame.a) := by
  have hm : τ.negative.detectors = some HP.k := rfl
  have hlaw := narrowLaw (τ := τ.negative) (B := B) (Hz := Hz) hg.fits k_sub_valid hm rfl
  have hmean := mean_narrowTruth τ.negative.frame hg.base_ne (Hz := Hz)
    (hg.stage_le.trans hg.roof_le) hg.stage_le_u hlaw x y
  have htruth : τ.negative.truth B =
      narrowTruth τ.negative.frame (copyBase P HP) HP.K HP.incomingCap
      (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.toHierarchyParams.atomCutoff
      (polynomialPrepCutoff4 HP.θ) HP.ρ (fun y => HP.γ (B.detMax P τ.stage HP.k y))
      (τ.negative.matrix B) := rfl
  have hchange := mean_mask_change τ.negative.frame (copyBase P HP) (a := τ.frame.a)
    (k := τ.stage) (t := τ.negative.frame.t) rfl (τ.negative.truth B) (fun σ x y hy => by
      rw [htruth, narrowTruth, ite_eq_right hy]) x y
  have hval : rate τ.stage * HP.toHierarchyParams.atomCutoff (τ.negative.matrix B x y /
      rate τ.stage) * HP.γ (B.detMax P τ.stage HP.k y) = B.corrE P τ.stage HP.k x y :=
    narrow_value_corr_last (τ := τ.negative) (B := B) (Hz := Hz) hg.fits rfl x y
  rw [RowLine.account]
  simp only [lineOf, neg_mul, one_mul, neg_inj]
  refine Eq.trans hchange ?_
  rw [← hval]
  refine Eq.trans (congrArg _ hmean) ?_
  rw [div_mul_eq_mul_div, mul_assoc]
  rfl

omit hg in
open Classical in
/-- The account of an exact line. -/
private theorem account_exact (k : ℕ) (x y : ZMod P) :
    (lineOf B n E τ (.exact k)).account τ.frame (copyBase P HP) x y =
      binPart (HP := HP) k (fun _ => 1) (B.stage P τ.stage x y) / rate τ.frame.a := by
  rw [RowLine.account]
  simp only [lineOf, one_mul]
  refine (lineScale_mul_mean_mask τ.frame (copyBase P HP) (a := τ.frame.a) (k := k) rfl
    (fun x y => binFn HP k (fun _ => 1) (B.stage P τ.stage x y / rate k)) x y).trans ?_
  rw [binPart, div_mul_eq_mul_div]

open Classical in
/-- The account of a copy. -/
private theorem account_copy {k : ℕ} (hk : k ≤ n) {l : ℕ} (hl : τ.stage = l + 1)
    (i j : Fin (HP.m + 1)) (x y : ZMod P) :
    (lineOf B n E τ (.copy k i j)).account τ.frame (copyBase P HP) x y =
      (if HierarchyBase.symbol HP x = i ∧ HierarchyBase.symbol HP y = j then
        detectorWeight HP.κ (B.detMax P l HP.k) i (HierarchyBase.parent HP x) *
          binPart (HP := HP) k (copyRoute HP l j)
            (B.resid P l (HierarchyBase.parent HP x) (HierarchyBase.parent HP y)) else 0) /
        rate τ.frame.a := by
  have hl' : τ.stage - 1 = l := by omega
  have hfits : B.Fits Hz l := hg.fits.mono (by omega)
  obtain ⟨h0, h1, h2⟩ := matrix_bounds (τ := (⟨τ.copyFrame k i j, l, .copyBin j, false⟩ :
    RowTask P HP)) hfits trivial
  have h := lineScale_mul_mean_mainTruth (τ.copyFrame k i j) hg.base_ne Hz (hk.trans hg.roof_le)
    (a := τ.frame.a) rfl (denseLaw k (copyRoute HP l j) h0 h1) (HierarchyBase.parent HP x)
    (HierarchyBase.parent HP y)
  have hcopy := conditionalTableMean_copyTable (HP := HP) (i := i) (j := j)
    (s := τ.frame.source) (t := τ.frame.terminal) (ks := τ.frame.u) (kt := τ.frame.a) τ.frame.ss
    τ.frame.st (detectorWeight HP.κ (B.detMax P l HP.k) i) ((τ.copy k i j).truth B) x y
  rw [RowLine.account]
  simp only [lineOf, one_mul, hl']
  refine (congrArg (lineScale P τ.frame.a k * ·) hcopy).trans ?_
  split_ifs with hsym
  · rw [mul_left_comm, mul_div_assoc]
    congr 1
    have htruth : (τ.copy k i j).truth B = mainTruth (τ.copyFrame k i j) (copyBase P HP) HP.K
        (binFn HP k (copyRoute HP l j)) (polynomialPrepCutoff4 HP.θ) HP.ρ (B.resid P l) := by
      subst hl'
      rfl
    rw [htruth]
    refine Eq.trans h ?_
    rw [binPart, div_mul_eq_mul_div]
    rfl
  · rw [mul_zero, zero_div]

/-! ### The sum -/

open Classical in
omit hg in
private theorem resid_zero {l : ℕ} (h : B.Fits Hz l) {x y : ZMod P}
    (hxy : B.size l ≤ x.val ∨ B.size l ≤ y.val) : B.resid P l x y = 0 := by
  rw [HierarchyBase.resid, HierarchyBase.stage_eq h.size_le,
    HP.residual_extendBlock _ _ _ _ (rank_pos HP)]
  refine extendBlock_eq_zero _ (hxy.imp ?_ ?_)
  · exact fun hx he => hx.not_gt ((B.exists_embed_iff h.size_le x).1 he)
  · exact fun hy he => hy.not_gt ((B.exists_embed_iff h.size_le y).1 he)

/-- The bins and the tail of an entry of the stage. -/
private theorem sum_stage (x y : ZMod P) : ∑ k ∈ range (n + 1),
    binPart (HP := HP) k (fun _ => 1) (B.stage P τ.stage x y) +
      binTail n (fun _ => 1) (B.stage P τ.stage x y) = B.stage P τ.stage x y := by
  have h := sum_binFn HP ((HierarchyBase.stage_bounds hg.fits.size_le
    (Nat.le_succ_of_le hg.fits.le_exponent)).1 x y)
    (stage_le_cap hg.fits x y) n fun _ => 1
  rw [mul_one] at h
  exact h

omit hg in
/-- The matrix of a task by its left factor. -/
private theorem matrix_eq (hb : τ.kind ≠ .bin) (x y : ZMod P) :
    τ.matrix B x y = B.stage P τ.stage x y +
    (match τ.leftKind with
      | some κ => ∑ z, κ.leftMatrix B τ.stage x z * B.stage P τ.stage z y
      | none => 0) -
    (match τ.kind with
      | .copyBin _ => B.corrE P τ.stage HP.k x y
      | _ => 0) := by
  obtain ⟨F, l, κ, b⟩ := τ
  rcases κ with _ | j | (_ | i) | (_ | i) | (_ | i)
  · exact (hb rfl).elim
  · simp only [RowTask.matrix, RowTask.leftKind, RowKind.leftFactor, RowKind.leftMatrix,
      Nat.sub_add_cancel HP.k_pos,
      resid_eq]
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
    ring
  · simp only [RowTask.matrix, RowTask.leftKind, RowKind.leftFactor, HierarchyBase.pilotIn,
      Cslib.LogSpaceDerandomization.pilotInput]
    rw [← HierarchyBase.pilotE, pilotE_zero]
    simp
  · simp only [RowTask.matrix, RowTask.leftKind, RowKind.leftFactor, HierarchyBase.pilotIn,
      Cslib.LogSpaceDerandomization.pilotInput,
      RowKind.leftMatrix]
    rw [← HierarchyBase.pilotE, Matrix.add_apply, Matrix.mul_apply, sub_zero]
  · simp only [RowTask.matrix, RowTask.leftKind, RowKind.leftFactor, HierarchyBase.corrIn,
      HierarchyParams.correctionInput]
    rw [← HierarchyBase.corrE, corrE_zero]
    simp
  · simp only [RowTask.matrix, RowTask.leftKind, RowKind.leftFactor, HierarchyBase.corrIn,
      HierarchyParams.correctionInput, RowKind.leftMatrix]
    rw [← HierarchyBase.corrE, Matrix.add_apply, Matrix.mul_apply, sub_zero]
  · simp only [RowTask.matrix, RowTask.leftKind, RowKind.leftFactor, HierarchyBase.pilotIn,
      Cslib.LogSpaceDerandomization.pilotInput]
    rw [← HierarchyBase.pilotE, pilotE_zero]
    simp
  · simp only [RowTask.matrix, RowTask.leftKind, RowKind.leftFactor, HierarchyBase.pilotIn,
      Cslib.LogSpaceDerandomization.pilotInput,
      RowKind.leftMatrix]
    rw [← HierarchyBase.pilotE, Matrix.add_apply, Matrix.mul_apply, sub_zero]

omit hg in
/-- The bins of an entry below the range of its stage are empty. -/
private theorem binPart_eq_zero (hd : 2 * entryCap HP ≤ 16 ^ d) {l k : ℕ} (hk : k + d ≤ l)
    {route : ℝ → ℝ} {w : ℝ} (hw : w ≤ entryCap HP * rate l) :
    binPart (HP := HP) k route w = 0 := by
  rw [binPart, binFn_zero HP k route ?_, mul_zero]
  rw [div_le_iff₀ (rate_pos k)]
  have hrate : rate l ≤ rate k / 16 ^ d := by
    have h : rate (k + d) = rate k / 16 ^ d := by
      rw [rate_eq_source_grid, rate_eq_source_grid, pow_add, div_eq_mul_inv, inv_pow 16 d]
    rw [← h]
    exact rate_antitone hk
  have hk0 := rate_pos k
  have hcap := one_le_entryCap HP
  calc w ≤ entryCap HP * rate l := hw
    _ ≤ entryCap HP * (rate k / 16 ^ d) := mul_le_mul_of_nonneg_left hrate (by linarith)
    _ ≤ 1 / 2 * rate k := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith

omit hg in
/-- The bins in the range of a stage are all bins of an entry of the stage. -/
private theorem sum_binRange (hd : 2 * entryCap HP ≤ 16 ^ d) {l l' : ℕ} (hl : l ≤ l')
    (hl' : l' ≤ l + 1) (route : ℝ → ℝ) {w : ℝ} (hw : w ≤ entryCap HP * rate l) :
    ∑ k ∈ binRange n d l', binPart (HP := HP) k route w =
      ∑ k ∈ range (n + 1), binPart (HP := HP) k route w := by
  refine sum_subset (filter_subset _ _) fun k hk hk' => ?_
  have : ¬l' ≤ k + d := fun h => hk' (mem_filter.2 ⟨hk, h⟩)
  exact binPart_eq_zero hd (by omega) hw

omit hg in
theorem mem_binRange {l k : ℕ} (h : k ∈ binRange n d l) : k ≤ n ∧ l ≤ k + d :=
  ⟨Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 h).1), (mem_filter.1 h).2⟩

/-- The sum of the accounts of the bins of the stage. -/
private theorem sum_direct (hd : 2 * entryCap HP ≤ 16 ^ d) (x y : ZMod P) :
    ∑ ix ∈ (binRange n d τ.stage).image
    (LineIx.direct : ℕ → LineIx (Fin (HP.m + 1))),
      (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y =
    (∑ k ∈ range (n + 1), binPart (HP := HP) k (fun _ => 1) (B.stage P τ.stage x y)) /
      rate τ.frame.a := by
  rw [sum_image (by intro a _ b _ h; simpa using h),
    ← sum_binRange hd le_rfl (Nat.le_succ _) _ (stage_le_rate hg.fits x y), sum_div]
  exact sum_congr rfl fun k hk => account_direct hg E (mem_binRange hk).1 x y

/-- The sum of the accounts of the products. -/
private theorem sum_products (hd : 2 * entryCap HP ≤ 16 ^ d) {κ : RowKind (Fin (HP.m + 1))}
    (hκ : τ.leftKind = some κ) (x y : ZMod P) :
    ∑ ix ∈ (binRange n d τ.stage).image (LineIx.product : ℕ → LineIx (Fin (HP.m + 1))),
      (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y =
    (∑ z, κ.leftMatrix B τ.stage x z * ∑ k ∈ range (n + 1),
      binPart (HP := HP) k (fun _ => 1) (B.stage P τ.stage z y)) / rate τ.frame.a := by
  rw [sum_image (by intro a _ b _ h; simpa using h)]
  rw [sum_congr rfl fun k hk =>
    account_product hg E (mem_binRange hk).1 hκ x y, ← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_binRange hd le_rfl (Nat.le_succ _) _ (stage_le_rate hg.fits z y), mul_sum]

omit hg in
/-- The tail of a task with bins of its own stage. -/
theorem tailMatrix_of_ne_bin (hb : τ.kind ≠ .bin) (x y : ZMod P) : tailMatrix B n τ x y =
    binTail n (fun _ => 1) (B.stage P τ.stage x y) + (match τ.leftKind with
      | some κ => ∑ z, κ.leftMatrix B τ.stage x z *
          binTail n (fun _ => 1) (B.stage P τ.stage z y)
      | none => 0) := by
  rcases hk : τ.kind with _ | j | i | i | i
  · exact (hb hk).elim
  all_goals
    simp only [tailMatrix, hk]
    rfl

omit hg in
/-- The tail of the bins of the first stage. -/
theorem tailMatrix_bin_zero (hk : τ.kind = .bin) (hs : τ.stage = 0) (x y : ZMod P) :
    tailMatrix B n τ x y = binTail n (fun _ => 1) (B.stage P τ.stage x y) := by
  simp only [tailMatrix, hk, hs]
  rfl

omit hg in
/-- The tail of the bins of a later stage. -/
theorem tailMatrix_bin_succ {l : ℕ} (hk : τ.kind = .bin) (hs : τ.stage = l + 1) (x y : ZMod P) :
    tailMatrix B n τ x y = if x.val < B.size (l + 1) ∧ y.val < B.size (l + 1) then
      detectorWeight HP.κ (B.detMax P l HP.k) (HierarchyBase.symbol HP x)
        (HierarchyBase.parent HP x) * binTail n (copyRoute HP l (HierarchyBase.symbol HP y))
          (B.resid P l (HierarchyBase.parent HP x) (HierarchyBase.parent HP y)) else 0 := by
  simp only [tailMatrix, hk, hs]
  rfl

theorem account_tail (x y : ZMod P) :
    (lineOf B n E τ .tail).account τ.frame (copyBase P HP) x y =
      tailMatrix B n τ x y / rate τ.frame.a :=
  account_tailLine τ.frame (copyBase P HP) hg.a_le (tailMatrix B n τ) x y

/-- The lines of the bins of a later stage add up to the stage. -/
private theorem sum_account_bin_succ (hd : 2 * entryCap HP ≤ 16 ^ d) {l : ℕ} (hk : τ.kind = .bin)
    (hs : τ.stage = l + 1) (x y : ZMod P) :
    ∑ ix ∈ lineSet n d τ, (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y =
      τ.matrix B x y / rate τ.frame.a := by
  have hfits : B.Fits Hz (l + 1) := hs ▸ hg.fits
  have hfits' : B.Fits Hz l := hfits.mono (Nat.le_succ l)
  set w := detectorWeight HP.κ (B.detMax P l HP.k) (HierarchyBase.symbol HP x)
    (HierarchyBase.parent HP x)
  set w₀ := B.resid P l (HierarchyBase.parent HP x) (HierarchyBase.parent HP y)
  set j := HierarchyBase.symbol HP y
  have hd0 : 0 ≤ w₀ := (resid_bounds hfits').1 _ _
  have hdcap : w₀ ≤ entryCap HP := ((resid_bounds hfits').2.2 _ _).trans (by
    have h1 : rate l ≤ 1 := (rate_antitone (Nat.zero_le l)).trans_eq (by simp [rate])
    unfold entryCap
    exact mul_le_of_le_one_right (by positivity) h1)
  have hset : lineSet n d τ = insert .tail
      ((binRange n d τ.stage ×ˢ (univ : Finset (Fin (HP.m + 1) × Fin (HP.m + 1)))).image
        fun q => .copy q.1 q.2.1 q.2.2) := by
    simp only [lineSet, hk, hs]
  have hcopies : ∑ ix ∈ (binRange n d τ.stage ×ˢ
      (univ : Finset (Fin (HP.m + 1) × Fin (HP.m + 1)))).image
        (fun q => LineIx.copy q.1 q.2.1 q.2.2),
      (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y =
      (w * ∑ k ∈ range (n + 1), binPart (HP := HP) k (copyRoute HP l j) w₀) /
        rate τ.frame.a := by
    rw [sum_image (by rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simpa using h), sum_product,
      ← sum_binRange hd (l' := τ.stage) (by omega) (by omega) _
        ((resid_bounds hfits').2.2 _ _), mul_sum, sum_div]
    refine sum_congr rfl fun k hkn => ?_
    rw [sum_congr rfl fun q _ => account_copy hg E (mem_binRange hkn).1 hs
      q.1 q.2 x y, ← sum_div]
    congr 1
    rw [sum_eq_single (HierarchyBase.symbol HP x, HierarchyBase.symbol HP y)]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro q _ hq
      rw [ite_eq_right fun h => hq (Prod.ext h.1.symm h.2.symm)]
    · exact fun h => (h (mem_univ _)).elim
  have hsumd := sum_binFn HP hd0 hdcap n (copyRoute HP l j)
  have hmat : τ.matrix B x y = B.stage P (l + 1) x y := by
    simp only [RowTask.matrix, hk, hs]
  have htail : tailMatrix B n τ x y = if x.val < B.size (l + 1) ∧ y.val < B.size (l + 1) then
      w * binTail n (copyRoute HP l j) w₀ else 0 := tailMatrix_bin_succ hk hs x y
  rw [hset, sum_insert (by simp), account_tail hg, htail, hcopies, hmat, ← add_div]
  congr 1
  by_cases hxy : x.val < B.size (l + 1) ∧ y.val < B.size (l + 1)
  · rw [ite_eq_left hxy, HierarchyBase.stage_succ hfits.size_le hxy.1 hxy.2, ← mul_add]
    rw [← detMax_last, mul_assoc]
    congr 1
    rw [add_comm]
    exact hsumd
  · rw [ite_eq_right hxy, zero_add]
    have hd : w₀ = 0 := by
      refine resid_zero hfits' ?_
      rcases not_and_or.1 hxy with h | h
      · exact .inl (size_le_parent (not_lt.1 h))
      · exact .inr (size_le_parent (not_lt.1 h))
    have hstage : B.stage P (l + 1) x y = 0 := by
      rcases not_and_or.1 hxy with h | h
      · exact HierarchyBase.stage_zero_left y (not_lt.1 h)
      · exact HierarchyBase.stage_zero_right x (not_lt.1 h)
    rw [hstage, hd, sum_eq_zero fun k _ => ?_, mul_zero]
    rw [binPart, zero_div, binFn_zero HP k _ (by norm_num), mul_zero]

/-- **The lines of a task add up to its matrix.** -/
theorem sum_account (hd : 2 * entryCap HP ≤ 16 ^ d) (x y : ZMod P) :
    ∑ ix ∈ lineSet n d τ, (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y =
      τ.matrix B x y / rate τ.frame.a := by
  -- the lines of a task with bins of its own stage
  have hsmall (x y : ZMod P) : binTail n (fun _ => 1) (B.stage P τ.stage x y) =
      B.stage P τ.stage x y -
        ∑ k ∈ range (n + 1), binPart (HP := HP) k (fun _ => 1) (B.stage P τ.stage x y) := by
    linarith [sum_stage hg x y]
  have hown (hb : τ.kind ≠ .bin) : ∑ ix ∈ insert .tail ((binRange n d τ.stage).image
      (LineIx.direct : ℕ → LineIx (Fin (HP.m + 1))) ∪
        if τ.leftKind.isSome then (binRange n d τ.stage).image LineIx.product else ∅),
      (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y =
      (B.stage P τ.stage x y + (match τ.leftKind with
        | some κ => ∑ z, κ.leftMatrix B τ.stage x z * B.stage P τ.stage z y
        | none => 0)) / rate τ.frame.a := by
    rw [sum_insert (by split_ifs <;> simp), account_tail hg, tailMatrix_of_ne_bin hb]
    rcases hκ : τ.leftKind with _ | κ
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, union_empty, add_zero]
      rw [sum_direct hg E hd, ← add_div, hsmall, sub_add_cancel]
    · simp only [Option.isSome_some, ↓reduceIte]
      rw [sum_union (by
        rw [disjoint_left]
        intro ix h₁ h₂
        obtain ⟨k, -, rfl⟩ := mem_image.1 h₁
        obtain ⟨k', -, h⟩ := mem_image.1 h₂
        simp at h), sum_direct hg E hd, sum_products hg E hd hκ, ← add_div, ← add_div]
      congr 1
      sum_ring [hsmall]
  rcases hk : τ.kind with _ | j | i | i | i
  · rcases hs : τ.stage with _ | l
    · -- the first stage
      have hset : lineSet n d τ = insert .tail ((binRange n d τ.stage).image .exact) := by
        simp only [lineSet, hk, hs]
      have hmat : τ.matrix B x y = B.stage P τ.stage x y := by simp only [RowTask.matrix, hk]
      rw [hset, sum_insert (by simp), account_tail hg, tailMatrix_bin_zero hk hs, hmat,
        sum_image (by intro a _ b _ h; simpa using h),
        sum_congr rfl fun k _ => account_exact (n := n) E k x y, ← sum_div, ← add_div, hsmall,
        sum_binRange hd le_rfl (Nat.le_succ _) _ (stage_le_rate hg.fits x y), sub_add_cancel]
    · exact sum_account_bin_succ hg E hd hk hs x y
  · -- the residual
    have hb : τ.kind ≠ .bin := by rw [hk]; simp
    have hκ : τ.leftKind = some (.corr (HP.k - 1)) := by rw [RowTask.leftKind, hk,
        RowKind.leftFactor]
    have hset : lineSet n d τ = insert .neg (insert .tail ((binRange n d τ.stage).image .direct ∪
        if τ.leftKind.isSome then (binRange n d τ.stage).image .product else ∅)) := by
      simp only [lineSet, hk, hκ, Option.isSome_some, ↓reduceIte]
    rw [hset, sum_insert (by simp [hκ]), hown hb, matrix_eq hb, account_neg hg E]
    simp only [hk]
    ring
  all_goals
    have hb : τ.kind ≠ .bin := by rw [hk]; simp
    have hset : lineSet n d τ = insert .tail ((binRange n d τ.stage).image .direct ∪
        if τ.leftKind.isSome then (binRange n d τ.stage).image .product else ∅) := by
      simp only [lineSet, hk]
    rw [hset, hown hb, matrix_eq hb]
    simp only [hk, sub_zero]

end Account

omit [Fact P.Prime] in
/-- The tail line belongs to every task's line set. -/
theorem tail_mem_lineSet (τ : RowTask P HP) : LineIx.tail ∈ lineSet n d τ := by
  rcases hk : τ.kind with _ | j | i | i | i
  · rcases hs : τ.stage with _ | l <;> simp [lineSet, hk, hs]
  all_goals simp [lineSet, hk]

omit [Fact P.Prime] in
/-- Case decomposition of membership in `lineSet`. -/
theorem mem_lineSet_cases {τ : RowTask P HP} {ix : LineIx (Fin (HP.m + 1))}
    (h : ix ∈ lineSet n d τ) :
    ix = .tail ∨
    (∃ k ∈ binRange n d τ.stage, ix = .exact k ∧ τ.kind = .bin ∧ τ.stage = 0) ∨
    (∃ k ∈ binRange n d τ.stage, ∃ i j, ix = .copy k i j ∧ τ.kind = .bin ∧ τ.stage ≠ 0) ∨
    (∃ j, ix = .neg ∧ τ.kind = .copyBin j) ∨
    (∃ k ∈ binRange n d τ.stage, ix = .direct k ∧ τ.kind ≠ .bin) ∨
    (∃ k ∈ binRange n d τ.stage, ∃ κ,
      ix = .product k ∧ τ.kind ≠ .bin ∧ τ.leftKind = some κ) := by
  rcases hk : τ.kind with _ | j | i | i | i
  · rcases hs : τ.stage with _ | l
    · simp only [lineSet, hk, hs, mem_insert, mem_image] at h
      rcases h with rfl | ⟨k, hkk, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨k, hs ▸ hkk, rfl, rfl, rfl⟩)
    · simp only [lineSet, hk, hs, mem_insert, mem_image, mem_product, mem_univ, and_true] at h
      rcases h with rfl | ⟨⟨k, i, j⟩, hkk, rfl⟩
      · exact .inl rfl
      · exact .inr (.inr (.inl ⟨k, hs ▸ hkk, i, j, rfl, rfl, by omega⟩))
  · have hκ : τ.leftKind = some (.corr (HP.k - 1)) := by rw [RowTask.leftKind, hk,
      RowKind.leftFactor]
    simp only [lineSet, hk, mem_insert, mem_union, mem_image] at h
    rcases h with rfl | rfl | ⟨k, hkk, rfl⟩ | ⟨k, hkk, rfl⟩
    · exact .inr (.inr (.inr (.inl ⟨j, rfl, rfl⟩)))
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inr (.inl ⟨k, hkk, rfl, by simp⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨k, hkk, _, rfl, by simp, hκ⟩))))
  all_goals
    have hset : lineSet n d τ = insert .tail ((binRange n d τ.stage).image .direct ∪
        if τ.leftKind.isSome then (binRange n d τ.stage).image .product else ∅) := by
      simp only [lineSet, hk]
    rw [hset] at h
    rcases hκ : τ.leftKind with _ | κ
    · simp only [hκ, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, union_empty, mem_insert,
        mem_image] at h
      rcases h with rfl | ⟨k, hkk, rfl⟩
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr (.inl ⟨k, hkk, rfl, by simp⟩))))
    · simp only [hκ, Option.isSome_some, ↓reduceIte, mem_insert, mem_union, mem_image] at h
      rcases h with rfl | ⟨k, hkk, rfl⟩ | ⟨k, hkk, rfl⟩
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr (.inl ⟨k, hkk, rfl, by simp⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨k, hkk, κ, rfl, by simp, rfl⟩))))

omit [Fact P.Prime] in
/-- Only `copyBin` tasks include the negative line. -/
theorem exists_copyBin_of_neg_mem_lineSet {τ : RowTask P HP} (h : LineIx.neg ∈ lineSet n d τ) :
    ∃ j, τ.kind = .copyBin j := by
  rcases mem_lineSet_cases h with h | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨j, -, hj⟩ |
    ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> first | exact ⟨j, hj⟩ | cases h

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
