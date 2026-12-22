/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Accounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The tables of the lines

The tables of the lines of a raw row are bounded and vanish off their terminal masks, for the truth
and for estimates of the right shape, and every line is dominated by the entry.

## Main definitions

* `Estimates.Shaped`: the shape of all tables and vectors.
* `lineCap`: the bound of the tables of the lines.
* `domConst`: the constant of domination.

## Main results

* `line_truth_mem`, `line_est_mem`: the bounds.
* `abs_account_le`: the domination.
* `card_offset_le`: the number of lines of a scale.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {Hz : Horizon P} {n d : ℕ}

/-- The shape of all tables and vectors. -/
structure Estimates.Shaped (E : Estimates P HP) : Prop where
  row (τ : RowTask P HP) : Shape τ (E.row τ)
  vec (v : VecTask P) (σ : Environment P 3) (x : ZMod P) : E.vec v σ x ∈ Set.Icc 0 1

variable (HP) in
/-- A bound of the tables of all lines. -/
@[expose] noncomputable def lineCap : ℝ := HP.K * (tableCap HP * tableCap HP)

theorem tableCap_le_lineCap : tableCap HP ≤ lineCap HP := by
  have h1 := one_le_tableCap (HP := HP)
  have hK : (1 : ℝ) ≤ HP.K := by exact_mod_cast FourthRootHierarchyParams.NormalizedRow.rank_pos HP
  unfold lineCap
  nlinarith [mul_le_mul hK h1 zero_le_one (by linarith)]

theorem lineCap_nonneg : 0 ≤ lineCap HP :=
  (zero_le_one.trans one_le_tableCap).trans tableCap_le_lineCap

/-- The cap of the bins is at most the cap of the tables. -/
theorem max_le_tableCap : max (entryCap HP) 16 ≤ tableCap HP := by
  refine le_trans ?_ (le_max_left _ _)
  have h : (16 : ℝ) ≤ max (entryCap HP) 16 := le_max_right _ _
  nlinarith [sq_nonneg (2 * (1 + max (entryCap HP) 16)), sq_nonneg (max (entryCap HP) 16)]

/-- **A power of two above the line cap** is above the caps of the entries and of the atoms. -/
theorem caps_le_of_lineCap_le {c : ℕ} (h : lineCap HP ≤ (2 : ℝ) ^ c) :
    4 ≤ c ∧ 2 * max (entryCap HP) 16 ≤ (2 : ℝ) ^ c ∧ HP.k + 2 ≤ 2 ^ c ∧
      2 * HP.Q HP.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c := by
  have htab := tableCap_le_lineCap.trans h
  have hA : (16 : ℝ) ≤ max (entryCap HP) 16 := le_max_right _ _
  have hE : 2 * max (entryCap HP) 16 ≤ (2 : ℝ) ^ c :=
    (le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))).trans
      ((le_max_left _ _).trans htab)
  have hq := HP.Q_nonneg HP.toHierarchyParams.atomCap
  have hroot : (2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) ^ 4 =
      16 * HP.Q HP.toHierarchyParams.atomCap := by
    have h4 : (4⁻¹ : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [mul_pow, h4, Real.rpow_inv_natCast_pow hq (by decide)]
    norm_num
  have hQ : 16 * HP.Q HP.toHierarchyParams.atomCap ≤ tableCap HP :=
    hroot ▸ (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨(pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (by norm_num; linarith), hE,
    ?_, by linarith⟩
  have hk : (HP.k : ℝ) + 2 ≤ 2 * max (entryCap HP) 16 := by
    have := le_max_left (entryCap HP) 16
    unfold entryCap at this ⊢
    linarith [(Nat.cast_nonneg HP.k : (0 : ℝ) ≤ HP.k)]
  exact_mod_cast hk.trans hE

theorem detectorWeight_mem {V : Type*} (M : V → ℝ) (i : Fin (HP.m + 1)) (x : V) :
    detectorWeight HP.κ M i x ∈ Set.Icc 0 1 := by
  unfold detectorWeight
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨HP.κ_nonneg _, HP.κ_le_one _⟩

/-- The left factors are nonnegative with bounded rows. -/
private theorem leftMatrix_bounds {l : ℕ} (h : B.Fits Hz l) {κ : RowKind (Fin (HP.m + 1))}
    (hv : κ.Valid HP.k) : (∀ x z, 0 ≤ κ.leftMatrix (P := P) B l x z) ∧
      ∀ x, ∑ z, κ.leftMatrix (P := P) B l x z ≤ HP.k := by
  obtain ⟨h0, h1, h2⟩ := HierarchyBase.stage_bounds h.size_le
    (Nat.le_succ_of_le h.le_exponent)
  have hseq {F : ℕ → Matrix (ZMod P) (ZMod P) ℝ} (hF : IsCorrectionSeq (B.stage P l) F) {i : ℕ}
      (hi : i < HP.k) : (∀ x z, 0 ≤ F (i + 1) x z) ∧ ∀ x, ∑ z, F (i + 1) x z ≤ HP.k :=
    ⟨fun x z => hF.nonneg _ x z, fun x => (hF.sum_le h1 _ x).trans (by exact_mod_cast hi)⟩
  cases κ with
  | pilotCorr i => exact hseq (isCorrectionSeq_pilotE h) hv
  | corr i => exact hseq (isCorrectionSeq_corrE h) hv
  | bin => exact ⟨fun _ _ => le_rfl, fun x => by simp [RowKind.leftMatrix]⟩
  | copyBin j => exact ⟨fun _ _ => le_rfl, fun x => by simp [RowKind.leftMatrix]⟩
  | score i => exact ⟨fun _ _ => le_rfl, fun x => by simp [RowKind.leftMatrix]⟩

section Lines

variable {τ : RowTask P HP} (hg : τ.Geo B Hz n)
include hg

/-- The entries of the tail. -/
theorem tailMatrix_mem (x y : ZMod P) :
    tailMatrix B n τ x y ∈ Set.Icc 0 (entryCap HP * rate n) := by
  have hn := (rate_pos n).le
  have hcap := one_le_entryCap HP
  have h0 := (HierarchyBase.stage_bounds hg.fits.size_le
    (Nat.le_succ_of_le hg.fits.le_exponent)).1
  have hsmall (x y : ZMod P) := (binTail_mem (h0 x y) n one_mem).1
  have hrate : rate n ≤ entryCap HP * rate n := le_mul_of_one_le_left hn hcap
  have hown (hb : τ.kind ≠ .bin) : tailMatrix B n τ x y ∈ Set.Icc 0 (entryCap HP * rate n) := by
    rw [tailMatrix_of_ne_bin hb]
    rcases hκ : τ.leftKind with _ | κ
    · simp only [add_zero]
      exact ⟨(hsmall x y).1, (hsmall x y).2.trans hrate⟩
    · obtain ⟨hl0, hl1⟩ := leftMatrix_bounds (P := P) hg.fits (left_valid hg hκ)
      refine ⟨add_nonneg (hsmall x y).1 (sum_nonneg fun z _ => mul_nonneg (hl0 x z)
        (hsmall z y).1), ?_⟩
      have hsum : ∑ z, κ.leftMatrix B τ.stage x z * binTail n (fun _ => 1)
          (B.stage P τ.stage z y) ≤ HP.k * rate n := by
        calc _ ≤ ∑ z, κ.leftMatrix B τ.stage x z * rate n :=
              sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hsmall z y).2 (hl0 x z)
          _ ≤ _ := by
              rw [← sum_mul]
              exact mul_le_mul_of_nonneg_right (hl1 x) hn
      have := (hsmall x y).2
      unfold entryCap
      simp only at hsum ⊢
      linarith
  rcases hk : τ.kind with _ | j | i | i | i
  · rcases hs : τ.stage with _ | l
    · rw [tailMatrix_bin_zero hk hs]
      exact ⟨(hsmall x y).1, (hsmall x y).2.trans hrate⟩
    · rw [tailMatrix_bin_succ hk hs]
      split_ifs
      · have hf : B.Fits Hz l := hg.fits.mono (by omega)
        have ht := (binTail_mem ((resid_bounds hf).1 (HierarchyBase.parent HP x)
          (HierarchyBase.parent HP y)) n (copyRoute_mem HP l (HierarchyBase.symbol HP y))).1
        have hw := detectorWeight_mem (B.detMax P l HP.k) (HierarchyBase.symbol HP x)
          (HierarchyBase.parent HP x)
        exact ⟨mul_nonneg hw.1 ht.1, (mul_le_of_le_one_left ht.1 hw.2).trans (ht.2.trans hrate)⟩
      · exact ⟨le_rfl, hn.trans hrate⟩
  all_goals exact hown (by rw [hk]; simp)

omit hg in
open Classical in
/-- Common range and support bounds for the four shaped line constructors. -/
private theorem line_mem_of_shaped
    {R : RowTask P HP → Environment P 3 → ZMod P → ZMod P → ℝ} (hR : ∀ τ, Shape τ (R τ))
    {w : ℕ → Fin (HP.m + 1) → Fin (HP.m + 1) → Environment P 3 → ZMod P → ℝ}
    (hw : ∀ k i j σ x, w k i j σ x ∈ Set.Icc 0 1)
    (T : LineIx (Fin (HP.m + 1)) → Environment P 3 → ZMod P → ZMod P → ℝ)
    (K : LineIx (Fin (HP.m + 1)) → ℕ)
    (ix : LineIx (Fin (HP.m + 1))) (σ : Environment P 3) (x y : ZMod P)
    (hdirect : ∀ k, K (.direct k) = k ∧ T (.direct k) = R (τ.direct k))
    (hproduct_none : ∀ k, τ.leftKind = none → K (.product k) = k ∧ T (.product k) = fun _ _ _ => 0)
    (hproduct_some : ∀ k κ, τ.leftKind = some κ → K (.product k) = k ∧
      T (.product k) = productTable τ.stage (τ.leftFrame.Y (copyBase P HP) τ.stage)
        (R (τ.left κ)) (R (τ.right k)))
    (hcopy : ∀ k i j, K (.copy k i j) = k ∧
      T (.copy k i j) = copyTable HP i j (w k i j) (R (τ.copy k i j)))
    (hneg : K .neg = τ.stage ∧ T .neg = R τ.negative)
    (hexact : ∀ k, T (.exact k) σ x y ∈ Set.Icc 0 (lineCap HP) ∧
      (¬τ.frame.Y (copyBase P HP) (max τ.frame.a (K (.exact k))) σ y → T (.exact k) σ x y = 0))
    (htail : T .tail σ x y ∈ Set.Icc 0 (lineCap HP) ∧
      (¬τ.frame.Y (copyBase P HP) (max τ.frame.a (K .tail)) σ y → T .tail σ x y = 0)) :
    T ix σ x y ∈ Set.Icc 0 (lineCap HP) ∧
      (¬τ.frame.Y (copyBase P HP) (max τ.frame.a (K ix)) σ y → T ix σ x y = 0) := by
  have hmem (τ' : RowTask P HP) (σ x y) : R τ' σ x y ∈ Set.Icc 0 (lineCap HP) :=
    ⟨((hR τ').mem σ x y).1, ((hR τ').mem σ x y).2.trans tableCap_le_lineCap⟩
  cases ix with
  | direct k =>
    obtain ⟨hK, hT⟩ := hdirect k
    rw [hK, hT]
    exact ⟨hmem (τ.direct k) σ x y, fun hy => (hR (τ.direct k)).off σ x y rfl hy⟩
  | product k =>
    rcases hκ : τ.leftKind with _ | κ
    · obtain ⟨hK, hT⟩ := hproduct_none k hκ
      rw [hK, hT]
      exact ⟨⟨le_rfl, lineCap_nonneg⟩, fun _ => rfl⟩
    · obtain ⟨hK, hT⟩ := hproduct_some k κ hκ
      rw [hK, hT]
      exact ⟨productTable_mem (fun σ x z => (hR (τ.left κ)).mem σ x z)
          (fun σ z y => (hR (τ.right k)).mem σ z y)
          (fun σ x => (hR (τ.left κ)).row σ x) σ x y,
        fun hy => productTable_zero_off
          (fun σ z y hy => (hR (τ.right k)).off σ z y rfl hy) σ x y hy⟩
  | copy k i j =>
    obtain ⟨hK, hT⟩ := hcopy k i j
    rw [hK, hT]
    exact ⟨copyTable_mem (HP := HP) (i := i) (j := j) (hw k i j) (hmem (τ.copy k i j)) σ x y,
      fun hy => copyTable_zero_off
        (fun σ x y hy => (hR (τ.copy k i j)).off σ x y rfl hy) σ x y hy⟩
  | neg =>
    obtain ⟨hK, hT⟩ := hneg
    rw [hK, hT]
    exact ⟨hmem τ.negative σ x y, fun hy => (hR τ.negative).off σ x y rfl hy⟩
  | exact k => exact hexact k
  | tail => exact htail

omit hg in
open Classical in
/-- The exact tables are bounded and vanish off their masks. -/
private theorem exactTable_mem (k : ℕ) (σ : Environment P 3) (x y : ZMod P) :
    exactTable B τ k σ x y ∈ Set.Icc 0 (lineCap HP) ∧
      (¬τ.frame.Y (copyBase P HP) (max τ.frame.a k) σ y → exactTable B τ k σ x y = 0) := by
  refine ⟨?_, fun hy => ite_eq_right hy⟩
  unfold exactTable
  split_ifs
  · obtain ⟨h1, h2⟩ := binFn_mem HP k one_mem (B.stage P τ.stage x y / rate k)
    exact ⟨h1, h2.trans (max_le_tableCap.trans tableCap_le_lineCap)⟩
  · exact ⟨le_rfl, lineCap_nonneg⟩

open Classical in
/-- **The true tables of the lines** are bounded and vanish off their masks. -/
theorem line_truth_mem (E : ℕ → Estimates P HP) (ix : LineIx (Fin (HP.m + 1)))
    (σ : Environment P 3) (x y : ZMod P) :
    (lineOf B n E τ ix).truth σ x y ∈ Set.Icc 0 (lineCap HP) ∧
      (¬τ.frame.Y (copyBase P HP) (max τ.frame.a (lineOf B n E τ ix).k) σ y →
        (lineOf B n E τ ix).truth σ x y = 0) := by
  refine line_mem_of_shaped (τ := τ) (shape_truth B)
    (w := fun _ i _ _ => detectorWeight HP.κ (B.detMax P (τ.stage - 1) HP.k) i)
    (fun _ i _ _ x => detectorWeight_mem _ i x)
    (fun ix => (lineOf B n E τ ix).truth) (fun ix => (lineOf B n E τ ix).k) ix σ x y
    (fun _ => ⟨rfl, rfl⟩) (fun k hκ => by simp [lineOf, hκ])
    (fun k κ hκ => by simp [lineOf, hκ]) (fun _ _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩ ?_ ?_
  · exact fun k => exactTable_mem k σ x y
  · have hcap : entryCap HP ≤ lineCap HP :=
      (le_max_left _ _).trans (max_le_tableCap.trans tableCap_le_lineCap)
    have h := tailLine_mem τ.frame (copyBase P HP) n (T := tailMatrix B n τ) (C := entryCap HP)
      (by linarith [one_le_entryCap HP]) (tailMatrix_mem hg) σ x y
    refine ⟨⟨h.1, h.2.trans hcap⟩, fun hy => ?_⟩
    change (if _ then _ else _) = (0 : ℝ)
    rw [ite_eq_right]
    rwa [show max τ.frame.a (lineOf B n E τ .tail).k = n from max_eq_right hg.a_le] at hy

omit hg in
/-- **The estimates of the lines** are bounded and vanish off their masks. -/
theorem line_est_mem {E : ℕ → Estimates P HP} {m : ℕ} (hE : (E m).Shaped)
    (ix : LineIx (Fin (HP.m + 1))) (σ : Environment P 3) (x y : ZMod P) :
    (lineOf B n E τ ix).est m σ x y ∈ Set.Icc 0 (lineCap HP) ∧
      (¬τ.frame.Y (copyBase P HP) (max τ.frame.a (lineOf B n E τ ix).k) σ y →
        (lineOf B n E τ ix).est m σ x y = 0) := by
  refine line_mem_of_shaped (τ := τ) hE.row
    (w := fun k i j σ => detectorWeight HP.κ (maxVec (fun i' =>
      (E m).vec (sourceDetector (τ.copyFrame k i j) (τ.stage - 1) i')) HP.k σ) i)
    (fun _ i _ _ x => detectorWeight_mem _ i x)
    (fun ix => (lineOf B n E τ ix).est m) (fun ix => (lineOf B n E τ ix).k) ix σ x y
    (fun _ => ⟨rfl, rfl⟩) (fun k hκ => by simp [lineOf, hκ])
    (fun k κ hκ => by simp [lineOf, hκ]) (fun _ _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
    (fun k => ?_) ⟨⟨le_rfl, lineCap_nonneg⟩, fun _ => rfl⟩
  by_cases h0 : m = 0
  · have hest : (lineOf B n E τ (.exact k)).est m σ x y = 0 := by
      simp only [lineOf, h0, ↓reduceIte, Pi.zero_apply]
    rw [hest]
    exact ⟨⟨le_rfl, lineCap_nonneg⟩, fun _ => rfl⟩
  · have hest : (lineOf B n E τ (.exact k)).est m σ x y =
        (lineOf B n E τ (.exact k)).truth σ x y := by
      simp only [lineOf, h0, ↓reduceIte]
    rw [hest]
    exact exactTable_mem k σ x y

omit hg in
/-- The lines are zero at budget zero. -/
theorem line_est_zero {E : ℕ → Estimates P HP} (h0 : (E 0).row = 0)
    (ix : LineIx (Fin (HP.m + 1))) (σ : Environment P 3) (x y : ZMod P) :
    (lineOf B n E τ ix).est 0 σ x y = 0 := by
  cases ix with
  | direct k => simp [lineOf, h0]
  | product k =>
    simp only [lineOf]
    rcases τ.leftKind with _ | κ
    · rfl
    · simp [productTable, h0]
  | copy k i j => simp [lineOf, copyTable, h0]
  | neg => simp [lineOf, h0]
  | exact k => simp [lineOf]
  | tail => rfl

omit hg in
theorem line_sign (E : ℕ → Estimates P HP) (ix : LineIx (Fin (HP.m + 1))) :
    |(lineOf B n E τ ix).sign| = 1 := by
  cases ix with
  | product k =>
    simp only [lineOf]
    rcases τ.leftKind with _ | κ <;> simp
  | _ => simp [lineOf, tailLine]

/-- The lines other than the negative term have nonnegative accounts. -/
private theorem account_nonneg (E : ℕ → Estimates P HP) {ix : LineIx (Fin (HP.m + 1))}
    (hix : ix ≠ .neg) (x y : ZMod P) :
    0 ≤ (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y := by
  have hsign : (lineOf B n E τ ix).sign = 1 := by
    cases ix with
    | product k =>
      simp only [lineOf]
      rcases τ.leftKind with _ | κ <;> rfl
    | neg => exact (hix rfl).elim
    | _ => rfl
  rw [RowLine.account, hsign, one_mul]
  exact mul_nonneg (lineScale_nonneg _ _)
    (expect_nonneg fun σ _ => (line_truth_mem hg E ix σ x y).1.1)

variable (HP) in
omit hg in
/-- The constant of domination. -/
@[expose] noncomputable def domConst : ℝ := max 1 (2 * HP.k / HP.θ)

/-- **Domination.** The account of a line is at most a multiple of the entry. -/
theorem abs_account_le (hd : 2 * entryCap HP ≤ 16 ^ d) (E : ℕ → Estimates P HP)
    {ix : LineIx (Fin (HP.m + 1))}
    (hix : ix ∈ lineSet n d τ) (x y : ZMod P) :
    |(lineOf B n E τ ix).account τ.frame (copyBase P HP) x y| ≤
      domConst HP * (τ.matrix B x y / rate τ.frame.a) := by
  have ha := rate_pos τ.frame.a
  have hm := div_nonneg ((matrix_bounds (B := B) hg.fits hg.valid).1 x y) ha.le
  have hsum := sum_account hg E hd x y
  by_cases hneg : LineIx.neg ∈ lineSet n d τ
  · -- a residual
    obtain ⟨j, hj⟩ := exists_copyBin_of_neg_mem_lineSet hneg
    have hmat : τ.matrix B x y = B.resid P τ.stage x y := by simp only [RowTask.matrix, hj]
    have hdom := resid_dominates (B := B) hg.fits x y
    obtain ⟨h0, h1, h2⟩ := HierarchyBase.stage_bounds hg.fits.size_le
      (Nat.le_succ_of_le hg.fits.le_exponent)
    have hE0 := (isCorrectionSeq_corrE (B := B) hg.fits).nonneg HP.k
    have hEC : 0 ≤ (B.corrE P τ.stage HP.k * B.stage P τ.stage) x y :=
      sum_nonneg fun z _ => mul_nonneg (hE0 x z) (h0 z y)
    rw [Matrix.add_apply, Matrix.add_apply] at hdom
    have hk0 : (0 : ℝ) < HP.k := by exact_mod_cast HP.k_pos
    have hθ := HP.θ_pos
    have hres := resid_eq (B := B) (P := P) (l := τ.stage)
    have hbound {t : ℝ} (ht : t ≤ B.stage P τ.stage x y + B.corrE P τ.stage HP.k x y +
        (B.corrE P τ.stage HP.k * B.stage P τ.stage) x y) :
        t ≤ domConst HP * τ.matrix B x y := by
      rw [hmat]
      calc t ≤ 2 * HP.k / HP.θ * (HP.θ / (2 * HP.k) * (B.stage P τ.stage x y +
            B.corrE P τ.stage HP.k x y + (B.corrE P τ.stage HP.k * B.stage P τ.stage) x y)) := by
            rw [← mul_assoc, div_mul_div_comm, mul_comm (2 * (HP.k : ℝ)) HP.θ,
              div_self (by positivity), one_mul]
            exact ht
        _ ≤ 2 * HP.k / HP.θ * B.resid P τ.stage x y :=
            mul_le_mul_of_nonneg_left hdom (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ((resid_bounds hg.fits).1 x y)
    rw [← mul_div_assoc]
    by_cases hix' : ix = .neg
    · subst hix'
      rw [account_neg hg E, abs_neg, abs_of_nonneg (div_nonneg (hE0 x y) ha.le)]
      refine div_le_div_of_nonneg_right (hbound ?_) ha.le
      linarith [h0 x y]
    · rw [abs_of_nonneg (account_nonneg hg E hix' x y)]
      have hle : (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y ≤
          ∑ ix ∈ (lineSet n d τ).erase .neg,
            (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y :=
        single_le_sum (f := fun ix => (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y)
          (fun i hi => account_nonneg hg E (mem_erase.1 hi).1 x y) (mem_erase.2 ⟨hix', hix⟩)
      rw [← add_sum_erase _ _ hneg, account_neg hg E] at hsum
      have heq : ∑ ix ∈ (lineSet n d τ).erase .neg,
          (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y =
          (τ.matrix B x y + B.corrE P τ.stage HP.k x y) / rate τ.frame.a := by
        rw [add_div]
        linarith
      rw [heq] at hle
      refine hle.trans (div_le_div_of_nonneg_right (hbound ?_) ha.le)
      rw [hmat, hres, Matrix.add_apply, Matrix.sub_apply]
      linarith [hE0 x y]
  · have hne {ix} (h : ix ∈ lineSet n d τ) : ix ≠ .neg := fun he => hneg (he ▸ h)
    rw [abs_of_nonneg (account_nonneg hg E (hne hix) x y)]
    have hle := single_le_sum (f := fun ix =>
      (lineOf B n E τ ix).account τ.frame (copyBase P HP) x y)
      (fun i hi => account_nonneg hg E (hne hi) x y) hix
    rw [hsum] at hle
    exact hle.trans (le_mul_of_one_le_left hm (le_max_left _ _))

variable (HP) in
omit hg in
/-- A bound of the number of lines of a scale. -/
@[expose] def scaleCount : ℕ := 5 + (HP.m + 1) * (HP.m + 1)

omit hg in
/-- **Few lines have the same scale.** -/
theorem card_offset_le (E : ℕ → Estimates P HP) (S : Finset (LineIx (Fin (HP.m + 1)))) (a : ℕ)
    (z : ℤ) : #{ix ∈ S | lineOffset a (lineOf B n E τ ix).k = z} ≤ scaleCount HP := by
  let k : ℕ := ((a : ℤ) - z / 4).toNat
  have hk {k' : ℕ} (h : lineOffset a k' = z) : k' = k := by
    simp only [lineOffset] at h
    omega
  have hsub : {ix ∈ S | lineOffset a (lineOf B n E τ ix).k = z} ⊆
      ({.direct k, .product k, .neg, .exact k, .tail} : Finset (LineIx (Fin (HP.m + 1)))) ∪
        (univ : Finset (Fin (HP.m + 1) × Fin (HP.m + 1))).image fun q => .copy k q.1 q.2 := by
    intro ix hix
    have h := hk (mem_filter.1 hix).2
    cases ix with
    | direct k' => obtain rfl : k' = k := h
                   simp
    | product k' =>
      have h' : k' = k := by
        rcases hκ : τ.leftKind with _ | κ <;> simp only [lineOf, hκ] at h <;> exact h
      subst h'
      simp
    | copy k' i j => obtain rfl : k' = k := h
                     simp
    | neg => simp
    | exact k' => obtain rfl : k' = k := h
                  simp
    | tail => simp
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine add_le_add ?_ (card_image_le.trans_eq (by simp))
  exact card_le_five

end Lines

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
