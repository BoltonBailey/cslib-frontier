/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowStep
public import CslibFrontier.Computability.LogSpaceDerandomization.TrueSampleMeans
import CslibFrontier.Foundations.Probability.CoordinateFactorization

/-!
# True tables of dense tasks

The true table of a dense task is a sparse random table whose conditional mean is a function of an
exact matrix. Its denominator is the mean of the preparation, which is the same table with another
function of the entries.

The dense table normalizes by a conditional mean over environments.
`mainTruth_eq_denseAtom` reduces this mean to the terminal frame of the dense atom.

## Main definitions

* `rankOf`: the rank of a row of a matrix among the retained terminals.
* `prepTruth`, `mainTruth`: the true preparation and the true table.

## Main results

* `expect_pair`: the mean of a function of the source frame and the terminal frame.
* `mean_mask_change`: conditional means over a wider terminal mask.
* `lineScale_mul_mean_mask`: the account of a deterministic table on a terminal mask.
* `prepTruth_eq`: the true preparation by a row function.
* `lineScale_mul_mean_mainTruth`: the true account of a dense line.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 5.2 and Lemma 5.1, for the tables, and Section 7.2 and Lemma 7.1, for their accounts
  (preprint, not peer reviewed).
-/

public section

open Cslib.ForMathlib.Finset (expect_mul_dens_div_of_subset)

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow NormalizedMoments
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

/-! ### Conditional means -/

/-- The terminal mask of exponent `k`, as a condition on the terminal frame. -/
@[expose] def RowFrame.mask (F : RowFrame P J) (D : ZMod P) (k : ℕ) (A : FrameChannel P 4 1)
    (y : ZMod P) : Prop :=
  frameRetains P 4 (side P k) A (CopyPadding.identifier D F.st y)

open Classical in
private theorem frame_nonempty (k : ℕ) (a : ZMod P) :
    ({A : FrameChannel P 4 1 | frameRetains P 4 (side P k) A a} : Finset _).Nonempty := by
  have h := dens_frame (side_le P k) a
  have hpos : (0 : ℝ) < ((side P k : ℕ) / P : ℝ) ^ 4 := gridMass_pos k
  rw [← h] at hpos
  exact dens_pos.1 (by exact_mod_cast hpos)

open Classical in
theorem RowFrame.mask_nonempty (F : RowFrame P J) (D : ZMod P) (k : ℕ) (y : ZMod P) :
    ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)).Nonempty := by
  obtain ⟨A, hA⟩ := frame_nonempty k (CopyPadding.identifier D F.st y)
  exact ⟨A, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2⟩⟩

/-- The source mask, as a condition on the source frame. -/
@[expose] def RowFrame.smask (F : RowFrame P J) (D : ZMod P) (A : FrameChannel P 4 1)
    (x : ZMod P) : Prop :=
  frameRetains P 4 (side P F.u) A (CopyPadding.identifier D F.ss x)

open Classical in
theorem RowFrame.smask_nonempty (F : RowFrame P J) (D : ZMod P) (x : ZMod P) :
    ({A | F.smask D A x} : Finset (FrameChannel P 4 1)).Nonempty := by
  obtain ⟨A, hA⟩ := frame_nonempty F.u (CopyPadding.identifier D F.ss x)
  exact ⟨A, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2⟩⟩

open Classical in
/-- The density of a terminal mask, in one frame. -/
theorem dens_mask (F : RowFrame P J) (D : ZMod P) (k : ℕ) (y : ZMod P) :
    (dens ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)) : ℝ) = gridMass P k := by
  unfold gridMass
  rw [← dens_frame (side_le P k) (CopyPadding.identifier D F.st y)]
  congr 2
  ext A
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

open Classical in
/-- The density of the environments that retain a source and a terminal. -/
theorem dens_pair (F : RowFrame P J) (D : ZMod P) (k : ℕ) (x y : ZMod P) :
    (dens ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)) : ℝ) =
      gridMass P F.u * gridMass P k := by
  have h := independent (P := P) F.source F.terminal F.ne.symm (side P F.u) (side P k)
    (CopyPadding.identifier D F.ss x) (CopyPadding.identifier D F.st y)
  have h₁ := dens_frame (side_le P F.u) (CopyPadding.identifier D F.ss x)
  have h₂ := dens_frame (side_le P k) (CopyPadding.identifier D F.st y)
  have h' := congrArg (NNRat.cast : ℚ≥0 → ℝ) h
  rw [NNRat.cast_mul] at h'
  unfold gridMass
  rw [← h₁, ← h₂]
  convert h' using 2
  congr 1
  ext A
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

open Classical in
/-- Some environment retains a source and a terminal. -/
theorem pair_nonempty (F : RowFrame P J) (D : ZMod P) (k : ℕ) (x y : ZMod P) :
    ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)).Nonempty := by
  have h : (0 : ℝ) < dens ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)) := by
    rw [dens_pair]
    exact mul_pos (gridMass_pos _) (gridMass_pos _)
  exact dens_pos.1 (by exact_mod_cast h)

open Classical in
/-- **A wider terminal mask.** A table that vanishes off the mask of exponent `t`, read in a row of
exponent `a`, at a scale `k` with `t = max a k`. -/
theorem mean_mask_change (F : RowFrame P J) (D : ZMod P) {a k t : ℕ} (hat : t = max a k)
    (T : Environment P J → ZMod P → ZMod P → ℝ) (hT : ∀ σ x y, ¬F.Y D t σ y → T σ x y = 0)
    (x y : ZMod P) : lineScale P a k * conditionalTableMean (F.X D) (F.Y D a) T x y =
      rate k / rate a * conditionalTableMean (F.X D) (F.Y D t) T x y := by
  have hsub : ({σ | F.X D σ x ∧ F.Y D t σ y} : Finset (Environment P J)) ⊆
      ({σ | F.X D σ x ∧ F.Y D a σ y} : Finset (Environment P J)) := fun σ hσ => by
    obtain ⟨-, hx, hy⟩ := mem_filter.1 hσ
    exact mem_filter.2 ⟨mem_univ _, hx,
      NormalizedMoments.retainedMask_mono (hat ▸ le_max_left _ _) hy⟩
  have h := expect_mul_dens_div_of_subset hsub (pair_nonempty F D t x y) (fun σ => T σ x y)
    fun σ hσ hσ' => hT σ x y fun hy => hσ' (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ).2.1, hy⟩)
  rw [dens_pair, dens_pair, ← mul_expect] at h
  have hu := (gridMass_pos (P := P) F.u).ne'
  rw [mul_div_mul_left _ _ hu] at h
  unfold conditionalTableMean
  rw [lineScale, ← hat, mul_assoc, h]

open Classical in
/-- The account of a deterministic table on a terminal mask. -/
theorem lineScale_mul_mean_mask (F : RowFrame P J) (D : ZMod P) {a k t : ℕ} (hat : t = max a k)
    (T : ZMod P → ZMod P → ℝ) (x y : ZMod P) :
    lineScale P a k * conditionalTableMean (F.X D) (F.Y D a)
      (fun σ x y => if F.Y D t σ y then T x y else 0) x y = rate k / rate a * T x y := by
  rw [mean_mask_change F D hat _ fun σ x y hy => ite_eq_right hy, conditionalTableMean,
    expect_congr rfl fun σ hσ => by rw [ite_eq_left (mem_filter.1 hσ).2.2]]
  exact congrArg _ (expect_const (M := ℝ) (pair_nonempty F D t x y) _)

open Classical in
/-- The mean of a function of the source frame and the terminal frame, under conditions on both. -/
theorem expect_pair (F : RowFrame P J) (D : ZMod P) (k : ℕ)
    (f : FrameChannel P 4 1 → FrameChannel P 4 1 → ℝ) (x y : ZMod P) :
    𝔼 σ ∈ ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)),
      f (σ F.source) (σ F.terminal) =
      𝔼 p ∈ ({A | F.smask D A x} : Finset (FrameChannel P 4 1)) ×ˢ
        ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)), f p.1 p.2 := by
  rw [expect_product' _ _ f]
  refine (expect_pi_split_filter F.ne (fun A => F.smask D A x) (fun A => F.mask D k A y)
    fun rest => f (rest ⟨F.source, F.ne⟩)).trans ?_
  exact expect_pi_eval_filter F.source (fun A => F.smask D A x) fun A =>
    𝔼 A' ∈ ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)), f A A'

open Classical in
private theorem expect_terminal (F : RowFrame P J) (D : ZMod P) (k : ℕ)
    (f : FrameChannel P 4 1 → ℝ) (x y : ZMod P) :
    𝔼 σ ∈ ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)), f (σ F.terminal) =
      𝔼 A ∈ ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)), f A := by
  rw [expect_pair F D k fun _ => f, expect_product' _ _ fun _ => f]
  exact expect_const (M := ℝ) (F.smask_nonempty D x) _

/-! ### Dense tables -/

open Classical in
/-- The rank of the row `x` of `G` in units of the rate, among the retained terminals. -/
@[expose] noncomputable def rankOf (F : RowFrame P J) (D : ZMod P) (K : ℕ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x : ZMod P) : ℝ :=
  kthLargest K {z | F.Y D F.a σ z} fun z => G x z / rate F.a

open Classical in
/-- The dense atom preparation on the terminals retained by the rank frame of `σ`. -/
@[expose] noncomputable def prepTruth (F : RowFrame P J) (D : ZMod P) (K : ℕ) (h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  atomPrep h ρ K (rate F.a) G {z | F.Y D F.a σ z} x y

open Classical in
/-- The true table of a dense task [OpenAI2026LogSpace, (5.11)]. -/
@[expose] noncomputable def mainTruth (F : RowFrame P J) (D : ZMod P) (K : ℕ) (φ h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  if F.Y D F.t σ y then φ (G x y / rate F.a) * ρ (rankOf F D K G σ x) /
    clip (conditionalTableMean (F.X D) (F.Y D F.t) (prepTruth F D K h ρ G) x y) else 0

open Classical in
/-- The order statistic of the exact two-signal row at column zero is the rank used in truth. -/
theorem firstRank_target (F : RowFrame P J) (D : ZMod P) (K : ℕ)
    (G q : Matrix (ZMod P) (ZMod P) ℝ) (ζ : ℝ) (σ : Environment P J) (x : ZMod P) :
    firstRank {z | F.Y D F.a σ z} K 0
      (twoSignalTarget F.terminal (side P F.t) D F.st F.a G q ζ σ x) = rankOf F D K G σ x := by
  unfold firstRank rankOf
  rw [max_eq_right kthLargest_nonneg]
  rfl

/-- The true preparation is that of its row function. -/
theorem prepTruth_eq (F : RowFrame P J) (D : ZMod P) (K : ℕ) (h ρ : ℝ → ℝ) (ζ : ℝ)
    (G q : Matrix (ZMod P) (ZMod P) ℝ) :
    prepTruth F D K h ρ G = trueRowTable F D K ζ (fun d _ r => h d * ρ r) G q := by
  funext σ x y
  have hr := firstRank_target F D K G q ζ σ x
  simp only [trueRowTable, hr, prepTruth, atomPrep, rowGate, rankOf]

open Classical in
private theorem mean_prepTruth (F : RowFrame P J) (D : ZMod P) (K : ℕ) (h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (k : ℕ) (x y : ZMod P) :
    conditionalTableMean (F.X D) (F.Y D k) (prepTruth F D K h ρ G) x y =
      atomNormalizer (F.mask D F.a) (F.mask D k) h ρ K (rate F.a) G x y :=
  expect_terminal F D k (fun A => atomPrep h ρ K (rate F.a) G {w | F.mask D F.a A w} x y) x y

open Classical in
/-- The frame part of a true table is that of a dense atom. -/
theorem mainTruth_eq_denseAtom (F : RowFrame P J) (D : ZMod P) (K : ℕ) (φ h ρ : ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x y : ZMod P) :
    mainTruth F D K φ h ρ G σ x y = denseAtom (F.mask D F.a) (F.mask D F.t)
      φ h ρ K (rate F.a) G (σ F.terminal) x y := by
  unfold mainTruth denseAtom
  rw [mean_prepTruth]
  rfl

open Classical in
/-- Bound joint terminal retention at distinct vertices by the count retaining the usage vertex. -/
theorem pair_count (F : RowFrame P J) {D : ZMod P} (hD : D ≠ 0) {Hz : Horizon P}
    (hk : F.a ≤ Hz.maxExponent) (k : ℕ) {w y : ZMod P} (hwy : w ≠ y) :
    (#({A | F.mask D k A y ∧ F.mask D F.a A w} : Finset (FrameChannel P 4 1)) : ℝ) ≤
      32 * rate F.a * #({A | F.mask D k A y} : Finset (FrameChannel P 4 1)) := by
  refine card_filter_and_le_of_dens_le ?_
  convert frame_pair_density Hz hk (side P k) (side_le P k)
    ((CopyPadding.identifier_injective hD F.st).ne hwy) using 5 <;> exact Iff.rfl

/-- What a dense task needs for its mean: the threshold of the rank gate and the bounds of the
rows of the matrix. -/
structure DenseLaw {V : Type*} [Fintype V] (K : ℕ) (φ h ρ : ℝ → ℝ) (G : Matrix V V ℝ) (Mass : ℝ) :
    Prop where
  φh : ∀ d, φ d ≠ 0 → h d = 1
  ρ0 : ∀ r, 0 ≤ ρ r
  ρ1 : ∀ r, ρ r ≤ 1
  gate : ∃ η > 0, (∀ r, r ≤ η → ρ r = 1) ∧ 2 * (1 + 32 * Mass / η) ≤ K
  nonneg : ∀ x y, 0 ≤ G x y
  mass : ∀ x, ∑ y, G x y ≤ Mass

open Classical in
/-- **The true account of a dense line.** The child of exponent `F.a` is read in a row of exponent
`a`, on the narrower of both terminal masks. -/
theorem lineScale_mul_mean_mainTruth (F : RowFrame P J) {D : ZMod P} (hD : D ≠ 0) (Hz : Horizon P)
    (hk : F.a ≤ Hz.maxExponent) {a K : ℕ} (hat : F.t = max a F.a) {φ h ρ : ℝ → ℝ}
    {G : Matrix (ZMod P) (ZMod P) ℝ} {Mass : ℝ} (H : DenseLaw K φ h ρ G Mass) (x y : ZMod P) :
    lineScale P a F.a * conditionalTableMean (F.X D) (F.Y D a) (mainTruth F D K φ h ρ G) x y =
      rate F.a / rate a * φ (G x y / rate F.a) := by
  obtain ⟨η, hη, hρη, hK⟩ := H.gate
  have hmean : conditionalTableMean (F.X D) (F.Y D a) (mainTruth F D K φ h ρ G) x y =
      𝔼 A ∈ ({A | F.mask D a A y} : Finset (FrameChannel P 4 1)),
        denseAtom (F.mask D F.a) (F.mask D F.t) φ h ρ K (rate F.a) G A x y := by
    rw [← expect_terminal F D a]
    exact expect_congr rfl fun σ _ => mainTruth_eq_denseAtom F D K φ h ρ G σ x y
  have hatom := expect_denseAtom_change_usage (Y := F.mask D F.a) (Ya := F.mask D a)
    (Yt := F.mask D F.t) (k := φ) (h := h) (ρ := ρ) (K := K) (b := rate F.a) (G := G) (x := x)
    (y := y) (fun A hA => mem_retentionBox.2 fun i => (mem_retentionBox.1 hA i).trans_le
      (side_anti (hat ▸ le_max_left _ _))) (F.mask_nonempty D F.t y) H.φh H.ρ0 H.ρ1 hη hρη
    (rate_pos _) (H.nonneg x) (H.mass x) (by norm_num) hK fun w hwy => pair_count F hD hk F.t hwy
  rw [hmean, lineScale, ← hat]
  rw [dens_mask, dens_mask, ← mul_expect] at hatom
  calc _ = (rate a)⁻¹ * (rate F.a * (gridMass P a / gridMass P F.t) *
        𝔼 A ∈ ({A | F.mask D a A y} : Finset (FrameChannel P 4 1)),
          denseAtom (F.mask D F.a) (F.mask D F.t) φ h ρ K (rate F.a) G A x y) := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hatom, div_eq_mul_inv]; ring

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
