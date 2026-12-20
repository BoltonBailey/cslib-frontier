/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.MidpointExtension
import CslibFrontier.Foundations.Geometry.CAT0.MidpointSystemSmoothing
public import CslibFrontier.Foundations.Geometry.CAT0.FlatTable

/-!
# Flatness of minimizing midpoint systems

The proof of Lemma 6.4 of [OpenAI2026HamiltonianPermanent] minimizes variance over
consistent systems. Averaging slices at linked suffixes preserves the system. Equality
of variances then forces almost sure flatness on linked squares. Exchanging blocks
makes the second average admissible even for arbitrary suffixes. A second use of
minimality gives flatness on every square simultaneously in each finite dimension.

## Main results

* `PowerRealizable.exists_flat_linked_grid` gives the finite grids used to extend
  power-realizable tables by a midpoint.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 6.4][OpenAI2026HamiltonianPermanent]
-/

public noncomputable section

open MeasureTheory MeasureTheory.ProbabilityMeasure
  Cslib.ForMathlib.MeasureTheory.ProbabilityMeasure
open scoped BigOperators NNReal

namespace Cslib.CAT0.HadamardClass.MidpointGrid

variable {A : Type*} {M : HadamardClass} {d : A → A → ℝ} {a b : A}

private def termSq {n : ℕ} (p q : FreeMagma (Fin n → Option A)) : C(M.MidpointGrid d a b n, ℝ) :=
  ⟨fun t => t.val p q ^ 2,
    (((continuous_apply q).comp ((continuous_apply p).comp continuous_subtypeVal)).pow 2)⟩

private theorem realization_mul_eq_mid {n : ℕ} {t : M.MidpointGrid d a b n}
    {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y]
    {f : FreeMagma (Fin n → Option A) → Y} (hf : ∀ u v, dist (f u) (f v) = t.val u v)
    (u v : FreeMagma (Fin n → Option A)) : f (u * v) = mid (f u) (f v) := by
  apply eq_mid_of_dist <;> simp only [hf]
  · exact (t.property.2.2 u v).1
  · exact (t.property.2.2 u v).2

private theorem fixBlock_leaf {n j : ℕ} (u : Fin j → Option A)
    (t : M.MidpointGrid d a b (n + j)) (x y : Fin n → Option A) :
    (fixBlock n j u t).val (.of x) (.of y) =
      t.val (.of (suffixWord u x)) (.of (suffixWord u y)) := by
  induction j with
  | zero =>
    have he (z : Fin n → Option A) : suffixWord u z = z := funext fun i => by
      simpa [suffixWord] using Fin.append_right u z i
    simp [fixBlock, he]
  | succ j ih =>
    simp only [fixBlock, ContinuousMap.comp_apply, ih]
    change t.val (.of (Fin.cons (u 0) (suffixWord (Fin.tail u) x)))
      (.of (Fin.cons (u 0) (suffixWord (Fin.tail u) y))) = _
    simp only [← suffixWord_cons, Fin.cons_self_tail]

variable [Fintype A]

omit [Fintype A] in
private theorem integral_reindex [Finite A] {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)}
    (hs : ∀ n, Symmetric (μ n)) {k l : ℕ} (e : Fin l ≃ Fin k) (x y : Fin k → Option A) :
    ∫ t : M.MidpointGrid d a b k, termSq (.of x) (.of y) t ∂(μ k : Measure _) =
    ∫ t : M.MidpointGrid d a b l, termSq (.of (x ∘ e)) (.of (y ∘ e)) t ∂(μ l : Measure _) := by
  have h : l = k := by simpa using Fintype.card_congr e
  subst l
  conv_lhs => rw [← hs k e]
  rw [ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable
    (permute e).continuous.measurable (termSq _ _).continuous.stronglyMeasurable]
  rfl

private def transposeBlocks (j n : ℕ) : Fin (j + n) ≃ Fin (n + j) :=
  let c := finCongr (Nat.add_comm j n)
  (c.trans finAddFlip).trans c

private theorem suffix_transpose {B : Type*} {j n : ℕ} (u : Fin j → B) (z : Fin n → B) :
    suffixWord u z ∘ transposeBlocks j n = suffixWord z u := by
  funext i
  simp only [transposeBlocks, suffixWord, Function.comp_apply, Equiv.trans_apply, finCongr_apply,
    Fin.cast_cast, Fin.cast_refl]
  generalize i.cast (Nat.add_comm j n) = k
  refine Fin.addCases (fun p => ?_) (fun q => ?_) k <;> simp

private theorem expected_suffix_sq
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    {n : ℕ} (j : ℕ) (x y : Fin n → Option A) :
    ∫ t : M.MidpointGrid d a b n, termSq (.of x) (.of y) t ∂(μ n : Measure _) =
      𝔼 u : Fin j → Option A, ∫ t : M.MidpointGrid d a b (j + n),
        termSq (.of (suffixWord x u)) (.of (suffixWord y u)) t
        ∂(μ (j + n) : Measure _) := by
  rw [integral_eq_expect_fixBlock hμ n j (termSq (.of x) (.of y))]
  apply Finset.expect_congr rfl
  intro u _
  have h := integral_reindex (fun k => (hμ k).1) (transposeBlocks j n)
    (suffixWord u x) (suffixWord u y)
  rw [suffix_transpose, suffix_transpose] at h
  convert h using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => congrArg (· ^ 2) (fixBlock_leaf u t x y)

attribute [local instance] instCompactSpaceMidpointGridOfFinite

private theorem integral_expect {X I : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] [Fintype I] (μ : ProbabilityMeasure X)
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∫ x, (𝔼 i, f i x) ∂(μ : Measure X) = 𝔼 i, ∫ x, f i x ∂(μ : Measure X) := by
  simp only [Finset.expect, NNRat.smul_def, integral_const_mul]
  rw [integral_finsetSum _ fun i _ =>
    (hf i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]

private theorem continuous_expect {X I : Type*} [TopologicalSpace X] [Fintype I]
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x => 𝔼 i, f i x) := by
  simp only [Finset.expect, NNRat.smul_def]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => hf i)

private def meanSq {n : ℕ} (μ : ProbabilityMeasure (M.MidpointGrid d a b n))
    (p q : FreeMagma (Fin n → Option A)) : ℝ :=
  ∫ t, termSq p q t ∂(μ : Measure (M.MidpointGrid d a b n))

private theorem variance_eq_expect_meanSq {n : ℕ}
    (μ : ProbabilityMeasure (M.MidpointGrid d a b n)) :
    variance μ = 𝔼 x, 𝔼 y, meanSq μ (.of x) (.of y) := by
  let f (x y : Fin n → Option A) := termSq (M := M) (d := d) (a := a) (b := b) (.of x) (.of y)
  change (∫ t, (𝔼 x, 𝔼 y, f x y t) ∂(μ : Measure _)) = _
  rw [integral_expect μ _ (fun x => continuous_expect _ (fun y => (f x y).continuous))]
  exact Finset.expect_congr rfl fun x _ => integral_expect μ _ fun y => (f x y).continuous

omit [Fintype A] in
/-- The quadrilateral inequality compares squared lengths before and after slicing.
Equality of their means forces the quadrilateral to be flat almost surely. -/
private theorem meanSq_midpoint [Finite A] {n : ℕ} (μ : ProbabilityMeasure (M.MidpointGrid d a b n))
    (p q r s : FreeMagma (Fin n → Option A)) :
    meanSq μ (p * s) (q * r) ≤ (meanSq μ p q + meanSq μ s r) / 2 ∧
    (meanSq μ (p * s) (q * r) = (meanSq μ p q + meanSq μ s r) / 2 →
      ∀ᵐ t ∂(μ : Measure (M.MidpointGrid d a b n)), FlatTable.tableDefect t.val p q r s = 0) := by
  let gap (t : M.MidpointGrid d a b n) :=
    (termSq p q t + termSq s r t) / 2 - termSq (p * s) (q * r) t
  have point (t : M.MidpointGrid d a b n) :
      0 ≤ FlatTable.tableDefect t.val p q r s ∧
        FlatTable.tableDefect t.val p q r s ≤ 4 * gap t := by
    obtain ⟨Y, _, f, hY, hf⟩ := t.property.1
    have := M.cat0 Y hY
    have hq := dist_mid_mid_sq_le_quadDefect (f p) (f q) (f r) (f s)
    have hn := quadDefect_nonneg (f p) (f q) (f r) (f s)
    simp only [← realization_mul_eq_mid hf, quadDefect, hf] at hn hq
    refine ⟨hn, ?_⟩
    simp only [gap, FlatTable.tableDefect, termSq, ContinuousMap.coe_mk]
    linarith only [hq]
  have hn (t) : 0 ≤ gap t := by linarith only [(point t).1, (point t).2]
  have int (u v) : Integrable (termSq u v) (μ : Measure (M.MidpointGrid d a b n)) :=
    (termSq u v).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ∫ t, gap t ∂(μ : Measure _) =
      (meanSq μ p q + meanSq μ s r) / 2 - meanSq μ (p * s) (q * r) := by
    have hadd : Integrable (fun t => (termSq p q t + termSq s r t) / 2)
        (μ : Measure (M.MidpointGrid d a b n)) := by
      simpa only [Pi.add_apply] using ((int p q).add (int s r)).div_const 2
    dsimp only [gap]
    rw [integral_sub hadd (int _ _), integral_div, integral_add (int p q) (int s r)]
    rfl
  refine ⟨by linarith [integral_nonneg (μ := (μ : Measure _)) (f := gap) hn], fun eqn => ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg (f := gap) hn
      ((((int p q).add (int s r)).div_const 2).sub (int _ _))).mp
      (by rwa [eqn, sub_self] at he)] with t ht
  linarith only [show gap t = 0 from ht, (point t).1, (point t).2]

private theorem eq_of_expect_eq {I : Type*} [Fintype I] {f g : I → ℝ}
    (hle : ∀ i, f i ≤ g i) (heq : (𝔼 i, f i) = 𝔼 i, g i) (i : I) : f i = g i := by
  apply (hle i).antisymm
  by_contra! hi
  exact heq.not_lt (Finset.expect_lt_expect (fun k _ => hle k) ⟨i, Finset.mem_univ _, hi⟩)

/-- The square on retained words `x,y` and suffixes `u,v` has zero quadrilateral defect. -/
private def FlatSquare {j n : ℕ} (t : M.MidpointGrid d a b (j + n))
    (x y : Fin n → Option A) (u v : Fin j → Option A) : Prop :=
  FlatTable.tableDefect t.val (.of (suffixWord x u)) (.of (suffixWord y u))
    (.of (suffixWord y v)) (.of (suffixWord x v)) = 0

/-- If averaging along a permutation of uniform settings produces another admissible system,
minimality forces every sampled square to be flat almost surely. -/
private theorem flat_of_permuted_slices
    {μ ν : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)}
    (hμ : μ ∈ M.midpointSystems d a b)
    (hmin : (∀ n, variance (ν n) ≤ variance (μ n)) → ∀ n, variance (ν n) = variance (μ n))
    {j : ℕ} (σ : Equiv.Perm (Fin j → Option A))
    (hν : ∀ n (x y : Fin n → Option A), meanSq (ν n) (.of x) (.of y) =
      𝔼 u, meanSq (μ (j + n))
        (.of (suffixWord x u) * .of (suffixWord x (σ u)))
        (.of (suffixWord y u) * .of (suffixWord y (σ u)))) :
    ∀ n (x y : Fin n → Option A) u, ∀ᵐ t ∂(μ (j + n) : Measure (M.MidpointGrid d a b (j + n))),
      FlatSquare t x y u (σ u) := by
  let V {n : ℕ} (x y : Fin n → Option A) (u : Fin j → Option A) :=
    meanSq (μ (j + n)) (.of (suffixWord x u)) (.of (suffixWord y u))
  let W {n : ℕ} (x y : Fin n → Option A) (u : Fin j → Option A) :=
    meanSq (μ (j + n)) (.of (suffixWord x u) * .of (suffixWord x (σ u)))
      (.of (suffixWord y u) * .of (suffixWord y (σ u)))
  have avg {n} (x y : Fin n → Option A) :
      (𝔼 u, (V x y u + V x y (σ u)) / 2) = meanSq (μ n) (.of x) (.of y) := by
    rw [← Finset.expect_div, Finset.expect_add_distrib,
      Fintype.expect_equiv σ (fun u => V x y (σ u)) (V x y) (fun _ => rfl)]
    dsimp only [V, meanSq]
    rw [expected_suffix_sq hμ j x y]
    ring
  have pt {n} (x y : Fin n → Option A) (u) : W x y u ≤ (V x y u + V x y (σ u)) / 2 :=
    (meanSq_midpoint (μ (j + n)) _ _ _ _).1
  have lexy {n} (x y : Fin n → Option A) :
      meanSq (ν n) (.of x) (.of y) ≤ meanSq (μ n) (.of x) (.of y) :=
    (hν n x y).trans_le <| (Finset.expect_le_expect fun u _ => pt x y u).trans_eq (avg x y)
  have leX {n} (x : Fin n → Option A) :
      (𝔼 y, meanSq (ν n) (.of x) (.of y)) ≤ 𝔼 y, meanSq (μ n) (.of x) (.of y) :=
    Finset.expect_le_expect fun y _ => lexy x y
  have eqV := hmin fun n => by
    rw [variance_eq_expect_meanSq, variance_eq_expect_meanSq]
    exact Finset.expect_le_expect fun x _ => leX x
  intro n x y u
  have he := eqV n
  rw [variance_eq_expect_meanSq, variance_eq_expect_meanSq] at he
  have hxy := eq_of_expect_eq (lexy x) (eq_of_expect_eq leX he x) y
  rw [hν, ← avg] at hxy
  exact (meanSq_midpoint (μ (j + n)) _ _ _ _).2 (eq_of_expect_eq (pt x y) hxy u)

omit [Fintype A] in
private theorem meanSq_weighted_image [Finite A] {I : Type*} [Fintype I] [Nonempty I] {m n : ℕ}
    (S : I → M.MidpointGrid d a b m → M.MidpointGrid d a b n) (hS : ∀ i, Measurable (S i))
    (μ : ProbabilityMeasure (M.MidpointGrid d a b m)) (x y : Fin n → Option A) :
    meanSq (weightedImage _ uniform_sum S μ) (.of x) (.of y) =
      𝔼 i, ∫ t, termSq (.of x) (.of y) (S i t) ∂(μ : Measure _) := by
  unfold meanSq
  rw [integral_weightedImage _ _ _ hS]
  simp [Finset.expect, NNRat.smul_def, ← Finset.mul_sum]

/-- Shared minimization step: any measurable slice family agreeing almost surely with
`suffixMidpointTable` along the transposition `Equiv.swap u v` forces `(x, y; u, v)` to be flat
almost surely. -/
private theorem ae_flatSquare_of_slices [DecidableEq A]
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    (hmin : ∀ ν ∈ M.midpointSystems d a b, (∀ n, variance (ν n) ≤ variance (μ n)) →
      ∀ n, variance (ν n) = variance (μ n))
    {j n : ℕ} (x y : Fin n → Option A) (u v : Fin j → Option A)
    (S : ∀ m, (Fin j → Option A) → M.MidpointGrid d a b (j + m) → M.MidpointGrid d a b m)
    (hSm : ∀ m k, Measurable (S m k))
    (hS : ∀ m k, ∀ᵐ t ∂(μ (j + m) : Measure (M.MidpointGrid d a b (j + m))),
      (S m k t).val = suffixMidpointTable k (Equiv.swap u v k) t) :
    ∀ᵐ t ∂(μ (j + n) : Measure (M.MidpointGrid d a b (j + n))), FlatSquare t x y u v := by
  classical
  let σ := Equiv.swap u v
  let ν (m : ℕ) := weightedImage _ uniform_sum (S m) (μ (j + m))
  have hν : ν ∈ M.midpointSystems d a b := average_mem_of_ae_suffix _ uniform_sum id σ hμ S hS
  have out := flat_of_permuted_slices hμ (hmin ν hν) σ (fun m z w => by
    rw [show ν m = _ from rfl, meanSq_weighted_image _ (hSm m)]
    refine Finset.expect_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [hS m k] with t ht
    exact congrArg (· ^ 2) (congrFun (congrFun ht (.of z)) (.of w)))
  simpa only [σ, Equiv.swap_apply_left] using out n x y u

/-- In any minimizing system a square with linked extra settings is flat almost surely.
For each linked pair, the transposition exchanging its two settings couples uniform marginals
and only averages linked slices. -/
private theorem ae_flatSquare_of_linked
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    (hmin : ∀ ν ∈ M.midpointSystems d a b, (∀ n, variance (ν n) ≤ variance (μ n)) →
      ∀ n, variance (ν n) = variance (μ n))
    {j n : ℕ} (x y : Fin n → Option A) (u v : Fin j → Option A)
    (huv : ∀ i, MidpointLinked a b (u i) (v i)) :
    ∀ᵐ t ∂(μ (j + n) : Measure (M.MidpointGrid d a b (j + n))), FlatSquare t x y u v := by
  classical
  have linked (k : Fin j → Option A) (i) : MidpointLinked a b (k i) (Equiv.swap u v k i) := by
    simp only [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact h1 ▸ huv i
    · exact h2 ▸ (huv i).symm
    · exact .refl _
  exact ae_flatSquare_of_slices hμ hmin x y u v
    (fun m k => linkedSuffixAverage (M := M) (d := d) (n := m) k (Equiv.swap u v k) (linked k))
    (fun _ k => (linkedSuffixAverage k _ (linked k)).continuous.measurable)
    fun _ k => Filter.Eventually.of_forall fun t =>
      funext fun p => funext (linkedSuffixAverage_apply k _ (linked k) t p)

omit [Fintype A] in
private theorem ae_defect_reindex [Finite A] {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)}
    (hs : ∀ n, Symmetric (μ n)) {k l : ℕ} (e : Fin l ≃ Fin k)
    (p q r s : Fin k → Option A)
    (h : ∀ᵐ t ∂(μ k : Measure (M.MidpointGrid d a b k)),
      FlatTable.tableDefect t.val (.of p) (.of q) (.of r) (.of s) = 0) :
    ∀ᵐ t ∂(μ l : Measure (M.MidpointGrid d a b l)),
      FlatTable.tableDefect t.val (.of (p ∘ e)) (.of (q ∘ e)) (.of (r ∘ e)) (.of (s ∘ e)) = 0 := by
  have he : l = k := by simpa using Fintype.card_congr e
  subst l
  rw [← hs k e, ProbabilityMeasure.toMeasure_map] at h
  exact ae_of_ae_map (permute e).continuous.measurable.aemeasurable h

/-- The second averaging step preserves all prescribed distances almost surely, even when
the suffix settings are unlinked. The linked flatness conclusion is applied after interchanging
the retained block and the extra block. -/
private theorem ae_suffixMidpointTable_mem
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    (hmin : ∀ ν ∈ M.midpointSystems d a b, (∀ n, variance (ν n) ≤ variance (μ n)) →
      ∀ n, variance (ν n) = variance (μ n))
    (j n : ℕ) (u v : Fin j → Option A) :
    ∀ᵐ t ∂(μ (j + n) : Measure (M.MidpointGrid d a b (j + n))),
      suffixMidpointTable u v t ∈ M.midpointTermTables (M.midpointPowerTables d a b n) := by
  have flat (x y : Fin n → Option A) : ∀ᵐ t ∂(μ (j + n) : Measure (M.MidpointGrid d a b (j + n))),
      (∀ i, MidpointLinked a b (x i) (y i)) →
      FlatTable.tableDefect t.val (.of (suffixWord x u)) (.of (suffixWord x v))
        (.of (suffixWord y v)) (.of (suffixWord y u)) = 0 := by
    by_cases hxy : ∀ i, MidpointLinked a b (x i) (y i)
    · exact (ae_defect_reindex (fun k => (hμ k).1) (transposeBlocks j n) _ _ _ _
        (ae_flatSquare_of_linked hμ hmin u v x y hxy)).mono fun t ht _ => by
          simpa only [suffix_transpose] using ht
    · exact Filter.Eventually.of_forall fun _ h => (hxy h).elim
  filter_upwards [ae_all_iff.mpr fun x => ae_all_iff.mpr (flat x)] with t ht
  obtain ⟨Y, _, f, hY, hf⟩ := t.property.1
  have := M.cat0 Y hY
  let p (x : Fin n → Option A) (k : Fin j → Option A) := FreeMagma.of (suffixWord x k)
  apply pullMidpointTable_mem t.property
  refine ⟨t.property.1.comp (fun x => p x u * p x v), fun x y hxy => ?_⟩
  have hflat : quadDefect (f (p x u)) (f (p x v)) (f (p y v)) (f (p y u)) = 0 := by
    simpa only [quadDefect, hf, p, FlatTable.tableDefect] using ht x y hxy
  have linked : ∀ i, MidpointLinked a b (suffixWord x u i) (suffixWord y u i) := fun i => by
    simp only [suffixWord, Function.comp_apply]
    generalize i.cast (Nat.add_comm j n) = k
    refine Fin.addCases (fun z => by simpa using hxy z)
      (fun _ => by simpa using MidpointLinked.refl _) k
  have self (z : Option A) : midpointLinkLength d a b z z = 0 :=
    midpointLinkLength_self_of_mem zero_lt_one (μ 1).nonempty.some.property.2.1 z
  have len : powTable (midpointLinkLength d a b) (j + n) (suffixWord x u) (suffixWord y u) =
      powTable (midpointLinkLength d a b) n x y := congrArg Real.sqrt <|
    (Equiv.sum_comp (finCongr (Nat.add_comm j n)) (fun i =>
      midpointLinkLength d a b (Fin.append x u i) (Fin.append y u i) ^ 2)).trans
      (by simp [Fin.sum_univ_add, self])
  change t.val (p x u * p x v) (p y u * p y v) = _
  rw [← hf, realization_mul_eq_mid hf, realization_mul_eq_mid hf]
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp <| by
    rw [dist_sq_midpoint_slices_of_flat hflat, hf,
      show t.val (p x u) (p y u) = _ from t.property.2.1.2 _ _ linked, len]
    rfl

/-- The second averaging argument of Lemma 6.4. Every square in a minimizing system is
flat almost surely. The unlinked slice maps take admissible values on a set of full measure. -/
private theorem ae_flatSquare
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    (hmin : ∀ ν ∈ M.midpointSystems d a b, (∀ n, variance (ν n) ≤ variance (μ n)) →
      ∀ n, variance (ν n) = variance (μ n))
    {j n : ℕ} (x y : Fin n → Option A) (u v : Fin j → Option A) :
    ∀ᵐ t ∂(μ (j + n) : Measure (M.MidpointGrid d a b (j + n))), FlatSquare t x y u v := by
  classical
  let K (m : ℕ) := M.midpointTermTables (M.midpointPowerTables d a b m)
  choose R hmR hR using fun m =>
    (isCompact_midpointTermTables M
      (isCompact_midpointPowerTables M d a b m)).isClosed.measurableSet.exists_measurable_proj
      ⟨(μ m).nonempty.some.val, (μ m).nonempty.some.property⟩
  exact ae_flatSquare_of_slices hμ hmin x y u v
    (fun m k t => R m (suffixMidpointTable k (Equiv.swap u v k) t))
    (fun m _ => (hmR m).comp
      ((continuous_pullMidpointTable _).comp continuous_subtypeVal).measurable)
    fun m k => (ae_suffixMidpointTable_mem hμ hmin j m k (Equiv.swap u v k)).mono
      fun t ht => congrArg Subtype.val (hR m ⟨_, ht⟩)

private theorem ae_piecewise_flat
    {μ : ∀ n, ProbabilityMeasure (M.MidpointGrid d a b n)} (hμ : μ ∈ M.midpointSystems d a b)
    (hmin : ∀ ν ∈ M.midpointSystems d a b, (∀ n, variance (ν n) ≤ variance (μ n)) →
      ∀ n, variance (ν n) = variance (μ n))
    {s : ℕ} (J S : Finset (Fin s)) (u v w y : Fin s → Option A) :
    ∀ᵐ t ∂(μ s : Measure (M.MidpointGrid d a b s)), FlatTable.tableDefect t.val
      (.of (J.piecewise u w)) (.of (J.piecewise u (S.piecewise y w)))
      (.of (J.piecewise v (S.piecewise y w))) (.of (J.piecewise v w)) = 0 := by
  classical
  let C := {i : Fin s // i ∉ J}
  let E := {i : Fin s // ¬ i ∉ J}
  let n := Fintype.card C
  let j := Fintype.card E
  let e₀ := (Equiv.sumCompl (fun i : Fin s => i ∉ J)).symm
  let e₁ := (Fintype.equivFin C).sumCongr (Fintype.equivFin E)
  let e := ((e₀.trans e₁).trans finSumFinEquiv).trans (finCongr (Nat.add_comm n j))
  let r (z : Fin s → Option A) : Fin n → Option A := fun i => z ((Fintype.equivFin C).symm i).val
  let k (z : Fin s → Option A) : Fin j → Option A := fun i => z ((Fintype.equivFin E).symm i).val
  have split (z z' : Fin s → Option A) : suffixWord (r z) (k z') ∘ e = J.piecewise z' z :=
    funext fun i => by by_cases hi : i ∈ J <;> simp [e, e₀, e₁, r, k, suffixWord, n, j, hi]
  simpa only [split] using ae_defect_reindex (fun m => (hμ m).1) e _ _ _ _
    (ae_flatSquare hμ hmin (r w) (r (S.piecewise y w)) (k u) (k v))

omit [Fintype A] in
/-- In every finite dimension there is a flat grid realizing exactly the prescribed linked
distances. All disjoint-block square identities hold in the same realization. -/
theorem _root_.Cslib.CAT0.HadamardClass.PowerRealizable.exists_flat_linked_grid
    [Finite A] (h : M.PowerRealizable d) (a b : A) (s : ℕ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (f : (Fin s → Option A) → Y) (hY : M.Mem Y),
      letI := M.cat0 Y hY
      FlatTable.IsFlat f ∧ ∀ x y, (∀ i, MidpointLinked a b (x i) (y i)) →
        dist (f x) (f y) = powTable (midpointLinkLength d a b) s x y := by
  let := Fintype.ofFinite A
  obtain ⟨μ, hμ, _, hmin⟩ := h.exists_minimizing_midpointSystem a b
  have allFlat : ∀ᵐ t ∂(μ s : Measure (M.MidpointGrid d a b s)),
      ∀ (J S : Finset (Fin s)), Disjoint J S → ∀ (u v w y : Fin s → Option A),
        FlatTable.tableDefect t.val (.of (J.piecewise u w)) (.of (J.piecewise u (S.piecewise y w)))
          (.of (J.piecewise v (S.piecewise y w))) (.of (J.piecewise v w)) = 0 := by
    simp only [ae_all_iff]
    intro J S _ u v w y
    exact ae_piecewise_flat hμ hmin J S u v w y
  obtain ⟨t, hflat⟩ := allFlat.exists
  obtain ⟨Y, _, f, hY, hf⟩ := t.property.1
  refine ⟨Y, inferInstance, fun x => f (.of x), hY, ?_, ?_⟩
  · intro J S hJS u v w y
    simpa only [quadDefect, hf, FlatTable.tableDefect] using hflat J S hJS u v w y
  · intro x y hxy
    exact (hf _ _).trans (t.property.2.1.2 x y hxy)

end Cslib.CAT0.HadamardClass.MidpointGrid
