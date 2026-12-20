/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredGoodCoordinates
public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredNormalizationWeights
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.FiniteMarkov
import CslibFrontier.Probability.PMF.Union

/-!
# Common alignment and normalization coordinates

The weighted normalization losses become conditional means on a coordinate where the
two-anchor win probability remains at least half the overall win probability. A single
finite Markov bound controls both ratio losses and the possible drop in win probability.
Intersecting with the alignment set produces common coordinates for the two analyses.
These are the good-coordinate steps of
[Bavarian, Vidick and Yuen, Lemmas 5.12 and 5.17][BavarianVidickYuen2022]
(arXiv:1509.07466v2, §§5.2–5.4, printed pp. 22 and 28–31).

The same coordinates can also control the statistical cost of conditioning on two anchors.

## Main results

* `exists_good_normalization_coordinates`: positive two-anchor win mass and both
  conditional squared ratio bounds.
* `exists_good_alignment_normalization_coordinates`: three unitary families and one
  set on which the alignment and normalization estimates hold together.
* `exists_good_conditioned_alignment_coordinates`: transport all three alignment
  bounds to the same winning two-anchor law as the normalization bounds.
-/

public section

namespace Cslib.PCP.AnchoredDependency

open Cslib.Probability.PMF
open Matrix Finset
open ParallelRepetition (Revealed)
open scoped unitInterval Cslib.Probability.PMF

variable {X Y A B ι κ : Type*} {n m : ℕ}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (C : Finset (Fin n)) (G : TwoProverGame X Y A B) (α : I)

local notation "Free" => {i : Fin n // i ∉ C}
local notation "Info" => Revealed (Option X) (Option Y) C
local notation "Label" => (Info × ((C → A) × (C → B)))
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

/-- Failure probability for the remaining-transcript statistical-distance threshold. -/
@[expose] noncomputable def anchorRestFailureBound (α : I) (m answers : ℕ) (p ξ : ℝ) : ℝ :=
  let w := (α : ℝ) ^ 2 / 2
  let ε₁ := Real.sqrt (m * Real.log (1 / p) / 2)
  let ε₂ := Real.sqrt (m * Real.log (answers / p) / 2)
  (w * ε₁ + (1 + w) * (2 * ε₁ + ε₂)) / ((m : ℝ) * (w * ξ))

/-- Estimate for the probability of missing a good normalization coordinate. -/
@[expose] noncomputable def anchorNormalizationFailureBound
    (α : I) (m answers : ℕ) (p η : ℝ) : ℝ :=
  let w := (α : ℝ) ^ 2 / 2
  let ε₁ := Real.sqrt (m * Real.log (1 / p) / 2)
  let ε₂ := Real.sqrt (m * Real.log (answers / p) / 2)
  let B := p * ((2 * w + 1 / 2) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂)))
  ((α : ℝ) * η * (p * ε₁ / 2) + (2 * (α : ℝ) + 1) * B) /
    ((m : ℝ) * (w * (α : ℝ) * η * (p / 2)))

/-- At a good coordinate the two-anchor win probability is positive, and the
ordinary and noisy conditional squared norm-ratio losses meet the same threshold. -/
@[expose] def AnchorNormalizationAt (S : RepeatedStrategy) (j : Free) (p η : ℝ) : Prop :=
  let p₀ := anchorWinProbability G α C S j
  p / 2 ≤ p₀ ∧ 0 < p₀ ∧
    restNormalizationRatioLoss G α C S j / p₀ ≤ η ∧
    leftNoisyNormalizationRatioLoss G α C S j / p₀ ≤ η

/-- The ordinary and noisy ratios admit a common conditional error bound, at
coordinates where two-anchor conditioning retains at least half the overall win mass.
The threshold `η` bounds the expected squared errors. -/
theorem exists_good_normalization_coordinates [NeZero m]
    (S : RepeatedStrategy) (e : Fin m ≃ Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ)) {η : ℝ} (hη : 0 < η) :
    let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
    ∃ good : Finset (Fin m),
      ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ good}).toReal ≤
        anchorNormalizationFailureBound α m (Fintype.card (C → A × B)) p η ∧
      ∀ i ∈ good, AnchorNormalizationAt C G α S (e i) p η := by
  classical
  intro p
  let w := (α : ℝ) ^ 2 / 2
  let f (i : Fin m) := w * (α : ℝ) *
    (η * |p - anchorWinProbability G α C S (e i)| +
      restNormalizationRatioLoss G α C S (e i) + leftNoisyNormalizationRatioLoss G α C S (e i))
  let good := univ.filter fun i => f i ≤ w * (α : ℝ) * η * (p / 2)
  have hcard : Fintype.card Free = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  have hp : 0 < p := (toOuterMeasure_toReal_pos_iff _ _).mpr hs
  have hwa : 0 < w * (α : ℝ) := by positivity
  have hor (i : Fin m) : 0 ≤ restNormalizationRatioLoss G α C S (e i) :=
    weightedAnchorRestScore_nonneg G α C S (e i) _ fun _ _ => sq_nonneg _
  have hno (i : Fin m) : 0 ≤ leftNoisyNormalizationRatioLoss G α C S (e i) :=
    weightedAnchorRestScore_nonneg G α C S (e i) _ fun _ _ => sq_nonneg _
  have hdev := sum_abs_anchorWinProbability_sub_le G α C S hs
  have hOrd := sum_restNormalizationRatioLoss_le G α C S hs
  have hNoisy := sum_leftNoisyNormalizationRatioLoss_le G α C S hs
  dsimp only at hdev hOrd hNoisy
  rw [hcard, ← e.sum_comp (fun j => |p - anchorWinProbability G α C S j|)] at hdev
  rw [hcard, ← e.sum_comp (restNormalizationRatioLoss G α C S)] at hOrd
  rw [hcard, ← e.sum_comp (leftNoisyNormalizationRatioLoss G α C S)] at hNoisy
  refine ⟨good, ?_, fun i hi => ?_⟩
  · simpa only [anchorNormalizationFailureBound, Fintype.card_fin] using
      uniform_compl_finset_le_of_sum good f (by positivity)
        (fun i => mul_nonneg hwa.le
          (by nlinarith [hor i, hno i, abs_nonneg (p - anchorWinProbability G α C S (e i))]))
        (fun i hi => le_of_lt
          (by simpa only [good, mem_filter, mem_univ, true_and, not_le] using hi))
        (by
          simp only [f, ← mul_sum, sum_add_distrib]
          dsimp only [w] at hOrd hNoisy ⊢
          nlinarith [mul_le_mul_of_nonneg_left hdev (show 0 ≤ (α : ℝ) * η / 2 by positivity),
            mul_le_mul_of_nonneg_left hOrd hα.le])
  · have hh : η * |p - anchorWinProbability G α C S (e i)| +
        restNormalizationRatioLoss G α C S (e i) + leftNoisyNormalizationRatioLoss G α C S (e i) ≤
        η * (p / 2) :=
      le_of_mul_le_mul_left (by simpa only [f, mul_assoc] using (mem_filter.mp hi).2) hwa
    have hlower : p / 2 ≤ anchorWinProbability G α C S (e i) := by
      nlinarith only [hh, hη, hor i, hno i, le_abs_self (p - anchorWinProbability G α C S (e i))]
    have hpos : 0 < anchorWinProbability G α C S (e i) := by linarith only [hp, hlower]
    refine ⟨hlower, hpos, (div_le_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩ <;>
      nlinarith only [hh, hlower, hη, hor i, hno i,
        abs_nonneg (p - anchorWinProbability G α C S (e i))]

private theorem uniform_compl_inter_le [NeZero m] [DecidableEq (Fin m)]
    (a b : Finset (Fin m)) {u v : ℝ}
    (ha : ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ a}).toReal ≤ u)
    (hb : ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ b}).toReal ≤ v) :
    ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ a ∩ b}).toReal ≤ u + v :=
  (toOuterMeasure_toReal_le_add (uniformOfFintype (Fin m)) (E := {i | i ∉ a ∩ b})
    (s := {i | i ∉ a}) (t := {i | i ∉ b})
    fun _ hi => not_and_or.mp fun h => hi (mem_inter.mpr h)).trans (add_le_add ha hb)

/-- All three alignments and both conditional normalization ratios hold on the
same set of unchecked coordinates. The failure bound adds the two estimates. -/
theorem exists_good_alignment_normalization_coordinates [NeZero m]
    (S : RepeatedStrategy) (e : Fin m ≃ Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ)) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let Q := T.filter W hs
    let p := (T.toOuterMeasure W).toReal
    let answers := Fintype.card (C → A × B)
    ∃ (VA : Fin m → Label → Option X → Matrix ι ι ℂ)
      (VB VAB : Fin m → Label → Option Y → Matrix κ κ ℂ) (good : Finset (Fin m)),
      (∀ i t x, VA i t x ∈ unitaryGroup ι ℂ) ∧
      (∀ i t y, VB i t y ∈ unitaryGroup κ ℂ) ∧
      (∀ i t y, VAB i t y ∈ unitaryGroup κ ℂ) ∧
      ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ good}).toReal ≤
        anchorAlignmentFailureBound α m answers p τ +
          anchorNormalizationFailureBound α m answers p η ∧
      ∀ i ∈ good, AnchorAlignmentAt C G α S Q e VA VB VAB i τ ∧
        AnchorNormalizationAt C G α S (e i) p η := by
  classical
  intro T W Q p answers
  obtain ⟨VA, VB, VAB, a, hVA, hVB, hVAB, ha, hA⟩ :=
    exists_good_alignment_coordinates C G α S e hs hα hτ
  obtain ⟨b, hb, hB⟩ := exists_good_normalization_coordinates C G α S e hs hα hη
  exact ⟨VA, VB, VAB, a ∩ b, hVA, hVB, hVAB, uniform_compl_inter_le a b ha hb,
    fun i hi => ⟨hA i (mem_inter.mp hi).1, hB i (mem_inter.mp hi).2⟩⟩

/-- Common good coordinates for the winning two-anchor law. Each alignment error
increases by at most `2 * ξ` from the change of law, and both normalization bounds
keep their threshold `η`. This combines the good-coordinate selection in
[Bavarian, Vidick and Yuen, §5.4, equations (68)–(73)][BavarianVidickYuen2022]. -/
theorem exists_good_conditioned_alignment_coordinates [NeZero m]
    (S : RepeatedStrategy) (e : Fin m ≃ Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ)) {τ η ξ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hξ : 0 < ξ) :
    let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
    let answers := Fintype.card (C → A × B)
    ∃ (VA : Fin m → Label → Option X → Matrix ι ι ℂ)
      (VB VAB : Fin m → Label → Option Y → Matrix κ κ ℂ) (good : Finset (Fin m)),
      (∀ i t x, VA i t x ∈ unitaryGroup ι ℂ) ∧
      (∀ i t y, VB i t y ∈ unitaryGroup κ ℂ) ∧
      (∀ i t y, VAB i t y ∈ unitaryGroup κ ℂ) ∧
      ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ good}).toReal ≤
        (anchorAlignmentFailureBound α m answers p τ +
          anchorNormalizationFailureBound α m answers p η) +
          anchorRestFailureBound α m answers p ξ ∧
      ∀ i ∈ good, AnchorNormalizationAt C G α S (e i) p η ∧
        ∃ hwin : ∃ r ∈ winsOnRest G α C (e i),
            r ∈ (restKernel G α C S (e i) (none, none)).support,
          AnchorAlignmentOnRestAt C G α S (e i) (VA i) (VB i) (VAB i)
            ((restKernel G α C S (e i) (none, none)).filter (winsOnRest G α C (e i)) hwin)
            (τ + 2 * ξ) := by
  classical
  intro p answers
  let d (j : Free) := dist (((transcriptLaw G α C S).filter (winsOnChecked G α C) hs).map
    (restTranscript C j))
    (restGivenPair C ((transcriptLaw G α C S).filter (winsOnChecked G α C) hs) j (none, none))
  let goodRest := univ.filter fun i => d (e i) ≤ ξ
  obtain ⟨VA, VB, VAB, good, hVA, hVB, hVAB, hgood, h⟩ :=
    exists_good_alignment_normalization_coordinates C G α S e hs hα hτ hη
  have hsum := sum_dist_anchorRest_marginal_le G α C S hs
  dsimp only at hsum
  rw [(Fintype.card_congr e.symm).trans (Fintype.card_fin m),
    ← e.sum_comp d, Finset.mul_sum] at hsum
  refine ⟨VA, VB, VAB, good ∩ goodRest, hVA, hVB, hVAB,
    uniform_compl_inter_le good goodRest hgood (by
      simpa only [anchorRestFailureBound, Fintype.card_fin] using
        uniform_compl_finset_le_of_sum goodRest (fun i => ((α : ℝ) ^ 2 / 2) * d (e i))
          (by positivity) (fun _ => mul_nonneg (by positivity) dist_nonneg)
          (fun i hi => mul_le_mul_of_nonneg_left
            (le_of_lt (by simpa only [goodRest, mem_filter, mem_univ, true_and, not_le] using hi))
            (by positivity)) hsum),
    fun i hi => ?_⟩
  obtain ⟨hAlign, hNorm⟩ := h i (mem_inter.mp hi).1
  have hwin := (toOuterMeasure_toReal_pos_iff _ _).mp hNorm.2.1
  exact ⟨hNorm, hwin, restGivenPair_anchor_eq_filter G α C S (e i) hs hα hwin ▸
    AnchorAlignmentOnRestAt.transfer C G α S (e i) (VA i) (VB i) (VAB i)
      (hVA i) (hVB i) (hVAB i) (mem_filter.mp (mem_inter.mp hi).2).2 hAlign⟩

end Cslib.PCP.AnchoredDependency
