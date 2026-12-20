/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredGoodNormalization
import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredCommonState
import CslibFrontier.Probability.PMF.Event

/-!
# Mean error of the prepared state for anchored repetition

The provers share the normalized doubly anchored checked branch for a sampled
winning remaining transcript. Each prover acts on their own part, using their own
question and the shared transcript. The pointwise comparison to the actual branch
is averaged on the winning two-anchor law. A squared norm-ratio bound gives a
first-moment bound by Cauchy–Schwarz. Replacing one question by its anchor costs an
extra factor of the inverse anchor rate in the second moment.

## Main results

* `mean_preparedCheckedVector_error_le`: the conditional mean preparation bound.
* `exists_good_prepared_state_coordinates`: choose the same good coordinates and
  local unitaries for the preparation bound.

## References

* [Bavarian, Vidick and Yuen, Claim 5.19][BavarianVidickYuen2022]
  (arXiv:1509.07466v2, §5.4, printed pp. 31–34).
-/

public section

namespace Cslib.PCP.AnchoredDependency

open Matrix Finset Cslib.Probability.PMF
open ParallelRepetition (Revealed Shared)
open scoped unitInterval Kronecker

variable {X Y A B ι κ : Type*} {n m : ℕ}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : TwoProverGame X Y A B) (α : I) (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "PairQ" => (Option X × Option Y)
local notation "Label" => (Revealed (Option X) (Option Y) C × ((C → A) × (C → B)))
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ
local notation "act" => toEuclideanCLM (𝕜 := ℂ)

/-- The vector prepared by the separate local actions on the shared two-anchor branch. -/
@[expose] noncomputable def preparedCheckedVector (S : RepeatedStrategy) (j : Free) (r : Rest j)
    (U : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) : EuclideanSpace ℂ (ι × κ) :=
  act (U ⊗ₖ V) (NormedSpace.normalize (checkedVectorGivenRest G α C S j
    (restQuestions C j r) (none, none) (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)))

/-- The prepared vector has norm one on the support of the winning two-anchor law. -/
theorem norm_preparedCheckedVector (S : RepeatedStrategy) (j : Free)
    (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support)
    (r : Rest j)
    (hr : r ∈ ((restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin).support)
    {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hV : V ∈ unitaryGroup κ ℂ) : ‖preparedCheckedVector G α C S j r U V‖ = 1 := by
  rw [preparedCheckedVector,
    (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp (kronecker_mem_unitary hU hV)]
  exact NormedSpace.norm_normalize (norm_pos_iff.mp
    (anchorBranchNorm_pos_of_mem_support G α C S j hwin r hr))

/-- Bound on the conditional mean preparation error at a good coordinate. -/
@[expose] noncomputable def anchorPreparationErrorBound (α : I) (τ η : ℝ) : ℝ :=
  let β := (noise α : ℝ)
  (τ + Real.sqrt (η / (α : ℝ))) + (τ + Real.sqrt (η / (α : ℝ))) +
    (Real.sqrt β⁻¹ + Real.sqrt (1 - β)⁻¹) * (τ + Real.sqrt η + Real.sqrt (η / (α : ℝ))) +
    Real.sqrt η

/-- The mean distance between the prepared and actual normalized states over independent
prior questions and the winning two-anchor remaining transcript. The first two unitaries
depend only on the question of the player that applies them and on the shared transcript. -/
theorem mean_preparedCheckedVector_error_le (S : RepeatedStrategy) (j : Free)
    (VA : Label → Option X → Matrix ι ι ℂ)
    (VB VAB : Label → Option Y → Matrix κ κ ℂ)
    (hVA : ∀ t x, VA t x ∈ unitaryGroup ι ℂ)
    (hVB : ∀ t y, VB t y ∈ unitaryGroup κ ℂ)
    (hVAB : ∀ t y, VAB t y ∈ unitaryGroup κ ℂ)
    (hα : 0 < (α : ℝ)) {τ η : ℝ}
    (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support) :
    let R := (restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin
    restNormalizationRatioLoss G α C S j / anchorWinProbability G α C S j ≤ η →
    leftNoisyNormalizationRatioLoss G α C S j / anchorWinProbability G α C S j ≤ η →
    AnchorAlignmentOnRestAt C G α S j VA VB VAB R τ →
    anchoredPairRestScore C G α j R (fun q r =>
      ‖preparedCheckedVector G α C S j r
        (VA (restoreCheckedTranscript C j r (.inr none)) q.1)
        (VB (restoreCheckedTranscript C j r (.inl none)) q.2) -
        NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
          q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))‖) ≤
      anchorPreparationErrorBound α τ η := by
  intro R hNormOrd hNormNoisy hAlign
  let score := anchoredPairRestScore C G α j R
  let φ (q : PairQ) (r : Rest j) := checkedVectorGivenRest G α C S j (restQuestions C j r)
    q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)
  let φN (q : PairQ) (r : Rest j) := checkedVectorGivenBob G α C S j (restQuestions C j r)
    (.inl q.1) q.2 (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)
  let tA (r : Rest j) := restoreCheckedTranscript C j r (.inr none)
  let φA (x : Option X) (r : Rest j) :=
    checkedVectorGivenAlice G α C S j (tA r).1 x (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)
  let d (q : PairQ) (r : Rest j) := |1 - ‖φ q r‖ / ‖φ (none, none) r‖|
  let dN (q : PairQ) (r : Rest j) := |1 - ‖φN q r‖ / ‖φ (none, none) r‖|
  let errA (q : PairQ) (r : Rest j) := localUnitaryError (VA (tA r) q.1) (φA none r) (φA q.1 r)
  let errB (q : PairQ) (r : Rest j) :=
    localUnitaryError (VB (restoreCheckedTranscript C j r (.inl none)) q.2)
      (φ (none, none) r) (φ (none, q.2) r)
  let errN (q : PairQ) (r : Rest j) :=
    localUnitaryError (VAB (restoreCheckedTranscript C j r (.inl q.1)) q.2)
      (φN q r) (φN (q.1, none) r)
  let b := Real.sqrt (noise α : ℝ)⁻¹ + Real.sqrt (1 - (noise α : ℝ))⁻¹
  have hβnonneg : 0 ≤ b := by positivity
  have heA : score errA ≤ τ := hAlign.1
  have heB : score errB ≤ τ := by
    have hb := hAlign.2.1
    simp only [taggedPairRestScore, omitMessage_restoreCheckedTranscript,
      halves_restoreCheckedTranscript, checkedVectorGivenBob_inl_none] at hb
    exact hb
  have heN : score errN ≤ τ := by
    have hn := hAlign.2.2
    simp only [taggedPairRestScore, omitMessage_restoreCheckedTranscript,
      halves_restoreCheckedTranscript, Function.comp_apply] at hn
    exact hn
  have hscore (f : PairQ → Rest j → ℝ) :
      score f = weightedAnchorRestScore G α C S j f / anchorWinProbability G α C S j :=
    (eq_div_iff ((toOuterMeasure_toReal_pos_iff _ _).mpr hwin).ne').mpr <|
      (mul_comm _ _).trans <| by
        simpa only [score, anchoredPairRestScore, TwoProverGame.anchored_questions,
          ← map_snd_law] using (weightedAnchorRestScore_eq_winMass_mul G α C S j hwin f).symm
  have hd : score (fun q r => (d q r) ^ 2) ≤ η := by
    simpa only [hscore, d, φ, sq_abs, restNormalizationRatioLoss] using hNormOrd
  have hdN : score (fun q r => (dN q r) ^ 2) ≤ η := by
    simpa only [hscore, dN, φN, φ, sq_abs, leftNoisyNormalizationRatioLoss] using hNormNoisy
  have hmean {f : PairQ → Rest j → ℝ} {a : ℝ} (h : score (fun q r => (f q r) ^ 2) ≤ a) :
      score f ≤ Real.sqrt a :=
    Real.le_sqrt_of_sq_le ((anchoredPairRestScore_sq_le C G α j R f).trans h)
  have herase {f : PairQ → Rest j → ℝ} {erase : PairQ → PairQ}
      (he : ∀ g : PairQ → ℝ, (∀ q, 0 ≤ g q) →
        (α : ℝ) * ∑ q, (anchorPair G.questions α α q).toReal * g (erase q) ≤
          ∑ q, (anchorPair G.questions α α q).toReal * g q)
      (hf : score (fun q r => (f q r) ^ 2) ≤ η) :
      score (fun q r => f (erase q) r) ≤ Real.sqrt (η / (α : ℝ)) :=
    hmean <| (le_div_iff₀ hα).2 <| (mul_comm _ _).trans_le <| le_trans (by
      simpa only [score, anchoredPairRestScore, TwoProverGame.anchored_questions] using
        he (fun q => ∑ r, (R r).toReal * (f q r) ^ 2) fun _ => by positivity) hf
  have hdA' := herase (rate_mul_sum_anchorPair_erase_right_le G.questions α α) hd
  have hdB' := herase (rate_mul_sum_anchorPair_erase_left_le G.questions α α) hd
  have hdN' := herase (rate_mul_sum_anchorPair_erase_right_le G.questions α α) hdN
  have hd_m := hmean hd
  have hdN_m := hmean hdN
  refine (anchoredPairRestScore_mono C G α j R
    (g := fun q r => (errB q r + d (none, q.2) r) + (errA q r + d (q.1, none) r) +
      b * (errN q r + dN q r + dN (q.1, none) r) + d q r) fun q r hr => ?_).trans ?_
  · have hγ : 0 < ‖φ (none, none) r‖ := anchorBranchNorm_pos_of_mem_support G α C S j hwin r hr
    have hBob := norm_right_sub_div_le (hVB (restoreCheckedTranscript C j r (.inl none)) q.2)
      (φ (none, none) r) (φ (none, q.2) r) hγ.le
    have hNoisy := norm_right_sub_div_le (hVAB (restoreCheckedTranscript C j r (.inl q.1)) q.2)
      (φN q r) (φN (q.1, none) r) hγ.le
    have hAlice := norm_right_sub_div_le (hVA (tA r) q.1) (φA none r) (φA q.1 r) hγ.le
    have hswap (U' : Matrix ι ι ℂ) (x : Option X) :
        ‖act (U' ⊗ₖ (1 : Matrix κ κ ℂ)) (φ (none, none) r) - φ (x, none) r‖ =
          ‖act ((1 : Matrix κ κ ℂ) ⊗ₖ U') (φA none r) - φA x r‖ := by
      simpa only [tA, φA, φ, omitMessage_restoreCheckedTranscript] using
        norm_sub_checkedAlice_inr_none G α C S j (tA r).1 x
          (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers) U'
          (halves_restoreCheckedTranscript C j r (.inr none))
    have hnorm (x : Option X) : ‖φ (x, none) r‖ = ‖φA x r‖ := by
      simpa only [zero_kronecker, kronecker_zero, map_zero, zero_apply, zero_sub,
        norm_neg] using hswap 0 x
    simp only [← hswap, ← hnorm, div_self hγ.ne', sub_self, abs_zero, add_zero] at hBob hAlice
    have h := norm_sub_normalized_checked_common_le G α C S j (restQuestions C j r)
      q.1 q.2 (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers)
      (VA (tA r) q.1) (VB (restoreCheckedTranscript C j r (.inl none)) q.2)
      (VAB (restoreCheckedTranscript C j r (.inl q.1)) q.2) (hVA _ _) (hVAB _ _) hα
    dsimp only at h
    rw [add_div, add_div, mul_div_assoc, abs_sub_comm] at h
    exact h.trans (by gcongr)
  · simp only [anchoredPairRestScore_add, anchoredPairRestScore_mul, anchorPreparationErrorBound]
    gcongr

/-- On a common set of coordinates the two local actions give the mean preparation
bound. Bob's auxiliary unitary is used to derive the bound and is absent from the
prepared vector. -/
theorem exists_good_prepared_state_coordinates [NeZero m]
    (S : RepeatedStrategy) (e : Fin m ≃ Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ)) {τ η ξ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hξ : 0 < ξ) :
    let p := ((transcriptLaw G α C S).toOuterMeasure (winsOnChecked G α C)).toReal
    let answers := Fintype.card (C → A × B)
    ∃ (U : (i : Fin m) → Rest (e i) → Option X → Matrix ι ι ℂ)
      (V : (i : Fin m) → Rest (e i) → Option Y → Matrix κ κ ℂ) (good : Finset (Fin m)),
      (∀ i r x, U i r x ∈ unitaryGroup ι ℂ) ∧
      (∀ i r y, V i r y ∈ unitaryGroup κ ℂ) ∧
      ((uniformOfFintype (Fin m)).toOuterMeasure {i | i ∉ good}).toReal ≤
        (anchorAlignmentFailureBound α m answers p τ +
          anchorNormalizationFailureBound α m answers p η) +
          anchorRestFailureBound α m answers p ξ ∧
      ∀ i ∈ good,
        ∃ hwin : ∃ r ∈ winsOnRest G α C (e i),
            r ∈ (restKernel G α C S (e i) (none, none)).support,
          let j := e i
          let R := (restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin
          anchoredPairRestScore C G α j R (fun q r =>
            ‖preparedCheckedVector G α C S j r (U i r q.1) (V i r q.2) -
              NormedSpace.normalize (checkedVectorGivenRest G α C S j (restQuestions C j r)
                q (Prod.fst ∘ r.answers) (Prod.snd ∘ r.answers))‖) ≤
            anchorPreparationErrorBound α (τ + 2 * ξ) η := by
  obtain ⟨VA, VB, VAB, good, hVA, hVB, hVAB, hprob, hgood⟩ :=
    exists_good_conditioned_alignment_coordinates C G α S e hs hα hτ hη hξ
  exact ⟨fun i r => VA i (restoreCheckedTranscript C (e i) r (.inr none)),
    fun i r => VB i (restoreCheckedTranscript C (e i) r (.inl none)),
    good, fun i _ => hVA i _, fun i _ => hVB i _, hprob, fun i hi =>
      let ⟨hn, hwin, ha⟩ := hgood i hi
      ⟨hwin, mean_preparedCheckedVector_error_le G α C S (e i) (VA i) (VB i) (VAB i)
        (hVA i) (hVB i) (hVAB i) hα hwin hn.2.2.1 hn.2.2.2 ha⟩⟩

end Cslib.PCP.AnchoredDependency
