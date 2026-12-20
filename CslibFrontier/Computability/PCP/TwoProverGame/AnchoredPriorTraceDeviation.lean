/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredCoordinateTraceDistance
public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredTranscriptDistance
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Trace deviation under an independent selected trial

Keep the states conditioned under the winning law. Draw the selected question pair and
its tagged message from the prior, independently of the winning remaining transcript.
The sum of squared trace deviations under this experiment is bounded by its value
under the winning law plus four times the summed statistical-distance cost. This is
the prior-draw and anchor comparisons used around equations (49)–(54) of
[Bavarian, Vidick and Yuen][BavarianVidickYuen2022] (arXiv:1509.07466v2, §5.2, printed pp. 26–27).
The density families are kept fixed, including the chosen defaults at null observations.

## Main results

* `priorConditionalTraceNormSq_le`: the cost of changing the averaging law.
* `leftTaggedPairConditionalTraceNormSq_le` and `rightTaggedPairConditionalTraceNormSq_le`:
  select the message tag and replace its value by the corresponding question.
* `leftTaggedPairAnchorTraceNormSq_le` and `rightTaggedPairAnchorTraceNormSq_le`:
  compare the opposite player’s question with its anchor value.
* `leftTaggedPairAnchorMissMass_le` and `rightTaggedPairAnchorMissMass_le`: the same
  statistical-distance cost bounds missing winning support at the sampled or anchored question.
-/

public section

namespace Cslib.PCP.AnchoredDependency

open Cslib.Probability.PMF
open Quantum Matrix Finset
open ParallelRepetition (Revealed Shared)
open scoped unitInterval Cslib.Probability.PMF

variable {X Y A B ι κ D U : Type*} {n m : ℕ}
variable [Fintype D] [DecidableEq D]
variable (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "Info" => Revealed (Option X) (Option Y) C
local notation "Answer" => ((C → A) × (C → B))
local notation "Label" => (Info × Answer)
local notation "PairQ" => (Option X × Option Y)
local notation "Message" => (Option X ⊕ Option Y)
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "Transcript" => ((Info × (C → A × B)) × (Free → PairQ))
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

private theorem restoreCheckedTranscript_restTranscript (j : Free) (z : Transcript) :
    restoreCheckedTranscript C j (restTranscript C j z) (freeTrials C z j).1 =
      (let ((t, a), _) := z
       (t, (Prod.fst ∘ a, Prod.snd ∘ a))) := by
  rcases z with ⟨⟨⟨qs, msgs⟩, a⟩, u⟩
  refine Prod.ext (congrArg (Revealed.mk qs) (funext fun i => ?_)) rfl
  by_cases hi : i = j <;> simp [hi, freeTrials, restTranscript, Shared.ofRevealed.eq_1]

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable (G : TwoProverGame X Y A B) (α : I)

/-- Sum a score over independently redrawn selected trials and the remaining transcript. -/
@[expose] noncomputable def priorTrialScore (Q : PMF Transcript) (read : PairQ → U)
    (e : Fin m ≃ Free)
    (score : Fin m → Label → U → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ z, ((priorTrialAndRest G α C Q (e i)) z).toReal *
    (let ((msg, q), r) := z
     score i (restoreCheckedTranscript C (e i) r msg) (read q))

private theorem priorTrialScore_le [Fintype U]
    (Q : PMF Transcript) (read : PairQ → U) (e : Fin m ≃ Free)
    (score : Fin m → Label → U → ℝ) {bound : ℝ}
    (hzero : ∀ i t u, 0 ≤ score i t u) (hbound : ∀ i t u, score i t u ≤ bound) :
    let P := Q.map (questionTranscriptProjection C read e)
    priorTrialScore C G α Q read e score ≤
      (∑ i : Fin m, ∑ z, (P z).toReal * score i z.1 (z.2 i)) +
      bound * ∑ j : Free, dist (Q.map fun z => (freeTrials C z j, restTranscript C j z))
        (priorTrialAndRest G α C Q j) := by
  classical
  intro P
  unfold priorTrialScore
  rw [← e.sum_comp (fun j => dist (Q.map fun z => (freeTrials C z j, restTranscript C j z))
    (priorTrialAndRest G α C Q j)), mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := abs_sum_mul_sub_le_of_nonneg (priorTrialAndRest G α C Q (e i))
    (Q.map fun z => (freeTrials C z (e i), restTranscript C (e i) z))
    (fun z => score i (restoreCheckedTranscript C (e i) z.2 z.1.1) (read z.1.2))
    (fun _ => hzero _ _ _) (fun _ => hbound _ _ _)
  rw [dist_comm, sum_map_mul] at h
  simp only [restoreCheckedTranscript_restTranscript] at h
  rw [sum_map_mul]
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

/-- The squared change on an independently redrawn trial uses the same conditional
states as the winning law. The read function selects the relevant player's question. -/
@[expose] noncomputable def priorConditionalTraceNormSq [Fintype U] [DecidableEq U]
    (Q : PMF Transcript) (read : PairQ → U)
    (e : Fin m ≃ Free) (ρ : Label × (Fin m → U) → Matrix D D ℂ) : ℝ :=
  let P := Q.map (questionTranscriptProjection C read e)
  priorTrialScore C G α Q read e (fun i t u => conditionalTraceNormSq P ρ t i u)

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Transfer the trace deviation to an independent prior draw of the selected trial.
The extra cost is four times the statistical-distance bound. The density family
specifies conditional states also at null labels, where the comparison only uses
that they are density matrices. -/
theorem priorConditionalTraceNormSq_le [Fintype U] [DecidableEq U] (S : RepeatedStrategy)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (read : PairQ → U) (e : Fin m ≃ Free) {ρ : Label × (Fin m → U) → Matrix D D ℂ}
    (hρ : ∀ z, IsDensityMatrix (ρ z)) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let Q := T.filter W hs
    let P := Q.map (questionTranscriptProjection C read e)
    let p := (T.toOuterMeasure W).toReal
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt (m * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (m * Real.log (Fintype.card (C → A × B) / p) / 2)
    w * priorConditionalTraceNormSq C G α Q read e ρ ≤
      w * sumConditionalTraceNormSq P ρ + 8 * (w * ε₁ + (1 + w) * (2 * ε₁ + ε₂)) := by
  classical
  intro T W Q P p w ε₁ ε₂
  have h := priorTrialScore_le C G α Q read e (fun i t u => conditionalTraceNormSq P ρ t i u)
    (fun _ _ _ => sq_nonneg _) (fun i t u => conditionalTraceNormSq_le_four P hρ t i u)
  have hdist := sum_dist_trial_rest_independent_given_wins G α C S hs
  dsimp only [T, W, Q, P, p, w, ε₁, ε₂, priorConditionalTraceNormSq] at h hdist ⊢
  rw [← sumConditionalTraceNormSq_eq_sum_joint _ ρ] at h
  rw [(Fintype.card_congr e.symm).trans (Fintype.card_fin m)] at hdist
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (α : ℝ) ^ 2 / 2 by positivity)]

/-- Average a score under the prior anchored questions independently of the remaining transcript. -/
@[expose] noncomputable def anchoredPairRestScore (j : Free) (R : PMF (Rest j))
    (score : PairQ → Rest j → ℝ) : ℝ :=
  ∑ q, ((G.anchored α).questions q).toReal * ∑ r, (R r).toReal * score q r

/-- A pointwise inequality on the support of the remaining transcript survives averaging. -/
theorem anchoredPairRestScore_mono (j : Free) (R : PMF (Rest j))
    {f g : PairQ → Rest j → ℝ} (h : ∀ q r, r ∈ R.support → f q r ≤ g q r) :
    anchoredPairRestScore C G α j R f ≤ anchoredPairRestScore C G α j R g := by
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_)
    ENNReal.toReal_nonneg
  by_cases hr : r ∈ R.support
  · exact mul_le_mul_of_nonneg_left (h q r hr) ENNReal.toReal_nonneg
  · simp [(PMF.apply_eq_zero_iff _ _).2 hr]

/-- Averaging distributes over the sum of two scores. -/
theorem anchoredPairRestScore_add (j : Free) (R : PMF (Rest j)) (f g : PairQ → Rest j → ℝ) :
    anchoredPairRestScore C G α j R (fun q r => f q r + g q r) =
      anchoredPairRestScore C G α j R f + anchoredPairRestScore C G α j R g := by
  simp only [anchoredPairRestScore, mul_add, sum_add_distrib]

/-- Constant factors pull out of the average of a score. -/
theorem anchoredPairRestScore_mul (j : Free) (R : PMF (Rest j)) (c : ℝ) (f : PairQ → Rest j → ℝ) :
    anchoredPairRestScore C G α j R (fun q r => c * f q r) =
      c * anchoredPairRestScore C G α j R f := by
  simp only [anchoredPairRestScore, mul_left_comm _ c, ← mul_sum]

/-- The squared mean of a score is at most its second moment. -/
theorem anchoredPairRestScore_sq_le (j : Free) (R : PMF (Rest j)) (f : PairQ → Rest j → ℝ) :
    (anchoredPairRestScore C G α j R f) ^ 2 ≤
      anchoredPairRestScore C G α j R (fun q r => (f q r) ^ 2) := by
  let p (z : PairQ × Rest j) : ℝ := ((G.anchored α).questions z.1).toReal * (R z.2).toReal
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (PairQ × Rest j))
    (r := fun z => p z * f z.1 z.2) (f := p) (g := fun z => p z * (f z.1 z.2) ^ 2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => le_of_eq (by ring))
  rw [show ∑ z, p z = 1 by simp only [Fintype.sum_prod_type, p, ← mul_sum, sum_toReal, mul_one],
    one_mul] at h
  simpa only [Fintype.sum_prod_type, p, anchoredPairRestScore, mul_sum, mul_assoc] using h

/-- Evaluate a tagged anchored redraw score with an independent remaining transcript. -/
@[expose] noncomputable def taggedPairRestScore (j : Free) (R : PMF (Rest j))
    (read : PairQ → U) (tag : PairQ → Message) (score : Label → U → ℝ) : ℝ :=
  anchoredPairRestScore C G α j R fun q r => score (restoreCheckedTranscript C j r (tag q)) (read q)

/-- Changing the independent remaining transcript costs at most the score bound
times the statistical distance of the two remaining-transcript laws. -/
theorem taggedPairRestScore_le_add_dist (j : Free) (R R' : PMF (Rest j))
    (read : PairQ → U) (tag : PairQ → Message) (score : Label → U → ℝ)
    {bound : ℝ} (hzero : ∀ t u, 0 ≤ score t u) (hbound : ∀ t u, score t u ≤ bound) :
    taggedPairRestScore C G α j R' read tag score ≤
      taggedPairRestScore C G α j R read tag score + bound * dist R R' := by
  unfold taggedPairRestScore anchoredPairRestScore
  rw [← one_mul (bound * dist R R'), ← sum_toReal (G.anchored α).questions, sum_mul,
    ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_add]
  gcongr
  have h := abs_sum_mul_sub_le_of_nonneg R' R
    (fun r => score (restoreCheckedTranscript C j r (tag q)) (read q))
    (fun _ => hzero _ _) (fun _ => hbound _ _)
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (dist_comm R' R ▸ h))

/-- Evaluate a score at one coordinate under the tagged independent anchored redraw. -/
@[expose] noncomputable def taggedPairCoordinateScore (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (e : Fin m ≃ Free) (score : Fin m → Label → U → ℝ) (i : Fin m) : ℝ :=
  taggedPairRestScore C G α (e i) (Q.map (restTranscript C (e i))) read tag (score i)

/-- Sum the coordinate scores of the independent anchored redraw. -/
@[expose] noncomputable def taggedPairScore (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (e : Fin m ≃ Free) (score : Fin m → Label → U → ℝ) : ℝ :=
  ∑ i, taggedPairCoordinateScore C G α Q read tag e score i

/-- A nonnegative score has nonnegative expectation at each redrawn coordinate. -/
theorem taggedPairCoordinateScore_nonneg (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (e : Fin m ≃ Free) (f : Fin m → Label → U → ℝ) (i : Fin m)
    (hf : ∀ t u, 0 ≤ f i t u) : 0 ≤ taggedPairCoordinateScore C G α Q read tag e f i := by
  exact sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hf _ _))

/-- The squared mean is at most the second moment at a redrawn coordinate. -/
theorem taggedPairCoordinateScore_sq_le (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (e : Fin m ≃ Free) (f : Fin m → Label → U → ℝ) (i : Fin m) :
    (taggedPairCoordinateScore C G α Q read tag e f i) ^ 2 ≤
      taggedPairCoordinateScore C G α Q read tag e (fun j t u => (f j t u) ^ 2) i :=
  anchoredPairRestScore_sq_le C G α (e i) (Q.map (restTranscript C (e i))) _

/-- Average a score bounded by a main term plus a penalty. A second-moment bound on the
main term and a first-moment bound on the penalty suffice, including at zero weight. -/
theorem taggedPairScore_le_sqrt_add (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (e : Fin m ≃ Free) (score main penalty : Fin m → Label → U → ℝ)
    {w bound M : ℝ} (hw : 0 ≤ w)
    (hpoint : ∀ i t u, score i t u ≤ main i t u + penalty i t u)
    (hB : w * taggedPairScore C G α Q read tag e (fun i t u => (main i t u) ^ 2) ≤ bound)
    (hM : w * taggedPairScore C G α Q read tag e penalty ≤ M) :
    w * taggedPairScore C G α Q read tag e score ≤ Real.sqrt (m * w * bound) + M := by
  classical
  have hsum : taggedPairScore C G α Q read tag e score ≤
      taggedPairScore C G α Q read tag e main + taggedPairScore C G α Q read tag e penalty := by
    rw [taggedPairScore, taggedPairScore, taggedPairScore, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (anchoredPairRestScore_mono C G α (e i) _
      fun _ _ _ => hpoint i _ _).trans_eq (anchoredPairRestScore_add ..)
  have hsq : (taggedPairScore C G α Q read tag e main) ^ 2 ≤
      m * taggedPairScore C G α Q read tag e (fun i t u => (main i t u) ^ 2) := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m)) (fun _ => (1 : ℝ))
      (taggedPairCoordinateScore C G α Q read tag e main)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => taggedPairCoordinateScore_sq_le C G α Q read tag e main i)
      (Nat.cast_nonneg m))
  have hmain : w * taggedPairScore C G α Q read tag e main ≤ Real.sqrt (m * w * bound) :=
    Real.le_sqrt_of_sq_le <| by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg w),
        mul_le_mul_of_nonneg_left hB (show 0 ≤ (m : ℝ) * w by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hsum hw]

/-- Pull a constant out of the averaged tagged score. -/
theorem taggedPairScore_mul (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (e : Fin m ≃ Free) (f : Fin m → Label → U → ℝ) (a : ℝ) :
    taggedPairScore C G α Q read tag e (fun i t u => a * f i t u) =
      a * taggedPairScore C G α Q read tag e f := by
  simp only [taggedPairScore, taggedPairCoordinateScore, taggedPairRestScore,
    anchoredPairRestScore_mul, ← mul_sum]

private theorem taggedPairScore_fixedTag_le_of_erase
    (Q : PMF Transcript) (read : PairQ → U) (tag : PairQ → Message) (msg : Message)
    (e : Fin m ≃ Free) (f : Fin m → Label → U → ℝ) (hf : ∀ i t u, 0 ≤ f i t u)
    (erase : PairQ → PairQ) (htag : ∀ q, tag (erase q) = msg)
    (hread : ∀ q, read (erase q) = read q)
    (hslice : ∀ g : PairQ → ℝ, (∀ q, 0 ≤ g q) →
      (α : ℝ) * (∑ q, ((G.anchored α).questions q).toReal * g (erase q)) ≤
        ∑ q, ((G.anchored α).questions q).toReal * g q) :
    (α : ℝ) * taggedPairScore C G α Q read (fun _ => msg) e f ≤
      taggedPairScore C G α Q read tag e f := by
  classical
  rw [taggedPairScore, taggedPairScore, mul_sum]
  exact sum_le_sum fun i _ => by
    simpa only [taggedPairCoordinateScore, taggedPairRestScore, anchoredPairRestScore, htag, hread]
      using hslice (fun q => ∑ r, ((Q.map (restTranscript C (e i))) r).toReal *
        f i (restoreCheckedTranscript C (e i) r (tag q)) (read q))
      (fun _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hf _ _ _))

/-- Holding the left message at its anchor costs one factor of the anchor rate. -/
theorem leftAnchorTagScore_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    (f : Fin m → Label → Option Y → ℝ) (hf : ∀ i t u, 0 ≤ f i t u) :
    (α : ℝ) * taggedPairScore C G α Q Prod.snd (fun _ => Sum.inl none) e f ≤
      taggedPairScore C G α Q Prod.snd (Sum.inl ∘ Prod.fst) e f :=
  taggedPairScore_fixedTag_le_of_erase C G α Q _ _ _ e f hf (fun q => (none, q.2))
    (fun _ => rfl) (fun _ => rfl) fun g hg => by
      rw [TwoProverGame.anchored_questions]
      exact rate_mul_sum_anchorPair_erase_left_le G.questions α α g hg

/-- Holding the right message at its anchor costs one factor of the anchor rate. -/
theorem rightAnchorTagScore_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    (f : Fin m → Label → Option X → ℝ) (hf : ∀ i t u, 0 ≤ f i t u) :
    (α : ℝ) * taggedPairScore C G α Q Prod.fst (fun _ => Sum.inr none) e f ≤
      taggedPairScore C G α Q Prod.fst (Sum.inr ∘ Prod.snd) e f :=
  taggedPairScore_fixedTag_le_of_erase C G α Q _ _ _ e f hf (fun q => (q.1, none))
    (fun _ => rfl) (fun _ => rfl) fun g hg => by
      rw [TwoProverGame.anchored_questions]
      exact rate_mul_sum_anchorPair_erase_right_le G.questions α α g hg

/-- Average the conditional trace deviation using an independent anchored pair, with the
noisy message set to the indicated player's question. -/
@[expose] noncomputable def taggedPairConditionalTraceNormSq [Fintype U] [DecidableEq U]
    (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (e : Fin m ≃ Free) (ρ : Label × (Fin m → U) → Matrix D D ℂ) : ℝ :=
  let P := Q.map (questionTranscriptProjection C read e)
  taggedPairScore C G α Q read tag e (fun i t u => conditionalTraceNormSq P ρ t i u)

private theorem taggedPairScore_le_of_compare
    (Q : PMF Transcript) (read : PairQ → U) (tag : PairQ → Message)
    (e : Fin m ≃ Free) (score : Fin m → Label → U → ℝ)
    (hscore : ∀ i t u, 0 ≤ score i t u)
    (compare : ∀ (score : Message → U → ℝ), (∀ msg u, 0 ≤ score msg u) →
      ((α : ℝ) / 4) * (∑ q, ((G.anchored α).questions q).toReal * score (tag q) (read q)) ≤
        ∑ z, (law G.questions α z).toReal * score z.1 (read z.2)) :
    ((α : ℝ) / 4) * taggedPairScore C G α Q read tag e score ≤
      priorTrialScore C G α Q read e score := by
  classical
  unfold taggedPairScore taggedPairCoordinateScore taggedPairRestScore anchoredPairRestScore
    priorTrialScore
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [priorTrialAndRest, sum_bind_mul]
  simp only [sum_map_mul (Q.map (restTranscript C (e i))), mul_sum]
  rw [sum_comm, sum_comm (s := univ (α := Message × PairQ))]
  refine sum_le_sum fun r _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (compare (fun msg x => score i (restoreCheckedTranscript C (e i) r msg) x)
      fun _ _ => hscore _ _ _)
    (ENNReal.toReal_nonneg (a := (Q.map (restTranscript C (e i))) r))
  simp only [mul_sum] at h
  refine (sum_congr rfl fun q _ => by ring).trans_le (h.trans_eq (sum_congr rfl fun z _ => by ring))

/-- Setting Alice's tag to her original question bounds `α / 4` times the left tagged-pair
score by the independently redrawn prior-trial score for any nonnegative score. -/
private theorem leftTaggedPairScore_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    (score : Fin m → Label → Option Y → ℝ)
    (hscore : ∀ i t u, 0 ≤ score i t u) :
    ((α : ℝ) / 4) * taggedPairScore C G α Q Prod.snd (Sum.inl ∘ Prod.fst) e score ≤
      priorTrialScore C G α Q Prod.snd e score :=
  taggedPairScore_le_of_compare C G α Q _ _ e score hscore fun score hs => by
    rw [TwoProverGame.anchored_questions]
    refine (sum_anchoredPair_le_sum_leftReveal G.questions α
      (fun q => score (.inl q.1) q.2) (fun q => hs _ _)).trans ?_
    gcongr with z
    rcases z with ⟨m | m, x, y⟩ <;> first | exact le_rfl | exact hs _ _

/-- Setting Alice's tag to her original question costs a factor at most `4 / α` relative
to the independently redrawn trial. Use Alice's density family to compare her reduced states. -/
theorem leftTaggedPairConditionalTraceNormSq_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    [DecidableEq Y] (ρ : Label × (Fin m → Option Y) → Matrix D D ℂ) :
    ((α : ℝ) / 4) *
        taggedPairConditionalTraceNormSq C G α Q Prod.snd (Sum.inl ∘ Prod.fst) e ρ ≤
      priorConditionalTraceNormSq C G α Q Prod.snd e ρ :=
  leftTaggedPairScore_le C G α Q e _ fun _ _ _ => sq_nonneg _

/-- Setting Bob's tag to his original question bounds `α / 4` times the right tagged-pair
score by the independently redrawn prior-trial score for any nonnegative score. -/
private theorem rightTaggedPairScore_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    (score : Fin m → Label → Option X → ℝ)
    (hscore : ∀ i t u, 0 ≤ score i t u) :
    ((α : ℝ) / 4) * taggedPairScore C G α Q Prod.fst (Sum.inr ∘ Prod.snd) e score ≤
      priorTrialScore C G α Q Prod.fst e score :=
  taggedPairScore_le_of_compare C G α Q _ _ e score hscore fun score hs => by
    rw [TwoProverGame.anchored_questions]
    refine (sum_anchoredPair_le_sum_rightReveal G.questions α
      (fun q => score (.inr q.2) q.1) (fun q => hs _ _)).trans ?_
    gcongr with z
    rcases z with ⟨m | m, x, y⟩ <;> first | exact le_rfl | exact hs _ _

/-- Setting Bob's tag to his original question has the same cost. Use Bob's density family to
compare his reduced states. -/
theorem rightTaggedPairConditionalTraceNormSq_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    [DecidableEq X] (ρ : Label × (Fin m → Option X) → Matrix D D ℂ) :
    ((α : ℝ) / 4) *
        taggedPairConditionalTraceNormSq C G α Q Prod.fst (Sum.inr ∘ Prod.snd) e ρ ≤
      priorConditionalTraceNormSq C G α Q Prod.fst e ρ :=
  rightTaggedPairScore_le C G α Q e _ fun _ _ _ => sq_nonneg _

/-- Average the squared trace norm between the winning-law states at the selected prior
question and at its anchor value. Both states use the same restored transcript. -/
@[expose] noncomputable def taggedPairAnchorTraceNormSq [Fintype U] [DecidableEq U]
    (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (anchor : U) (e : Fin m ≃ Free)
    (ρ : Label × (Fin m → U) → Matrix D D ℂ) : ℝ :=
  let P := Q.map (questionTranscriptProjection C read e)
  taggedPairScore C G α Q read tag e fun i t u =>
    let state := quantumMarginalGivenMap (conditionalSnd P t) (fun y => ρ (t, y)) (fun y => y i)
    (state u - state anchor).traceNorm ^ 2

private theorem traceNorm_sub_sq_le (M N R : Matrix D D ℂ) :
    (M - N).traceNorm ^ 2 ≤ 2 * ((M - R).traceNorm ^ 2 + (N - R).traceNorm ^ 2) := by
  have h := traceNorm_add_le (M - R) (R - N)
  rw [sub_add_sub_cancel, ← neg_sub N R, traceNorm_neg] at h
  nlinarith [traceNorm_nonneg (M - N), traceNorm_nonneg (M - R), traceNorm_nonneg (N - R),
    sq_nonneg ((M - R).traceNorm - (N - R).traceNorm)]

private theorem taggedPairComparisonScore_le_of_erase
    (Q : PMF Transcript) (read : PairQ → U) (tag : PairQ → Message) (anchor : U)
    (e : Fin m ≃ Free) (score comparison : Fin m → Label → U → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (hscore : ∀ i t u, 0 ≤ score i t u)
    (hcompare : ∀ i t u, comparison i t u ≤ k * (score i t u + score i t anchor))
    (erase : PairQ → PairQ) (htag : ∀ q, tag (erase q) = tag q)
    (hread : ∀ q, read (erase q) = anchor)
    (hslice : ∀ f : PairQ → ℝ, (∀ q, 0 ≤ f q) →
      (α : ℝ) * (∑ q, ((G.anchored α).questions q).toReal * f (erase q)) ≤
        ∑ q, ((G.anchored α).questions q).toReal * f q) :
    (α : ℝ) * taggedPairScore C G α Q read tag e comparison ≤
      (k * (α : ℝ) + k) * taggedPairScore C G α Q read tag e score := by
  classical
  rw [taggedPairScore, taggedPairScore, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let R := Q.map (restTranscript C (e i))
  let g (q : PairQ) :=
    ∑ r, (R r).toReal * score i (restoreCheckedTranscript C (e i) r (tag q)) (read q)
  have hsum : taggedPairCoordinateScore C G α Q read tag e comparison i ≤
      k * (taggedPairCoordinateScore C G α Q read tag e score i +
        ∑ q, ((G.anchored α).questions q).toReal * g (erase q)) := by
    simp only [taggedPairCoordinateScore, taggedPairRestScore, anchoredPairRestScore, g,
      mul_add, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q _ => sum_le_sum fun r _ => ?_
    simp only [htag q, R]
    have htri := hcompare i (restoreCheckedTranscript C (e i) r (tag q)) (read q)
    rw [← hread q] at htri
    nlinarith [mul_le_mul_of_nonneg_left htri (show 0 ≤ ((G.anchored α).questions q).toReal *
      ((Q.map (restTranscript C (e i))) r).toReal by positivity)]
  have herase : (α : ℝ) * ∑ q, ((G.anchored α).questions q).toReal * g (erase q) ≤
      taggedPairCoordinateScore C G α Q read tag e score i :=
    hslice g fun _ => sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hscore _ _ _)
  nlinarith [mul_le_mul_of_nonneg_left hsum α.property.1, mul_le_mul_of_nonneg_left herase hk]

/-- Bound a comparison against the anchored question by the separate scores at the
sampled and anchored observations, with the left tag fixed. -/
private theorem leftTaggedPairComparisonScore_le
    (Q : PMF Transcript) (e : Fin m ≃ Free) (score comparison : Fin m → Label → Option Y → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (hscore : ∀ i t u, 0 ≤ score i t u)
    (hcompare : ∀ i t u, comparison i t u ≤ k * (score i t u + score i t none)) :
    (α : ℝ) * taggedPairScore C G α Q Prod.snd (Sum.inl ∘ Prod.fst) e comparison ≤
      (k * (α : ℝ) + k) * taggedPairScore C G α Q Prod.snd (Sum.inl ∘ Prod.fst) e score :=
  taggedPairComparisonScore_le_of_erase C G α Q _ _ none e score comparison
    hk hscore hcompare (fun q => (q.1, none)) (fun _ => rfl) (fun _ => rfl) fun f hf => by
      rw [TwoProverGame.anchored_questions]
      exact rate_mul_sum_anchorPair_erase_right_le G.questions α α f hf

/-- Bound a comparison against the anchored question by the separate scores at the
sampled and anchored observations, with the right tag fixed. -/
private theorem rightTaggedPairComparisonScore_le
    (Q : PMF Transcript) (e : Fin m ≃ Free) (score comparison : Fin m → Label → Option X → ℝ)
    {k : ℝ} (hk : 0 ≤ k) (hscore : ∀ i t u, 0 ≤ score i t u)
    (hcompare : ∀ i t u, comparison i t u ≤ k * (score i t u + score i t none)) :
    (α : ℝ) * taggedPairScore C G α Q Prod.fst (Sum.inr ∘ Prod.snd) e comparison ≤
      (k * (α : ℝ) + k) * taggedPairScore C G α Q Prod.fst (Sum.inr ∘ Prod.snd) e score :=
  taggedPairComparisonScore_le_of_erase C G α Q _ _ none e score comparison
    hk hscore hcompare (fun q => (none, q.2)) (fun _ => rfl) (fun _ => rfl) fun f hf => by
      rw [TwoProverGame.anchored_questions]
      exact rate_mul_sum_anchorPair_erase_left_le G.questions α α f hf

/-- Compare Alice's reduced states at Bob's actual/anchor questions under the prior pair
and the winning remaining transcript. The message stays set to Alice's question. -/
theorem leftTaggedPairAnchorTraceNormSq_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    [DecidableEq Y] (ρ : Label × (Fin m → Option Y) → Matrix D D ℂ) :
    (α : ℝ) * taggedPairAnchorTraceNormSq C G α Q Prod.snd (Sum.inl ∘ Prod.fst) none e ρ ≤
      (2 * (α : ℝ) + 2) *
        taggedPairConditionalTraceNormSq C G α Q Prod.snd (Sum.inl ∘ Prod.fst) e ρ :=
  leftTaggedPairComparisonScore_le C G α Q e _ _ zero_le_two
    (fun _ _ _ => sq_nonneg _) (fun _ _ _ => traceNorm_sub_sq_le _ _ _)

/-- Compare Bob's reduced states at Alice's actual/anchor questions under the prior pair
and the winning remaining transcript. The message stays set to Bob's question. -/
theorem rightTaggedPairAnchorTraceNormSq_le (Q : PMF Transcript) (e : Fin m ≃ Free)
    [DecidableEq X] (ρ : Label × (Fin m → Option X) → Matrix D D ℂ) :
    (α : ℝ) * taggedPairAnchorTraceNormSq C G α Q Prod.fst (Sum.inr ∘ Prod.snd) none e ρ ≤
      (2 * (α : ℝ) + 2) *
        taggedPairConditionalTraceNormSq C G α Q Prod.fst (Sum.inr ∘ Prod.snd) e ρ :=
  rightTaggedPairComparisonScore_le C G α Q e _ _ zero_le_two
    (fun _ _ _ => sq_nonneg _) (fun _ _ _ => traceNorm_sub_sq_le _ _ _)

/-- The selected question and restored label occur together under the winning law. -/
@[expose] def WinningQuestionSupported {L : Type*} (P : PMF (L × (Fin m → U)))
    (i : Fin m) (t : L) (u : U) : Prop :=
  (t, u) ∈ (P.map fun z => (z.1, z.2 i)).support

/-- Joint support provides both support hypotheses for a winning conditional state. -/
theorem winningQuestionSupported_iff {L : Type*} (P : PMF (L × (Fin m → U)))
    (i : Fin m) (t : L) (u : U) :
    WinningQuestionSupported P i t u ↔
      t ∈ (P.map Prod.fst).support ∧ u ∈ ((conditionalSnd P t).map fun z => z i).support := by
  classical
  simp only [WinningQuestionSupported, PMF.mem_support_map_iff, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨t', z, hz, rfl, rfl⟩
    exact ⟨⟨t', z, hz, rfl⟩, z,
      (mem_support_conditionalSnd_iff P t' ((PMF.mem_support_map_iff _ _ _).mpr ⟨(t', z), hz, rfl⟩)
        z).mpr hz, rfl⟩
  · rintro ⟨⟨_, z₀, hz₀, rfl⟩, z, hz, rfl⟩
    exact ⟨_, z,
      (mem_support_conditionalSnd_iff P _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨(_, z₀), hz₀, rfl⟩)
        z).mp hz, rfl, rfl⟩

open Classical in
/-- The indicator that a selected question or its anchor is outside joint winning support. -/
@[expose] noncomputable def winningAnchorMiss {L : Type*} (P : PMF (L × (Fin m → U)))
    (anchor : U) (i : Fin m) (t : L) (u : U) : ℝ :=
  if WinningQuestionSupported P i t u ∧ WinningQuestionSupported P i t anchor then 0 else 1

open Classical in
private noncomputable def winningQuestionMiss (P : PMF (Label × (Fin m → U)))
    (i : Fin m) (t : Label) (u : U) : ℝ :=
  if WinningQuestionSupported P i t u then 0 else 1

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem winningQuestionMiss_nonneg (P : PMF (Label × (Fin m → U))) (i t u) :
    0 ≤ winningQuestionMiss C P i t u := by
  unfold winningQuestionMiss
  split_ifs <;> norm_num

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem winningAnchorMiss_le (P : PMF (Label × (Fin m → U))) (anchor : U) (i t u) :
    winningAnchorMiss P anchor i t u ≤
      1 * (winningQuestionMiss C P i t u + winningQuestionMiss C P i t anchor) := by
  unfold winningAnchorMiss winningQuestionMiss
  split_ifs <;> first | tauto | norm_num

/-- Sum the probabilities of missing joint support at the sampled or anchored question
under the independent tagged redraw. The same restored transcript is used for both. -/
@[expose] noncomputable def taggedPairAnchorMissMass (Q : PMF Transcript) (read : PairQ → U)
    (tag : PairQ → Message) (anchor : U) (e : Fin m ≃ Free) : ℝ :=
  taggedPairScore C G α Q read tag e
    (winningAnchorMiss (Q.map (questionTranscriptProjection C read e)) anchor)

private theorem taggedPairAnchorMissMass_le_of_scores [Finite U] (Q : PMF Transcript)
    (read : PairQ → U) (tag : PairQ → Message) (anchor : U) (e : Fin m ≃ Free)
    (hTag : let P := Q.map (questionTranscriptProjection C read e)
      ((α : ℝ) / 4) * taggedPairScore C G α Q read tag e (winningQuestionMiss C P) ≤
        priorTrialScore C G α Q read e (winningQuestionMiss C P))
    (hErase : let P := Q.map (questionTranscriptProjection C read e)
      (α : ℝ) * taggedPairAnchorMissMass C G α Q read tag anchor e ≤
        ((α : ℝ) + 1) * taggedPairScore C G α Q read tag e (winningQuestionMiss C P)) :
    ((α : ℝ) / 4) * (α : ℝ) * taggedPairAnchorMissMass C G α Q read tag anchor e ≤
      ((α : ℝ) + 1) * ∑ j : Free,
        dist (Q.map fun z => (freeTrials C z j, restTranscript C j z))
          (priorTrialAndRest G α C Q j) := by
  classical
  dsimp only at hTag hErase
  let := Fintype.ofFinite U
  let P := Q.map (questionTranscriptProjection C read e)
  have hmiss := priorTrialScore_le C G α Q read e (winningQuestionMiss C P)
    (winningQuestionMiss_nonneg C P) (bound := 1) fun _ _ _ => by
      unfold winningQuestionMiss
      split_ifs <;> norm_num
  have hzero (i : Fin m) : ∑ z, (P z).toReal * winningQuestionMiss C P i z.1 (z.2 i) = 0 :=
    sum_eq_zero fun z _ => by
      by_cases hz : z ∈ P.support
      · have hsup : WinningQuestionSupported P i z.1 (z.2 i) :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
        simp only [winningQuestionMiss, hsup, ite_true, mul_zero]
      · simp only [(PMF.apply_eq_zero_iff _ _).mpr hz, ENNReal.toReal_zero, zero_mul]
  dsimp only at hmiss
  simp only [P, hzero, sum_const_zero, zero_add, one_mul] at hmiss
  have hα : 0 ≤ (α : ℝ) := α.property.1
  linarith [mul_le_mul_of_nonneg_left hErase (show 0 ≤ (α : ℝ) / 4 by positivity),
    mul_le_mul_of_nonneg_left (hTag.trans hmiss) (show 0 ≤ (α : ℝ) + 1 by positivity)]

/-- For Alice's marginal, the mass of missing support under the tagged redraw and its
Bob-anchor comparison is bounded by the summed prior-trial statistical-distance cost. -/
theorem leftTaggedPairAnchorMissMass_le (Q : PMF Transcript) (e : Fin m ≃ Free) :
    ((α : ℝ) / 4) * (α : ℝ) *
        taggedPairAnchorMissMass C G α Q Prod.snd (Sum.inl ∘ Prod.fst) none e ≤
      ((α : ℝ) + 1) * ∑ j : Free,
        dist (Q.map fun z => (freeTrials C z j, restTranscript C j z))
          (priorTrialAndRest G α C Q j) := by
  exact taggedPairAnchorMissMass_le_of_scores C G α Q _ _ none e
    (leftTaggedPairScore_le C G α Q e _ (winningQuestionMiss_nonneg C _))
    (by
      simpa only [one_mul, taggedPairAnchorMissMass] using
        leftTaggedPairComparisonScore_le C G α Q e _ (winningAnchorMiss _ none)
          zero_le_one (winningQuestionMiss_nonneg C _) (winningAnchorMiss_le C _ none))

/-- For Bob's marginal, the same bound holds after exchanging the tags and players. -/
theorem rightTaggedPairAnchorMissMass_le (Q : PMF Transcript) (e : Fin m ≃ Free) :
    ((α : ℝ) / 4) * (α : ℝ) *
        taggedPairAnchorMissMass C G α Q Prod.fst (Sum.inr ∘ Prod.snd) none e ≤
      ((α : ℝ) + 1) * ∑ j : Free,
        dist (Q.map fun z => (freeTrials C z j, restTranscript C j z))
          (priorTrialAndRest G α C Q j) := by
  exact taggedPairAnchorMissMass_le_of_scores C G α Q _ _ none e
    (rightTaggedPairScore_le C G α Q e _ (winningQuestionMiss_nonneg C _))
    (by
      simpa only [one_mul, taggedPairAnchorMissMass] using
        rightTaggedPairComparisonScore_le C G α Q e _ (winningAnchorMiss _ none)
          zero_le_one (winningQuestionMiss_nonneg C _) (winningAnchorMiss_le C _ none))

end Cslib.PCP.AnchoredDependency
