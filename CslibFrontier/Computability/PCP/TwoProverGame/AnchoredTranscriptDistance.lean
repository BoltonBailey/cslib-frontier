/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredTranscript
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.FilteredKernel
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Marginal
import Mathlib.Algebra.Order.Chebyshev

/-!
# Comparing anchored transcripts after conditioning on wins

The comparisons of [Bavarian, Vidick and Yuen, Lemma 4.6(3–4)][BavarianVidickYuen2022]
follow from the exact omitted-message identity and the probability of seeing two anchors
under every possible noisy message. Both comparisons first use the same prior trial distribution
and differ only in how they generate the remaining transcript. The lower bound on the two-anchor
slice then transfers the joint distance estimate to that conditional transcript.

## Main results

* `sum_dist_anchoredRest_given_wins`: summed distance bounds for replacing the remaining
  transcript by its law when both questions are anchors.
* `sum_dist_trial_rest_independent_given_wins`: replace the selected trial by its prior law
  independently of the winning remaining transcript.
* `sum_abs_anchorWinProbability_sub_le`: summed deviation of the two-anchor win probabilities
  from the overall checked-win probability.
* `sum_dist_anchorRest_marginal_le`: bound the distance to the winning two-anchor
  marginal, which `restGivenPair_anchor_eq_filter` identifies with the filtered kernel.
-/

public section

open scoped unitInterval Cslib.Probability.PMF ENNReal

namespace Cslib.PCP.AnchoredDependency

open Cslib.Probability.PMF
open ParallelRepetition (Revealed Shared)

section Comparison

variable {M U R : Type*}

/-- Keep a message and the rest of the transcript and redraw the question pair given the message. -/
private noncomputable def redraw (p : PMF (M × R)) (k : M → PMF U) : PMF ((M × U) × R) :=
  p.bind fun (m, r) => (k m).map fun u => ((m, u), r)

private theorem redraw_eq (p : PMF (M × R)) (k : M → PMF U) :
    redraw p k = ((p.map Prod.fst).bind (fun m => (k m).map (m, ·))).bind
      fun z => (conditionalSnd p z.1).map (z, ·) := by
  conv_lhs => rw [← bind_conditionalSnd p]
  simp only [redraw, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1 with m : 1
  exact PMF.bind_comm _ _ _

variable [Fintype M] [Fintype U] [Fintype R]

/-- Use the same prior trial marginal on both sides of the comparison. -/
private theorem dist_prior_completions_le (prior : PMF (M × U)) (J : PMF ((M × U) × R))
    (K : U → PMF R)
    (hK : ∀ z ∈ (J.map Prod.fst).support, conditionalSnd J z = K z.2) :
    let P := J.map (Prod.map Prod.fst id)
    let L := conditionalSnd P
    dist (prior.bind fun z => (K z.2).map (z, ·))
      (prior.bind fun z => (L z.1).map (z, ·)) ≤
        2 * dist (J.map Prod.fst) prior + dist J (redraw P (conditionalSnd prior)) := by
  intro P L
  have hJ : (J.map Prod.fst).bind (fun z => (K z.2).map (z, ·)) = J := by
    conv_rhs => rw [← bind_conditionalSnd J]
    exact bind_congr_on_support _ _ _ fun z hz => congrArg (PMF.map (z, ·)) (hK z hz).symm
  have h₁ := dist_bind_le prior (J.map Prod.fst) (fun z => (K z.2).map (z, ·))
  rw [hJ, dist_comm prior] at h₁
  have h₂ : dist (redraw P (conditionalSnd prior)) (prior.bind fun z => (L z.1).map (z, ·)) ≤
      dist (J.map Prod.fst) prior := by
    rw [redraw_eq]
    refine (dist_bind_le _ _ _).trans ?_
    nth_rewrite 2 [← bind_conditionalSnd prior]
    refine (dist_bind_le _ _ _).trans ?_
    rw [show P.map Prod.fst = (J.map Prod.fst).map Prod.fst from
      (PMF.map_comp ..).trans (PMF.map_comp Prod.fst J Prod.fst).symm]
    exact dist_map_le _ _ Prod.fst
  linarith [dist_triangle (prior.bind fun z => (K z.2).map (z, ·)) J
      (prior.bind fun z => (L z.1).map (z, ·)),
    dist_triangle J (redraw P (conditionalSnd prior)) (prior.bind fun z => (L z.1).map (z, ·))]

/-- Retain one question-pair slice of the average conditional distance. -/
private theorem mass_mul_dist_slice_le (prior : PMF (M × U)) (K : U → PMF R) (L : M → PMF R)
    (u₀ : U) (w : ℝ) (h : ∀ m, w * ((prior.map Prod.fst) m).toReal ≤ (prior (m, u₀)).toReal) :
    w * dist (((prior.map Prod.fst).bind fun m => (K u₀).map (m, ·)))
        (((prior.map Prod.fst).bind fun m => (L m).map (m, ·))) ≤
      dist (prior.bind fun z => (K z.2).map (z, ·))
        (prior.bind fun z => (L z.1).map (z, ·)) := by
  classical
  rw [dist_bind_pair, dist_bind_pair, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h m) dist_nonneg).trans
    (Finset.single_le_sum (f := fun u => (prior (m, u)).toReal * dist (K u) (L m))
      (fun _ _ => by positivity) (Finset.mem_univ u₀))

end Comparison

variable {X Y A B ι κ : Type*} {n : ℕ}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Message" => (Option X ⊕ Option Y)
local notation "PairQ" => (Option X × Option Y)
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

variable (G : TwoProverGame X Y A B) (α : I) (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "Transcript" => ((Revealed (Option X) (Option Y) C × (C → A × B)) × (Free → PairQ))

/-- The law of the remaining transcript conditioned on the selected question pair. -/
noncomputable def restGivenPair (Q : PMF Transcript) (j : Free) (q : PairQ) : PMF (Rest j) :=
  conditionalSnd (Q.map fun r => ((freeTrials C r j).2, restTranscript C j r)) q

/-- The joint law of the selected message and the remaining transcript. -/
noncomputable def messageAndRest (Q : PMF Transcript) (j : Free) : PMF (Message × Rest j) :=
  Q.map fun r => ((freeTrials C r j).1, restTranscript C j r)

private theorem dist_prior_completions_given_wins (S : RepeatedStrategy) (j : Free)
    (hW : ∃ r ∈ winsOnChecked G α C, r ∈ (transcriptLaw G α C S).support) :
    let Q := (transcriptLaw G α C S).filter (winsOnChecked G α C) hW
    let P := law G.questions α
    let L := conditionalSnd (messageAndRest C Q j)
    let K := restGivenPair C Q j
    dist (P.bind fun z => (K z.2).map (z, ·)) (P.bind fun z => (L z.1).map (z, ·)) ≤
      2 * dist (Q.map fun r => freeTrials C r j) P +
        dist (Q.map fun r => (r.1, r.2 j))
          ((Q.map Prod.fst).bind fun (t, v) => (pairGiven G α C j t).map ((t, v), ·)) := by
  intro Q P L K
  let J := Q.map fun r => (freeTrials C r j, restTranscript C j r)
  let read : (Revealed (Option X) (Option Y) C × (C → A × B)) × PairQ → _ :=
    fun ((t, v), q) => ((t.halves j, q), Shared.ofRevealed j t v)
  have h := dist_prior_completions_le P J K (conditionalSnd_restTranscript_given_wins G α C S j hW)
  dsimp only at h
  rw [show J.map (Prod.map Prod.fst id) = messageAndRest C Q j from PMF.map_comp ..,
    show J.map Prod.fst = Q.map fun r => freeTrials C r j from PMF.map_comp ..,
    show redraw (messageAndRest C Q j) (conditionalSnd P) =
      ((Q.map Prod.fst).bind fun (t, v) => (pairGiven G α C j t).map ((t, v), ·)).map read by
      simp only [redraw, messageAndRest, P, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
      rfl] at h
  exact h.trans (add_le_add_right (by
    simpa only [J, PMF.map_comp, Function.comp_def, read, freeTrials, restTranscript] using
      dist_map_le (Q.map fun r => (r.1, r.2 j)) _ read) _)

/-- The law of the selected message and the remaining transcript, keeping the message marginal
and generating the rest from the two-anchor conditional law. -/
noncomputable def messageAndAnchoredRest (Q : PMF Transcript) (j : Free) : PMF (Message × Rest j) :=
  ((messageAndRest C Q j).map Prod.fst).bind fun m =>
    (restGivenPair C Q j (none, none)).map (m, ·)

/-- The prior selected questions followed by the transcript law conditional on those questions. -/
noncomputable def questionsAndRest (Q : PMF Transcript) (j : Free) : PMF (PairQ × Rest j) :=
  ((law G.questions α).map Prod.snd).bind fun q => (restGivenPair C Q j q).map (q, ·)

/-- The prior selected questions independently of the two-anchor conditional transcript. -/
noncomputable def questionsAndAnchoredRest (Q : PMF Transcript) (j : Free) : PMF (PairQ × Rest j) :=
  ((law G.questions α).map Prod.snd).bind fun q =>
    (restGivenPair C Q j (none, none)).map (q, ·)

private theorem both_anchor_comparisons (S : RepeatedStrategy) (j : Free)
    (hW : ∃ r ∈ winsOnChecked G α C, r ∈ (transcriptLaw G α C S).support) :
    let Q := (transcriptLaw G α C S).filter (winsOnChecked G α C) hW
    let P := law G.questions α
    let w := (α : ℝ) ^ 2 / 2
    let d := dist (Q.map fun r => freeTrials C r j) P
    let e := 2 * d + dist (Q.map fun r => (r.1, r.2 j))
      ((Q.map Prod.fst).bind fun (t, v) => (pairGiven G α C j t).map ((t, v), ·))
    w * dist (messageAndAnchoredRest C Q j) (messageAndRest C Q j) ≤ 2 * w * d + e ∧
    w * dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j) ≤ (1 + w) * e := by
  intro Q P w d e
  let M₀ := P.map Prod.fst
  let L := conditionalSnd (messageAndRest C Q j)
  let K := restGivenPair C Q j
  have hw : 0 ≤ w := div_nonneg (sq_nonneg _) zero_le_two
  have he : dist (P.bind fun z => (K z.2).map (z, ·)) (P.bind fun z => (L z.1).map (z, ·)) ≤ e :=
    dist_prior_completions_given_wins G α C S j hW
  have hslice : w * dist (M₀.bind fun m => (K (none, none)).map (m, ·))
      (M₀.bind fun m => (L m).map (m, ·)) ≤ e := by
    refine (mass_mul_dist_slice_le P K L (none, none) w fun m => ?_).trans he
    have h := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (law_bothAnchors_le G.questions α m)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (noise α).property.1,
      ENNReal.toReal_ofReal α.property.1, coe_noise] at h
    exact (by ring : (α : ℝ) ^ 2 / 2 * (M₀ m).toReal = (M₀ m).toReal * ((α : ℝ) / 2) * α).symm ▸ h
  constructor
  · have hm : dist ((messageAndRest C Q j).map Prod.fst) M₀ ≤ d := by
      simpa only [M₀, messageAndRest, PMF.map_comp, Function.comp_def] using
        dist_map_le (Q.map fun r => freeTrials C r j) P Prod.fst
    have ha : dist (messageAndAnchoredRest C Q j)
        (M₀.bind fun m => (K (none, none)).map (m, ·)) ≤ d :=
      (dist_bind_le _ _ _).trans hm
    have hb := (dist_bind_le M₀ ((messageAndRest C Q j).map Prod.fst)
      fun m => (L m).map (m, ·)).trans (dist_comm M₀ _ ▸ hm)
    rw [bind_conditionalSnd (messageAndRest C Q j)] at hb
    nlinarith [dist_triangle (messageAndAnchoredRest C Q j)
      (M₀.bind fun m => (K (none, none)).map (m, ·)) (messageAndRest C Q j),
      dist_triangle (M₀.bind fun m => (K (none, none)).map (m, ·))
      (M₀.bind fun m => (L m).map (m, ·)) (messageAndRest C Q j)]
  · let k : Message × (Rest j) → PMF (PairQ × (Rest j)) :=
      fun (m, r) => (conditionalSnd P m).map (·, r)
    have hmap (H : Message → PMF (Rest j)) :
        (M₀.bind fun m => (H m).map (m, ·)).bind k =
          (P.bind fun z => (H z.1).map (z, ·)).map (Prod.map Prod.snd id) := by
      conv_rhs => rw [← bind_conditionalSnd P]
      simp only [M₀, k, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def, Prod.map_apply, id_eq]
      exact congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
    have hleft : w * dist (questionsAndAnchoredRest G α C Q j)
        ((M₀.bind fun m => (L m).map (m, ·)).bind k) ≤ e := by
      rw [show questionsAndAnchoredRest G α C Q j =
          (M₀.bind fun m => (K (none, none)).map (m, ·)).bind k by
        rw [hmap]
        simp only [questionsAndAnchoredRest, P, K, PMF.map_bind, PMF.map_comp, PMF.bind_map,
          Function.comp_def, Prod.map_apply, id_eq]]
      exact (mul_le_mul_of_nonneg_left (dist_bind_le _ _ _) hw).trans hslice
    have hright : dist ((M₀.bind fun m => (L m).map (m, ·)).bind k)
        (questionsAndRest G α C Q j) ≤ e := by
      rw [hmap L, show questionsAndRest G α C Q j = (P.bind fun z => (K z.2).map (z, ·)).map
          (Prod.map Prod.snd id) by
        simp only [questionsAndRest, P, K, PMF.map_bind, PMF.map_comp, PMF.bind_map,
          Function.comp_def, Prod.map_apply, id_eq], dist_comm]
      exact (dist_map_le _ _ _).trans he
    nlinarith [dist_triangle (questionsAndAnchoredRest G α C Q j)
      ((M₀.bind fun m => (L m).map (m, ·)).bind k) (questionsAndRest G α C Q j)]

private theorem sum_dist_freeTrials_given_wins_le (S : RepeatedStrategy)
    (hW : ∃ r ∈ winsOnChecked G α C, r ∈ (transcriptLaw G α C S).support) :
    let P := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let Q := P.filter W hW
    let p := (P.toOuterMeasure W).toReal
    (∑ j : Free, dist (Q.map fun r => freeTrials C r j) (law G.questions α)) ≤
      Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2) := by
  intro P W Q p
  refine Real.le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_)
  rw [Finset.card_univ, mul_div_assoc]
  gcongr
  exact sum_sq_dist_freeTrials_given_wins_le G α C S hW

/-- **BVY Lemma 4.6(3–4)** in summed form. Replacing the remaining transcript by its
two-anchor conditional law has small statistical cost, both when keeping the selected
message and when keeping a prior draw of the selected questions. The factor `α² / 2` is
the lower bound on the prior probability of two anchors given each supported message.
The convention of `conditionalSnd` supplies a PMF even for a null observation. -/
theorem sum_dist_anchoredRest_given_wins (S : RepeatedStrategy)
    (hW : ∃ r ∈ winsOnChecked G α C, r ∈ (transcriptLaw G α C S).support) :
    let P := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let Q := P.filter W hW
    let p := (P.toOuterMeasure W).toReal
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (Fintype.card Free * Real.log (Fintype.card (C → A × B) / p) / 2)
    w * (∑ j : Free, dist (messageAndAnchoredRest C Q j) (messageAndRest C Q j)) ≤
      (2 + 2 * w) * ε₁ + ε₂ ∧
    w * (∑ j : Free, dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j)) ≤
      (1 + w) * (2 * ε₁ + ε₂) := by
  classical
  intro P W Q p w ε₁ ε₂
  let d (j : Free) := dist (Q.map fun r => freeTrials C r j) (law G.questions α)
  let e (j : Free) := dist (Q.map fun r => (r.1, r.2 j))
    ((Q.map Prod.fst).bind fun (t, v) => (pairGiven G α C j t).map ((t, v), ·))
  have hd : ∑ j, d j ≤ ε₁ := sum_dist_freeTrials_given_wins_le G α C S hW
  have he : ∑ j, e j ≤ ε₂ := sum_dist_questions_given_wins_le G α C S hW
  have hw : 0 ≤ w := div_nonneg (sq_nonneg _) zero_le_two
  constructor
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ =>
      ((both_anchor_comparisons G α C S j hW).1).trans_eq (by ring :
        2 * w * d j + (2 * d j + e j) = (2 + 2 * w) * d j + e j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  · rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ => show w * dist (questionsAndAnchoredRest G α C Q j)
        (questionsAndRest G α C Q j) ≤ (1 + w) * (2 * d j + e j) from
      (both_anchor_comparisons G α C S j hW).2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    gcongr

private theorem pairRest_filter (S : RepeatedStrategy) (j : Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let E := winsOnRest G α C j
    let obs (z : Transcript) := ((freeTrials C z j).2, restTranscript C j z)
    ∃ hs' : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ (T.map obs).support,
      (T.filter W hs).map obs = (T.map obs).filter (Prod.snd ⁻¹' E) hs' ∧
      ((T.map obs).toOuterMeasure (Prod.snd ⁻¹' E)).toReal = (T.toOuterMeasure W).toReal := by
  intro T W E obs
  have hpre : obs ⁻¹' (Prod.snd ⁻¹' E) = W := preimage_winsOnRest G α C j
  have hs' : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ (T.map obs).support :=
    let ⟨z, hz, hzt⟩ := hs
    ⟨obs z, Set.mem_preimage.mp (hpre.symm ▸ hz), (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hzt, rfl⟩⟩
  refine ⟨hs', by
    rw [filter_map T obs (Prod.snd ⁻¹' E) hs' (hpre.symm ▸ hs)]
    congr 2
    exact hpre.symm, by rw [PMF.toOuterMeasure_map_apply, hpre]⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem priorAnchorPair_mass :
    (((law G.questions α).map Prod.snd) (none, none)).toReal = (α : ℝ) ^ 2 := by
  rw [map_snd_law, ← TwoProverGame.anchored_questions, TwoProverGame.anchored_questions_apply,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal α.property.1]

/-- Probability of the checked wins in the remaining transcript kernel with both
selected questions anchored. -/
@[expose] noncomputable def anchorWinProbability (S : RepeatedStrategy) (j : Free) : ℝ :=
  ((restKernel G α C S j (none, none)).toOuterMeasure (winsOnRest G α C j)).toReal

omit [Fintype A] [Fintype B] in
private theorem dist_actual_pair_marginal_le (Q : PMF Transcript) (j : Free) :
    let F := Q.map fun z => ((freeTrials C z j).2, restTranscript C j z)
    dist (F.map Prod.fst) ((law G.questions α).map Prod.snd) ≤
      dist (Q.map fun z => freeTrials C z j) (law G.questions α) := by
  simpa only [PMF.map_comp, Function.comp_def] using
    dist_map_le (Q.map fun z => freeTrials C z j) (law G.questions α) Prod.snd

/-- Compare the conditional win probabilities at two anchors with the overall win
probability. The summed bound preserves the prior two-anchor mass as a factor. -/
theorem sum_abs_anchorWinProbability_sub_le (S : RepeatedStrategy)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let p := (T.toOuterMeasure W).toReal
    let ε := Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2)
    (α : ℝ) ^ 2 * (∑ j : Free, |p - anchorWinProbability G α C S j|) ≤ p * ε := by
  classical
  intro T W p ε
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_dist_freeTrials_given_wins_le G α C S hs)
      ENNReal.toReal_nonneg)
  obtain ⟨hs', hF, hp⟩ := pairRest_filter G α C S j hs
  have h := weighted_abs_kernelEventProbability_sub_le ((law G.questions α).map Prod.snd)
    (restKernel G α C S j) (winsOnRest G α C j) _
    (map_pair_restTranscriptLaw G α C S j) hs' (none, none)
  dsimp only at h
  rw [hp, ← hF, priorAnchorPair_mass G α] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dist_actual_pair_marginal_le G α C (T.filter W hs) j)
    ENNReal.toReal_nonneg)

/-- Average the absolute difference of the unnormalized winning masses in the sampled
and two-anchor remaining transcript kernels. -/
@[expose] noncomputable def restKernelWinL1 (S : RepeatedStrategy) (j : Free) : ℝ :=
  open Classical in
  ∑ q, (((law G.questions α).map Prod.snd) q).toReal *
    ∑ r ∈ Finset.univ.filter (· ∈ winsOnRest G α C j),
      |(restKernel G α C S j q r).toReal -
        (restKernel G α C S j (none, none) r).toReal|

private theorem dist_actual_pair_rest_anchored_le (Q : PMF Transcript) (j : Free) :
    let F := Q.map fun z => ((freeTrials C z j).2, restTranscript C j z)
    dist F (questionsAndAnchoredRest G α C Q j) ≤
      dist (Q.map fun z => freeTrials C z j) (law G.questions α) +
        dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j) := by
  intro F
  have hb : dist F (questionsAndRest G α C Q j) ≤
      dist (F.map Prod.fst) ((law G.questions α).map Prod.snd) := by
    unfold questionsAndRest restGivenPair
    simpa only [bind_conditionalSnd] using
      dist_bind_le (F.map Prod.fst) ((law G.questions α).map Prod.snd)
        (fun q => (conditionalSnd F q).map (q, ·))
  linarith [dist_triangle F (questionsAndRest G α C Q j) (questionsAndAnchoredRest G α C Q j),
    dist_comm (questionsAndRest G α C Q j) (questionsAndAnchoredRest G α C Q j),
    dist_actual_pair_marginal_le G α C Q j]

/-- The conditional remaining transcript at two anchors is the two-anchor kernel
filtered by the winning event on the checked coordinates. -/
theorem restGivenPair_anchor_eq_filter (S : RepeatedStrategy) (j : Free)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support)
    (hα : 0 < (α : ℝ))
    (hwin : ∃ r ∈ winsOnRest G α C j, r ∈ (restKernel G α C S j (none, none)).support) :
    restGivenPair C ((transcriptLaw G α C S).filter (winsOnChecked G α C) hs) j
      (none, none) =
      (restKernel G α C S j (none, none)).filter (winsOnRest G α C j) hwin := by
  classical
  obtain ⟨hs', hF, _⟩ := pairRest_filter G α C S j hs
  rw [restGivenPair, hF]
  exact conditionalSnd_filteredKernel_eq_filter _ _ _ _ (map_pair_restTranscriptLaw G α C S j)
    hs' (none, none) (priorAnchorPair_mass G α ▸ (sq_pos_of_pos hα).ne') hwin

/-- The change from the winning remaining-transcript marginal to its two-anchor
conditional law, summed over unchecked coordinates. This is the comparison used
in [Bavarian, Vidick and Yuen, equation (68)][BavarianVidickYuen2022]. -/
theorem sum_dist_anchorRest_marginal_le (S : RepeatedStrategy)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let Q := T.filter W hs
    let p := (T.toOuterMeasure W).toReal
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (Fintype.card Free * Real.log (Fintype.card (C → A × B) / p) / 2)
    w * (∑ j : Free, dist (Q.map (restTranscript C j)) (restGivenPair C Q j (none, none))) ≤
      w * ε₁ + (1 + w) * (2 * ε₁ + ε₂) := by
  classical
  intro T W Q p w ε₁ ε₂
  have hd := sum_dist_freeTrials_given_wins_le G α C S hs
  have ha := (sum_dist_anchoredRest_given_wins G α C S hs).2
  dsimp only at hd ha
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun j => dist (Q.map fun z => freeTrials C z j) (law G.questions α) +
      dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j))
    fun j _ => ?_) (by positivity)).trans ?_
  · have h := dist_map_le (Q.map fun z => ((freeTrials C z j).2, restTranscript C j z))
      (questionsAndAnchoredRest G α C Q j) Prod.snd
    rw [show (questionsAndAnchoredRest G α C Q j).map Prod.snd =
          restGivenPair C Q j (none, none) from map_snd_bind_pair_const _ _, PMF.map_comp] at h
    exact h.trans (dist_actual_pair_rest_anchored_le G α C Q j)
  · rw [Finset.sum_add_distrib, mul_add]
    gcongr

/-- Summed unnormalized comparison in BVY Claim 5.18. Both kernels use the same retained
winning event, and the estimate remains valid at zero anchor rate. -/
theorem sum_restKernelWinL1_le (S : RepeatedStrategy)
    (hs : ∃ z ∈ winsOnChecked G α C, z ∈ (transcriptLaw G α C S).support) :
    let T := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let p := (T.toOuterMeasure W).toReal
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (Fintype.card Free * Real.log (Fintype.card (C → A × B) / p) / 2)
    w * (∑ j : Free, restKernelWinL1 G α C S j) ≤
      p * ((2 * w + 1 / 2) * ε₁ + 2 * ((1 + w) * (2 * ε₁ + ε₂))) := by
  classical
  intro T W p w ε₁ ε₂
  let Q := T.filter W hs
  let d (j : Free) := dist (Q.map fun z => freeTrials C z j) (law G.questions α)
  let a (j : Free) := dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j)
  have hw : 0 ≤ w := div_nonneg (sq_nonneg _) zero_le_two
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hpoint (j : Free) : w * restKernelWinL1 G α C S j ≤
      p * ((2 * w + 1 / 2) * d j + 2 * w * a j) := by
    let F := Q.map fun z => ((freeTrials C z j).2, restTranscript C j z)
    obtain ⟨hs', hF, hpeq⟩ := pairRest_filter G α C S j hs
    have hx := restrictedKernelL1_le ((law G.questions α).map Prod.snd)
      (restKernel G α C S j) (winsOnRest G α C j) _
      (map_pair_restTranscriptLaw G α C S j) hs' (none, none)
    dsimp only at hx
    rw [hpeq, ← hF, priorAnchorPair_mass G α,
      show (α : ℝ) ^ 2 = 2 * w from (mul_div_cancel₀ _ two_ne_zero).symm] at hx
    change (2 * w) * restKernelWinL1 G α C S j ≤
      p * (2 * (2 * w) * dist F (questionsAndAnchoredRest G α C Q j) +
        dist (F.map Prod.fst) ((law G.questions α).map Prod.snd)) at hx
    have hA : dist F (questionsAndAnchoredRest G α C Q j) ≤ d j + a j :=
      dist_actual_pair_rest_anchored_le G α C Q j
    have hd : dist (F.map Prod.fst) ((law G.questions α).map Prod.snd) ≤ d j :=
      dist_actual_pair_marginal_le G α C Q j
    linarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ p * (4 * w) by positivity),
      mul_le_mul_of_nonneg_left hd hp]
  have hd : ∑ j, d j ≤ ε₁ := sum_dist_freeTrials_given_wins_le G α C S hs
  have ha : w * ∑ j, a j ≤ (1 + w) * (2 * ε₁ + ε₂) :=
    (sum_dist_anchoredRest_given_wins G α C S hs).2
  refine le_trans ?_ (show p * ((2 * w + 1 / 2) * ∑ j, d j + 2 * (w * ∑ j, a j)) ≤ _ by gcongr)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hpoint j).trans_eq (by ring)

/-- Redraw the selected trial from the prior independently of the remaining transcript. -/
@[expose] noncomputable def priorTrialAndRest (Q : PMF Transcript) (j : Free) :
    PMF ((Message × PairQ) × Rest j) :=
  (law G.questions α).bind fun z => (Q.map (restTranscript C j)).map (z, ·)

/-- Replace the entire selected trial by an independent prior draw, while retaining
the original winning marginal of the remaining transcript. This controls the change of law
in the proof of [Bavarian, Vidick and Yuen, equation (48)][BavarianVidickYuen2022]
(arXiv:1509.07466v2, §5.2, printed pp. 25–26), before projecting to either question.
As in `sum_dist_anchoredRest_given_wins`, the weight `w = α² / 2` is the lower bound on
the prior probability of two anchors given each supported message. -/
theorem sum_dist_trial_rest_independent_given_wins (S : RepeatedStrategy)
    (hW : ∃ r ∈ winsOnChecked G α C, r ∈ (transcriptLaw G α C S).support) :
    let P := transcriptLaw G α C S
    let W := winsOnChecked G α C
    let Q := P.filter W hW
    let p := (P.toOuterMeasure W).toReal
    let w := (α : ℝ) ^ 2 / 2
    let ε₁ := Real.sqrt (Fintype.card Free * Real.log (1 / p) / 2)
    let ε₂ := Real.sqrt (Fintype.card Free * Real.log (Fintype.card (C → A × B) / p) / 2)
    w * ∑ j : Free, dist (Q.map fun r => (freeTrials C r j, restTranscript C j r))
      (priorTrialAndRest G α C Q j) ≤
      2 * (w * ε₁ + (1 + w) * (2 * ε₁ + ε₂)) := by
  classical
  intro P W Q p w ε₁ ε₂
  have hw : 0 ≤ w := div_nonneg (sq_nonneg _) zero_le_two
  have hlocal (j : Free) :
      dist (Q.map fun r => (freeTrials C r j, restTranscript C j r))
        (priorTrialAndRest G α C Q j) ≤
        2 * (dist (Q.map fun r => freeTrials C r j) (law G.questions α) +
          dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j)) := by
    let J := Q.map fun r => (freeTrials C r j, restTranscript C j r)
    let K := restGivenPair C Q j
    let T := (law G.questions α).bind fun z => (K z.2).map (z, ·)
    let T₀ := (law G.questions α).bind fun z => (K (none, none)).map (z, ·)
    have hJ : (J.map Prod.fst).bind (fun z => (K z.2).map (z, ·)) = J := by
      conv_rhs => rw [← bind_conditionalSnd J]
      exact bind_congr_on_support _ _ _ fun z hz =>
        congrArg (PMF.map (z, ·)) (conditionalSnd_restTranscript_given_wins G α C S j hW z hz).symm
    have hfirst : dist J T ≤ dist (Q.map fun r => freeTrials C r j) (law G.questions α) := by
      have h := dist_bind_le (J.map Prod.fst) (law G.questions α) (fun z => (K z.2).map (z, ·))
      rw [hJ] at h
      simpa only [J, PMF.map_comp, Function.comp_def] using h
    have hsecond : dist T T₀ =
        dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j) := by
      simpa only [T, T₀, questionsAndAnchoredRest, questionsAndRest, dist_bind_pair, sum_map_mul]
        using Finset.sum_congr rfl fun (z : Message × PairQ) _ =>
          congrArg (_ * ·) (dist_comm (K z.2) (K (none, none)))
    have hlast : dist T₀ (priorTrialAndRest G α C Q j) ≤ dist J T₀ := by
      rw [priorTrialAndRest, dist_bind_pair, ← Finset.sum_mul, sum_toReal, one_mul, dist_comm]
      simpa only [J, T₀, PMF.map_comp, Function.comp_def, map_snd_bind_pair_const] using
        dist_map_le J T₀ Prod.snd
    linarith [dist_triangle J T T₀, dist_triangle J T₀ (priorTrialAndRest G α C Q j)]
  have hd : ∑ j, dist (Q.map fun r => freeTrials C r j) (law G.questions α) ≤ ε₁ :=
    sum_dist_freeTrials_given_wins_le G α C S hW
  have ha : w * ∑ j, dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j) ≤
      (1 + w) * (2 * ε₁ + ε₂) := (sum_dist_anchoredRest_given_wins G α C S hW).2
  refine le_trans ?_ (show 2 *
      (w * ∑ j, dist (Q.map fun r => freeTrials C r j) (law G.questions α) +
        w * ∑ j, dist (questionsAndAnchoredRest G α C Q j) (questionsAndRest G α C Q j)) ≤ _ by
    gcongr)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by linarith [mul_le_mul_of_nonneg_left (hlocal j) hw]

end Cslib.PCP.AnchoredDependency
