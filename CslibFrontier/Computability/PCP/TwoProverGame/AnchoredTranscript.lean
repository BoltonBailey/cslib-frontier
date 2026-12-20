/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AnchoredConditioning
public import CslibFrontier.Computability.PCP.TwoProverGame.PlayerSwap
import CslibFrontier.Probability.Conditioning.Map
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.Product.Resample

/-!
# The transcript with one noisy message omitted

For an unchecked coordinate, the rest of the transcript is sampled by first fixing that
coordinate's question pair and then sampling every other trial and the checked answers.
This is the conditional independence used in the proof of
[Bavarian, Vidick and Yuen, Lemma 4.6(3)][BavarianVidickYuen2022], arXiv:1509.07466v2,
pp. 14–15. The winning event depends only on the rest of the transcript, so the
independence survives conditioning on the checked wins.

## Main definitions

* `swapInfo`: exchange the players in the checked questions and noisy messages.

## Main results

* `map_trial_restTranscriptLaw`: the remaining transcript uses only the selected question pair.
* `conditionalSnd_restTranscript_given_wins`: the same conditional law after checked wins.
-/

public section

open scoped unitInterval

namespace Cslib.PCP.AnchoredDependency

open Cslib.Probability.PMF
open ParallelRepetition (Revealed Shared)

variable {X Y A B ι κ : Type*} {n : ℕ}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "PairQ" => (Option X × Option Y)
local notation "Trial" => ((Option X ⊕ Option Y) × PairQ)
local notation "RepeatedStrategy" => QuantumStrategy (Fin n → Option X) (Fin n → Option Y)
  (Fin n → A) (Fin n → B) ι κ

variable (G : TwoProverGame X Y A B) (α : I) (C : Finset (Fin n))

local notation "Free" => {i : Fin n // i ∉ C}
local notation "Info" => Revealed (Option X) (Option Y) C
local notation "Rest" => Shared (Option X) (Option Y) A B C
local notation "Transcript" => ((Info × (C → A × B)) × (Free → PairQ))

/-- Exchange the players in the checked questions and noisy messages. -/
@[expose] def swapInfo : Revealed X Y C ≃ Revealed Y X C where
  toFun t := ⟨Prod.swap ∘ t.questions, Sum.swap ∘ t.halves⟩
  invFun t := ⟨Prod.swap ∘ t.questions, Sum.swap ∘ t.halves⟩
  left_inv t := by
    rcases t with ⟨qs, ms⟩
    exact congrArg (Revealed.mk qs) (funext fun i => Sum.swap_swap (ms i))
  right_inv t := by
    rcases t with ⟨qs, ms⟩
    exact congrArg (Revealed.mk qs) (funext fun i => Sum.swap_swap (ms i))

/-- Keep the checked questions and answers and the messages at all other unchecked trials. -/
@[expose] def restTranscript (j : Free) (r : Transcript) : Rest j :=
  let ((t, v), _) := r
  Shared.ofRevealed j t v

/-- The checked wins are determined by the remaining transcript. -/
def winsOnRest (j : Free) : Set (Rest j) :=
  {r | ∀ i : C, (G.anchored α).accepts (r.questions i).1 (r.questions i).2
    (r.answers i).1 (r.answers i).2}

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem preimage_winsOnRest (j : Free) :
    restTranscript C j ⁻¹' winsOnRest G α C j = winsOnChecked (A := A) (B := B) G α C := by
  ext ⟨⟨t, v⟩, u⟩
  rfl

/-- Given the selected question pair, draw every other trial and form the remaining
transcript. The erased message slot can be filled with any value. -/
noncomputable def restKernel (S : RepeatedStrategy) (j : Free) (q : PairQ) : PMF (Rest j) :=
  (pi fun _ : C => (G.anchored α).questions).bind fun checked =>
    (pi fun _ : Free => law G.questions α).bind fun u =>
      (completeTranscript C S checked (Function.update u j (Sum.inl none, q))).map
        (restTranscript C j)

omit [Fintype X] [Fintype Y] in
private theorem map_rest_complete_update (S : RepeatedStrategy) (j : Free)
    (checked : C → PairQ) (u : Free → Trial) (m : Option X ⊕ Option Y) (q : PairQ) :
    (completeTranscript C S checked (Function.update u j (m, q))).map (restTranscript C j) =
      (completeTranscript C S checked (Function.update u j (Sum.inl none, q))).map
        (restTranscript C j) := by
  simp only [completeTranscript, PMF.map_comp, Function.comp_def, restTranscript,
    Shared.ofRevealed.eq_1, Revealed.combine]
  congr 1
  · exact funext fun v => congrArg (Shared.mk checked · v)
      (funext fun i => by simp only [Function.update_of_ne i.property])
  · exact congrArg (checkedAnswerLaw C S) (congrArg _ (congrArg (checked, ·)
      (funext fun i => by by_cases h : i = j <;> simp [h])))

/-- The joint law of the selected trial and remaining transcript samples the latter from
a kernel depending only on the selected question pair. -/
theorem map_trial_restTranscriptLaw (S : RepeatedStrategy) (j : Free) :
    (transcriptLaw G α C S).map (fun r => (freeTrials C r j, restTranscript C j r)) =
      (law G.questions α).bind fun trial =>
        (restKernel G α C S j trial.2).map (trial, ·) := by
  have hread (t : C → PairQ) (u : Free → Trial) :
      (completeTranscript C S t u).map (fun r => (freeTrials C r j, restTranscript C j r)) =
        ((completeTranscript C S t u).map (restTranscript C j)).map (u j, ·) := by
    simp only [completeTranscript, PMF.map_comp, Function.comp_def, freeTrials]
  simp only [transcriptLaw_eq_complete, PMF.map_bind, hread]
  refine (congrArg _ (funext fun t =>
    (bind_pi_update (fun _ : Free => law G.questions α) j
      (fun trial u => ((completeTranscript C S t u).map (restTranscript C j)).map
        (trial, ·))).symm)).trans ?_
  rw [PMF.bind_comm]
  simp only [restKernel, PMF.map_bind]
  congr 1 with ⟨m, q⟩ : 1
  congr 1 with t : 1
  rw [pi_update_pure, PMF.bind_map]
  congr 1 with u : 1
  exact congrArg (PMF.map ((m, q), ·)) (map_rest_complete_update C S j t u m q)

/-- The selected question pair followed by its remaining transcript kernel. -/
theorem map_pair_restTranscriptLaw (S : RepeatedStrategy) (j : Free) :
    (transcriptLaw G α C S).map (fun r => ((freeTrials C r j).2, restTranscript C j r)) =
      ((law G.questions α).map Prod.snd).bind fun q =>
        (restKernel G α C S j q).map (q, ·) := by
  simpa only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def,
    Prod.map_apply, id_eq] using
      congrArg (PMF.map (Prod.map Prod.snd id)) (map_trial_restTranscriptLaw G α C S j)

/-- The checked questions and the noisy messages other than the selected one. -/
structure RestQuestions (X Y : Type*) {n : ℕ} (C : Finset (Fin n)) (j : {i : Fin n // i ∉ C}) where
  /-- The pairs on the checked coordinates. -/
  questions : C → X × Y
  /-- The noisy messages on the other free coordinates. -/
  halves : {i : {k : Fin n // k ∉ C} // i ≠ j} → X ⊕ Y
  deriving Fintype

local notation "Saved" => RestQuestions (Option X) (Option Y) C

/-- Forget the selected message in the question information. -/
def omitMessage (j : Free) (t : Info) : Saved j :=
  ⟨t.questions, fun i => t.halves i⟩

/-- Forget the answers in the remaining transcript. -/
def restQuestions (j : Free) (r : Rest j) : Saved j :=
  ⟨r.questions, r.halves⟩

/-- Restore the full checked transcript by inserting the selected noisy message. -/
@[expose] def restoreCheckedTranscript (j : Free) (r : Rest j) (msg : Option X ⊕ Option Y) :
    Info × ((C → A) × (C → B)) :=
  (⟨r.questions, fun i => if hi : i = j then msg else r.halves ⟨i, hi⟩⟩,
    (Prod.fst ∘ r.answers, Prod.snd ∘ r.answers))

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- Forgetting the selected message after restoration leaves precisely the saved questions. -/
theorem omitMessage_restoreCheckedTranscript (j : Free) (r : Rest j) (msg : Option X ⊕ Option Y) :
    omitMessage C j (restoreCheckedTranscript C j r msg).1 = restQuestions C j r := by
  unfold omitMessage restoreCheckedTranscript restQuestions
  congr 1
  exact funext fun i => dite_eq_right i.property

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- Restoration records the supplied message at the selected coordinate. -/
theorem halves_restoreCheckedTranscript (j : Free) (r : Rest j) (msg : Option X ⊕ Option Y) :
    (restoreCheckedTranscript C j r msg).1.halves j = msg := by
  simp only [restoreCheckedTranscript, dite_true]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- The retained questions and checked answers determine the remaining transcript. -/
theorem restQuestions_answers_injective (j : Free) :
    Function.Injective (fun r : Rest j => (restQuestions C j r, r.answers)) := by
  rintro ⟨qs, hs, a⟩ ⟨qs', hs', a'⟩ h
  unfold restQuestions at h
  cases h
  rfl

/-- Restore the unused message with a dummy value so that the full questions can be recombined. -/
@[expose] def restoreMessage (j : Free) (t : Saved j) : Info :=
  ⟨t.questions, fun i => if hi : i = j then Sum.inl none else t.halves ⟨i, hi⟩⟩

/-- The retained question information has a distribution independent of the selected pair. -/
noncomputable def restQuestionsLaw (j : Free) : PMF (Saved j) :=
  (infoLaw G α C).map (omitMessage C j)

/-- Reconstruct the full question tuples from the retained information and a fixed selected
pair. Other free coordinates are filled in from their own noisy messages. -/
@[expose] noncomputable def questionsGivenRest (j : Free) (t : Saved j) (q : PairQ) :
    PMF (Fin n → PairQ) :=
  let full := restoreMessage C j t
  (pi (Function.update (fun i => pairGiven G α C i full) j (PMF.pure q))).map full.combine

/-- The distribution of the checked answers under the question law reconstructed from
the retained information. -/
@[expose] noncomputable def answersGivenRest (S : RepeatedStrategy) (j : Free) (t : Saved j)
    (q : PairQ) : PMF (C → A × B) :=
  (questionsGivenRest G α C j t q).bind (checkedAnswerLaw C S)

omit [Fintype A] [Fintype B] in
/-- Omitting the selected message and setting the selected question pair is equivalent
to replacing just that coordinate in the product of conditional question laws. -/
theorem questionsGivenRest_omit (j : Free) (t : Info) (q : PairQ) :
    questionsGivenRest G α C j (omitMessage C j t) q =
      (pi (Function.update (fun i => pairGiven G α C i t) j (PMF.pure q))).map t.combine := by
  refine congrArg (PMF.map t.combine) (congrArg pi (funext fun i => ?_))
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hi, pairGiven, restoreMessage, omitMessage, dite_eq_right hi]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
private theorem pairGiven_swap (i : Free) (t : Info) :
    pairGiven G.swap α C i (swapInfo C t) = (pairGiven G α C i t).map Prod.swap := by
  change conditionalSnd (law (G.questions.map Prod.swap) α) (Sum.swap (t.halves i)) = _
  rw [← map_swap_law]
  exact conditionalSnd_map_prodCongr (law G.questions α)
    (Equiv.sumComm _ _) (Equiv.prodComm _ _) (t.halves i)

/-- Reassemble the checked and free parts of a full question tuple. -/
@[expose] def appendQuestions {Q : Type*} (checked : C → Q) (free : Free → Q) : Fin n → Q :=
  (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ => Q).symm (checked, free)

omit [Fintype X] [Fintype Y] in
/-- Applying a function to a completed question tuple applies it to both parts. -/
theorem project_combine {Q : Type*} (f : PairQ → Q) (t : Info) (u : Free → PairQ) :
    f ∘ t.combine u = appendQuestions C (f ∘ t.questions) (f ∘ u) := by
  funext i
  by_cases hi : i ∈ C <;>
    simp [appendQuestions, Revealed.combine, Equiv.piEquivPiSubtypeProd_symm_apply, hi]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- Projecting a completed question tuple projects the checked questions and each free factor. -/
theorem map_pi_combine {U : Type*} [Finite U] [Finite PairQ] (f : PairQ → U)
    (t : Info) (p : Free → PMF PairQ) :
    ((pi p).map t.combine).map (fun q => f ∘ q) =
      (pi fun i => (p i).map f).map (appendQuestions C (f ∘ t.questions)) := by
  rw [PMF.map_comp, show (fun q => f ∘ q) ∘ t.combine =
      appendQuestions C (f ∘ t.questions) ∘ (fun q : Free → PairQ => f ∘ q) from
    funext (project_combine C f t), ← PMF.map_comp]
  exact congrArg (PMF.map _) (pi_map p (fun _ => f)).symm

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
/-- Projection also commutes with setting the selected coordinate to a fixed question. -/
theorem map_pi_update_combine {U : Type*} [Finite U] [Finite PairQ] (f : PairQ → U)
    (t : Info) (p : Free → PMF PairQ) (j : Free) (z : PairQ) :
    ((pi (Function.update p j (PMF.pure z))).map t.combine).map (fun q => f ∘ q) =
      (pi (Function.update (fun i => (p i).map f) j (PMF.pure (f z)))).map
        (appendQuestions C (f ∘ t.questions)) := by
  rw [map_pi_combine]
  congr 2
  funext i
  rw [Function.apply_update (fun _ => PMF.map f), PMF.pure_map]

omit [Fintype A] [Fintype B] in
/-- Completing a remaining transcript commutes with exchanging the players. -/
theorem questionsGivenRest_swap (j : Free) (t : Info) (q : PairQ) :
    questionsGivenRest G.swap α C j (omitMessage C j (swapInfo C t)) q.swap =
      (questionsGivenRest G α C j (omitMessage C j t) q).map (fun u => Prod.swap ∘ u) := by
  rw [questionsGivenRest_omit, questionsGivenRest_omit,
    map_pi_update_combine C Prod.swap t (fun i => pairGiven G α C i t) j q]
  simp only [pairGiven_swap]
  rfl

omit [Fintype A] [Fintype B] in
/-- Each retained message in a supported observation is itself possible under the prior. -/
theorem mem_support_halves_of_mem_support_restQuestionsLaw (j : Free) (t : Saved j)
    (ht : t ∈ (restQuestionsLaw G α C j).support) (i : {i : Free // i ≠ j}) :
    t.halves i ∈ ((law G.questions α).map Prod.fst).support := by
  obtain ⟨full, hfull, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
  simp only [infoLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hfull
  obtain ⟨_, -, halves, hhalves, rfl⟩ := hfull
  exact (mem_support_pi_iff _ _).mp hhalves i

/-- With the selected pair fixed, sample the retained information first and then the answers.
This disintegration keeps the same experiment as the original transcript kernel. -/
theorem map_restKernel_eq_bind (S : RepeatedStrategy) (j : Free) (q : PairQ) :
    (restKernel G α C S j q).map (fun r => (restQuestions C j r, r.answers)) =
      (restQuestionsLaw G α C j).bind fun t =>
        (answersGivenRest G α C S j t q).map (t, ·) := by
  let finish (t : Info) (u : Free → PairQ) :=
    (checkedAnswerLaw C S (t.combine (Function.update u j q))).map (omitMessage C j t, ·)
  have hread (checked : C → PairQ) (u : Free → Trial) :
      ((completeTranscript C S checked (Function.update u j (Sum.inl none, q))).map
        (restTranscript C j)).map (fun r => (restQuestions C j r, r.answers)) =
          finish ⟨checked, Prod.fst ∘ u⟩ (Prod.snd ∘ u) := by
    simp only [completeTranscript, PMF.map_comp, Function.comp_def, restTranscript,
      Shared.ofRevealed.eq_1, restQuestions, finish, omitMessage, Revealed.combine]
    congr 1
    · exact funext fun v => congrArg (·, v) (congrArg (RestQuestions.mk checked)
        (funext fun i => by simp only [Function.update_of_ne i.property]))
    · exact congrArg (checkedAnswerLaw C S) (congrArg _ (congrArg (checked, ·)
        (funext fun i => by by_cases hi : i = j <;> simp [hi])))
  simp only [restKernel, restQuestionsLaw, infoLaw, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, hread]
  congr 1 with checked : 1
  have h := congrArg (PMF.bind · fun (m, u) => finish ⟨checked, m⟩ u)
    (pi_joint_eq_bind_conditionalSnd (fun _ : Free => law G.questions α))
  simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def] at h
  refine h.trans (congrArg _ (funext fun m => ?_))
  rw [answersGivenRest, questionsGivenRest_omit, pi_update_pure, PMF.bind_map, PMF.bind_map,
    PMF.map_bind]
  rfl

private theorem conditionalSnd_filter_forget {U V R : Type*} (prior : PMF U)
    (forget : U → V) (K : V → PMF R) (E : Set R)
    (hE : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ (prior.bind fun x => (K (forget x)).map (x, ·)).support)
    (x : U) :
    let J := prior.bind fun y => (K (forget y)).map (y, ·)
    let F := J.filter (Prod.snd ⁻¹' E) hE
    x ∈ (F.map Prod.fst).support →
      conditionalSnd F x = conditionalSnd (F.map (Prod.map forget id)) (forget x) := by
  intro J F hx
  let J' := (prior.map forget).bind fun y => (K y).map (y, ·)
  have hJ : J.map (Prod.map forget id) = J' := by
    simp only [J, J', PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def,
      Prod.map_apply, id_eq]
  have hE' : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ J'.support :=
    let ⟨z, hz, hs⟩ := hE
    ⟨Prod.map forget id z, hz, hJ ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hs, rfl⟩⟩
  rw [show F.map (Prod.map forget id) = J'.filter (Prod.snd ⁻¹' E) hE' from
    (filter_map J (Prod.map forget id) (Prod.snd ⁻¹' E) (hJ ▸ hE') hE).symm.trans (by congr 1)]
  have hp : (prior.map forget) (forget x) ≠ 0 := by
    obtain ⟨⟨y, r⟩, hyr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    have hmass := (PMF.mem_support_iff _ _).mp (PMF.support_filter .. ▸ hyr).2
    rw [bind_map_prodMk_apply] at hmass
    exact ne_of_gt ((pos_iff_ne_zero.mpr (left_ne_zero_of_mul hmass)).trans_le
      (le_map_apply prior forget y))
  apply conditionalSnd_eq_of_scaled_slices F _ x (forget x)
    ((prior.map forget) (forget x)) (prior x) hx hp (PMF.apply_ne_top _ _)
  intro r
  rw [show F (x, r) = _ from PMF.filter_apply .., PMF.filter_apply, ← PMF.toOuterMeasure_apply,
    ← PMF.toOuterMeasure_apply, show J'.toOuterMeasure (Prod.snd ⁻¹' E) =
      J.toOuterMeasure (Prod.snd ⁻¹' E) from hJ ▸ PMF.toOuterMeasure_map_apply ..]
  by_cases hr : r ∈ E
  · simp only [Set.indicator_of_mem, hr, Set.mem_preimage, J, J', bind_map_prodMk_apply]
    ac_rfl
  · simp [Set.indicator_of_notMem, hr]

/-- After conditioning on the checked wins, the remaining transcript given the selected pair
and its noisy message has the same law as when given the pair alone. -/
theorem conditionalSnd_restTranscript_given_wins (S : RepeatedStrategy) (j : Free)
    (hW : ∃ r ∈ winsOnChecked G α C, r ∈ (transcriptLaw G α C S).support) (trial : Trial) :
    let Q := (transcriptLaw G α C S).filter (winsOnChecked G α C) hW
    let J := Q.map fun r => (freeTrials C r j, restTranscript C j r)
    trial ∈ (J.map Prod.fst).support →
      conditionalSnd J trial =
        conditionalSnd (Q.map fun r => ((freeTrials C r j).2, restTranscript C j r)) trial.2 := by
  let observe : Transcript → Trial × Rest j := fun r => (freeTrials C r j, restTranscript C j r)
  have hpre : observe ⁻¹' (Prod.snd ⁻¹' winsOnRest G α C j) = winsOnChecked G α C :=
    preimage_winsOnRest G α C j
  have hE : ∃ z ∈ Prod.snd ⁻¹' winsOnRest G α C j,
      z ∈ ((transcriptLaw G α C S).map observe).support :=
    let ⟨r, hr, hs⟩ := hW
    ⟨observe r, Set.mem_preimage.mp (hpre.symm ▸ hr),
      (PMF.mem_support_map_iff _ _ _).mpr ⟨r, hs, rfl⟩⟩
  have hF : ((transcriptLaw G α C S).filter (winsOnChecked G α C) hW).map observe =
      ((law G.questions α).bind fun x => (restKernel G α C S j x.2).map (x, ·)).filter
        (Prod.snd ⁻¹' winsOnRest G α C j) (map_trial_restTranscriptLaw G α C S j ▸ hE) := by
    rw [show ((transcriptLaw G α C S).filter (winsOnChecked G α C) hW).map observe =
      ((transcriptLaw G α C S).filter _ (hpre ▸ hW)).map observe by congr,
      ← filter_map (transcriptLaw G α C S) observe _ hE (hpre ▸ hW)]
    congr 1
    exact map_trial_restTranscriptLaw G α C S j
  dsimp only
  rw [show ((transcriptLaw G α C S).filter (winsOnChecked G α C) hW).map
      (fun r => ((freeTrials C r j).2, restTranscript C j r)) =
      (((transcriptLaw G α C S).filter (winsOnChecked G α C) hW).map observe).map
        (Prod.map Prod.snd id) by
      simp only [PMF.map_comp, observe, Function.comp_def, Prod.map_apply, id_eq], hF]
  exact conditionalSnd_filter_forget (law G.questions α) Prod.snd (restKernel G α C S j)
    (winsOnRest G α C j) (map_trial_restTranscriptLaw G α C S j ▸ hE) trial

end Cslib.PCP.AnchoredDependency
