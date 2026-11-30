/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerTally
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay

/-!
# Choice transcripts for layer weight evaluation

A branch skips a gate or supplies a list of OR choices for it. A passing branch
replays a valid tree at every selected gate and matches the expected count and
total weight. This connects the per-certificate replay to the layer tally in
van Melkebeek and Prakriya [VanMelkebeekPrakriya2019], preprint Appendix A, Algorithm 2.
-/

public section

open Finset

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G} {k : ℕ}

/-- A choice list for each selected gate of layer `k`. -/
abbrev LayerChoices (C : LayeredSemiUnboundedCircuit G) (k : ℕ) :=
  {g // C.layer g = k} → Option (List G)

/-- Replay a supplied certificate using the root and fuel for this layer. -/
@[expose] def replayAtLayerGate [DecidableRel C.orChild] (w : G → ℕ)
    (g : {g // C.layer g = k}) (choices : List G) : Option ℕ :=
  C.replayProofTree w (2 ^ (k + 1) - 1) [g.val] choices

open Classical in
/-- Compare the count and weight sum using the results of the bounded replay.
A failed replay at any selected gate disqualifies the transcript. -/
@[expose] def LayerChoices.Passes [Fintype G] [DecidableRel C.orChild]
    (w : G → ℕ) (count total : ℕ) (branch : LayerChoices C k) : Prop :=
  let selected := univ.filter fun g => (branch g).isSome
  let replay := fun g : {g // C.layer g = k} =>
    (branch g).bind (replayAtLayerGate w g)
  (∀ g ∈ selected, (replay g).isSome) ∧ selected.card = count ∧
    (∑ g ∈ selected, (replay g).getD 0) = total

private def LayerTranscript.toChoices (t : LayerTranscript C k) : LayerChoices C k :=
  fun g => (t g).map ProofTree.choices

private theorem LayerTranscript.replay_toChoices [DecidableRel C.orChild]
    (w : G → ℕ) (t : LayerTranscript C k) (g : {g // C.layer g = k}) :
    (t.toChoices g).bind (replayAtLayerGate w g) = (t g).map (ProofTree.weight w) := by
  cases h : t g with
  | none => simp [LayerTranscript.toChoices, h]
  | some p =>
      simpa only [LayerTranscript.toChoices, h, Option.map_some, Option.bind_some,
        replayAtLayerGate, g.property] using p.replay_choices_of_layer w

open Classical in
private theorem passes_toChoices [Fintype G] [DecidableRel C.orChild]
    (w : G → ℕ) (t : LayerTranscript C k) :
    t.toChoices.Passes w t.selected.card (∑ g ∈ t.selected, t.weightAt w g) := by
  have hsel : univ.filter (fun g => (t.toChoices g).isSome) = t.selected := by
    ext g
    simp [LayerTranscript.selected, LayerTranscript.toChoices]
  simp only [LayerChoices.Passes, hsel, LayerTranscript.replay_toChoices, LayerTranscript.weightAt]
  exact ⟨fun g hg => by simpa [LayerTranscript.selected] using hg, trivial, trivial⟩

open Classical in
private theorem exists_transcript_of_passes [Fintype G] [DecidableRel C.orChild]
    {w : G → ℕ} {count total : ℕ} {branch : LayerChoices C k}
    (h : branch.Passes w count total) :
    ∃ t : LayerTranscript C k, t.toChoices = branch ∧ t.selected.card = count ∧
      (∑ g ∈ t.selected, t.weightAt w g) = total := by
  let replay (g : {g // C.layer g = k}) :=
    (branch g).bind (replayAtLayerGate w g)
  obtain ⟨hvalid, hcount, hsum⟩ := h
  have hex (g : {g // C.layer g = k}) (hg : (branch g).isSome) :
      ∃ p : ProofTree C g.val, some p.choices = branch g ∧ some (p.weight w) = replay g := by
    cases hbranch : branch g with
    | none => simp [hbranch] at hg
    | some choices =>
      have hsome := hvalid g (mem_filter.mpr ⟨mem_univ _, hg⟩)
      change (replay g).isSome at hsome
      cases hr : replay g with
      | none => simp [hr] at hsome
      | some weight =>
        have hv : C.replayProofTree w (2 ^ (C.layer g.val + 1) - 1) [g.val] choices =
            some weight := by
          simpa only [replay, hbranch, Option.bind_some, replayAtLayerGate, g.property] using hr
        obtain ⟨p, hc, hw⟩ := proofTree_of_replay w hv
        exact ⟨p, congrArg some hc, congrArg some hw⟩
  let t : LayerTranscript C k := fun g =>
    if hg : (branch g).isSome then some (hex g hg).choose else none
  have hchoices (g : {g // C.layer g = k}) : t.toChoices g = branch g := by
    cases hg : branch g with
    | none => simp [LayerTranscript.toChoices, t, hg]
    | some choices =>
      have hs : (branch g).isSome := by simp [hg]
      simpa only [LayerTranscript.toChoices, t, dite_eq_left hs, Option.map_some, hg] using
        (hex g hs).choose_spec.1
  have hweight (g : {g // C.layer g = k}) : t.weightAt w g = (replay g).getD 0 := by
    cases hg : branch g with
    | none => simp [LayerTranscript.weightAt, t, replay, hg]
    | some choices =>
      have hs : (branch g).isSome := by simp [hg]
      simpa only [LayerTranscript.weightAt, t, dite_eq_left hs, Option.map_some] using
        congrArg (fun value : Option ℕ => value.getD 0) (hex g hs).choose_spec.2
  have hs : t.selected = univ.filter (fun g => (branch g).isSome) := by
    ext g
    simp only [LayerTranscript.selected, mem_filter, mem_univ, true_and]
    simpa [LayerTranscript.toChoices] using congrArg Option.isSome (hchoices g)
  refine ⟨t, funext hchoices, hs ▸ hcount, ?_⟩
  simpa only [hweight, hs] using hsum

private theorem eq_minimumChoices_of_passes [Fintype G] [DecidableRel C.orChild]
    (w : G → ℕ) (branch : LayerChoices C k)
    (hisolated : ∀ g : {g // C.layer g = k}, C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p)
    (h : branch.Passes w (LayerTranscript.minimum C k w).selected.card
      (∑ g ∈ (LayerTranscript.minimum C k w).selected,
        (LayerTranscript.minimum C k w).weightAt w g)) :
    branch = (LayerTranscript.minimum C k w).toChoices := by
  obtain ⟨t, hchoices, hcount, hweight⟩ := exists_transcript_of_passes h
  obtain ⟨ref, -, huniq⟩ := C.existsUnique_layerTranscript_of_min_isolation k w hisolated
  have ht : t = ref := huniq t ⟨hcount, hweight⟩
  have hmin : LayerTranscript.minimum C k w = ref := huniq _ ⟨rfl, rfl⟩
  rw [← hchoices, ht, ← hmin]

/-- Exactly one layer choice transcript passes at the reference count and weight sum
when all true gates in the layer have a unique minimum tree. -/
theorem existsUnique_layerChoices_of_min_isolation [Fintype G] [DecidableRel C.orChild]
    (w : G → ℕ)
    (hisolated : ∀ g : {g // C.layer g = k}, C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p) :
    ∃! branch : LayerChoices C k,
      branch.Passes w (LayerTranscript.minimum C k w).selected.card
        (∑ g ∈ (LayerTranscript.minimum C k w).selected,
          (LayerTranscript.minimum C k w).weightAt w g) := by
  exact ⟨(LayerTranscript.minimum C k w).toChoices, passes_toChoices w _,
    fun branch h => eq_minimumChoices_of_passes w branch hisolated h⟩

/-- A passing transcript at the reference tally returns the minimum weight of its target,
or `none` when the target is false, if the layer is min-isolated. -/
theorem LayerChoices.replayAt_eq_minimum_of_passes [Fintype G] [DecidableRel C.orChild]
    (w : G → ℕ) (branch : LayerChoices C k) (target : {g // C.layer g = k})
    (hisolated : ∀ g : {g // C.layer g = k}, C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p)
    (h : branch.Passes w (LayerTranscript.minimum C k w).selected.card
      (∑ g ∈ (LayerTranscript.minimum C k w).selected,
        (LayerTranscript.minimum C k w).weightAt w g)) :
    (branch target).bind (replayAtLayerGate w target) =
      (LayerTranscript.minimum C k w target).map (ProofTree.weight w) := by
  rw [eq_minimumChoices_of_passes w branch hisolated h]
  exact LayerTranscript.replay_toChoices w _ target

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
