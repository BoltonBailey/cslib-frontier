/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Data.Finset.CountSum

/-!
# Double-counting transcripts for a circuit layer

A transcript chooses at most one valid proof tree per gate of a layer. The expected tally
counts true gates and sums their minimum proof-tree weights. Matching the count forces all
true gates to be represented, and matching the sum then forces every selected tree to be
minimum. If the layer is min-isolated, exactly one transcript passes.

This is the transcript argument for PromiseWeightEval in Algorithm 2 of van Melkebeek and
Prakriya [VanMelkebeekPrakriya2019], March 20, 2017 preprint, Appendix A. The uniform stack
implementation, its resource bounds, and the `LogCFL = UAuxPDA = coUAuxPDA` endpoint (via
`SemiUnbounded.DoubleCounting`) are proved in
`CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan` and
`CslibFrontier.Computability.Complexity.Classes.LogCFL.Unambiguous`.

## Main result

* `existsUnique_layerTranscript_of_min_isolation`: the exact tally forces a unique transcript.
-/

public section

open Finset
open Cslib.ForMathlib.Finset (eq_and_eqOn_of_card_eq_of_sum_eq)

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G} {k : ℕ}

/-- For each gate of layer `k`, either skip it or supply a valid proof tree. -/
abbrev LayerTranscript (C : LayeredSemiUnboundedCircuit G) (k : ℕ) :=
  (g : {g // C.layer g = k}) → Option (ProofTree C g.val)

/-- Gates represented in a transcript. -/
@[expose] noncomputable def LayerTranscript.selected [Fintype G] (t : LayerTranscript C k) :
    Finset {g // C.layer g = k} :=
  open scoped Classical in
  univ.filter fun g => (t g).isSome

/-- Weight contributed by a selected tree, with zero for a skipped gate. -/
@[expose] def LayerTranscript.weightAt (t : LayerTranscript C k) (w : G → ℕ)
    (g : {g // C.layer g = k}) : ℕ :=
  ((t g).map (ProofTree.weight w)).getD 0

/-- A transcript matching the tally of minimum trees is uniquely determined when the layer
is min-isolated. -/
private theorem LayerTranscript.eq_of_matching_tally [Fintype G] {w : G → ℕ}
    {canonical candidate : LayerTranscript C k}
    (hmin : ∀ g, C.Eval g.val →
      ∃ p, canonical g = some p ∧ IsMinOn (ProofTree.weight w) Set.univ p)
    (hisolated : ∀ g : {g // C.layer g = k}, C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p)
    (hcount : candidate.selected.card = canonical.selected.card)
    (hsum : ∑ g ∈ candidate.selected, candidate.weightAt w g =
      ∑ g ∈ canonical.selected, canonical.weightAt w g) :
    candidate = canonical := by
  classical
  have mem_selected (t : LayerTranscript C k) (g : {g // C.layer g = k}) :
      g ∈ t.selected ↔ ∃ p, t g = some p := by
    cases h : t g <;> simp [LayerTranscript.selected, h]
  have hsubset : candidate.selected ⊆ canonical.selected := by
    intro g hg
    obtain ⟨p, _⟩ := (mem_selected candidate g).mp hg
    obtain ⟨q, hq, _⟩ := hmin g ((C.eval_iff_nonempty_proofTree _).mpr ⟨p⟩)
    exact (mem_selected canonical g).mpr ⟨q, hq⟩
  have hle (g : {g // C.layer g = k}) (hg : g ∈ candidate.selected) :
      canonical.weightAt w g ≤ candidate.weightAt w g := by
    obtain ⟨p, hp⟩ := (mem_selected candidate g).mp hg
    obtain ⟨q, hq, hqmin⟩ := hmin g ((C.eval_iff_nonempty_proofTree _).mpr ⟨p⟩)
    simpa only [LayerTranscript.weightAt, hp, hq, Option.map_some, Option.getD_some] using
      isMinOn_univ_iff.mp hqmin p
  obtain ⟨hsame, heq⟩ := eq_and_eqOn_of_card_eq_of_sum_eq hsubset hle hcount hsum
  funext g
  by_cases hg : g ∈ candidate.selected
  · obtain ⟨p, hp⟩ := (mem_selected candidate g).mp hg
    have htrue := (C.eval_iff_nonempty_proofTree _).mpr ⟨p⟩
    obtain ⟨q, hq, hqmin⟩ := hmin g htrue
    have hweight : q.weight w = p.weight w := by
      simpa only [LayerTranscript.weightAt, hp, hq, Option.map_some, Option.getD_some] using
        heq hg
    have hpmin : IsMinOn (ProofTree.weight w) Set.univ p :=
      isMinOn_univ_iff.mpr fun r => hweight ▸ isMinOn_univ_iff.mp hqmin r
    obtain ⟨_, _, huniq⟩ := hisolated g htrue
    rw [hp, hq, huniq p hpmin, huniq q hqmin]
  · have hnone (t : LayerTranscript C k) (ht : g ∉ t.selected) : t g = none :=
      Option.eq_none_iff_forall_not_mem.mpr fun p hp => ht ((mem_selected t g).mpr ⟨p, hp⟩)
    rw [hnone candidate hg, hnone canonical (hsame ▸ hg)]

open Classical in
/-- The reference transcript for the expected count and weight sum. It uses a minimum
tree for each true gate and skips every false gate. -/
noncomputable def LayerTranscript.minimum (C : LayeredSemiUnboundedCircuit G) (k : ℕ)
    (w : G → ℕ) : LayerTranscript C k :=
  fun g => if hg : C.Eval g.val then
    letI : Nonempty (ProofTree C g.val) := (C.eval_iff_nonempty_proofTree _).mp hg
    some (Function.argmin (ProofTree.weight w))
  else none

private theorem LayerTranscript.minimum_apply_of_eval {w : G → ℕ}
    (g : {g // C.layer g = k}) (hg : C.Eval g.val) :
    ∃ p, LayerTranscript.minimum C k w g = some p ∧
      IsMinOn (ProofTree.weight w) Set.univ p := by
  let : Nonempty (ProofTree C g.val) := (C.eval_iff_nonempty_proofTree _).mp hg
  refine ⟨Function.argmin (ProofTree.weight w), ?_, ?_⟩
  · simp only [LayerTranscript.minimum, dite_eq_left hg]
  · exact isMinOn_univ_iff.mpr fun q => le_of_not_gt (Function.not_lt_argmin _ q)

/-- The reference transcript returns a weight exactly when a minimum-weight tree attains it. -/
theorem LayerTranscript.minimum_map_weight_eq_some_iff (w : G → ℕ)
    (g : {g // C.layer g = k}) (n : ℕ) :
    ((LayerTranscript.minimum C k w g).map (ProofTree.weight w) = some n) ↔
      ∃ p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p ∧ p.weight w = n := by
  by_cases hg : C.Eval g.val
  · obtain ⟨p, hp, hmin⟩ := LayerTranscript.minimum_apply_of_eval (w := w) g hg
    simp only [hp, Option.map_some, Option.some.injEq]
    refine ⟨fun hw => ⟨p, hmin, hw⟩, ?_⟩
    rintro ⟨q, hq, hw⟩
    rw [← hw]
    exact le_antisymm (isMinOn_univ_iff.mp hmin q) (isMinOn_univ_iff.mp hq p)
  · simp only [LayerTranscript.minimum, dite_eq_right hg, Option.map_none, reduceCtorEq,
      false_iff]
    rintro ⟨q, -, -⟩
    exact hg ((C.eval_iff_nonempty_proofTree _).mpr ⟨q⟩)

/-- The reference weight is absent exactly when the gate is false. -/
theorem LayerTranscript.minimum_map_weight_eq_none_iff (w : G → ℕ)
    (g : {g // C.layer g = k}) :
    (LayerTranscript.minimum C k w g).map (ProofTree.weight w) = none ↔ ¬ C.Eval g.val := by
  by_cases hg : C.Eval g.val
  · obtain ⟨p, hp, -⟩ := LayerTranscript.minimum_apply_of_eval (w := w) g hg
    simp [hp, hg]
  · simp [LayerTranscript.minimum, hg]

open Classical in
/-- The expected count counts exactly the true gates of the layer. -/
theorem LayerTranscript.selected_minimum [Fintype G] (C : LayeredSemiUnboundedCircuit G)
    (k : ℕ) (w : G → ℕ) :
    (LayerTranscript.minimum C k w).selected = univ.filter (fun g => C.Eval g.val) := by
  ext g
  by_cases hg : C.Eval g.val
  · obtain ⟨p, hp, _⟩ := LayerTranscript.minimum_apply_of_eval (w := w) g hg
    simp [LayerTranscript.selected, hp, hg]
  · simp [LayerTranscript.selected, LayerTranscript.minimum, hg]

/-- The expected weight contribution of a true gate is its minimum proof-tree weight. -/
theorem LayerTranscript.weightAt_minimum {w : G → ℕ}
    (g : {g // C.layer g = k}) (hg : C.Eval g.val) :
    ∃ p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p ∧
      (LayerTranscript.minimum C k w).weightAt w g = p.weight w := by
  obtain ⟨p, hp, hmin⟩ := LayerTranscript.minimum_apply_of_eval (w := w) g hg
  exact ⟨p, hmin, by simp [LayerTranscript.weightAt, hp]⟩

/-- Under layer min-isolation, the exact count and weight sum admit exactly one valid
transcript. This is the branch-counting step of the circuit weight scan. -/
theorem existsUnique_layerTranscript_of_min_isolation [Fintype G]
    (C : LayeredSemiUnboundedCircuit G) (k : ℕ) (w : G → ℕ)
    (hisolated : ∀ g : {g // C.layer g = k}, C.Eval g.val →
      ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p) :
    ∃! t : LayerTranscript C k, t.selected.card = (LayerTranscript.minimum C k w).selected.card ∧
      (∑ g ∈ t.selected, t.weightAt w g) =
        ∑ g ∈ (LayerTranscript.minimum C k w).selected,
          (LayerTranscript.minimum C k w).weightAt w g := by
  refine ⟨LayerTranscript.minimum C k w, ⟨rfl, rfl⟩, fun t ht => ?_⟩
  exact LayerTranscript.eq_of_matching_tally
    LayerTranscript.minimum_apply_of_eval hisolated ht.1 ht.2

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
