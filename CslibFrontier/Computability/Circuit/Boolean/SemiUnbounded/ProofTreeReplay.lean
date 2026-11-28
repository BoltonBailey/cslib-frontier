/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded

/-!
# Replaying a proof tree with a stack of gates

The pending stack keeps gates yet to visit. The replay reads a child ID only at an OR
occurrence and visits both children of a binary AND, left first. It sums weights with
multiplicity and rejects invalid choices, false leaves, and extra or missing choices.

This is the per-certificate stack procedure used in Algorithm 2 of van Melkebeek and
Prakriya [VanMelkebeekPrakriya2019], March 20, 2017 preprint, Appendix A, p. 40.
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G}

/-- The OR-child IDs in depth-first, left-to-right order. -/
@[expose] def ProofTree.choices : {g : G} → ProofTree C g → List G
  | _, .leaf _ => []
  | _, .andUnary _ p => p.choices
  | _, .andBinary _ p q => p.choices ++ q.choices
  | _, @ProofTree.orChoice _ _ _ c _ _ p => c :: p.choices

/-- Replay a pending stack using one unit of fuel per visited gate. Success returns the
total weight and requires consuming the entire choice list. -/
@[expose] def replayProofTree (C : LayeredSemiUnboundedCircuit G) [DecidableRel C.orChild]
    (w : G → ℕ) : ℕ → List G → List G → Option ℕ
  | _, [], [] => some 0
  | _, [], _ :: _ => none
  | 0, _ :: _, _ => none
  | fuel + 1, g :: stack, choices =>
    let visit stack choices := (C.replayProofTree w fuel stack choices).map (w g + ·)
    match C.kind g with
    | .leaf true => visit stack choices
    | .leaf false => none
    | .and (.unary c) => visit (c :: stack) choices
    | .and (.binary l r) => visit (l :: r :: stack) choices
    | .or =>
      match choices with
      | [] => none
      | c :: rest => if C.orChild g c then visit (c :: stack) rest else none

/-- Inserting a proof tree at the top of the pending stack consumes its choices and one fuel
unit per occurrence. Its weight is added to the result of the remaining replay. -/
theorem ProofTree.replay_choices [DecidableRel C.orChild] (w : G → ℕ) {g : G}
    (p : ProofTree C g) (fuel : ℕ) (stack choices : List G) :
    C.replayProofTree w (p.weight (fun _ => 1) + fuel) (g :: stack) (p.choices ++ choices) =
      (C.replayProofTree w fuel stack choices).map (p.weight w + ·) := by
  induction p generalizing fuel stack choices with
  | leaf hk =>
      rw [ProofTree.weight, Nat.one_add]
      simp [replayProofTree, ProofTree.choices, ProofTree.weight, hk]
  | andUnary hk p ih =>
      rw [ProofTree.weight, show 1 + p.weight (fun _ => 1) + fuel =
        (p.weight (fun _ => 1) + fuel) + 1 by omega]
      simp [replayProofTree, ProofTree.choices, ProofTree.weight, hk, ih, Option.map_map,
        Function.comp_def,
        Nat.add_assoc]
  | andBinary hk p q ihp ihq =>
      rw [ProofTree.weight, show 1 + p.weight (fun _ => 1) + q.weight (fun _ => 1) + fuel =
        (p.weight (fun _ => 1) + (q.weight (fun _ => 1) + fuel)) + 1 by omega]
      simp [replayProofTree, ProofTree.choices, ProofTree.weight, List.append_assoc, hk, ihp, ihq,
        Option.map_map, Function.comp_def, Nat.add_assoc]
  | orChoice hk hc p ih =>
      rw [ProofTree.weight, show 1 + p.weight (fun _ => 1) + fuel =
        (p.weight (fun _ => 1) + fuel) + 1 by omega]
      simp [replayProofTree, ProofTree.choices, ProofTree.weight, hk, hc, ih, Option.map_map,
        Function.comp_def,
        Nat.add_assoc]

/-- The number of visited occurrences is strictly below two to the power of one
plus the root layer, since each gate contributes at most two children. -/
theorem ProofTree.weight_one_lt_pow {g : G} (p : ProofTree C g) :
    p.weight (fun _ => 1) < 2 ^ (C.layer g + 1) := by
  induction p with
  | @leaf root hk =>
      simp only [ProofTree.weight, pow_succ]
      have := Nat.two_pow_pos (C.layer root)
      omega
  | andUnary hk p ih =>
      rw [ProofTree.weight, ← C.layer_andUnary hk, pow_succ]
      omega
  | andBinary hk p q ihp ihq =>
      obtain ⟨hl, hr⟩ := C.layer_andBinary hk
      rw [hl] at ihp
      rw [hr] at ihq
      rw [ProofTree.weight, pow_succ]
      omega
  | orChoice hk hc p ih =>
      rw [ProofTree.weight, ← C.layer_orChild hk hc, pow_succ]
      omega

/-- The root-layer bound supplies enough fuel for replaying every proof tree at that root. -/
theorem ProofTree.replay_choices_of_layer [DecidableRel C.orChild] (w : G → ℕ)
    {g : G} (p : ProofTree C g) :
    C.replayProofTree w (2 ^ (C.layer g + 1) - 1) [g] p.choices = some (p.weight w) := by
  have hle : p.weight (fun _ => 1) ≤ 2 ^ (C.layer g + 1) - 1 :=
    Nat.le_pred_of_lt p.weight_one_lt_pow
  have h := p.replay_choices w (2 ^ (C.layer g + 1) - 1 - p.weight (fun _ => 1)) [] []
  rw [show p.weight (fun _ => 1) +
    (2 ^ (C.layer g + 1) - 1 - p.weight (fun _ => 1)) = 2 ^ (C.layer g + 1) - 1 by omega] at h
  simpa only [List.append_nil, replayProofTree,
    Option.map_some, Nat.add_zero] using h

private inductive ProofForest (C : LayeredSemiUnboundedCircuit G) : List G → Type _
  | nil : ProofForest C []
  | cons {g stack} : ProofTree C g → ProofForest C stack → ProofForest C (g :: stack)

private def ProofForest.choices : {stack : List G} → ProofForest C stack → List G
  | _, .nil => []
  | _, .cons p rest => p.choices ++ rest.choices

private def ProofForest.weight (w : G → ℕ) : {stack : List G} → ProofForest C stack → ℕ
  | _, .nil => 0
  | _, .cons p rest => p.weight w + rest.weight w

private theorem proofForest_of_replay [DecidableRel C.orChild] (w : G → ℕ)
    {fuel : ℕ} {stack choices : List G} {total : ℕ}
    (h : C.replayProofTree w fuel stack choices = some total) :
    ∃ forest : ProofForest C stack, forest.choices = choices ∧ forest.weight w = total := by
  induction fuel generalizing stack choices total with
  | zero =>
      cases stack <;> cases choices <;>
        simp only [replayProofTree, Option.some.injEq, reduceCtorEq] at h
      exact ⟨.nil, rfl, h⟩
  | succ fuel ih =>
      cases stack with
      | nil =>
          cases choices <;> simp only [replayProofTree, Option.some.injEq, reduceCtorEq] at h
          exact ⟨.nil, rfl, h⟩
      | cons g stack =>
          have visit {stack' choices' : List G}
              (hv : (C.replayProofTree w fuel stack' choices').map (w g + ·) = some total) :
              ∃ forest : ProofForest C stack',
                forest.choices = choices' ∧ w g + forest.weight w = total := by
            cases hnext : C.replayProofTree w fuel stack' choices' with
            | none => simp [hnext] at hv
            | some next =>
                obtain ⟨forest, hc, hw⟩ := ih hnext
                exact ⟨forest, hc, hw ▸ Option.some.inj (by simpa only [hnext, Option.map_some]
                  using hv)⟩
          rw [replayProofTree.eq_def] at h
          cases hk : C.kind g with
          | leaf b =>
              cases b
              · simp [hk] at h
              · obtain ⟨rest, hc, hw⟩ := visit (by simpa only [hk] using h)
                exact ⟨.cons (.leaf hk) rest, hc, hw⟩
          | and inputs =>
              cases inputs with
              | unary c =>
                  obtain ⟨forest, hc, hw⟩ := visit (stack' := c :: stack)
                    (by simpa only [hk] using h)
                  cases forest with
                  | cons p rest =>
                      exact ⟨.cons (.andUnary hk p) rest, hc, by
                        simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hw⟩
              | binary l r =>
                  obtain ⟨forest, hc, hw⟩ := visit (stack' := l :: r :: stack)
                    (by simpa only [hk] using h)
                  cases forest with
                  | cons p tail =>
                      cases tail with
                      | cons q rest =>
                          exact ⟨.cons (.andBinary hk p q) rest, by
                            simpa only [ProofForest.choices, ProofTree.choices, List.append_assoc]
                              using hc, by
                            simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc]
                              using hw⟩
          | or =>
              cases choices with
              | nil => simp [hk] at h
              | cons c choices =>
                  by_cases hc : C.orChild g c
                  · obtain ⟨forest, hcs, hw⟩ := visit (stack' := c :: stack) (choices' := choices)
                      (by simpa only [hk, ite_eq_left hc] using h)
                    cases forest with
                    | cons p rest =>
                        exact ⟨.cons (.orChoice hk hc p) rest, by
                          simpa only [ProofForest.choices, ProofTree.choices, List.cons_append,
                            List.cons.injEq, true_and] using hcs, by
                          simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hw⟩
                  · simp [hk, hc] at h

/-- A successful replay from a single gate gives a proof tree with exactly the supplied
choices and the returned weight. -/
theorem proofTree_of_replay [DecidableRel C.orChild] (w : G → ℕ)
    {fuel : ℕ} {g : G} {choices : List G} {total : ℕ}
    (h : C.replayProofTree w fuel [g] choices = some total) :
    ∃ p : ProofTree C g, p.choices = choices ∧ p.weight w = total := by
  obtain ⟨forest, hc, hw⟩ := proofForest_of_replay w h
  cases forest with
  | cons p tail =>
      cases tail with
      | nil =>
          exact ⟨p, by simpa only [ProofForest.choices, List.append_nil] using hc,
            by simpa only [ProofForest.weight, Nat.add_zero] using hw⟩

/-- If the gate has a unique minimum proof tree, exactly one choice list replays to
its weight with the root-layer fuel bound. -/
theorem ProofTree.existsUnique_replay_min [DecidableRel C.orChild] (w : G → ℕ) {g : G}
    (p : ProofTree C g) (hp : IsMinOn (ProofTree.weight w) Set.univ p)
    (huniq : ∀ q : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ q → q = p) :
    ∃! choices, C.replayProofTree w (2 ^ (C.layer g + 1) - 1) [g] choices = some (p.weight w) := by
  refine ⟨p.choices, p.replay_choices_of_layer w, fun choices h => ?_⟩
  obtain ⟨q, hchoices, hweight⟩ := proofTree_of_replay w h
  have hq : IsMinOn (ProofTree.weight w) Set.univ q :=
    isMinOn_univ_iff.mpr fun r => hweight.symm ▸ isMinOn_univ_iff.mp hp r
  rw [← hchoices, huniq q hq]

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
