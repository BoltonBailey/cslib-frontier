/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded
public import CslibFrontier.Foundations.Data.BitString.List.FinWord
import Mathlib.Data.Nat.Size

/-!
# Replaying a proof tree with a stack of gates

The pending stack keeps gates yet to visit. A single `replayVisit` reads a child ID only at an
OR occurrence and schedules both children of a binary AND, left first. The tail-recursive
`replayProofTreeFrom` carries a running weight total and a fuel counter. It sums weights with
multiplicity and rejects invalid choices, false leaves, and extra or missing choices.
A successful certificate gives exactly one online trace, and fixed-width binary frames
implement each online visit over a Boolean stack alphabet.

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

/-- Online stack update after reading a gate kind. A child ID must be supplied exactly at an
OR gate. The child must be an OR input, and an AND schedules its children left first. -/
@[expose] def replayGate (kind : GateKind G) (allowed : G → Bool) :
    Option G → List G → Option (List G) :=
  fun choice stack => match kind, choice with
  | .leaf true, none => some stack
  | .and (.unary c), none => some (c :: stack)
  | .and (.binary l r), none => some (l :: r :: stack)
  | .or, some c => if allowed c then some (c :: stack) else none
  | _, _ => none

/-- Process the popped gate and return the new pending stack and unused OR choices. -/
@[expose] def replayVisit (C : LayeredSemiUnboundedCircuit G) [DecidableRel C.orChild]
    (g : G) (stack choices : List G) : Option (List G × List G) :=
  let kind := C.kind g
  let allowed := fun c => decide (C.orChild g c)
  match kind with
  | .or =>
    match choices with
    | [] => none
    | c :: rest => (replayGate kind allowed (some c) stack).map (·, rest)
  | _ => (replayGate kind allowed none stack).map (·, choices)

/-- Given the unused suffix, a certificate visit determines exactly one online choice.
Deterministic visits consume none of the supplied child IDs. -/
theorem replayVisit_eq_some_iff [DecidableRel C.orChild]
    (g : G) (stack choices next rest : List G) :
    C.replayVisit g stack choices = some (next, rest) ↔
      ∃! choice : Option G,
        replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice stack = some next ∧
          choices = choice.toList ++ rest := by
  cases hkind : C.kind g with
  | leaf b =>
    cases b <;> simp [replayVisit, replayGate, hkind, ExistsUnique, Option.forall, Option.exists]
  | and inputs =>
    cases inputs <;>
      simp [replayVisit, replayGate, hkind, ExistsUnique, Option.forall, Option.exists]
  | or =>
    cases choices with
    | nil => simp [replayVisit, replayGate, hkind, ExistsUnique, Option.forall, Option.exists]
    | cons c tail =>
      by_cases h : C.orChild g c
      · simp +contextual [replayVisit, replayGate, hkind, h, ExistsUnique,
          Option.forall, Option.exists]
      · simp +contextual [replayVisit, replayGate, hkind, h, ExistsUnique,
          Option.forall, Option.exists]

/-- Replay using one unit of fuel per visited gate and a running weight total.
Success requires consuming all pending gates and OR choices. -/
@[expose] def replayProofTreeFrom (C : LayeredSemiUnboundedCircuit G) [DecidableRel C.orChild]
    (w : G → ℕ) : ℕ → List G → List G → ℕ → Option ℕ
  | _, [], [], total => some total
  | _, [], _ :: _, _ | 0, _ :: _, _, _ => none
  | fuel + 1, g :: stack, choices, total =>
    match C.replayVisit g stack choices with
    | none => none
    | some (pending, supplied) =>
      C.replayProofTreeFrom w fuel pending supplied (total + w g)

/-- Check an online replay trace containing one entry per gate visit. At an OR gate that
entry supplies an input ID. Every deterministic visit has an empty entry. -/
@[expose] def replayOnlineFrom (C : LayeredSemiUnboundedCircuit G) [DecidableRel C.orChild]
    (w : G → ℕ) : ℕ → List G → List (Option G) → ℕ → Option ℕ
  | _, [], [], total => some total
  | fuel + 1, g :: pending, choice :: rest, total =>
    match replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending with
    | none => none
    | some next => C.replayOnlineFrom w fuel next rest (total + w g)
  | _, _, _, _ => none

private theorem replayVisit_of_replayGate [DecidableRel C.orChild]
    {g : G} {choice : Option G} {pending next : List G} (rest : List G)
    (h : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next) :
    C.replayVisit g pending (choice.toList ++ rest) = some (next, rest) := by
  apply (replayVisit_eq_some_iff g pending _ next rest).mpr
  refine ⟨choice, ⟨h, rfl⟩, ?_⟩
  intro other ho
  cases choice <;> cases other <;> simp_all

private theorem replayOnlineFrom_cons_some [DecidableRel C.orChild]
    (w : G → ℕ) {fuel : ℕ} {g : G} {pending : List G} {trace : List (Option G)}
    {start total : ℕ} (h : C.replayOnlineFrom w (fuel + 1) (g :: pending) trace start =
      some total) :
    ∃ choice rest next, trace = choice :: rest ∧
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next ∧
      C.replayOnlineFrom w fuel next rest (start + w g) = some total := by
  cases trace with
  | nil => simp [replayOnlineFrom] at h
  | cons choice rest =>
    cases hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending with
    | none => simp [replayOnlineFrom, hs] at h
    | some next =>
      exact ⟨choice, rest, next, rfl, hs, by simpa only [replayOnlineFrom, hs] using h⟩

private theorem filterMap_choice_cons (choice : Option G) (rest : List (Option G)) :
    (choice :: rest).filterMap id = choice.toList ++ rest.filterMap id := by
  cases choice <;> rfl

private theorem replayProofTreeFrom_eq_some_of_online [DecidableRel C.orChild]
    (w : G → ℕ) (fuel : ℕ) (pending : List G) (trace : List (Option G)) (start total : ℕ)
    (h : C.replayOnlineFrom w fuel pending trace start = some total) :
    C.replayProofTreeFrom w fuel pending (trace.filterMap id) start = some total := by
  induction fuel generalizing pending trace start with
  | zero => cases pending <;> cases trace <;> simp_all [replayOnlineFrom, replayProofTreeFrom]
  | succ fuel ih =>
    cases pending with
    | nil => cases trace <;> simp_all [replayOnlineFrom, replayProofTreeFrom]
    | cons g pending =>
      obtain ⟨choice, rest, next, rfl, hs, hr⟩ := replayOnlineFrom_cons_some w h
      rw [filterMap_choice_cons, replayProofTreeFrom, replayVisit_of_replayGate _ hs]
      exact ih next rest (start + w g) hr

private theorem unique_online_of_empty [DecidableRel C.orChild]
    (w : G → ℕ) (fuel : ℕ) (choices : List G) (start total : ℕ)
    (h : C.replayProofTreeFrom w fuel [] choices start = some total) :
    ∃! trace : List (Option G), trace.filterMap id = choices ∧
      C.replayOnlineFrom w fuel [] trace start = some total := by
  cases choices with
  | nil =>
    refine ⟨[], ⟨rfl, ?_⟩, ?_⟩
    · simpa only [replayOnlineFrom, replayProofTreeFrom] using h
    · intro trace ht
      cases trace <;> simp_all [replayOnlineFrom]
  | cons c rest => simp [replayProofTreeFrom] at h

/-- A successful certificate replay yields exactly one online trace with those OR choices
and the same weight. Thus deterministic visits add no multiplicity to certificate branches. -/
theorem replayProofTreeFrom_eq_some_iff_unique_online [DecidableRel C.orChild]
    (w : G → ℕ) (fuel : ℕ) (pending choices : List G) (start total : ℕ) :
    C.replayProofTreeFrom w fuel pending choices start = some total ↔
      ∃! trace : List (Option G), trace.filterMap id = choices ∧
        C.replayOnlineFrom w fuel pending trace start = some total := by
  constructor
  · intro h
    induction fuel generalizing pending choices start with
    | zero =>
      cases pending with
      | nil => exact unique_online_of_empty w 0 choices start total h
      | cons g rest => simp [replayProofTreeFrom] at h
    | succ fuel ih =>
      cases pending with
      | nil => exact unique_online_of_empty w (fuel + 1) choices start total h
      | cons g pending =>
        cases hv : C.replayVisit g pending choices with
        | none => simp [replayProofTreeFrom, hv] at h
        | some result =>
          obtain ⟨next, rest⟩ := result
          have hrest : C.replayProofTreeFrom w fuel next rest (start + w g) = some total :=
            by simpa only [replayProofTreeFrom, hv] using h
          obtain ⟨choice, ⟨hc, hchoices⟩, hcuniq⟩ :=
            (replayVisit_eq_some_iff g pending choices next rest).mp hv
          obtain ⟨trace, ⟨ht, hr⟩, htuniq⟩ := ih next rest (start + w g) hrest
          refine ⟨choice :: trace, ⟨?_, ?_⟩, ?_⟩
          · rw [filterMap_choice_cons, ht, ← hchoices]
          · simpa only [replayOnlineFrom, hc] using hr
          · rintro other ⟨hf, ho⟩
            obtain ⟨chosen, tail, after, rfl, hstep, htail⟩ :=
              replayOnlineFrom_cons_some w ho
            rw [filterMap_choice_cons] at hf
            have hvisit := replayVisit_of_replayGate (tail.filterMap id) hstep
            rw [hf, hv, Option.some.injEq, Prod.mk.injEq] at hvisit
            obtain ⟨rfl, hremainder⟩ := hvisit
            have hchosen := hcuniq chosen ⟨hstep, hremainder ▸ hf.symm⟩
            have hsame := htuniq tail ⟨hremainder.symm, htail⟩
            rw [hchosen, hsame]
  · rintro ⟨trace, ⟨hf, ho⟩, -⟩
    exact hf ▸ replayProofTreeFrom_eq_some_of_online w fuel pending trace start total ho

/-- Encode the pending gate stack top first, using the same width for every frame. -/
@[expose] def pendingGateBits {N : ℕ} (stack : List (Fin N)) : List Bool :=
  stack.flatMap Cslib.BitString.finWord

/-- The Boolean stack uses one fixed-width frame per pending gate. -/
theorem length_pendingGateBits {N : ℕ} (stack : List (Fin N)) :
    (pendingGateBits stack).length = stack.length * N.size := by
  induction stack with
  | nil => simp [pendingGateBits]
  | cons g rest ih =>
    simp only [pendingGateBits, List.flatMap_cons, List.length_append, List.length_cons]
    rw [Cslib.BitString.length_finWord g,
      ← pendingGateBits, ih, Nat.succ_mul, Nat.add_comm]

/-- Read one gate frame, check its online choice, and push its children as Boolean frames.
The already pending frames are untouched. -/
@[expose] def replayStackVisit {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (choice : Option (Fin N)) (stack : List Bool) : Option (List Bool) :=
  do
    let (g, pending) ← Cslib.BitString.readFinWord (N := N) stack
    let pushed ← replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice []
    pure (pendingGateBits pushed ++ pending)

/-- The Boolean-stack visit implements the same online step as the stack of gate IDs. -/
theorem replayStackVisit_pendingGateBits {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (choice : Option (Fin N)) (g : Fin N) (stack : List (Fin N)) :
    C.replayStackVisit choice (pendingGateBits (g :: stack)) =
      (replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice stack).map
        pendingGateBits := by
  unfold replayStackVisit
  have hpop : Cslib.BitString.readFinWord (pendingGateBits (g :: stack)) =
      some (g, pendingGateBits stack) :=
    (Cslib.BitString.readFinWord_eq_some_iff _ _ _).mpr rfl
  rw [hpop]
  change (replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice []).bind
    (fun pushed => some (pendingGateBits pushed ++ pendingGateBits stack)) = _
  cases hk : C.kind g with
  | leaf b => cases b <;> cases choice <;> rfl
  | and inputs =>
    cases inputs <;> cases choice <;> simp [replayGate, pendingGateBits, List.append_assoc]
  | or =>
    cases choice with
    | none => rfl
    | some c =>
      by_cases hc : C.orChild g c <;> simp [replayGate, hc, pendingGateBits]

/-- Replay a pending stack starting with weight zero. -/
@[expose] def replayProofTree (C : LayeredSemiUnboundedCircuit G) [DecidableRel C.orChild]
    (w : G → ℕ) (fuel : ℕ) (stack choices : List G) : Option ℕ :=
  C.replayProofTreeFrom w fuel stack choices 0

private theorem replayProofTreeFrom_add [DecidableRel C.orChild] (w : G → ℕ) (fuel : ℕ)
    (stack choices : List G) (bias start : ℕ) :
    C.replayProofTreeFrom w fuel stack choices (bias + start) =
      (C.replayProofTreeFrom w fuel stack choices start).map (bias + ·) := by
  induction fuel generalizing stack choices start with
  | zero => cases stack <;> cases choices <;> rfl
  | succ fuel ih =>
    cases stack with
    | nil => cases choices <;> rfl
    | cons g stack =>
      cases h : C.replayVisit g stack choices with
      | none => simp only [replayProofTreeFrom, h, Option.map_none]
      | some next =>
        simpa only [replayProofTreeFrom, h, Nat.add_assoc] using
          ih next.1 next.2 (start + w g)

/-- With no pending gates or choices, there is nothing left to add to the weight. -/
@[simp]
theorem replayProofTree_done [DecidableRel C.orChild] (w : G → ℕ) (fuel : ℕ) :
    C.replayProofTree w fuel [] [] = some 0 := by
  simp only [replayProofTree, replayProofTreeFrom]

/-- Extra choices are rejected after all pending gates are visited. -/
@[simp]
theorem replayProofTree_extra_choice [DecidableRel C.orChild] (w : G → ℕ) (fuel : ℕ)
    (c : G) (choices : List G) :
    C.replayProofTree w fuel [] (c :: choices) = none := by
  simp only [replayProofTree, replayProofTreeFrom]

/-- Replay rejects any nonempty pending stack when it runs out of fuel. -/
@[simp]
theorem replayProofTree_out_of_fuel [DecidableRel C.orChild] (w : G → ℕ)
    (g : G) (stack choices : List G) :
    C.replayProofTree w 0 (g :: stack) choices = none := rfl

/-- One successful visit removes a unit of fuel and contributes the popped gate's weight. -/
theorem replayProofTree_cons [DecidableRel C.orChild] (w : G → ℕ) (fuel : ℕ)
    (g : G) (stack choices : List G) :
    C.replayProofTree w (fuel + 1) (g :: stack) choices =
      (C.replayVisit g stack choices).bind fun (pending, supplied) =>
        (C.replayProofTree w fuel pending supplied).map (w g + ·) := by
  cases h : C.replayVisit g stack choices with
  | none => simp only [replayProofTree, replayProofTreeFrom, h, Option.bind_none]
  | some next =>
    simpa only [replayProofTree, replayProofTreeFrom, h, Option.bind_some, Nat.zero_add,
      Nat.add_zero] using replayProofTreeFrom_add w fuel next.1 next.2 (w g) 0

/-- A successful replay adds at most one bounded gate weight per fuel unit. -/
theorem replayProofTreeFrom_weight_le [DecidableRel C.orChild] {w : G → ℕ}
    {cap fuel start total : ℕ} {stack choices : List G} (hw : ∀ g, w g ≤ cap)
    (h : C.replayProofTreeFrom w fuel stack choices start = some total) :
    total ≤ start + fuel * cap := by
  induction fuel generalizing stack choices start with
  | zero =>
    cases stack <;> cases choices <;>
      simp only [replayProofTreeFrom, Option.some.injEq, reduceCtorEq] at h
    simp only [← h, Nat.zero_mul, Nat.add_zero, le_refl]
  | succ fuel ih =>
    cases stack with
    | nil =>
      cases choices <;> simp only [replayProofTreeFrom, Option.some.injEq, reduceCtorEq] at h
      exact h ▸ Nat.le_add_right _ _
    | cons g stack =>
      cases hstep : C.replayVisit g stack choices with
      | none => simp only [replayProofTreeFrom, hstep, reduceCtorEq] at h
      | some next =>
        have hnext : C.replayProofTreeFrom w fuel next.1 next.2 (start + w g) = some total := by
          simpa only [replayProofTreeFrom, hstep] using h
        refine (ih hnext).trans ?_
        rw [Nat.succ_mul, Nat.add_comm (fuel * cap), ← Nat.add_assoc]
        exact Nat.add_le_add_right (Nat.add_le_add_left (hw g) start) _

/-- With the root-layer clock, the replay weight fits in the gate-weight bit width plus one
bit per layer, including the leaf layer. -/
theorem replayProofTree_weight_lt_two_pow [DecidableRel C.orChild] {w : G → ℕ}
    {g : G} {bits total : ℕ} {choices : List G} (hw : ∀ v, w v < 2 ^ bits)
    (h : C.replayProofTree w (2 ^ (C.layer g + 1) - 1) [g] choices = some total) :
    total < 2 ^ (C.layer g + 1 + bits) := by
  have hle := replayProofTreeFrom_weight_le (fun v => (hw v).le) h
  rw [pow_add]
  exact (Nat.zero_add _ ▸ hle).trans_lt
    (Nat.mul_lt_mul_of_pos_right
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _))

/-- Inserting a proof tree at the top of the pending stack consumes its choices and one fuel
unit per occurrence. Its weight is added to the result of the remaining replay. -/
theorem ProofTree.replay_choices [DecidableRel C.orChild] (w : G → ℕ) {g : G}
    (p : ProofTree C g) (fuel : ℕ) (stack choices : List G) :
    C.replayProofTree w (p.weight (fun _ => 1) + fuel) (g :: stack) (p.choices ++ choices) =
      (C.replayProofTree w fuel stack choices).map (p.weight w + ·) := by
  induction p generalizing fuel stack choices with
  | leaf hk =>
      rw [ProofTree.weight, Nat.one_add]
      simp [replayProofTree_cons, replayVisit, replayGate, ProofTree.choices, ProofTree.weight, hk]
  | andUnary hk p ih =>
      rw [ProofTree.weight, show 1 + p.weight (fun _ => 1) + fuel =
        (p.weight (fun _ => 1) + fuel) + 1 by omega, replayProofTree_cons]
      simp [replayVisit, replayGate, ProofTree.choices, ProofTree.weight, hk, ih, Option.map_map,
        Function.comp_def, Nat.add_assoc]
  | andBinary hk p q ihp ihq =>
      rw [ProofTree.weight, show 1 + p.weight (fun _ => 1) + q.weight (fun _ => 1) + fuel =
        (p.weight (fun _ => 1) + (q.weight (fun _ => 1) + fuel)) + 1 by omega, replayProofTree_cons]
      simp [replayVisit, replayGate, ProofTree.choices, ProofTree.weight, List.append_assoc, hk,
        ihp, ihq,
        Option.map_map, Function.comp_def, Nat.add_assoc]
  | orChoice hk hc p ih =>
      rw [ProofTree.weight, show 1 + p.weight (fun _ => 1) + fuel =
        (p.weight (fun _ => 1) + fuel) + 1 by omega, replayProofTree_cons]
      simp [replayVisit, replayGate, ProofTree.choices, ProofTree.weight, hk, hc, ih,
        Option.map_map,
        Function.comp_def, Nat.add_assoc]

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
  simpa only [List.append_nil, replayProofTree_done,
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
        simp only [replayProofTree_done, replayProofTree_extra_choice, replayProofTree_out_of_fuel,
          Option.some.injEq, reduceCtorEq] at h
      exact ⟨.nil, rfl, h⟩
  | succ fuel ih =>
      cases stack with
      | nil =>
          cases choices <;> simp only [replayProofTree_done, replayProofTree_extra_choice,
            Option.some.injEq, reduceCtorEq] at h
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
          rw [replayProofTree_cons] at h
          cases hk : C.kind g with
          | leaf b =>
              cases b
              · simp [replayVisit, replayGate, hk] at h
              · obtain ⟨rest, hc, hw⟩ := visit
                  (by simpa only [replayVisit, replayGate, hk, Option.map_some,
                      Option.bind_some] using h)
                exact ⟨.cons (.leaf hk) rest, hc, hw⟩
          | and inputs =>
              cases inputs with
              | unary c =>
                  obtain ⟨forest, hc, hw⟩ := visit (stack' := c :: stack)
                    (by simpa only [replayVisit, replayGate, hk, Option.map_some,
                      Option.bind_some] using h)
                  cases forest with
                  | cons p rest =>
                      exact ⟨.cons (.andUnary hk p) rest, hc, by
                        simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hw⟩
              | binary l r =>
                  obtain ⟨forest, hc, hw⟩ := visit (stack' := l :: r :: stack)
                    (by simpa only [replayVisit, replayGate, hk, Option.map_some,
                      Option.bind_some] using h)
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
              | nil => simp [replayVisit, hk] at h
              | cons c choices =>
                  by_cases hc : C.orChild g c
                  · obtain ⟨forest, hcs, hw⟩ := visit (stack' := c :: stack) (choices' := choices)
                      (by simpa only [replayVisit, replayGate, hk, decide_eq_true hc, ite_true,
                        Option.map_some, Option.bind_some] using h)
                    cases forest with
                    | cons p rest =>
                        exact ⟨.cons (.orChoice hk hc p) rest, by
                          simpa only [ProofForest.choices, ProofTree.choices, List.cons_append,
                            List.cons.injEq, true_and] using hcs, by
                          simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hw⟩
                  · simp [replayVisit, replayGate, hk, hc] at h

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
