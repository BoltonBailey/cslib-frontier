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
import CslibFrontier.Foundations.Data.Nat.Log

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
  rcases hkind : C.kind g with b | inputs | _
  · cases b <;> simp [replayVisit, replayGate, hkind, ExistsUnique, Option.forall, Option.exists]
  · cases inputs <;>
      simp [replayVisit, replayGate, hkind, ExistsUnique, Option.forall, Option.exists]
  · rcases choices with _ | ⟨c, tail⟩
    · simp [replayVisit, replayGate, hkind, ExistsUnique, Option.forall, Option.exists]
    · by_cases h : C.orChild g c <;>
        simp +contextual [replayVisit, replayGate, hkind, h, ExistsUnique,
          Option.forall, Option.exists]

/-- The remaining visit bound sums the full binary unfolding bound of each pending gate. -/
@[expose] def pendingVisitBound (C : LayeredSemiUnboundedCircuit G) (pending : List G) : ℕ :=
  (pending.map fun g => 2 ^ (C.layer g + 1) - 1).sum

/-- A pending gate contributes at least one remaining visit. -/
theorem pendingVisitBound_pos_cons (C : LayeredSemiUnboundedCircuit G)
    (g : G) (pending : List G) : 0 < C.pendingVisitBound (g :: pending) :=
  Nat.add_pos_left (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))) _

/-- A successful visit strictly decreases the remaining visit bound, including when one gate
is replaced by two children. -/
theorem pendingVisitBound_lt_of_replayGate [DecidableRel C.orChild]
    {g : G} {pending next : List G} {choice : Option G}
    (h : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next) :
    C.pendingVisitBound next < C.pendingVisitBound (g :: pending) := by
  have hpos := Nat.two_pow_pos (C.layer g)
  rcases hk : C.kind g with (_ | _) | (child | ⟨left, right⟩) | _ <;>
    rcases choice with _ | ch <;>
    simp only [replayGate, hk, reduceCtorEq] at h <;>
    (try split_ifs at h with hc) <;>
    cases h <;>
    simp only [pendingVisitBound, List.map_cons, List.sum_cons]
  · rw [pow_succ]
    omega
  · rw [C.layer_andUnary hk, pow_succ]
    omega
  · rw [(C.layer_andBinary hk).1, (C.layer_andBinary hk).2, pow_succ]
    omega
  · rw [C.layer_orChild hk (of_decide_eq_true hc), pow_succ]
    omega

/-- A successful visit uses at least one unit of the remaining visit budget. If each visit
costs at most `bound`, the running total plus the budget for pending gates cannot increase. -/
theorem replayWeightPotential_le_of_replayGate [DecidableRel C.orChild]
    {g : G} {pending next : List G} {choice : Option G}
    (hvisit : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next)
    (total weight bound : ℕ) (hweight : weight ≤ bound) :
    total + weight + C.pendingVisitBound next * bound ≤
      total + C.pendingVisitBound (g :: pending) * bound := by
  have hcost := Nat.mul_le_mul_right bound
    (Nat.succ_le_of_lt (C.pendingVisitBound_lt_of_replayGate hvisit))
  rw [Nat.succ_mul] at hcost
  omega

/-- Logarithmic AND-depth bounds a single root's visit budget by a polynomial
in the size parameter. -/
theorem pendingVisitBound_singleton_le_of_andLevel_le (C : LayeredSemiUnboundedCircuit G)
    (g : G) (n depthFactor : ℕ) (h : C.andLevel g ≤ depthFactor * (Nat.log2 n + 1)) :
    C.pendingVisitBound [g] ≤ (2 * (n + 1)) ^ (2 * depthFactor + 2) := by
  have h2 := Nat.mul_le_mul_left 2 h
  calc C.pendingVisitBound [g] ≤ 2 ^ (C.layer g + 1) := by simp [pendingVisitBound]
    _ ≤ 2 ^ ((2 * depthFactor + 2) * (Nat.log2 n + 1)) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by
        rw [Nat.add_mul, Nat.mul_assoc]
        simp only [andLevel] at h2
        omega)
    _ = (2 ^ (Nat.log2 n + 1)) ^ (2 * depthFactor + 2) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ (2 * (n + 1)) ^ (2 * depthFactor + 2) :=
      Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le n) _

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
    C.replayVisit g pending (choice.toList ++ rest) = some (next, rest) :=
  (replayVisit_eq_some_iff g pending _ next rest).mpr
    ⟨choice, ⟨h, rfl⟩, fun other ho => by cases choice <;> cases other <;> simp_all⟩

/-- A successful online visit on a nonempty stack has one legal current choice, followed by
successful replay from the updated stack and weight. -/
theorem replayOnlineFrom_cons_some [DecidableRel C.orChild]
    (w : G → ℕ) {fuel : ℕ} {g : G} {pending : List G} {trace : List (Option G)}
    {start total : ℕ} (h : C.replayOnlineFrom w (fuel + 1) (g :: pending) trace start =
      some total) :
    ∃ choice rest next, trace = choice :: rest ∧
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next ∧
      C.replayOnlineFrom w fuel next rest (start + w g) = some total := by
  rcases trace with _ | ⟨choice, rest⟩
  · simp [replayOnlineFrom] at h
  · cases hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending with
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
  | zero =>
    rcases pending with _ | ⟨_, _⟩ <;> rcases trace with _ | ⟨_, _⟩ <;>
      simp only [replayOnlineFrom, reduceCtorEq] at h
    simpa only [List.filterMap_nil, replayProofTreeFrom] using h
  | succ fuel ih =>
    rcases pending with _ | ⟨g, pending⟩
    · rcases trace with _ | ⟨_, _⟩
      · simpa only [List.filterMap_nil, replayProofTreeFrom, replayOnlineFrom] using h
      · simp only [replayOnlineFrom, reduceCtorEq] at h
    · rcases trace with _ | ⟨choice, rest⟩
      · simp only [replayOnlineFrom, reduceCtorEq] at h
      · cases hgate : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending with
        | none => simp only [replayOnlineFrom, hgate, reduceCtorEq] at h
        | some next =>
          rw [filterMap_choice_cons, replayProofTreeFrom, replayVisit_of_replayGate _ hgate]
          exact ih next rest (start + w g) (by simpa only [replayOnlineFrom, hgate] using h)

/-- A successful certificate replay yields exactly one online trace with those OR choices
and the same weight. Thus deterministic visits add no multiplicity to certificate branches. -/
theorem replayProofTreeFrom_eq_some_iff_unique_online [DecidableRel C.orChild]
    (w : G → ℕ) (fuel : ℕ) (pending choices : List G) (start total : ℕ) :
    C.replayProofTreeFrom w fuel pending choices start = some total ↔
      ∃! trace : List (Option G), trace.filterMap id = choices ∧
        C.replayOnlineFrom w fuel pending trace start = some total := by
  refine ⟨fun h => ?_, fun ⟨trace, ⟨hf, ho⟩, _⟩ =>
    hf ▸ replayProofTreeFrom_eq_some_of_online w fuel pending trace start total ho⟩
  induction fuel generalizing pending choices start with
  | zero =>
    rcases pending with _ | ⟨_, _⟩ <;> rcases choices with _ | ⟨_, _⟩ <;>
      simp only [replayProofTreeFrom, reduceCtorEq] at h
    exact ⟨[], ⟨rfl, by simpa only [replayOnlineFrom] using h⟩,
      fun t ht => by cases t <;> simp_all [replayOnlineFrom]⟩
  | succ fuel ih =>
    rcases pending with _ | ⟨g, pending⟩
    · rcases choices with _ | ⟨_, _⟩
      · exact ⟨[], ⟨rfl, by simpa only [replayOnlineFrom, replayProofTreeFrom] using h⟩,
          fun t ht => by cases t <;> simp_all [replayOnlineFrom]⟩
      · simp only [replayProofTreeFrom, reduceCtorEq] at h
    · cases hv : C.replayVisit g pending choices with
      | none => simp only [replayProofTreeFrom, hv, reduceCtorEq] at h
      | some p =>
        obtain ⟨next, rest⟩ := p
        obtain ⟨choice, ⟨hc, hchoices⟩, hcuniq⟩ :=
          (replayVisit_eq_some_iff g pending choices next rest).mp hv
        obtain ⟨trace, ⟨ht, hr⟩, htuniq⟩ :=
          ih next rest (start + w g) (by simpa only [replayProofTreeFrom, hv] using h)
        refine ⟨choice :: trace, ⟨by rw [filterMap_choice_cons, ht, ← hchoices],
          by simpa only [replayOnlineFrom, hc] using hr⟩, ?_⟩
        rintro other ⟨hf, ho⟩
        obtain ⟨chosen, tail, _, rfl, hstep, htail⟩ := replayOnlineFrom_cons_some w ho
        rw [filterMap_choice_cons] at hf
        obtain ⟨rfl, hrem⟩ := Option.some.inj (by
          simpa only [hf, hv] using replayVisit_of_replayGate (tail.filterMap id) hstep) |>
          Prod.mk.inj
        rw [hcuniq chosen ⟨hstep, hrem ▸ hf.symm⟩, htuniq tail ⟨hrem.symm, htail⟩]

/-- Encode the pending gate stack top first, using the same width for every frame. -/
@[expose] def pendingGateBits {N : ℕ} (stack : List (Fin N)) : List Bool :=
  stack.flatMap Cslib.BitString.finWord

/-- The Boolean stack uses one fixed-width frame per pending gate. -/
theorem length_pendingGateBits {N : ℕ} (stack : List (Fin N)) :
    (pendingGateBits stack).length = stack.length * N.size := by
  simp [pendingGateBits, List.length_flatMap, Cslib.BitString.length_finWord]

private theorem readPendingGateBits_cons {N : ℕ} (g : Fin N) (stack : List (Fin N)) :
    Cslib.BitString.readFinWord (pendingGateBits (g :: stack)) =
      some (g, pendingGateBits stack) :=
  (Cslib.BitString.readFinWord_eq_some_iff _ _ _).mpr rfl

/-- Exactly the empty pending stack has an empty frame encoding. -/
@[simp] theorem pendingGateBits_eq_nil_iff {N : ℕ} (pending : List (Fin N)) :
    pendingGateBits pending = [] ↔ pending = [] := by
  rcases pending with _ | ⟨gate, rest⟩
  · simp [pendingGateBits]
  · simp [← List.length_eq_zero_iff, length_pendingGateBits,
      Nat.ne_of_gt (Nat.size_pos.mpr (Nat.zero_lt_of_lt gate.isLt))]

/-- The fixed-width stack encoding determines the pending gate IDs. -/
theorem pendingGateBits_injective {N : ℕ} :
    Function.Injective (pendingGateBits (N := N)) := by
  intro first second h
  induction first generalizing second with
  | nil => exact ((pendingGateBits_eq_nil_iff second).mp h.symm).symm
  | cons gate pending ih =>
    rcases second with _ | ⟨next, rest⟩
    · exact (List.cons_ne_nil _ _ ((pendingGateBits_eq_nil_iff _).mp h)).elim
    · have he := congrArg (Cslib.BitString.readFinWord (N := N)) h
      simp only [readPendingGateBits_cons, Option.some.injEq, Prod.mk.injEq] at he
      rw [he.1, ih he.2]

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
  rw [readPendingGateBits_cons]
  change (replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice []).bind
    (fun pushed => some (pendingGateBits pushed ++ pendingGateBits stack)) = _
  rcases hk : C.kind g with (_ | _) | (_ | _) | _ <;> rcases choice with _ | c <;>
    simp [replayGate, pendingGateBits, List.append_assoc]
  by_cases hc : C.orChild g c <;> simp [hc]

/-- Replay a pending stack starting with weight zero. -/
@[expose] def replayProofTree (C : LayeredSemiUnboundedCircuit G) [DecidableRel C.orChild]
    (w : G → ℕ) (fuel : ℕ) (stack choices : List G) : Option ℕ :=
  C.replayProofTreeFrom w fuel stack choices 0

private theorem replayProofTreeFrom_add [DecidableRel C.orChild] (w : G → ℕ) (fuel : ℕ)
    (stack choices : List G) (bias start : ℕ) :
    C.replayProofTreeFrom w fuel stack choices (bias + start) =
      (C.replayProofTreeFrom w fuel stack choices start).map (bias + ·) := by
  induction fuel generalizing stack choices start with
  | zero => rcases stack with _ | ⟨_, _⟩ <;> rcases choices with _ | ⟨_, _⟩ <;> rfl
  | succ fuel ih =>
    rcases stack with _ | ⟨g, stack⟩
    · rcases choices with _ | ⟨_, _⟩ <;> rfl
    · cases hv : C.replayVisit g stack choices with
      | none => simp only [replayProofTreeFrom, hv, Option.map_none]
      | some next => simpa only [replayProofTreeFrom, hv, Nat.add_assoc] using ih next.1 next.2 _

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
    rcases stack with _ | ⟨_, _⟩ <;> rcases choices with _ | ⟨_, _⟩ <;>
      simp only [replayProofTreeFrom, Option.some.injEq, reduceCtorEq] at h
    exact h ▸ Nat.le_add_right _ _
  | succ fuel ih =>
    rcases stack with _ | ⟨g, stack⟩
    · rcases choices with _ | ⟨_, _⟩ <;>
        simp only [replayProofTreeFrom, Option.some.injEq, reduceCtorEq] at h
      exact h ▸ Nat.le_add_right _ _
    · cases hstep : C.replayVisit g stack choices with
      | none => simp only [replayProofTreeFrom, hstep, reduceCtorEq] at h
      | some next =>
        refine (ih (by simpa only [replayProofTreeFrom, hstep] using h)).trans ?_
        rw [Nat.succ_mul, Nat.add_comm (fuel * cap), ← Nat.add_assoc]
        exact Nat.add_le_add_right (Nat.add_le_add_left (hw g) start) _

/-- With the root-layer clock, the replay weight fits in the gate-weight bit width plus one
bit per layer, including the leaf layer. -/
theorem replayProofTree_weight_lt_two_pow [DecidableRel C.orChild] {w : G → ℕ}
    {g : G} {bits total : ℕ} {choices : List G} (hw : ∀ v, w v < 2 ^ bits)
    (h : C.replayProofTree w (2 ^ (C.layer g + 1) - 1) [g] choices = some total) :
    total < 2 ^ (C.layer g + 1 + bits) := by
  rw [pow_add]
  exact (Nat.zero_add _ ▸ replayProofTreeFrom_weight_le (fun v => (hw v).le) h).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.two_pow_pos _))

/-- Inserting a proof tree at the top of the pending stack consumes its choices and one fuel
unit per occurrence. Its weight is added to the result of the remaining replay. -/
theorem ProofTree.replay_choices [DecidableRel C.orChild] (w : G → ℕ) {g : G}
    (p : ProofTree C g) (fuel : ℕ) (stack choices : List G) :
    C.replayProofTree w (p.weight (fun _ => 1) + fuel) (g :: stack) (p.choices ++ choices) =
      (C.replayProofTree w fuel stack choices).map (p.weight w + ·) := by
  induction p generalizing fuel stack choices <;> (
    simp only [ProofTree.weight, ProofTree.choices, Nat.add_assoc]
    rw [Nat.one_add, replayProofTree_cons]
    simp [replayVisit, replayGate, List.append_assoc, Option.map_map, Function.comp_def, *])

/-- The number of visited occurrences is strictly below two to the power of one
plus the root layer, since each gate contributes at most two children. -/
theorem ProofTree.weight_one_lt_pow {g : G} (p : ProofTree C g) :
    p.weight (fun _ => 1) < 2 ^ (C.layer g + 1) := by
  induction p with
  | leaf _ => exact Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  | andUnary hk _ ih =>
    rw [ProofTree.weight, ← C.layer_andUnary hk, pow_succ]
    omega
  | andBinary hk _ _ ihp ihq =>
    simp only [(C.layer_andBinary hk).1, (C.layer_andBinary hk).2] at ihp ihq
    rw [ProofTree.weight, pow_succ]
    omega
  | orChoice hk hc _ ih =>
    rw [ProofTree.weight, ← C.layer_orChild hk hc, pow_succ]
    omega

/-- The root-layer bound supplies enough fuel for replaying every proof tree at that root. -/
theorem ProofTree.replay_choices_of_layer [DecidableRel C.orChild] (w : G → ℕ)
    {g : G} (p : ProofTree C g) :
    C.replayProofTree w (2 ^ (C.layer g + 1) - 1) [g] p.choices = some (p.weight w) := by
  have h := p.replay_choices w (2 ^ (C.layer g + 1) - 1 - p.weight (fun _ => 1)) [] []
  rw [Nat.add_sub_of_le (Nat.le_sub_one_of_lt p.weight_one_lt_pow)] at h
  simpa only [List.append_nil, replayProofTree_done, Option.map_some, Nat.add_zero] using h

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
    {fuel start : ℕ} {stack choices : List G} {total : ℕ}
    (h : C.replayProofTreeFrom w fuel stack choices start = some total) :
    ∃ forest : ProofForest C stack, forest.choices = choices ∧ start + forest.weight w = total := by
  induction fuel generalizing stack choices start with
  | zero =>
    rcases stack with _ | ⟨_, _⟩ <;> rcases choices with _ | ⟨_, _⟩ <;>
      simp only [replayProofTreeFrom, reduceCtorEq] at h
    exact ⟨.nil, rfl, by simpa [ProofForest.weight] using Option.some.inj h⟩
  | succ fuel ih =>
    rcases stack with _ | ⟨g, stack⟩
    · rcases choices with _ | ⟨_, _⟩ <;> simp only [replayProofTreeFrom, reduceCtorEq] at h
      exact ⟨.nil, rfl, by simpa [ProofForest.weight] using Option.some.inj h⟩
    · cases hv : C.replayVisit g stack choices with
      | none => simp only [replayProofTreeFrom, hv, reduceCtorEq] at h
      | some p =>
        obtain ⟨next, rest⟩ := p
        obtain ⟨forest, rfl, hwt⟩ := ih (by simpa only [replayProofTreeFrom, hv] using h)
        rcases hk : C.kind g with (_ | _) | (c | ⟨l, r⟩) | _ <;>
          simp only [replayVisit, replayGate, hk, Option.map_none, Option.map_some,
            Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hv
        · obtain ⟨rfl, rfl⟩ := hv
          exact ⟨.cons (.leaf hk) forest, rfl,
            by simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hwt⟩
        · obtain ⟨rfl, rfl⟩ := hv
          rcases forest with _ | ⟨p, tail⟩
          exact ⟨.cons (.andUnary hk p) tail, rfl,
            by simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hwt⟩
        · obtain ⟨rfl, rfl⟩ := hv
          rcases forest with _ | ⟨p, _ | ⟨q, tail⟩⟩
          exact ⟨.cons (.andBinary hk p q) tail,
            by simp [ProofForest.choices, ProofTree.choices, List.append_assoc],
            by simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hwt⟩
        · rcases choices with _ | ⟨c, cs⟩ <;> simp only [reduceCtorEq] at hv
          split_ifs at hv with hc <;>
            simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              reduceCtorEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          rcases forest with _ | ⟨p, tail⟩
          exact ⟨.cons (.orChoice hk (of_decide_eq_true hc) p) tail,
            by simp [ProofForest.choices, ProofTree.choices],
            by simpa only [ProofForest.weight, ProofTree.weight, Nat.add_assoc] using hwt⟩

/-- A successful replay from a single gate gives a proof tree with exactly the supplied
choices and the returned weight. -/
theorem proofTree_of_replay [DecidableRel C.orChild] (w : G → ℕ)
    {fuel : ℕ} {g : G} {choices : List G} {total : ℕ}
    (h : C.replayProofTree w fuel [g] choices = some total) :
    ∃ p : ProofTree C g, p.choices = choices ∧ p.weight w = total := by
  obtain ⟨forest, hc, hw⟩ := proofForest_of_replay w h
  rcases forest with _ | ⟨p, _ | _⟩
  exact ⟨p, by simpa only [ProofForest.choices, List.append_nil] using hc,
    by simpa only [ProofForest.weight, Nat.zero_add, Nat.add_zero] using hw⟩

/-- Starting with one gate and zero weight, a complete online replay returns a total
exactly when a proof tree at that gate has that weight. -/
theorem exists_replayOnlineFrom_singleton_iff [DecidableRel C.orChild] (w : G → ℕ)
    (g : G) (total : ℕ) :
    (∃ visits, C.replayOnlineFrom w (C.pendingVisitBound [g]) [g] visits 0 = some total) ↔
      ∃ p : ProofTree C g, p.weight w = total := by
  constructor
  · rintro ⟨visits, hv⟩
    exact let ⟨p, _, hp⟩ :=
      proofTree_of_replay w (replayProofTreeFrom_eq_some_of_online w _ [g] visits 0 _ hv)
      ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨visits, ⟨_, hv⟩, _⟩ :=
      (C.replayProofTreeFrom_eq_some_iff_unique_online w (C.pendingVisitBound [g]) [g]
        p.choices 0 _).mp (by simpa [pendingVisitBound, replayProofTree] using
        p.replay_choices_of_layer w)
    exact ⟨visits, hv⟩

/-- If the gate has a unique minimum proof tree, exactly one choice list replays to
its weight with the root-layer fuel bound. -/
theorem ProofTree.existsUnique_replay_min [DecidableRel C.orChild] (w : G → ℕ) {g : G}
    (p : ProofTree C g) (hp : IsMinOn (ProofTree.weight w) Set.univ p)
    (huniq : ∀ q : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ q → q = p) :
    ∃! choices, C.replayProofTree w (2 ^ (C.layer g + 1) - 1) [g] choices = some (p.weight w) := by
  refine ⟨p.choices, p.replay_choices_of_layer w, fun choices h => ?_⟩
  obtain ⟨q, hchoices, hweight⟩ := proofTree_of_replay w h
  rw [← hchoices, huniq q (isMinOn_univ_iff.mpr fun r => hweight.symm ▸ isMinOn_univ_iff.mp hp r)]

/-- A unique minimum proof tree has a unique online transcript, including the deterministic
visits between its OR choices. -/
theorem ProofTree.existsUnique_online_min [DecidableRel C.orChild] (w : G → ℕ) {g : G}
    (p : ProofTree C g) (hp : IsMinOn (ProofTree.weight w) Set.univ p)
    (huniq : ∀ q : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ q → q = p) :
    ∃! visits, C.replayOnlineFrom w (C.pendingVisitBound [g]) [g] visits 0 = some (p.weight w) := by
  obtain ⟨choices, hc, hunique⟩ := p.existsUnique_replay_min w hp huniq
  obtain ⟨visits, ⟨_, hv⟩, hvisit⟩ :=
    (C.replayProofTreeFrom_eq_some_iff_unique_online w (C.pendingVisitBound [g]) [g]
      choices 0 _).mp (by simpa [pendingVisitBound, replayProofTree] using hc)
  refine ⟨visits, hv, fun other ho => hvisit other ⟨hunique _ ?_, ho⟩⟩
  simpa [pendingVisitBound, replayProofTree] using
    replayProofTreeFrom_eq_some_of_online w _ [g] other 0 _ ho

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
