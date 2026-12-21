/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.DoubleCounting.Predecessor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Scalar controller for one double-counting round

The outer cursor requests membership before testing incoming edges. A negative membership
reply starts the predecessor loop for that vertex. The outer cursor advances only after a
positive membership reply or a completed predecessor count. A rejected request terminates
the round, distinct from a completed round that encountered a tie.
-/

public section

namespace Turing.DoubleCounting.SourceRound

open Cslib.DoubleCounting MultiTapeTM ComputableInSpaceWithOutput
open Cslib.ForMathlib.Fin (foldlMFrom foldlMFrom_zero foldlMFrom_of_le foldlMFrom_step)
open NondeterministicQueryMachine (encReadChoice HaltsFrom.mono haltsFrom_call)

/-- Immutable arguments for a round of membership and adjacency calls. -/
structure Context where
  /-- Number of vertices. -/
  size : ℕ
  /-- Source for membership requests. -/
  source : ℕ
  /-- Radius used for every membership request in this round. -/
  radius : ℕ
  /-- Tally supplied to membership requests throughout this round. -/
  expected : Tally

/-- The current round prefix and any active predecessor loop. -/
structure State where
  /-- Original callback arguments. -/
  context : Context
  /-- Number of completed vertices. -/
  cursor : ℕ
  /-- Updated tally and tie flag for the completed prefix. -/
  update : RoundUpdate
  /-- Present while testing the incoming edges of the current vertex. -/
  predecessor : Option Predecessor.State
  /-- A callback rejected. -/
  rejected : Bool

/-- Binary graph size, source, radius and expected tally. -/
enc_structure encContext : Context where
  size : encNat, source : encNat, radius : encNat, expected : encTally

/-- Binary outer cursor and tally, with the active predecessor loop if present. -/
enc_structure encState : State where
  context : encContext, cursor : encNat, update : encRoundUpdate,
  predecessor : (encSilentOption Predecessor.encState), rejected : encBool

/-- Arguments of the currently requested same-input callback. -/
inductive Request where
  /-- Test the directed edge from one vertex to another. -/
  | edge (source target : ℕ)
  /-- Test membership in the original round for this vertex. -/
  | member (vertex : ℕ)

/-- Every vertex ID in the callback request is within the round's carrier. -/
@[expose] def Request.InRange (req : Request) (size : ℕ) : Prop :=
  match req with
  | .edge u v => u < size ∧ v < size
  | .member v => v < size

/-- Start with the supplied tally and no completed vertices. -/
@[expose] def initial (ctx : Context) : State :=
  ⟨ctx, 0, ⟨ctx.expected, false⟩, none, false⟩

/-- Rejection and completion of the outer cursor stop the controller. -/
@[expose] def halted (q : State) : Bool :=
  q.rejected || decide (q.context.size ≤ q.cursor)

/-- Dispatch the outer membership test or the current predecessor request. -/
@[expose] def request (q : State) : Request :=
  match q.predecessor with
  | none => .member q.cursor
  | some p => if p.memberPhase then .member p.cursor else .edge p.cursor q.cursor

private def predecessorContext (q : State) : Predecessor.Context :=
  ⟨q.context.size, q.context.source, q.cursor, q.context.radius, q.context.expected⟩

/-- Consume one result from the selected callback. The active predecessor loop uses its
landed reply handler, and every finished count contributes through `RoundUpdate.addVertex`. -/
@[expose] def advance (q : State) (reply : Option Bool) : State :=
  let nextVertex (update : RoundUpdate) : State :=
    { q with cursor := q.cursor + 1, update := update, predecessor := none }
  match reply with
  | none => { q with rejected := true }
  | some hit =>
    match q.predecessor with
    | none =>
      if hit then nextVertex q.update
      else
        { q with predecessor := some (Predecessor.initial
            ⟨q.context.size, q.context.source, q.cursor, q.context.radius, q.context.expected⟩) }
    | some p =>
      let next := Predecessor.advance p (some hit)
      if Predecessor.halted next then
        nextVertex (q.update.addVertex q.context.radius next.count)
      else { q with predecessor := some next }

private theorem live_spec {q : State} (hlive : halted q = false) :
    q.rejected = false ∧ q.cursor < q.context.size := by
  simpa only [halted, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] using hlive

private theorem advance_cases {P : State → Prop} {q : State} {reply : Option Bool}
    (hnone : reply = none → P { q with rejected := true })
    (hmemT : q.predecessor = none → P { q with cursor := q.cursor + 1, predecessor := none })
    (hmemF : q.predecessor = none →
      P { q with predecessor := some (Predecessor.initial (predecessorContext q)) })
    (hpredDone : ∀ p hit, q.predecessor = some p →
      Predecessor.halted (Predecessor.advance p (some hit)) = true →
      P { q with
          cursor := q.cursor + 1,
          update := q.update.addVertex q.context.radius (Predecessor.advance p (some hit)).count,
          predecessor := none })
    (hpredLive : ∀ p hit, q.predecessor = some p →
      Predecessor.halted (Predecessor.advance p (some hit)) = false →
      P { q with predecessor := some (Predecessor.advance p (some hit)) }) :
    P (advance q reply) := by
  rcases q with ⟨ctx, cur, upd, _ | p, rej⟩
  · rcases reply with _ | (_ | _)
    · exact hnone rfl
    · exact hmemF rfl
    · exact hmemT rfl
  · rcases reply with _ | hit
    · exact hnone rfl
    · dsimp only [advance]
      cases hh : Predecessor.halted (Predecessor.advance p (some hit))
      · exact hpredLive p hit rfl hh
      · exact hpredDone p hit rfl hh

/-- The original callback arguments are unchanged by any reply. -/
theorem advance_context (q : State) (reply : Option Bool) :
    (advance q reply).context = q.context := by
  refine advance_cases (P := fun s => s.context = q.context)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- The cursor never exceeds the number of vertices, including after a rejected reply. -/
theorem advance_cursor_le {q : State} (hlive : halted q = false) (reply : Option Bool) :
    (advance q reply).cursor ≤ q.context.size := by
  have hlt := (live_spec hlive).2
  refine advance_cases (P := fun s => s.cursor ≤ q.context.size)
    (fun _ => hlt.le) (fun _ => hlt) (fun _ => hlt.le) (fun _ _ _ _ => hlt) (fun _ _ _ _ => hlt.le)

/-- A completed round retains its tie flag. A rejected round has no update. -/
@[expose] def result (q : State) : Option RoundUpdate :=
  if q.rejected then none else some q.update

/-- The controller retains its scalar registers while a callback reads the same input. -/
structure MachineState (τ : Type) where
  /-- Active or suspended controller. -/
  controller : State
  /-- Callback state while a request is pending. -/
  callee : Option τ

/-- The framed controller and, during a call, the entire encoded callee state. -/
enc_structure encMachineState (τ : Type) (encT : τ ↪ List Bool) : MachineState τ where
  controller : encState, callee : (encSilentOption encT)

/-- A bound on the entire round machine state, including the suspended caller and live callee. -/
theorem length_encMachineState_le {τ : Type} (encT : τ ↪ List Bool)
    (q : MachineState τ) (C D : ℕ) (hc : (encState q.controller).length ≤ C)
    (ht : ∀ t ∈ q.callee, (encT t).length ≤ D) :
    (encMachineState τ encT q).length ≤ 2 * C + D + 2 := by
  cases hcall : q.callee with
  | none => enc_len [encMachineState_apply, encMachineStateFields, hcall]
  | some t =>
    have := ht t (by simp [hcall])
    enc_len [encMachineState_apply, encMachineStateFields, hcall]

/-- Enter the fixed round transition machine with the supplied radius and tally. -/
@[expose] def entry {τ : Type} (ctx : Context) : MachineState τ :=
  ⟨initial ctx, none⟩

/-- Read the optional update after a completed round. -/
@[expose] def answer {τ : Type} (q : MachineState τ) : Option RoundUpdate :=
  result q.controller

/-- Run calls on the original input. Entering and returning use the false selector.
An active callback receives each choice unchanged until it halts. -/
@[expose] def machine {τ : Type} (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    NondeterministicQueryMachine (MachineState τ) where
  init := entry ctx
  query q := q.callee.elim 0 N.query
  next := fun ⟨q, bit, choice⟩ =>
    let reject := ⟨advance q.controller none, none⟩
    match q.callee with
    | none =>
      if choice then reject else
        ⟨q.controller, some (start q.controller.context (request q.controller))⟩
    | some callee =>
      if N.halted callee then
        if choice then reject else ⟨advance q.controller (finish callee), none⟩
      else ⟨q.controller, some (N.next (callee, bit, choice))⟩
  halted q := halted q.controller
  accept q := !q.controller.rejected

/-- Changing the round context changes only the entry state. -/
theorem machine_withInit {τ : Type} (ctx next : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    (machine ctx N start finish).withInit (entry next) = machine next N start finish :=
  rfl

open scoped Predecessor in
/-- Resume the round using the optional reply, updating only its binary scalar registers. -/
theorem advance_inSpace :
    ComputableInSpaceWithOutput (fun p : State × Option Bool => advance p.1 p.2)
      (encProd encState (encSilentOption encBool)) encState
      (fun p => (encProd encState (encSilentOption encBool) p).length) := by
  have := Predecessor.initial_inSpace
  have := Predecessor.advance_inSpace
  have := Predecessor.halted_inSpace
  have := addVertex_inSpace
  space [advance]

/-- Re-enter a fixed round controller using only the supplied binary context. -/
theorem entry_inSpace {τ : Type} (encT : τ ↪ List Bool) :
    ComputableInSpaceWithOutput (entry (τ := τ)) encContext (encMachineState τ encT)
      (fun ctx => (encContext ctx).length) := by
  space [entry, initial]

/-- Query the original input at the callee's position, or at zero between calls. -/
theorem machine_query_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (hq : ComputableInSpaceWithOutput N.query encT encNat (fun t => (encT t).length)) :
    ComputableInSpaceWithOutput (machine ctx N start finish).query (encMachineState τ encT) encNat
      (fun q => (encMachineState τ encT q).length) := by
  space [machine]

/-- The native halt test compares the binary cursor and size and checks the rejection bit. -/
theorem machine_halted_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    ComputableInSpaceWithOutput (machine ctx N start finish).halted (encMachineState τ encT) encBool
      (fun q => (encMachineState τ encT q).length) := by
  have := @budget_natLe
  space [machine, halted]

/-- A completed tied round accepts, while an explicit callback rejection does not. -/
theorem machine_accept_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    ComputableInSpaceWithOutput (machine ctx N start finish).accept (encMachineState τ encT) encBool
      (fun q => (encMachineState τ encT q).length) := by
  space [machine]

/-- Decode the reply for a caller while preserving the distinction between a tie and rejection. -/
theorem answer_inSpace {τ : Type} (encT : τ ↪ List Bool) :
    ComputableInSpaceWithOutput (answer (τ := τ)) (encMachineState τ encT)
      (encSilentOption encRoundUpdate)
      (fun q => (encMachineState τ encT q).length) := by
  space [answer, result]

private structure StepBase (κ : Type) where
  param : κ
  controller : State
  readChoice : Option Bool × Bool

private enc_structure encStepBase (κ : Type) (encK : κ ↪ List Bool) : StepBase κ where
  param : encK, controller : encState, readChoice : encReadChoice

/-- Step the scalar round with an extra immutable parameter for callback entry. -/
theorem machine_next_withParameter_inSpace {κ τ : Type} (encK : κ ↪ List Bool)
    (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : κ → Context → Request → τ) (finish : τ → Option Bool)
    (hs : ComputableInSpaceWithOutput (fun (k, q) => start k q.context (request q))
      (encProd encK encState) encT (fun p => (encProd encK encState p).length))
    (hf :
      ComputableInSpaceWithOutput finish encT (encSilentOption encBool) (fun t => (encT t).length))
    (hh : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hn : ComputableInSpaceWithOutput N.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length)) :
    let encStep := encProd (encProd encK (encMachineState τ encT)) encReadChoice
    ComputableInSpaceWithOutput (fun ((k, q), read, choice) => (machine ctx N (start k) finish).next
      (q, read, choice)) encStep (encMachineState τ encT) (fun p => (encStep p).length) := by
  intro encStep
  let encBase := encStepBase κ encK
  refine of_enc_eq (encB := encMachineState τ encT) (budget_comp_linear
    (encB := encProd encBase (encSilentOption encT))
    (f := fun p : (κ × MachineState τ) × Option Bool × Bool =>
      (⟨p.1.1, p.1.2.controller, p.2⟩, p.1.2.callee))
    (optionElimSnd
      (f := fun b : StepBase κ =>
        if b.readChoice.2 then ⟨advance b.controller none, none⟩
        else ⟨b.controller, some (start b.param b.controller.context (request b.controller))⟩)
      (g := fun p : StepBase κ × τ =>
        if N.halted p.2 then
          if p.1.readChoice.2 then ⟨advance p.1.controller none, none⟩
          else ⟨advance p.1.controller (finish p.2), none⟩
        else ⟨p.1.controller, some (N.next (p.2, p.1.readChoice))⟩)
      ?_ ?_) (by space)) fun
    | ((_, ⟨_, none⟩), _, _) | ((_, ⟨_, some _⟩), _, _) => by cases ‹Bool› <;> rfl
  · have := (budget_comp_linear (encIn := encBase) hs
      (f := fun b : StepBase κ => (b.param, b.controller)) (by space)).of_enc_eq fun _ => rfl
    have := budget_comp_linear (encIn := encBase) advance_inSpace
      (f := fun b : StepBase κ => (b.controller, (none : Option Bool))) (by space)
    space
  · have := budget_comp_linear (encIn := encProd encBase encT) advance_inSpace
      (f := fun p : StepBase κ × τ => (p.1.controller, (none : Option Bool))) (by space)
    have := budget_comp_linear (encIn := encProd encBase encT) advance_inSpace
      (f := fun p : StepBase κ × τ => (p.1.controller, finish p.2)) (by space)
    space

/-- Advance the suspended caller or the active callee in linear space in their joint encoding. -/
theorem machine_next_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (hs : ComputableInSpaceWithOutput (fun q : State => start q.context (request q)) encState encT
      (fun q => (encState q).length))
    (hf :
      ComputableInSpaceWithOutput finish encT (encSilentOption encBool) (fun t => (encT t).length))
    (hh : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hn : ComputableInSpaceWithOutput N.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length)) :
    ComputableInSpaceWithOutput (machine ctx N start finish).next
      (encProd (encMachineState τ encT) encReadChoice) (encMachineState τ encT)
      (fun p => (encProd (encMachineState τ encT) encReadChoice p).length) :=
  (budget_comp_linear (f := fun p : MachineState τ × Option Bool × Bool => (((), p.1), p.2))
    (machine_next_withParameter_inSpace encUnit encT ctx N (fun _ => start) finish
      (by space) hf hh hn) (by space)).of_enc_eq fun _ => rfl

open NondeterministicQueryMachine in
/-- Compile one round with a supplied input-dependent initializer and native same-input callbacks.
The state budget must cover all selector prefixes, including those on rejecting branches. -/
theorem exists_routines {α τ : Type} (enc : α ↪ List Bool) (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (contextOf : α → Context) (S : α → ℕ)
    (hinit : ComputableInSpaceWithOutput contextOf enc encContext S)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hs : ComputableInSpaceWithOutput (fun q : State => start q.context (request q)) encState encT
      (fun q => (encState q).length))
    (hf :
      ComputableInSpaceWithOutput finish encT (encSilentOption encBool) (fun t => (encT t).length))
    (hq : ComputableInSpaceWithOutput N.query encT encNat (fun t => (encT t).length))
    (hh : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hn : ComputableInSpaceWithOutput N.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length))
    (hstates : ∃ c, ∀ a bits, (encMachineState τ encT
      ((machine (contextOf a) N start finish).run (enc a) bits)).length ≤ c * S a) :
    Nonempty (Routines (machine ctx N start finish) (fun a => entry (contextOf a)) enc S) :=
  (machine ctx N start finish).exists_routines (machine_query_inSpace encT _ _ _ _ hq)
    (machine_next_inSpace encT _ _ _ _ hs hf hh hn) (machine_halted_inSpace encT _ _ _ _)
    (machine_accept_inSpace encT _ _ _ _) _ S hlog (budget_comp_linear (entry_inSpace encT) hinit)
    hstates

private theorem step_active {τ : Type} {ctx : Context}
    {N : NondeterministicQueryMachine τ} {start : Context → Request → τ}
    {finish : τ → Option Bool} {input : List Bool} {q : State} (hq : halted q = false)
    (s : τ) (choice : Bool) (hs : N.halted s = false) :
    (machine ctx N start finish).step input ⟨q, some s⟩ choice =
      ⟨q, some (N.step input s choice)⟩ := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, machine, hq, hs]

private theorem step_idle {τ : Type} {ctx : Context}
    {N : NondeterministicQueryMachine τ} {start : Context → Request → τ}
    {finish : τ → Option Bool} {input : List Bool} {q : State} (hq : halted q = false)
    (choice : Bool) :
    (machine ctx N start finish).step input ⟨q, none⟩ choice =
      if choice then ⟨advance q none, none⟩ else ⟨q, some (start q.context (request q))⟩ := by
  simp [NondeterministicQueryMachine.step, machine, hq]

private theorem step_return {τ : Type} {ctx : Context}
    {N : NondeterministicQueryMachine τ} {start : Context → Request → τ}
    {finish : τ → Option Bool} {input : List Bool} {q : State} (hq : halted q = false)
    {s : τ} (hs : N.halted s = true) (choice : Bool) :
    (machine ctx N start finish).step input ⟨q, some s⟩ choice =
      ⟨advance q (if choice then none else finish s), none⟩ := by
  cases choice <;> simp [NondeterministicQueryMachine.step, machine, hq, hs]

/-- Replay a first-halting callback on the original input. One false selector enters the
call and one returns. The final reply may be negative or may reject. -/
theorem replay_request {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (q : State) (hq : halted q = false) (bits : List Bool)
    (hcall : N.FirstHalting input bits (start q.context (request q))) :
    (machine ctx N start finish).replay input (false :: bits ++ [false]) ⟨q, none⟩ =
      ⟨advance q (finish (N.replay input bits (start q.context (request q)))), none⟩ := by
  rw [List.cons_append, NondeterministicQueryMachine.replay_cons, step_idle hq]
  simp only [Bool.false_eq_true, ite_false, NondeterministicQueryMachine.replay_append,
    (machine ctx N start finish).replay_map_of_live input N (fun s => ⟨q, some s⟩)
      (step_active hq) bits _ hcall.2,
    NondeterministicQueryMachine.replay_cons, step_return hq hcall.1,
    NondeterministicQueryMachine.replay_nil]

/-- Every completed vertex contributes at most one count and one distance increment,
independently of the callback's replies. -/
private theorem advance_tally_bounds {q : State} (reply : Option Bool)
    (hc : q.update.tally.count ≤ q.context.expected.count + q.cursor)
    (hs : q.update.tally.lengthSum ≤
      q.context.expected.lengthSum + q.cursor * (q.context.radius + 1)) :
    let next := advance q reply
    next.update.tally.count ≤ q.context.expected.count + next.cursor ∧
    next.update.tally.lengthSum ≤
      q.context.expected.lengthSum + next.cursor * (q.context.radius + 1) := by
  refine advance_cases
    (P := fun next => next.update.tally.count ≤ q.context.expected.count + next.cursor ∧
      next.update.tally.lengthSum ≤
        q.context.expected.lengthSum + next.cursor * (q.context.radius + 1))
    (fun _ => ⟨hc, hs⟩)
    (fun _ => ⟨Nat.le_succ_of_le hc,
      hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)⟩)
    (fun _ => ⟨hc, hs⟩) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ⟨hc, hs⟩)
  dsimp only [RoundUpdate.addVertex]
  split_ifs <;> simp only [Nat.add_mul, Nat.one_mul] <;> exact ⟨by omega, by omega⟩

private def PredecessorBounded (q : State) : Prop :=
  ∀ p ∈ q.predecessor, p.context = predecessorContext q ∧
    Predecessor.Bounded p ∧ Predecessor.halted p = false

private theorem advance_predecessorBounded {q : State} (hlive : halted q = false)
    (hpre : PredecessorBounded q) (reply : Option Bool) :
    PredecessorBounded (advance q reply) := by
  have hsize : 0 < q.context.size := Nat.zero_lt_of_lt (live_spec hlive).2
  refine advance_cases (fun _ => hpre) (fun _ _ h => by cases h) (fun _ _ h => ?_)
    (fun _ _ _ _ _ h => by cases h) (fun p _ hp hh _ h => ?_)
  · exact Option.some.inj h ▸ ⟨rfl, Predecessor.initial_bounded _,
      by simp [Predecessor.halted, Predecessor.initial, predecessorContext, Nat.not_le.mpr hsize]⟩
  · obtain ⟨hctx, hbounded, hactive⟩ := hpre p (Option.mem_def.mpr hp)
    exact Option.some.inj h ▸ ⟨(Predecessor.advance_context _ _).trans hctx,
      Predecessor.advance_bounded hbounded hactive _, hh⟩

private def remaining {m : Type → Type} [Monad m] {n : ℕ}
    (edge : Fin n → Fin n → m Bool) (member : Fin n → m Bool)
    (failCount : m ℕ) (failRound : m RoundUpdate) (q : State) : m RoundUpdate :=
  let loop := foldlMFrom (scanVertex edge member q.context.radius)
  if q.rejected then failRound else
    match q.predecessor with
    | none => loop q.update q.cursor
    | some p =>
      if hv : q.cursor < n then do
        let c ← Predecessor.remaining edge member failCount ⟨q.cursor, hv⟩ p
        loop (q.update.addVertex q.context.radius c) (q.cursor + 1)
      else pure q.update

private theorem remaining_initial {m : Type → Type} [Monad m] (ctx : Context)
    (edge : Fin ctx.size → Fin ctx.size → m Bool) (member : MembershipScan m ctx.size)
    (failCount : m ℕ) (failRound : m RoundUpdate) :
    remaining edge (member ctx.radius ctx.expected) failCount failRound (initial ctx) =
      scanNextRound edge member ctx.radius ctx.expected := by
  simp only [remaining, initial, Bool.false_eq_true, ↓reduceIte, foldlMFrom_zero, scanNextRound]

private theorem remaining_of_done {m : Type → Type} [Monad m] {n : ℕ}
    (edge : Fin n → Fin n → m Bool) (member : Fin n → m Bool)
    (failCount : m ℕ) (failRound : m RoundUpdate) (q : State)
    (hr : q.rejected = false) (hi : n ≤ q.cursor) :
    remaining edge member failCount failRound q = pure q.update := by
  cases hp : q.predecessor <;> simp [remaining, hr, hi.not_gt, hp, foldlMFrom_of_le _ _ hi]

private theorem remaining_bind {m : Type → Type} [Monad m] [LawfulMonad m] {n : ℕ}
    (read : Request → m Bool) (failCount : m ℕ) (failRound : m RoundUpdate)
    (q : State) (hs : q.context.size = n) (hlive : halted q = false)
    (hp : PredecessorBounded q) :
    let edge (u v : Fin n) := read (.edge u v)
    let member (v : Fin n) := read (.member v)
    remaining edge member failCount failRound q =
      (read (request q) >>= fun hit =>
        remaining edge member failCount failRound (advance q (some hit))) := by
  intro edge member
  obtain ⟨hr, hv⟩ := live_spec hlive
  have hi : q.cursor < n := hs ▸ hv
  cases hpre : q.predecessor with
  | none =>
    simp only [remaining, hr, hpre, Bool.false_eq_true, ↓reduceIte, request,
      foldlMFrom_step _ _ hi, scanVertex, bind_assoc]
    exact congrArg (member ⟨q.cursor, hi⟩ >>= ·) (funext fun hit => by
      cases hit <;> simp [advance, hpre, Predecessor.remaining_initial, member, hi, hr])
  | some p =>
    obtain ⟨hctx, _, hplive⟩ := hp p (by simp [hpre])
    have hsize : p.context.size = n := (congrArg Predecessor.Context.size hctx).trans hs
    obtain ⟨hpr, hpc⟩ := Bool.or_eq_false_iff.mp hplive
    have hj : p.cursor < n := by simpa [hsize] using hpc
    conv_lhs => simp only [remaining, hr, hpre, Bool.false_eq_true, ↓reduceIte, dite_eq_left hi]
    rw [Predecessor.remaining_bind edge member failCount ⟨q.cursor, hi⟩ p hj hpr, bind_assoc,
      request, hpre, apply_ite read]
    refine congrArg (_ >>= ·) (funext fun hit => ?_)
    let next := Predecessor.advance p (some hit)
    have hnr : next.rejected = false := by
      cases he : Predecessor.observe p hit <;> simp [next, Predecessor.advance, he, hpr]
    cases hdone : Predecessor.halted next
    · simp [advance, hpre, next, hdone, hr, remaining, hi]
    · rw [Predecessor.remaining_of_done edge member failCount _ _ hnr
        (by simpa [next, Predecessor.halted, Predecessor.advance_context, hsize, hnr] using hdone),
        pure_bind]
      simp [advance, hpre, next, hdone, hr, remaining]

private def readRequest {τ : Type} (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (ctx : Context) (req : Request) : StateT (List Bool) Option Bool :=
  fun
    | false :: bits => N.readReply finish input (start ctx req) bits
    | _ => none

private theorem readRequest_of_success {τ : Type} {N : NondeterministicQueryMachine τ}
    {start : Context → Request → τ} {finish : τ → Option Bool}
    {input : List Bool} {ctx : Context} {req : Request}
    {bits rest : List Bool} {hit : Bool}
    (hread : (readRequest N start finish input ctx req).run bits = some (hit, rest)) :
    ∃ tail, bits = false :: tail ∧
      N.readReply finish input (start ctx req) tail = some (hit, rest) :=
  match bits, hread with
  | false :: tail, h => ⟨tail, rfl, h⟩

private theorem readRequest_length_lt {τ : Type} {N : NondeterministicQueryMachine τ}
    {start : Context → Request → τ} {finish : τ → Option Bool}
    {input : List Bool} {ctx : Context} {req : Request}
    {bits rest : List Bool} {hit : Bool}
    (hread : (readRequest N start finish input ctx req).run bits = some (hit, rest)) :
    rest.length < bits.length := by
  obtain ⟨tail, rfl, htail⟩ := readRequest_of_success hread
  obtain ⟨callBits, rfl, _, _⟩ := (N.readReply_iff finish input tail _ hit rest).mp htail
  simp only [List.length_cons, List.length_append]
  omega

private theorem successful_request_iff {τ : Type} {ctx : Context}
    {N : NondeterministicQueryMachine τ} {start : Context → Request → τ}
    {finish : τ → Option Bool} {input : List Bool} {q : State} {bits : List Bool}
    {update : RoundUpdate} (hlive : halted q = false) :
    ((machine ctx N start finish).FirstHalting input bits ⟨q, none⟩ ∧
        answer ((machine ctx N start finish).replay input bits ⟨q, none⟩) = some update) ↔
      ∃ hit rest, (readRequest N start finish input q.context (request q)).run bits =
          some (hit, rest) ∧
        (machine ctx N start finish).FirstHalting input rest ⟨advance q (some hit), none⟩ ∧
        answer ((machine ctx N start finish).replay input rest ⟨advance q (some hit), none⟩) =
          some update := by
  let M := machine ctx N start finish
  have hreject : M.halted ⟨advance q none, none⟩ = true := by simp [M, machine, halted, advance]
  rcases bits with _ | ⟨_ | _, bits⟩
  · simp [NondeterministicQueryMachine.FirstHalting, machine, hlive, readRequest, StateT.run]
  · rw [M.firstHalting_cons_iff, M.replay_cons, step_idle hlive]
    simp only [show M.halted ⟨q, none⟩ = false from hlive, true_and, Bool.false_eq_true, ite_false]
    have hcall (final) (hf : answer final = some update) :=
      M.successful_call_iff N input (fun s => ⟨q, some s⟩) finish
        (fun hit => ⟨advance q (some hit), none⟩) ⟨advance q none, none⟩ final hreject
        (fun he => by cases he ▸ hf) (fun _ => hlive) (step_active hlive)
        (fun s bit hs => by
          rw [step_return hlive hs]
          cases bit <;> cases finish s <;> rfl)
        (start q.context (request q)) bits
    exact ⟨fun ⟨hf, ha⟩ => let ⟨hit, rest, hr, hf', heq⟩ := (hcall _ ha).mp ⟨hf, rfl⟩
        ⟨hit, rest, hr, hf', heq ▸ ha⟩,
      fun ⟨hit, rest, hr, hf, ha⟩ => let ⟨hf', heq⟩ := (hcall _ ha).mpr ⟨hit, rest, hr, hf, rfl⟩
        ⟨hf', heq.symm ▸ ha⟩⟩
  · rw [M.firstHalting_cons_iff, M.replay_cons, step_idle hlive, ite_eq_left rfl,
      M.replay_of_halted input hreject]
    simp [answer, result, advance, readRequest, StateT.run]

/-- Interpret the finite round scan with the original input and a stream of selectors.
A result carries the unused suffix, so equality of return values cannot identify occurrences. -/
def replayScan {τ : Type} (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (input bits : List Bool) : Option (RoundUpdate × List Bool) :=
  (scanNextRound
    (fun u v : Fin ctx.size => readRequest N start finish input ctx (.edge u v))
    (fun _ _ v => readRequest N start finish input ctx (.member v))
    ctx.radius ctx.expected).run bits

-- Forget the selector suffix while keeping failure possible.
private def ReturnsOnSuccess {σ α : Type} (run : StateT σ Option α) (value : α) : Prop :=
  ∀ before actual after, run.run before = some (actual, after) → actual = value

private theorem returns_pure {σ α : Type} (value : α) :
    ReturnsOnSuccess (pure value : StateT σ Option α) value :=
  fun _ _ _ h => congrArg Prod.fst (Option.some.inj h).symm

private theorem returns_bind {σ α β : Type} {run : StateT σ Option α}
    {next : α → StateT σ Option β} {a : α} {b : β}
    (hrun : ReturnsOnSuccess run a) (hnext : ReturnsOnSuccess (next a) b) :
    ReturnsOnSuccess (run >>= next) b := by
  intro before actual after h
  obtain ⟨⟨value, middle⟩, hv, hn⟩ := Option.bind_eq_some_iff.mp h
  exact hnext middle actual after (hrun before value middle hv ▸ hn)

private theorem returns_foldlM {σ α : Type} {n : ℕ}
    (step : α → Fin n → StateT σ Option α) (spec : α → Fin n → α) (initial : α)
    (hstep : ∀ a i, ReturnsOnSuccess (step a i) (spec a i)) :
    ReturnsOnSuccess (Fin.foldlM n step initial) (Fin.foldlM (m := Id) n spec initial) := by
  induction n with
  | zero =>
    rw [Fin.foldlM_zero, Fin.foldlM_zero]
    exact returns_pure initial
  | succ n ih =>
    simpa only [Fin.foldlM_succ_last] using
      returns_bind (ih _ _ fun a i => hstep a i.castSucc) (hstep _ _)

private theorem replayScan_returns {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (edge : Fin ctx.size → Fin ctx.size → Bool) (member : Fin ctx.size → Bool)
    (hedge : ∀ u v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.edge u v)) bits = some (hit, rest) → hit = edge u v)
    (hmember : ∀ v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.member v)) bits = some (hit, rest) → hit = member v) :
    ReturnsOnSuccess (fun bits => replayScan ctx N start finish input bits)
      (scanNextRound (m := Id) edge (fun _ _ => member) ctx.radius ctx.expected) := by
  have hread (req : Request) (v : Bool) (hg : ∀ b h r, N.readReply finish input (start ctx req) b =
      some (h, r) → h = v) : ReturnsOnSuccess (readRequest N start finish input ctx req) v :=
    fun | false :: _, _, _, h => hg _ _ _ h
  unfold replayScan scanNextRound
  refine returns_foldlM _ _ _ fun a v => ?_
  simp only [scanVertex, countPredecessors, predecessorStep]
  refine returns_bind (hread (.member v) _ (hmember v)) ?_
  cases member v
  · refine returns_bind (returns_foldlM _ _ _ fun _ u =>
      returns_bind (hread (.edge u v) _ (hedge u v)) ?_) (returns_pure _)
    cases edge u v
    · exact returns_pure _
    · exact returns_bind (hread (.member u) _ (hmember u))
        (by cases member u <;> exact returns_pure _)
  · exact returns_pure _

/-- At exact current totals and a unique passing transcript, every successful round replay
returns the exact next tally and reports whether the next passing transcript is unique.
Each successful supplied callback parse must return the corresponding mathematical bit. -/
theorem replayScan_correct {τ : Type} (ctx : Context) (source : Fin ctx.size)
    (r : Fin ctx.size → Fin ctx.size → Prop)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (hexact : ctx.expected = expected r source ctx.radius)
    (hpass : ∃! w, Passes r source ctx.radius w)
    (hedge : ∀ u v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.edge u v)) bits = some (hit, rest) →
        (hit = true ↔ r u v))
    (hmember : ∀ v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.member v)) bits = some (hit, rest) →
        (hit = true ↔ v ∈ round r source ctx.radius))
    {bits rest : List Bool} {update : RoundUpdate}
    (h : replayScan ctx N start finish input bits = some (update, rest)) :
    update.tally = expected r source (ctx.radius + 1) ∧
      (update.bad = false ↔ ∃! w, Passes r source (ctx.radius + 1) w) := by
  classical
  let E (u v : Fin ctx.size) := decide (r u v)
  let M (v : Fin ctx.size) := decide (v ∈ round r source ctx.radius)
  obtain ⟨ideal, hideal, htally, hbad⟩ := scanNextRound_correct (m := Id) (edge := E)
    (member := fun _ _ => M) (fun _ _ => rfl) (fun _ => rfl) hpass
  rw [replayScan_returns ctx N start finish input E M (fun u v _ _ _ h => by grind)
    (fun v _ _ _ h => by grind) bits update rest h, hexact, hideal]
  exact ⟨htally, hbad⟩

private theorem firstHalting_iff_remaining {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (update : RoundUpdate) (q : State) (bits : List Bool)
    (hc : q.context = ctx) (hp : PredecessorBounded q) :
    let M := machine ctx N start finish
    (M.FirstHalting input bits ⟨q, none⟩ ∧ answer (M.replay input bits ⟨q, none⟩) = some update) ↔
    (remaining
      (fun u v : Fin ctx.size => readRequest N start finish input ctx (.edge u v))
      (fun v => readRequest N start finish input ctx (.member v))
      (fun _ => none) (fun _ => none) q).run bits = some (update, []) := by
  dsimp only
  let M := machine ctx N start finish
  induction bits using (measure (List.length : List Bool → ℕ)).wf.induction generalizing q with
  | h bits ih =>
    cases hlive : halted q with
    | false =>
      rw [successful_request_iff hlive,
        remaining_bind (readRequest N start finish input ctx) _ _ q (congrArg Context.size hc)
          hlive hp]
      simp only [StateT.run, bind, StateT.bind, Option.bind_eq_some_iff, Prod.exists, hc]
      exact exists₂_congr fun hit rest => and_congr_right fun hr =>
        ih rest (readRequest_length_lt hr) (advance q (some hit)) ((advance_context _ _).trans hc)
          (advance_predecessorBounded hlive hp _)
    | true =>
      rw [M.firstHalting_iff_nil_of_halted input bits ⟨q, none⟩ hlive,
        M.replay_of_halted input (s := ⟨q, none⟩) hlive]
      cases hr : q.rejected
      · have hge : ctx.size ≤ q.cursor := by simpa [halted, hr, hc] using hlive
        simp [answer, result, hr, remaining_of_done _ _ _ _ _ hr hge,
          StateT.run, pure, StateT.pure, and_comm]
      · simp [answer, result, hr, remaining, StateT.run]

/-- A successful first halt is precisely an occurrence of `scanNextRound` that consumes
the entire selector list. The equality identifies its full tally and tie flag. -/
theorem firstHalting_iff_replayScan {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input bits : List Bool) (update : RoundUpdate) :
    (machine ctx N start finish).FirstHalting input bits (entry ctx) ∧
        answer ((machine ctx N start finish).run input bits) = some update ↔
      replayScan ctx N start finish input bits = some (update, []) := by
  have h := firstHalting_iff_remaining ctx N start finish input update (initial ctx) bits rfl
    (by simp [PredecessorBounded, initial])
  rwa [remaining_initial ctx _ (fun _ _ v => readRequest N start finish input ctx (.member v))] at h

open NondeterministicQueryMachine in
/-- At a sufficient native clock, count exactly the selector lists on which the typed scan
returns a round update and consumes the whole list. Tied updates contribute and rejected
callbacks do not. -/
theorem branchCount_eq_encard_replayScan {α τ : Type}
    {enc : α ↪ List Bool} {S : α → ℕ} {ctx : Context}
    {N : NondeterministicQueryMachine τ} {start : Context → Request → τ}
    {finish : τ → Option Bool} {contextOf : α → Context}
    (R : Routines (machine ctx N start finish) (fun a => entry (contextOf a)) enc S)
    (a : α) {fuel : ℕ} (hclock : R.machine.RunsInTime (enc a) fuel) :
    ((Native.countingMachine R.I R.P R.F R.C).branchCount
      (fun out => decide (out = [true])) fuel (R.machine.initCfg (enc a)) : ℕ∞) =
      {bits : List Bool | ∃ update,
        replayScan (contextOf a) N start finish (enc a) bits = some (update, [])}.encard := by
  rw [R.branchCount_eq_encard_firstHalting a hclock]
  congr 1
  ext bits
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq, List.cons.injEq, and_true, machine]
  have he (s : MachineState τ) : (!s.controller.rejected) = true ↔ ∃ u, answer s = some u := by
    cases h : s.controller.rejected <;> simp [answer, result, h]
  rw [he, ← exists_and_left]
  exact exists_congr (firstHalting_iff_replayScan (contextOf a) N start finish (enc a) bits)

private theorem request_inRange {q : State} (hlive : halted q = false)
    (hp : PredecessorBounded q) : (request q).InRange q.context.size := by
  have hi := (live_spec hlive).2
  cases hq : q.predecessor with
  | none => simpa only [request, hq, Request.InRange] using hi
  | some p =>
    obtain ⟨hctx, _, hplive⟩ := hp p (by simp [hq])
    have hj : p.cursor < q.context.size := by
      simpa [Predecessor.halted, hctx, predecessorContext] using (Bool.or_eq_false_iff.mp hplive).2
    cases hph : p.memberPhase <;> simp [request, hq, hph, Request.InRange, hj, hi]

private def ScalarBounds (ctx : Context) (q : State) : Prop :=
  q.context = ctx ∧ q.cursor ≤ ctx.size ∧
    q.update.tally.count ≤ ctx.expected.count + q.cursor ∧
    q.update.tally.lengthSum ≤ ctx.expected.lengthSum + q.cursor * (ctx.radius + 1) ∧
    PredecessorBounded q

private theorem run_prefixInvariant {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let st := (machine ctx N start finish).run input choices
    ScalarBounds ctx st.controller ∧
      ∀ t ∈ st.callee, ∃ req bits, req.InRange ctx.size ∧
        N.replay input bits (start ctx req) = t := by
  let M := machine ctx N start finish
  have hadv {q : State} (hlive : halted q = false) (hq : ScalarBounds ctx q)
      (reply : Option Bool) : ScalarBounds ctx (advance q reply) :=
    let ⟨rfl, _, ht, hl, hp⟩ := hq
    let ⟨ht', hl'⟩ := advance_tally_bounds reply ht hl
    ⟨advance_context _ _, advance_cursor_le hlive reply, ht', hl',
      advance_predecessorBounded hlive hp reply⟩
  induction choices using List.reverseRecOn with
  | nil => simp [machine, entry, ScalarBounds, PredecessorBounded, initial]
  | append_singleton cs choice ih =>
    dsimp only at ih ⊢
    rw [M.run_append, M.replay_cons, M.replay_nil]
    generalize M.run input cs = st at ih ⊢
    rcases st with ⟨q, c⟩
    cases hlive : halted q with
    | true => exact (M.step_of_halted input (s := ⟨q, c⟩) hlive choice).symm ▸ ih
    | false =>
      rcases c with _ | s
      · rw [step_idle hlive]
        cases choice
        · exact ⟨ih.1, fun t ht => ⟨request q, [], ih.1.1 ▸ request_inRange hlive ih.1.2.2.2.2,
            (Option.some.inj ht).symm ▸ ih.1.1 ▸ rfl⟩⟩
        · exact ⟨hadv hlive ih.1 none, by simp⟩
      · cases hs : N.halted s
        · rw [step_active hlive _ _ hs]
          exact ⟨ih.1, fun _ ht => let ⟨req, bits, hr, h⟩ := ih.2 s rfl
            ⟨req, bits ++ [choice], hr, Option.some.inj ht ▸ h ▸ N.replay_append ..⟩⟩
        · rw [step_return hlive hs]
          exact ⟨hadv hlive ih.1 _, by simp⟩

/-- Every selector prefix retains the original context and bounds the cursor and tally.
These bounds also apply when a selector or callback rejects. -/
theorem run_scalar_bounds {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let q := ((machine ctx N start finish).run input choices).controller
    q.context = ctx ∧ q.cursor ≤ ctx.size ∧
      q.update.tally.count ≤ ctx.expected.count + q.cursor ∧
      q.update.tally.lengthSum ≤ ctx.expected.lengthSum + q.cursor * (ctx.radius + 1) :=
  let ⟨⟨hc, hcursor, hcount, hsum, _⟩, _⟩ := run_prefixInvariant ctx N start finish input choices
  ⟨hc, hcursor, hcount, hsum⟩

/-- On every branch any retained predecessor state has bounded cursor and count and belongs
to the current outer vertex. -/
theorem run_predecessor_bounds {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let q := ((machine ctx N start finish).run input choices).controller
    ∀ p : Predecessor.State, p ∈ q.predecessor →
      p.context = ⟨ctx.size, ctx.source, q.cursor, ctx.radius, ctx.expected⟩ ∧
      Predecessor.Bounded p ∧ Predecessor.halted p = false := by
  obtain ⟨⟨hc, _, _, _, hp⟩, _⟩ := run_prefixInvariant ctx N start finish input choices
  exact fun p hmem => by simpa only [predecessorContext, hc] using hp p hmem

/-- Space for the encoded round caller, including its context, tally and suspended predecessor. -/
@[expose] def callerStateBound (ctx : Context) : ℕ :=
  let B := Nat.log2 ctx.size + 1
  let V := max (ctx.expected.count + ctx.size)
    (ctx.expected.lengthSum + ctx.size * (ctx.radius + 1))
  6 * (encContext ctx).length + 18 * B + 12 * (Nat.log2 (V * V) + 1) + 33

/-- The framed caller and a fully encoded callee of length at most `D`. -/
@[expose] def roundStateBound (ctx : Context) (D : ℕ) : ℕ :=
  2 * callerStateBound ctx + D + 2

/-- The caller workspace charges its context, the finite indices, and the binary tally
envelope. The bound includes an active predecessor loop and also holds after rejection. -/
theorem length_encState_run_le {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let q := ((machine ctx N start finish).run input choices).controller
    (encState q).length ≤ callerStateBound ctx := by
  dsimp only [callerStateBound]
  obtain ⟨⟨hc, hcursor, hcount, hsum, hp⟩, _⟩ :=
    run_prefixInvariant ctx N start finish input choices
  set q := ((machine ctx N start finish).run input choices).controller
  set B := Nat.log2 ctx.size + 1
  set V := max (ctx.expected.count + ctx.size)
    (ctx.expected.lengthSum + ctx.size * (ctx.radius + 1))
  have hi : (encNat q.cursor).length ≤ B := length_encNat_le_log2 hcursor
  have hupdate : (encRoundUpdate q.update).length ≤ 6 * (Nat.log2 (V * V) + 1) + 4 :=
    length_encRoundUpdate_le
      (hcount.trans ((Nat.add_le_add_left hcursor _).trans (le_max_left _ _)))
      (hsum.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hcursor) _).trans
        ((le_max_right _ _).trans (Nat.le_mul_self V))))
  have hpred : ((encSilentOption Predecessor.encState) q.predecessor).length ≤
      2 * (encContext ctx).length + 8 * B + 10 := by
    rcases hq : q.predecessor with _ | p
    · simp [encSilentOption_none]
    · obtain ⟨hctx, hb, _⟩ := hp p (Option.mem_def.mpr hq)
      have : (Predecessor.encContext p.context).length ≤ (encContext ctx).length + 2 * B + 1 := by
        enc_len [hctx, predecessorContext, hc, Predecessor.encContext_apply,
          Predecessor.encContextFields, encContext_apply, encContextFields]
      have h := Predecessor.length_encState_le hb
      rw [show p.context.size = ctx.size by simp [hctx, predecessorContext, hc]] at h
      enc_len
  enc_len [encState_apply, encStateFields, hc]

/-- A round has at most one successful first-halting selector list when every in-range request
has at most one first-halting callback trace with a reply. A tied update still counts as success. -/
theorem subsingleton_successful_firstHalting {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (hrequest : ∀ req, req.InRange ctx.size →
      {bits : List Bool | N.FirstHalting input bits (start ctx req) ∧
        (finish (N.replay input bits (start ctx req))).isSome}.Subsingleton) :
    let M := machine ctx N start finish
    {bits : List Bool | M.FirstHalting input bits M.init ∧
      (answer (M.run input bits)).isSome}.Subsingleton := by
  intro M left ⟨hl1, hl2⟩ right ⟨hr1, hr2⟩
  obtain ⟨ul, hul⟩ := Option.isSome_iff_exists.mp hl2
  obtain ⟨ur, hur⟩ := Option.isSome_iff_exists.mp hr2
  have aux (left right : List Bool) (q : State) (hctx : q.context = ctx)
      (hp : PredecessorBounded q)
      (hl : M.FirstHalting input left ⟨q, none⟩ ∧ answer (M.replay input left ⟨q, none⟩) = some ul)
      (hr : M.FirstHalting input right ⟨q, none⟩ ∧
        answer (M.replay input right ⟨q, none⟩) = some ur) :
      left = right := by
    induction left using (measure List.length).wf.induction generalizing q right with
    | h left ih =>
      cases hh : halted q with
      | true =>
        exact ((M.firstHalting_iff_nil_of_halted input _ ⟨q, none⟩ hh).mp hl.1).trans
          ((M.firstHalting_iff_nil_of_halted input _ ⟨q, none⟩ hh).mp hr.1).symm
      | false =>
        obtain ⟨hit, suf, hlr, hl'⟩ := (successful_request_iff hh).mp hl
        obtain ⟨hit', suf', hrr, hr'⟩ := (successful_request_iff hh).mp hr
        obtain ⟨l, rfl, hlrep⟩ := readRequest_of_success hlr
        obtain ⟨r, rfl, hrrep⟩ := readRequest_of_success hrr
        obtain ⟨cb, rfl, rfl, _, _, rfl⟩ := N.readReply_commonPrefix finish input _
          (hrequest _ (hctx ▸ request_inRange hh hp)) (hctx ▸ hlrep) (hctx ▸ hrrep)
        rw [ih suf (readRequest_length_lt hlr) suf' _ ((advance_context _ _).trans hctx)
          (advance_predecessorBounded hh hp _) hl' hr']
  exact aux left right (initial ctx) rfl
    (by simp [PredecessorBounded, initial]) ⟨hl1, hul⟩ ⟨hr1, hur⟩

/-- Every suspended callee came from an in-range request on the original round context and input. -/
theorem run_callee_replay {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    ∀ t ∈ ((machine ctx N start finish).run input choices).callee,
      ∃ req bits, req.InRange ctx.size ∧ N.replay input bits (start ctx req) = t :=
  (run_prefixInvariant ctx N start finish input choices).2

/-- The complete machine state charges the scalar round envelope and an all-prefix bound for
the supplied same-input callbacks. The bound covers rejected selectors and replies. -/
theorem length_encMachineState_run_le {τ : Type} (encT : τ ↪ List Bool) (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) (D : ℕ)
    (hcallee : ∀ req, req.InRange ctx.size → ∀ bits,
      (encT (N.replay input bits (start ctx req))).length ≤ D) :
    (encMachineState τ encT ((machine ctx N start finish).run input choices)).length ≤
      roundStateBound ctx D :=
  length_encMachineState_le encT _ _ D (length_encState_run_le ctx N start finish input choices)
    fun t ht => let ⟨req, bits, hv, h⟩ := run_callee_replay ctx N start finish input choices t ht
      h ▸ hcallee req hv bits

private def remainingReplies (q : State) : ℕ :=
  if halted q then 0 else
    let block := 2 * q.context.size + 1
    (q.context.size - q.cursor) * block +
      q.predecessor.elim block Predecessor.remainingCalls

private theorem remainingReplies_pos {q : State} (hlive : halted q = false) :
    0 < remainingReplies q := by
  simp only [remainingReplies, hlive, Bool.false_eq_true, ite_false]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.sub_pos_of_lt (live_spec hlive).2) (Nat.succ_pos _))
    (Nat.le_add_right _ _)

private theorem remainingReplies_advance_lt {q : State} (hp : PredecessorBounded q)
    (hlive : halted q = false) (reply : Option Bool) :
    remainingReplies (advance q reply) < remainingReplies q := by
  by_cases hhalt : halted (advance q reply) = true
  · simpa only [remainingReplies, hhalt, ite_true] using remainingReplies_pos hlive
  have hn := Bool.eq_false_iff.mpr hhalt
  have hi := (live_spec hlive).2
  have hshift : (q.context.size - (q.cursor + 1)) * (2 * q.context.size + 1) +
      (2 * q.context.size + 1) = (q.context.size - q.cursor) * (2 * q.context.size + 1) := by
    rw [← Nat.add_one_mul, show q.context.size - (q.cursor + 1) + 1 =
      q.context.size - q.cursor by omega]
  simp only [remainingReplies, hlive, hn, Bool.false_eq_true, ite_false, advance_context]
  rcases reply with _ | hit
  · simp [halted, advance] at hn
  rcases hq : q.predecessor with _ | p
  · cases hit <;> simp [advance, hq, Predecessor.remainingCalls_initial, hshift]
  obtain ⟨_, _, hl⟩ := hp p (by simp [hq])
  by_cases hf : Predecessor.halted (Predecessor.advance p (some hit)) = true
  · simp [advance, hq, hf, hshift, Predecessor.remainingCalls_pos hl]
  · simpa [advance, hq, hf] using
      Predecessor.advance_progress hl (some hit) (Bool.eq_false_iff.mpr hf)

private theorem advance_some_not_rejected (q : State) (hit : Bool)
    (h : q.rejected = false) : (advance q (some hit)).rejected = false := by
  refine advance_cases (P := fun s => s.rejected = false)
    (fun hn => by cases hn) (fun _ => h) (fun _ => h) (fun _ _ _ _ => h) (fun _ _ _ _ => h)

/-- If every in-range callback has a successful first-halt trace, the round has one too.
A tied round update is a successful reply. -/
theorem exists_successful_firstHalting {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (hrequest : ∀ req, req.InRange ctx.size → ∃ callBits hit,
      N.FirstHalting input callBits (start ctx req) ∧
        finish (N.replay input callBits (start ctx req)) = some hit) :
    let M := machine ctx N start finish
    ∃ bits update, M.FirstHalting input bits M.init ∧
      answer (M.run input bits) = some update := by
  let M := machine ctx N start finish
  have aux (q : State) (hctx : q.context = ctx) (hp : PredecessorBounded q)
      (hvalid : q.rejected = false) :
      ∃ bits update, M.FirstHalting input bits ⟨q, none⟩ ∧
        answer (M.replay input bits ⟨q, none⟩) = some update := by
    induction q using (measure remainingReplies).wf.induction with
    | h q ih =>
      cases hlive : halted q with
      | true =>
        exact ⟨[], q.update, (M.firstHalting_iff_nil_of_halted input [] ⟨q, none⟩ hlive).mpr rfl,
          by simp [answer, result, hvalid]⟩
      | false =>
        obtain ⟨cb, hit, hfirst, hreply⟩ := hrequest _ (hctx ▸ request_inRange hlive hp)
        obtain ⟨rest, update, hrest, hanswer⟩ := ih (advance q (some hit))
          (remainingReplies_advance_lt hp hlive _) ((advance_context _ _).trans hctx)
          (advance_predecessorBounded hlive hp _) (advance_some_not_rejected q hit hvalid)
        refine ⟨false :: (cb ++ false :: rest), update,
          (successful_request_iff hlive).mpr ⟨hit, rest, ?_, hrest, hanswer⟩⟩
        exact hctx ▸ (N.readReply_iff finish input _ _ _ _).mpr ⟨cb, rfl, hfirst, hreply⟩
  exact aux (initial ctx) rfl (by simp [PredecessorBounded, initial]) rfl

/-- A common clock for the round, charging the maximum number of requests and their routing. -/
@[expose] def roundClock (size clock : ℕ) : ℕ :=
  (size + 1) * (2 * size + 1) * (clock + 2) + (clock + 1)

/-- The common round clock charges every callback selector and both deterministic routing
steps. The bound holds for rejecting replies and noncanonical selectors as well. -/
theorem haltsWithin {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool) (clock : ℕ)
    (hclock : ∀ req, req.InRange ctx.size → N.HaltsFrom input (start ctx req) clock) :
    (machine ctx N start finish).HaltsWithin input (roundClock ctx.size clock) := by
  let M := machine ctx N start finish
  have fromIdle (n : ℕ) (q : State) (hctx : q.context = ctx) (hp : PredecessorBounded q)
      (hn : remainingReplies q ≤ n) : M.HaltsFrom input ⟨q, none⟩ (n * (clock + 2)) := by
    induction n generalizing q with
    | zero =>
      exact M.haltsFrom_of_halted input
        (Bool.eq_true_of_not_eq_false fun hh => (remainingReplies_pos hh).not_ge hn) _
    | succ n ih =>
      cases hlive : halted q
      · have hreturn (r : Option Bool) :=
          ih (advance q r) ((advance_context _ _).trans hctx)
            (advance_predecessorBounded hlive hp r)
            (Nat.le_of_lt_succ ((remainingReplies_advance_lt hp hlive r).trans_le hn))
        rw [Nat.succ_mul]
        refine M.haltsFrom_succ input (t := n * (clock + 2) + (clock + 1)) fun choice => ?_
        rw [step_idle hlive]
        cases choice
        · rw [ite_eq_right Bool.false_ne_true, hctx]
          exact (haltsFrom_call M N input (fun s => ⟨q, some s⟩) (step_active hlive) _
            (hclock _ (hctx ▸ request_inRange hlive hp)) fun _ bit hfirst =>
              (step_return hlive hfirst.1 bit).symm ▸ hreturn _).mono (by omega)
        · exact (hreturn none).mono (Nat.le_add_right _ _)
      · exact M.haltsFrom_of_halted input (s := ⟨q, none⟩) hlive _
  refine HaltsFrom.mono
    (fromIdle _ (initial ctx) rfl (by simp [PredecessorBounded, initial]) le_rfl)
    (le_add_right (Nat.mul_le_mul_right _ ?_))
  by_cases h : ctx.size = 0 <;> simp [initial, halted, h, remainingReplies, Nat.succ_mul]

end Turing.DoubleCounting.SourceRound
