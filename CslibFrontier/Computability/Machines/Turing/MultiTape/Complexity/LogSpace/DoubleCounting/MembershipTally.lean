/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Reachability.DoubleCounting.Scan.BoundedWalk
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.DoubleCounting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Routines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Membership tally with same-input walk calls

The membership scan visits candidate vertices in increasing rank order. It chooses whether
to check a walk for each candidate. One suspended call retains the cursor and the tally while
the walk reads the original input. A return records the difference between the initial and
remaining walk budgets. When all candidates have been processed, the tally comparison reports
the membership bit, with a passing negative result distinct from rejection.

## Main definitions

* `Turing.DoubleCounting.MembershipTally.machine`: one membership scan using a supplied walk.
* `Turing.DoubleCounting.MembershipTally.withBoundedWalk`: the scan with the canonical bounded
  walk reading the original input.

## Main results

* `Turing.DoubleCounting.MembershipTally.withBoundedWalk_native_firstHalting_iff`: exactly one
  accepting native occurrence list for the selectors of each passing typed scan.

The native scanner fixes the graph dimension and adjacency clock. Its query parameters are
input-dependent. The branch correspondence is for one membership query.
-/

public section

namespace Turing.DoubleCounting.MembershipTally

open Cslib.DoubleCounting MultiTapeTM ComputableInSpaceWithOutput
open NondeterministicQueryMachine (encReadChoice HaltsFrom.mono haltsFrom_call)

/-- Runtime parameters for a membership query. -/
structure Context where
  /-- Number of vertices. -/
  size : ℕ
  /-- Rank of the start vertex. -/
  source : ℕ
  /-- Rank whose membership is queried. -/
  target : ℕ
  /-- Maximum length of each candidate walk. -/
  radius : ℕ
  /-- Required number and total length of the selected walks. -/
  expected : Tally

/-- Binary graph dimensions, endpoint ranks, and required tally. -/
enc_structure encContext : Context where
  size : encNat, source : encNat, target : encNat, radius : encNat, expected : encTally

/-- Binary tally followed by the membership bit. -/
enc_structure encResult : Scan.Result where tally : encTally, hit : encBool

/-- Registers retained between and during candidate walks. -/
structure Registers where
  /-- Parameters retained across all calls. -/
  context : Context
  /-- Rank of the next candidate or the candidate currently being checked. -/
  cursor : ℕ
  /-- Tally for the already processed candidates. -/
  observed : Scan.Result

/-- Encode the context, cursor, and observed tally. -/
enc_structure encRegisters : Registers where
  context : encContext, cursor : encNat, observed : encResult

/-- Boundary, in-progress walk, or terminal membership verdict. -/
abbrev State (τ : Type) := Registers ⊕ ((Registers × τ) ⊕ Option Bool)

/-- Encode the phase and retain the complete suspended registers and callee state. -/
def encState {τ : Type} (encT : τ ↪ List Bool) : State τ ↪ List Bool :=
  encSum encRegisters (encSum (encProd encRegisters encT) (encSilentOption encBool))

/-- Enter a query at the first candidate with an empty tally. -/
@[expose] def initial {τ : Type} (ctx : Context) : State τ :=
  .inl ⟨ctx, 0, Scan.Result.zero⟩

/-- Advance after skipping the current candidate. -/
@[expose] def Registers.skip (r : Registers) : Registers :=
  { r with cursor := r.cursor + 1 }

/-- Advance after checking the current candidate's walk. -/
@[expose] def Registers.record (r : Registers) (remaining : ℕ) : Registers :=
  { r.skip with
    observed := r.observed.recordWalk r.context.radius remaining (r.cursor == r.context.target) }

/-- The tally never counts more candidates or walk length than the processed prefix allows. -/
def Registers.Bounded (r : Registers) : Prop :=
  r.cursor ≤ r.context.size ∧
    r.observed.tally.count ≤ r.cursor ∧
    r.observed.tally.lengthSum ≤ r.cursor * r.context.radius

private theorem initial_bounded (ctx : Context) :
    (⟨ctx, 0, Scan.Result.zero⟩ : Registers).Bounded := by
  simp [Registers.Bounded, Scan.Result.zero]

private theorem Registers.Bounded.skip {r : Registers} (h : r.Bounded)
    (hlive : r.cursor < r.context.size) : r.skip.Bounded :=
  ⟨Nat.succ_le_of_lt hlive, h.2.1.trans (Nat.le_succ _),
    h.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

private theorem Registers.Bounded.record {r : Registers} (h : r.Bounded)
    (hlive : r.cursor < r.context.size) (remaining : ℕ) : (r.record remaining).Bounded :=
  ⟨Nat.succ_le_of_lt hlive, Nat.succ_le_succ h.2.1,
    (Nat.add_le_add h.2.2 (Nat.sub_le _ _)).trans_eq (Nat.succ_mul _ _).symm⟩

/-- Read the membership bit from a successful tally. A rejected tally or a live state
has no result. -/
@[expose] def reply {τ : Type} : State τ → Option Bool
  | .inr (.inr result) => result
  | _ => none

/-- A successful reply identifies the terminal state and preserves its membership bit. -/
theorem reply_eq_some_iff {τ : Type} (s : State τ) (hit : Bool) :
    reply s = some hit ↔ s = .inr (.inr (some hit)) := by
  rcases s with r | (pending | result) <;> simp [reply]

/-- Select candidates and call the supplied walk on the original input. At return and at the
terminal check only the false choice can succeed. A successful negative reply accepts as a
callback occurrence and carries the terminal value `some false`. -/
@[expose] def machine {τ : Type} (ctx : Context) (walk : NondeterministicQueryMachine τ)
    (enter : Registers → τ) (result : τ → Option ℕ) : NondeterministicQueryMachine (State τ) where
  init := initial ctx
  query
    | .inr (.inl (_, s)) => walk.query s
    | _ => 0
  next
    | (.inl r, _, choice) =>
      if r.cursor < r.context.size then
        if choice then .inr (.inl (r, enter r)) else .inl r.skip
      else
        .inr (.inr (if choice then none else r.observed.finish r.context.expected))
    | (.inr (.inl (r, s)), read, choice) =>
      if walk.halted s then
        if choice then .inr (.inr none)
        else match result s with
          | none => .inr (.inr none)
          | some remaining => .inl (r.record remaining)
      else
        .inr (.inl (r, walk.next (s, read, choice)))
    | (.inr (.inr hit), _, _) => .inr (.inr hit)
  halted
    | .inr (.inr _) => true
    | _ => false
  accept s := (reply s).isSome

/-- Initialize the empty tally in workspace linear in the encoded query parameters. -/
theorem initial_inSpace {τ : Type} (encT : τ ↪ List Bool) :
    ComputableInSpaceWithOutput (initial (τ := τ)) encContext (encState encT)
      (fun ctx => (encContext ctx).length) := by
  space [initial, encState]

/-- The query is the active walk's read position, or zero between calls. -/
theorem query_inSpace {τ : Type} (encT : τ ↪ List Bool) (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (hq : ComputableInSpaceWithOutput walk.query encT encNat (fun t => (encT t).length)) :
    ComputableInSpaceWithOutput (machine ctx walk enter result).query (encState encT) encNat
      (fun s => (encState encT s).length) := by
  space [machine, encState]

/-- The halt test reads only the phase tag. -/
theorem halted_inSpace {τ : Type} (encT : τ ↪ List Bool) (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ) :
    ComputableInSpaceWithOutput (machine ctx walk enter result).halted (encState encT) encBool
      (fun s => (encState encT s).length) := by
  space [machine, encState]

/-- Decode the optional terminal membership bit in linear workspace. -/
theorem reply_inSpace {τ : Type} (encT : τ ↪ List Bool) :
    ComputableInSpaceWithOutput reply (encState encT) (encSilentOption encBool)
      (fun s => (encState encT s).length) := by
  space [reply, encState]

/-- Acceptance is the presence of a membership bit at the terminal boundary. -/
theorem accept_inSpace {τ : Type} (encT : τ ↪ List Bool) (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ) :
    ComputableInSpaceWithOutput (machine ctx walk enter result).accept (encState encT) encBool
      (fun s => (encState encT s).length) :=
  budget_optionIsSome (reply_inSpace encT)

/-- Step a tally whose walk-entry operation uses an extra parameter from the request. -/
theorem next_withParameter_inSpace {π τ : Type} (encParam : π ↪ List Bool)
    (encT : τ ↪ List Bool) (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : π → Registers → τ)
    (result : τ → Option ℕ)
    (he : ComputableInSpaceWithOutput (fun p : π × Registers => enter p.1 p.2)
      (encProd encParam encRegisters) encT (fun p => (encProd encParam encRegisters p).length))
    (hn : ComputableInSpaceWithOutput walk.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length))
    (hh : ComputableInSpaceWithOutput walk.halted encT encBool (fun t => (encT t).length))
    (hr :
      ComputableInSpaceWithOutput result encT (encSilentOption encNat) (fun t => (encT t).length)) :
    let encStep := encProd (encState encT) (encProd encParam encReadChoice)
    ComputableInSpaceWithOutput
      (fun p : State τ × π × Option Bool × Bool =>
        (machine ctx walk (enter p.2.1) result).next (p.1, p.2.2))
      encStep (encState encT) (fun p => (encStep p).length) := by
  have := matches_inSpace
  simp only [machine, Registers.skip, Registers.record, Scan.Result.recordWalk,
    Scan.Result.finish, beq_eq_decide]
  space [encState]

/-- Stepping a tally uses native linear workspace in its encoded state and supplied read and
choice, given linear-space walk entry, step, halt, and result operations. -/
theorem next_inSpace {τ : Type} (encT : τ ↪ List Bool) (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (he : ComputableInSpaceWithOutput enter encRegisters encT (fun r => (encRegisters r).length))
    (hn : ComputableInSpaceWithOutput walk.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length))
    (hh : ComputableInSpaceWithOutput walk.halted encT encBool (fun t => (encT t).length))
    (hr :
      ComputableInSpaceWithOutput result encT (encSilentOption encNat) (fun t => (encT t).length)) :
    ComputableInSpaceWithOutput (machine ctx walk enter result).next
      (encProd (encState encT) encReadChoice) (encState encT)
      (fun p => (encProd (encState encT) encReadChoice p).length) :=
  (budget_comp_linear
    (next_withParameter_inSpace encUnit encT ctx walk (fun _ => enter) result (by space) hn hh hr)
    (f := fun p : State τ × Option Bool × Bool => (p.1, (), p.2)) (by space)).of_enc_eq fun _ => rfl

private theorem step_inl {τ : Type} {ctx : Context}
    {walk : NondeterministicQueryMachine τ} {enter : Registers → τ} {result : τ → Option ℕ}
    {input : List Bool} (r : Registers) (choice : Bool) :
    (machine ctx walk enter result).step input (.inl r) choice =
      if r.cursor < r.context.size then
        if choice then .inr (.inl (r, enter r)) else .inl r.skip
      else .inr (.inr (if choice then none else r.observed.finish r.context.expected)) :=
  rfl

private theorem step_pending_live {τ : Type} {ctx : Context}
    {walk : NondeterministicQueryMachine τ} {enter : Registers → τ} {result : τ → Option ℕ}
    {input : List Bool} {r : Registers} (t : τ) (choice : Bool) (hlive : walk.halted t = false) :
    (machine ctx walk enter result).step input (.inr (.inl (r, t))) choice =
      .inr (.inl (r, walk.step input t choice)) := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, machine, hlive]

private theorem step_pending_halted {τ : Type} {ctx : Context}
    {walk : NondeterministicQueryMachine τ} {enter : Registers → τ} {result : τ → Option ℕ}
    {input : List Bool} {r : Registers} {t : τ} (choice : Bool) (hh : walk.halted t = true) :
    (machine ctx walk enter result).step input (.inr (.inl (r, t))) choice =
      if choice then .inr (.inr none) else
        (result t).elim (.inr (.inr none)) fun remaining => .inl (r.record remaining) := by
  cases choice <;> cases h : result t <;> simp [NondeterministicQueryMachine.step, machine, hh, h]

/-- A selected walk runs on the same input and records its returned remaining fuel. The
select marker and the unique continuing return marker surround the walk's exact choice list. -/
theorem replay_checked_walk {τ : Type} (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input : List Bool) (r : Registers) (hcursor : r.cursor < r.context.size)
    (bits : List Bool) (remaining : ℕ)
    (h : walk.FirstHalting input bits (enter r))
    (hresult : result (walk.replay input bits (enter r)) = some remaining) :
    (machine ctx walk enter result).replay input (true :: (bits ++ [false])) (.inl r) =
      .inl (r.record remaining) := by
  let M := machine ctx walk enter result
  rw [M.replay_cons, step_inl, ite_eq_left hcursor, ite_eq_left rfl, M.replay_append,
    M.replay_map_of_live input walk (fun s => .inr (.inl (r, s))) step_pending_live bits
      (enter r) h.2,
    M.replay_cons, step_pending_halted _ h.1, M.replay_nil]
  simp [hresult]

/-- A successful tally trace from a suspended walk contains that walk's first-halting
choices followed by the false return choice and the remaining tally trace. -/
theorem firstHalting_walk_return {τ : Type} (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input : List Bool) (r : Registers) (choices : List Bool) (t : τ) (hit : Bool)
    (h : (machine ctx walk enter result).FirstHalting input choices (.inr (.inl (r, t))))
    (hend : (machine ctx walk enter result).replay input choices (.inr (.inl (r, t))) =
      .inr (.inr (some hit))) :
    let M := machine ctx walk enter result
    ∃ bits rest remaining, choices = bits ++ false :: rest ∧
      walk.FirstHalting input bits t ∧
      result (walk.replay input bits t) = some remaining ∧
      M.FirstHalting input rest (.inl (r.record remaining)) ∧
      M.replay input rest (.inl (r.record remaining)) = .inr (.inr (some hit)) := by
  obtain ⟨remaining, rest, hread, hrest, hdone⟩ :=
    ((machine ctx walk enter result).successful_call_iff walk input (fun s => .inr (.inl (r, s)))
      result (fun rem => .inl (r.record rem)) (.inr (.inr none)) (.inr (.inr (some hit)))
      rfl (by simp) (fun _ => rfl) step_pending_live (fun _ bit hh => step_pending_halted bit hh)
      t choices).mp ⟨h, hend⟩
  obtain ⟨bits, hbits, hfirst, hresult⟩ :=
    (walk.readReply_iff result input choices t remaining rest).mp hread
  exact ⟨bits, rest, remaining, hbits, hfirst, hresult, hrest, hdone⟩

private def renderSelection {N : ℕ} (selectors : List (Fin N) → List Bool) :
    Option (List (Fin N)) → List Bool
  | none => [false]
  | some tail => true :: (selectors tail ++ [false])

private def renderFrom {N : ℕ} (selectors : List (Fin N) → List Bool)
    (branch : Scan.Branch N) (n : ℕ) : ℕ → List Bool
  | 0 => [false]
  | fuel + 1 =>
    if h : n < N then
      renderSelection selectors (branch ⟨n, h⟩) ++ renderFrom selectors branch (n + 1) fuel
    else [false]

private def renderPrefix {N : ℕ} (walkSelectors : List (Fin N) → List Bool)
    (branch : Scan.Branch N) : ℕ → List Bool
  | 0 => []
  | n + 1 => renderPrefix walkSelectors branch n ++
    if h : n < N then renderSelection walkSelectors (branch ⟨n, h⟩) else []

private theorem render_split {N : ℕ} (walkSelectors : List (Fin N) → List Bool)
    (branch : Scan.Branch N) (n : ℕ) (hn : n ≤ N) :
    renderFrom walkSelectors branch 0 N =
      renderPrefix walkSelectors branch n ++ renderFrom walkSelectors branch n (N - n) := by
  induction n with
  | zero => simp [renderPrefix]
  | succ n ih =>
    rw [ih (Nat.le_of_succ_le hn), show N - n = (N - (n + 1)) + 1 by omega]
    simp only [renderFrom, dite_eq_left (Nat.lt_of_succ_le hn), renderPrefix, List.append_assoc]

/-- Serialize the candidate selections, the selected walk traces and the terminal tally check. -/
def selectors {N : ℕ} (walkSelectors : List (Fin N) → List Bool)
    (branch : Scan.Branch N) : List Bool :=
  renderFrom walkSelectors branch 0 N

/-- A walk serialization with no ambiguous prefix yields distinct traces for distinct
candidate selections. -/
theorem selectors_injective {N : ℕ} (walkSelectors : List (Fin N) → List Bool)
    (hwalk : ∀ {a b}, walkSelectors a <+: walkSelectors b → a = b) :
    Function.Injective (selectors walkSelectors) := by
  intro a b heq
  have aux (fuel n : ℕ) (hsize : n + fuel = N)
      (hbits : renderFrom walkSelectors a n fuel = renderFrom walkSelectors b n fuel)
      (v : Fin N) (hv : n ≤ v.val) : a v = b v := by
    induction fuel generalizing n with
    | zero => omega
    | succ fuel ih =>
      have hn : n < N := by omega
      simp only [renderFrom, dite_eq_left hn] at hbits
      have hsel : a ⟨n, hn⟩ = b ⟨n, hn⟩ := by
        rcases ha : a ⟨n, hn⟩ with _ | left <;> rcases hb : b ⟨n, hn⟩ with _ | right <;>
          simp [ha, hb, renderSelection, List.append_assoc] at hbits
        · rfl
        · exact congrArg some <| (List.prefix_or_prefix_of_prefix
            (List.prefix_append (walkSelectors left) _) ⟨_, hbits.symm⟩).elim
            hwalk (fun hp => (hwalk hp).symm)
      rw [hsel] at hbits
      exact (eq_or_lt_of_le hv).elim (fun h => Fin.ext (b := ⟨n, hn⟩) h.symm ▸ hsel)
        (ih (n + 1) (by omega) (List.append_cancel_left hbits))
  exact funext fun v => aux N 0 (Nat.zero_add N) heq v (Nat.zero_le _)

/-- A successful typed scan prefix reaches the corresponding binary selection boundary,
provided the selected walks have exact same-input replays with the returned fuel. -/
private theorem replay_of_tallyPrefix {τ : Type} {N : ℕ}
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input : List Bool) (edge : Fin N → Fin N → Bool) (source target : Fin N)
    (radius : ℕ) (expected : Tally) (branch : Scan.Branch N)
    (walkSelectors : List (Fin N) → List Bool)
    (hwalk : ∀ (v : Fin N) (acc : Scan.Result) (tail : List (Fin N)) (remaining : ℕ),
      (Scan.walkM Scan.readNext (fun u v => pure (edge u v)) v radius source tail).1 =
        some remaining →
      let r : Registers := ⟨⟨N, source.val, target.val, radius, expected⟩, v.val, acc⟩
      walk.FirstHalting input (walkSelectors tail) (enter r) ∧
        result (walk.replay input (walkSelectors tail) (enter r)) = some remaining)
    {n : ℕ} (hn : n ≤ N) (acc : Scan.Result)
    (hacc : Scan.tallyPrefix edge source target radius branch hn = some acc) :
    let ctx : Context := ⟨N, source.val, target.val, radius, expected⟩
    (machine ctx walk enter result).run input (renderPrefix walkSelectors branch n) =
      .inl ⟨ctx, n, acc⟩ := by
  dsimp only
  induction n generalizing acc with
  | zero =>
    exact Option.some.inj (Scan.tallyPrefix_zero edge source target radius branch ▸ hacc) ▸ rfl
  | succ n ih =>
    rw [Scan.tallyPrefix_succ edge source target radius branch hn] at hacc
    obtain ⟨prior, hp, hlast⟩ := Option.bind_eq_some_iff.mp hacc
    rw [renderPrefix, dite_eq_left (Nat.lt_of_succ_le hn), NondeterministicQueryMachine.run_append,
      ih (Nat.le_of_succ_le hn) prior hp]
    cases hbranch : branch ⟨n, hn⟩ <;> simp only [hbranch] at hlast
    · cases hlast
      simp [renderSelection, NondeterministicQueryMachine.replay_cons,
        NondeterministicQueryMachine.replay_nil, step_inl, Nat.lt_of_succ_le hn, Registers.skip]
    · obtain ⟨left, hleft, rfl⟩ := Option.map_eq_some_iff.mp hlast
      obtain ⟨hbits, hresult⟩ := hwalk ⟨n, hn⟩ prior _ left hleft
      exact replay_checked_walk _ walk enter result input
        ⟨⟨N, source.val, target.val, radius, expected⟩, n, prior⟩ hn _ left hbits hresult

/-- A complete tally with matching totals first halts after the final false choice.
A passing negative tally returns `some false` and is an accepting occurrence. -/
theorem firstHalting_finish {τ : Type} (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input bits : List Bool) (observed : Scan.Result) (hit : Bool)
    (hboundary : (machine ctx walk enter result).run input bits =
      .inl ⟨ctx, ctx.size, observed⟩)
    (hfinish : observed.finish ctx.expected = some hit) :
    let M := machine ctx walk enter result
    M.FirstHalting input (bits ++ [false]) M.init ∧
      M.run input (bits ++ [false]) = .inr (.inr (some hit)) := by
  let M := machine ctx walk enter result
  have hlast : M.run input (bits ++ [false]) = .inr (.inr (some hit)) := by
    rw [M.run_append, hboundary, M.replay_cons, M.replay_nil, step_inl]
    simp [hfinish]
  exact ⟨M.firstHalting_append_singleton input bits false (s := M.init)
    (show M.halted (M.run input bits) = false from hboundary ▸ rfl)
    (show M.halted (M.run input (bits ++ [false])) = true from hlast ▸ rfl), hlast⟩

/-- Replay a successful typed scan as a first-halting membership tally, using the supplied
same-input replay of each successful typed walk. -/
theorem firstHalting_of_scan {τ : Type} {N : ℕ}
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input : List Bool) (edge : Fin N → Fin N → Bool) (source target : Fin N)
    (radius : ℕ) (expected : Tally) (branch : Scan.Branch N) (hit : Bool)
    (walkSelectors : List (Fin N) → List Bool)
    (hwalk : ∀ (v : Fin N) (acc : Scan.Result) (tail : List (Fin N)) (remaining : ℕ),
      (Scan.walkM Scan.readNext (fun u v => pure (edge u v)) v radius source tail).1 =
        some remaining →
      let r : Registers := ⟨⟨N, source.val, target.val, radius, expected⟩, v.val, acc⟩
      walk.FirstHalting input (walkSelectors tail) (enter r) ∧
        result (walk.replay input (walkSelectors tail) (enter r)) = some remaining)
    (h : Scan.run edge source target radius expected branch = some hit) :
    let M := machine ⟨N, source.val, target.val, radius, expected⟩ walk enter result
    M.FirstHalting input (selectors walkSelectors branch) M.init ∧
      M.run input (selectors walkSelectors branch) = .inr (.inr (some hit)) := by
  rw [Scan.run_eq_finish] at h
  obtain ⟨acc, hacc, hfinish⟩ := Option.bind_eq_some_iff.mp h
  simpa [selectors, render_split walkSelectors branch N le_rfl, renderFrom] using
    firstHalting_finish _ walk enter result input (renderPrefix walkSelectors branch N) acc hit
      (replay_of_tallyPrefix walk enter result input edge source target radius expected branch
        walkSelectors hwalk le_rfl acc hacc) hfinish

/-- Decode the selected candidates of a successful first-halting tally, given a decoder for
each successful first-halting walk. The typed scan performs the same terminal tally check. -/
theorem exists_scan_of_firstHalting {τ : Type} {N : ℕ}
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input : List Bool) (edge : Fin N → Fin N → Bool) (source target : Fin N)
    (radius : ℕ) (expected : Tally) (walkSelectors : List (Fin N) → List Bool)
    (hwalk : ∀ (v : Fin N) (acc : Scan.Result) (bits : List Bool) (remaining : ℕ),
      let r : Registers := ⟨⟨N, source.val, target.val, radius, expected⟩, v.val, acc⟩
      walk.FirstHalting input bits (enter r) →
      result (walk.replay input bits (enter r)) = some remaining →
      ∃ tail, bits = walkSelectors tail ∧
        (Scan.walkM Scan.readNext (fun u v => pure (edge u v)) v radius source tail).1 =
        some remaining)
    (bits : List Bool) (hit : Bool) :
    let M := machine ⟨N, source.val, target.val, radius, expected⟩ walk enter result
    M.FirstHalting input bits M.init →
    M.run input bits = .inr (.inr (some hit)) →
    ∃ branch, bits = selectors walkSelectors branch ∧
      Scan.run edge source target radius expected branch = some hit := by
  classical
  dsimp only
  intro hfirst hend
  let ctx : Context := ⟨N, source.val, target.val, radius, expected⟩
  let M := machine ctx walk enter result
  have decode (fuel n : ℕ) (hn : n ≤ N) (hsum : n + fuel = N) (choices : List Bool)
      (acc : Scan.Result) (branch : Scan.Branch N)
      (htally : Scan.tallyPrefix edge source target radius branch hn = some acc)
      (hfirst : M.FirstHalting input choices (.inl ⟨ctx, n, acc⟩))
      (hend : M.replay input choices (.inl ⟨ctx, n, acc⟩) = .inr (.inr (some hit))) :
      ∃ branch', (∀ v : Fin N, v.val < n → branch' v = branch v) ∧
        choices = renderFrom walkSelectors branch' n fuel ∧
        Scan.run edge source target radius expected branch' = some hit := by
    induction fuel generalizing n choices acc branch with
    | zero =>
      rcases choices with _ | ⟨choice, choices⟩
      · cases hend
      obtain rfl : n = N := by omega
      rw [M.firstHalting_cons_iff, step_inl, ite_eq_right (Nat.lt_irrefl _)] at hfirst
      rw [M.replay_cons, step_inl, ite_eq_right (Nat.lt_irrefl _),
        M.replay_of_halted input rfl] at hend
      cases choice
      · exact ⟨branch, fun _ _ => rfl,
          by simp [(M.firstHalting_iff_nil_of_halted input choices _ rfl).mp hfirst.2, renderFrom],
          by simpa [Scan.run_eq_finish, htally] using hend⟩
      · cases hend
    | succ fuel ih =>
      rcases choices with _ | ⟨choice, choices⟩
      · cases hend
      have hlive : n < N := by omega
      let v : Fin N := ⟨n, hlive⟩
      let r : Registers := ⟨ctx, n, acc⟩
      rw [M.firstHalting_cons_iff, step_inl, ite_eq_left hlive] at hfirst
      rw [M.replay_cons, step_inl, ite_eq_left hlive] at hend
      have hupd (sel) (u : Fin N) (hu : u.val < n) :=
        Function.update_of_ne (Fin.ne_of_lt (a := u) (b := v) hu) sel branch
      have hpre (sel) :=
        (Scan.tallyPrefix_congr edge source target radius hlive.le (hupd sel)).trans htally
      have go (sel acc' rest) (hch : choice :: choices = renderSelection walkSelectors sel ++ rest)
          ht hf he :=
        (ih (n + 1) hlive (by omega) rest acc' (Function.update branch v sel) ht hf he).imp
          fun b' ⟨hp, hbits, hdone⟩ =>
            And.intro (fun u hu => (hp u (by omega)).trans (hupd sel u hu))
              (And.intro (show choice :: choices = renderFrom walkSelectors b' n (fuel + 1) by
                rw [hch, renderFrom, dite_eq_left hlive, (hp v (Nat.lt_succ_self n)).trans
                  (Function.update_self v sel branch), hbits]) hdone)
      cases choice
      · exact go none acc choices rfl (by
          rw [Scan.tallyPrefix_succ _ _ _ _ _ hlive, hpre]
          simp [v]) hfirst.2 hend
      · obtain ⟨wb, rest, left, rfl, hwf, hfl, hr, hd⟩ :=
          firstHalting_walk_return ctx walk enter result input r choices (enter r) hit hfirst.2 hend
        obtain ⟨tail, rfl, hcheck⟩ := hwalk v acc wb left hwf hfl
        exact go (some tail) (r.record left).observed rest (by simp [renderSelection]) (by
          rw [Scan.tallyPrefix_succ _ _ _ _ _ hlive, hpre]
          simp [v, r, ctx, hcheck, Registers.record, beq_eq_decide, Fin.ext_iff]) hr hd
  exact (decode N 0 (Nat.zero_le N) (Nat.zero_add N) bits Scan.Result.zero (fun _ => none)
    (Scan.tallyPrefix_zero ..) hfirst hend).imp fun _ ⟨_, h⟩ => h

/-- If successful walk calls have exact, prefix-free selector encodings, a successful
first-halting tally corresponds to a unique typed scan with the same membership reply. -/
theorem firstHalting_iff_scan {τ : Type} {N : ℕ}
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input : List Bool) (edge : Fin N → Fin N → Bool) (source target : Fin N)
    (radius : ℕ) (expected : Tally) (walkSelectors : List (Fin N) → List Bool)
    (hprefix : ∀ {a b}, walkSelectors a <+: walkSelectors b → a = b)
    (hwalk : ∀ (v : Fin N) (acc : Scan.Result) (bits : List Bool) (remaining : ℕ),
      let r : Registers := ⟨⟨N, source.val, target.val, radius, expected⟩, v.val, acc⟩
      walk.FirstHalting input bits (enter r) ∧
        result (walk.replay input bits (enter r)) = some remaining ↔
      ∃ tail, bits = walkSelectors tail ∧
        (Scan.walkM Scan.readNext (fun u v => pure (edge u v)) v radius source tail).1 =
          some remaining)
    (bits : List Bool) (hit : Bool) :
    let M := machine ⟨N, source.val, target.val, radius, expected⟩ walk enter result
    M.FirstHalting input bits M.init ∧ reply (M.run input bits) = some hit ↔
      ∃! branch, bits = selectors walkSelectors branch ∧
        Scan.run edge source target radius expected branch = some hit := by
  dsimp only
  rw [reply_eq_some_iff]
  refine ⟨fun ⟨hfirst, hend⟩ => ?_, fun ⟨branch, ⟨hbits, hscan⟩, _⟩ =>
    hbits ▸ firstHalting_of_scan walk enter result input edge source target radius expected branch
      hit walkSelectors (fun v acc tail left hw => (hwalk v acc _ left).mpr ⟨tail, rfl, hw⟩) hscan⟩
  obtain ⟨branch, hbits, hscan⟩ := exists_scan_of_firstHalting walk enter result input edge
    source target radius expected walkSelectors
    (fun v acc ws left hf hr => (hwalk v acc ws left).mp ⟨hf, hr⟩) bits hit hfirst hend
  exact ⟨branch, ⟨hbits, hscan⟩, fun _ h =>
    selectors_injective walkSelectors hprefix (h.1.symm.trans hbits)⟩

private def Invariant {τ : Type} (ctx : Context) (walk : NondeterministicQueryMachine τ)
    (enter : Registers → τ) (input : List Bool) : State τ → Prop
  | .inl r => r.context = ctx ∧ r.Bounded
  | .inr (.inl (r, s)) => r.context = ctx ∧ r.Bounded ∧ r.cursor < ctx.size ∧
      ∃ choices, walk.replay input choices (enter r) = s
  | .inr (.inr _) => True

private theorem invariant_run {τ : Type} (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input choices : List Bool) :
    Invariant ctx walk enter input ((machine ctx walk enter result).run input choices) := by
  induction choices using List.reverseRecOn with
  | nil => exact ⟨rfl, initial_bounded ctx⟩
  | append_singleton cs choice ih =>
    rw [NondeterministicQueryMachine.run_append, NondeterministicQueryMachine.replay_cons,
      NondeterministicQueryMachine.replay_nil]
    generalize (machine ctx walk enter result).run input cs = s at ih ⊢
    rcases s with r | (⟨r, t⟩ | _)
    · rw [step_inl]
      by_cases hlive : r.cursor < r.context.size
      · rw [ite_eq_left hlive]
        exact match choice with
          | false => ⟨ih.1, ih.2.skip hlive⟩
          | true => ⟨ih.1, ih.2, ih.1 ▸ hlive, [], rfl⟩
      · exact (ite_eq_right hlive).symm ▸ trivial
    · obtain ⟨hr, hb, hlive, bits, rfl⟩ := ih
      cases hhalt : walk.halted _
      · rw [step_pending_live _ _ hhalt]
        exact ⟨hr, hb, hlive, bits ++ [choice], walk.replay_append ..⟩
      · rw [step_pending_halted choice hhalt]
        exact match choice, result _ with
          | false, some rem => ⟨hr, hb.record (hr.symm ▸ hlive) rem⟩
          | false, none | true, _ => trivial
    · exact trivial

private theorem length_registers_le (r : Registers) (h : r.Bounded) :
    (encRegisters r).length ≤
      2 * (encContext r.context).length + 6 * (Nat.log2 r.context.size + 1) +
        2 * (Nat.log2 (r.context.size * r.context.radius) + 1) + 6 := by
  obtain ⟨hi, hc, hs⟩ := h
  have := length_encNat_le_log2 hi
  have := length_encNat_le_log2 (hc.trans hi)
  have := length_encNat_le_log2 (hs.trans (Nat.mul_le_mul_right _ hi))
  enc_len [encRegisters_apply, encRegistersFields, encResult_apply, encResultFields,
    encTally_apply, encTallyFields]

/-- Bound the phase, retained tally registers, and a suspended walk of at most `walkBound` bits. -/
@[expose] def stateBound (ctx : Context) (walkBound : ℕ) : ℕ :=
  4 * (encContext ctx).length + 12 * (Nat.log2 ctx.size + 1) +
    4 * (Nat.log2 (ctx.size * ctx.radius) + 1) + walkBound + 15

/-- Charge the complete suspended tally and the walk state on every finite branch prefix. -/
theorem length_replay_le {τ : Type} (encT : τ ↪ List Bool) (ctx : Context)
    (walk : NondeterministicQueryMachine τ) (enter : Registers → τ) (result : τ → Option ℕ)
    (input : List Bool) (budget : ℕ)
    (hwalk : ∀ r : Registers, r.context = ctx → r.Bounded → r.cursor < ctx.size →
      ∀ choices, (encT (walk.replay input choices (enter r))).length ≤ budget)
    (choices : List Bool) :
    (encState encT ((machine ctx walk enter result).run input choices)).length ≤
      stateBound ctx budget := by
  unfold stateBound
  match (machine ctx walk enter result).run input choices,
      invariant_run ctx walk enter result input choices with
  | .inl r, ⟨hr, hb⟩ =>
    have := hr ▸ length_registers_le r hb
    enc_len [encState]
  | .inr (.inl (r, _)), ⟨hr, hb, hlive, bits, rfl⟩ =>
    have := hr ▸ length_registers_le r hb
    have := hwalk r hr hb hlive bits
    enc_len [encState]
  | .inr (.inr b), _ => cases b <;> simp [encState, encSum_inr, encSilentOption, encBool_apply]

/-- A common walk clock gives a stopping clock for every branch of the tally, including
branches with rejected walks and incorrect final tallies. -/
theorem haltsWithin {τ : Type} (ctx : Context) (walk : NondeterministicQueryMachine τ)
    (enter : Registers → τ) (result : τ → Option ℕ) (input : List Bool) (walkClock : ℕ)
    (hwalk : ∀ r : Registers, r.context = ctx → r.Bounded → r.cursor < ctx.size →
      (walk.withInit (enter r)).HaltsWithin input walkClock) :
    (machine ctx walk enter result).HaltsWithin input (ctx.size * (walkClock + 2) + 1) := by
  let M := machine ctx walk enter result
  have aux (n : ℕ) (r : Registers) (hr : r.context = ctx) (hb : r.Bounded)
      (hn : ctx.size - r.cursor = n) : M.HaltsFrom input (.inl r) (n * (walkClock + 2) + 1) := by
    induction n generalizing r with
    | zero =>
      exact M.haltsFrom_succ input fun _ => by
        rw [step_inl, ite_eq_right (hr ▸ Nat.not_lt.mpr (Nat.le_of_sub_eq_zero hn))]
        exact M.haltsFrom_of_halted input rfl _
    | succ n ih =>
      have hlive : r.cursor < r.context.size := hr ▸ Nat.lt_of_sub_eq_succ hn
      have hdec : ctx.size - (r.cursor + 1) = n := by omega
      rw [Nat.succ_mul]
      refine M.haltsFrom_succ input (t := n * (walkClock + 2) + (walkClock + 2)) fun choice => ?_
      rw [step_inl, ite_eq_left hlive]
      cases choice
      · exact (ih r.skip hr (hb.skip hlive) hdec).mono (by omega)
      · exact (haltsFrom_call M walk input (fun s => .inr (.inl (r, s))) step_pending_live _
          (hwalk r hr hb (hr ▸ hlive)) fun bits bit hfirst => by
            rw [step_pending_halted bit hfirst.1]
            exact match bit, result (walk.replay input bits (enter r)) with
              | false, some rem => ih (r.record rem) hr (hb.record hlive rem) hdec
              | false, none | true, _ => M.haltsFrom_of_halted input rfl _).mono (by omega)
  exact aux _ _ rfl (initial_bounded ctx) rfl

open NondeterministicQueryMachine in
/-- Transfer a tally's first-halting reply correspondence to the compiler's native
accepting occurrence lists. The selector list fixes the typed scan transcript. -/
theorem native_firstHalting_iff_of_reply {α σ : Type} {N : ℕ}
    {M : NondeterministicQueryMachine σ} {init : α → σ} {enc : α ↪ List Bool} {S : α → ℕ}
    (R : Routines M init enc S) (a : α) (bits : List Bool)
    (readReply : σ → Option Bool) (walkSelectors : List (Fin N) → List Bool)
    (hprefix : ∀ {xs ys}, walkSelectors xs <+: walkSelectors ys → xs = ys)
    (adjacent : Fin N → Fin N → Bool) (source target : Fin N) (radius : ℕ)
    (expected : Tally) (haccept : ∀ s, M.accept s = (readReply s).isSome)
    (hreplay : ∀ hit,
      M.FirstHalting (enc a) bits (init a) ∧ readReply (M.replay (enc a) bits (init a)) = some hit ↔
        ∃! branch, bits = selectors walkSelectors branch ∧
          Scan.run adjacent source target radius expected branch = some hit) :
    (∃! indices, ∃ final,
      Native.replayChoices R.I R.P R.F R.C (R.machine.initCfg (enc a)) indices =
        some (bits, final) ∧ final.Halted ∧ final.output = [true]) ↔
      ∃! branch, bits = selectors walkSelectors branch ∧
        ∃ hit, Scan.run adjacent source target radius expected branch = some hit := by
  rw [R.existsUnique_accepting_replay_iff, haccept, Option.isSome_iff_exists, ← exists_and_left]
  simp only [hreplay]
  exact ⟨fun ⟨hit, b, ⟨h1, h2⟩, _⟩ => ⟨b, ⟨h1, hit, h2⟩,
      fun _ h => selectors_injective walkSelectors hprefix (h.1.symm.trans h1)⟩,
    fun ⟨b, ⟨h1, hit, h2⟩, _⟩ => ⟨hit, b, ⟨h1, h2⟩,
      fun _ h => selectors_injective walkSelectors hprefix (h.1.symm.trans h1)⟩⟩

section BoundedWalk

variable {N : ℕ} {τ : Type}

private def rankOr (fallback : Fin N) (rank : ℕ) : Fin N :=
  if h : rank < N then ⟨rank, h⟩ else fallback

private def walkRegisters (fallback : Fin N) (r : Registers) : BoundedWalk.Registers N :=
  ⟨rankOr fallback r.context.source, rankOr fallback r.cursor, r.context.radius⟩

private theorem walkRegisters_mk (fallback source target v : Fin N)
    (radius : ℕ) (expected : Tally) (acc : Scan.Result) :
    walkRegisters fallback ⟨⟨N, source.val, target.val, radius, expected⟩, v.val, acc⟩ =
      ⟨source, v, radius⟩ := by
  simp [walkRegisters, rankOr, source.isLt, v.isLt]

variable (edge : QueryMachine τ) (start : Fin N → Fin N → τ) (verdict : τ → Bool)
  (clock : ℕ) (fallback : Fin N)

private def fixedWalk := BoundedWalk.machine edge start verdict clock ⟨fallback, fallback, 0⟩

private def enterBoundedWalk (r : Registers) : BoundedWalk.State N τ :=
  (BoundedWalk.machine edge start verdict clock (walkRegisters fallback r)).init

local notation "W" => fixedWalk edge start verdict clock fallback
local notation "enterWalk" => enterBoundedWalk edge start verdict clock fallback

/-- The tally using the canonical bounded walk and a fixed same-input adjacency callback. -/
def withBoundedWalk (ctx : Context) :
    NondeterministicQueryMachine (State (BoundedWalk.State N τ)) :=
  machine ctx W enterWalk BoundedWalk.remainingFuel

/-- Changing the query parameters at entry leaves all tally transitions unchanged. -/
theorem withBoundedWalk_withInit (ctx newContext : Context) :
    (withBoundedWalk edge start verdict clock fallback ctx).withInit (initial newContext) =
      withBoundedWalk edge start verdict clock fallback newContext := by
  unfold withBoundedWalk
  rfl

private theorem boundedWalk_replay (input : List Bool)
    (adjacent : Fin N → Fin N → Bool) (source target v : Fin N)
    (radius : ℕ) (expected : Tally) (acc : Scan.Result) (bits : List Bool) (left : ℕ)
    (hclock : ∀ u v, edge.halted (edge.runFrom input (start u v) clock) = true)
    (hedge : ∀ u v, verdict (edge.runFrom input (start u v) clock) = adjacent u v) :
    let r : Registers := ⟨⟨N, source.val, target.val, radius, expected⟩, v.val, acc⟩
    (W).FirstHalting input bits (enterWalk r) ∧
        BoundedWalk.remainingFuel ((W).replay input bits (enterWalk r)) = some left ↔
      ∃ tail, bits = BoundedWalk.selectors clock tail ∧
        (Scan.walkM Scan.readNext (fun u v => pure (adjacent u v)) v radius source tail).1 =
          some left := by
  have h := BoundedWalk.firstHalting_remainingFuel_iff edge start verdict clock ⟨source, v, radius⟩
    input adjacent hclock hedge bits left
  rw [← BoundedWalk.machine_withInit edge start verdict clock ⟨fallback, fallback, 0⟩,
    NondeterministicQueryMachine.run_withInit] at h
  simpa only [enterBoundedWalk, walkRegisters_mk, fixedWalk,
    NondeterministicQueryMachine.firstHalting_withInit,
    NondeterministicQueryMachine.init_withInit] using h

/-- A successful first-halting tally uses exactly the selectors of a successful typed scan.
The returned membership bit distinguishes successful negative replies from rejected traces. -/
theorem withBoundedWalk_firstHalting_iff (input : List Bool)
    (adjacent : Fin N → Fin N → Bool) (source target : Fin N) (radius : ℕ)
    (expected : Tally) (bits : List Bool) (hit : Bool)
    (hclock : ∀ u v, edge.halted (edge.runFrom input (start u v) clock) = true)
    (hedge : ∀ u v, verdict (edge.runFrom input (start u v) clock) = adjacent u v) :
    let M := withBoundedWalk edge start verdict clock fallback
      ⟨N, source.val, target.val, radius, expected⟩
    M.FirstHalting input bits M.init ∧ M.run input bits = .inr (.inr (some hit)) ↔
      ∃! branch, bits = selectors (BoundedWalk.selectors clock) branch ∧
        Scan.run adjacent source target radius expected branch = some hit := by
  simpa only [reply_eq_some_iff, withBoundedWalk] using
    firstHalting_iff_scan W enterWalk BoundedWalk.remainingFuel input adjacent source target
      radius expected (BoundedWalk.selectors clock) (BoundedWalk.eq_of_selectors_prefix clock)
      (fun v acc ws left => boundedWalk_replay edge start verdict clock fallback input adjacent
        source target v radius expected acc ws left hclock hedge) bits hit

/-- Charge the full candidate scan clock, including all rejecting walk and tally choices. -/
theorem withBoundedWalk_haltsWithin (ctx : Context) (input : List Bool) :
    (withBoundedWalk edge start verdict clock fallback ctx).HaltsWithin input
      (ctx.size * (ctx.radius * (N.size + clock + 3) + (N.size + 2) + 2) + 1) :=
  haltsWithin ctx W enterWalk _ input _ fun r hr _ _ => by
    rw [fixedWalk, enterBoundedWalk, BoundedWalk.machine_withInit]
    simpa only [walkRegisters, hr] using
      BoundedWalk.haltsWithin edge start verdict clock (walkRegisters fallback r) input

/-- Encoded tally and walk registers plus one adjacency callback state. -/
def boundedWalkStateBound (N clock : ℕ) (ctx : Context) (calleeBound : ℕ) : ℕ :=
  stateBound ctx (12 * (encNat N).length + 4 * (Nat.log2 N.size + 1) +
    4 * (encNat ctx.radius).length + 2 * (encNat clock).length + calleeBound + 21)

/-- Charge both the suspended tally and the entire bounded walk on all branch prefixes. -/
theorem withBoundedWalk_length_run_le (encCallee : τ ↪ List Bool)
    (ctx : Context) (input : List Bool) (calleeBound : ℕ)
    (hcallee : ∀ (u v : Fin N) t, t ≤ clock →
      (encCallee (edge.runFrom input (start u v) t)).length ≤ calleeBound)
    (bits : List Bool) :
    (encState (BoundedWalk.encState encCallee)
      ((withBoundedWalk edge start verdict clock fallback ctx).run input bits)).length ≤
      boundedWalkStateBound N clock ctx calleeBound :=
  length_replay_le _ ctx W enterWalk _ input _ (fun r hr _ _ choices => by
    rw [← NondeterministicQueryMachine.run_withInit, fixedWalk, enterBoundedWalk,
      BoundedWalk.machine_withInit]
    simpa only [walkRegisters, hr] using
      BoundedWalk.length_run_le _ _ _ _ _ input encCallee calleeBound hcallee choices) bits

private theorem rankOr_budget {α : Type} {enc : α ↪ List Bool} {budget : α → ℕ}
    (fallback : Fin N) {rank : α → ℕ} (hr : ComputableInSpaceWithOutput rank enc encNat budget) :
    ComputableInSpaceWithOutput (fun a => rankOr fallback (rank a)) enc
      (Fin.valEmbedding.trans encNat) budget := by
  refine (budget_ite (budget_natLt hr (budget_const N)) hr
    (budget_const fallback.val)).of_enc_eq fun a => ?_
  by_cases h : rank a < N <;> simp [rankOr, h]

private theorem enterWalk_inSpace (encCallee : τ ↪ List Bool) :
    ComputableInSpaceWithOutput enterWalk encRegisters (BoundedWalk.encState encCallee)
      (fun r => (encRegisters r).length) :=
  BoundedWalk.init_budget edge start verdict clock <| BoundedWalk.encRegisters_mk_budget N
    (rankOr_budget fallback (by space)) (rankOr_budget fallback (by space)) (by space)

/-- Query the original input at the active bounded-walk position. -/
theorem withBoundedWalk_query_inSpace (ctx : Context) (encCallee : τ ↪ List Bool)
    (hq : ComputableInSpaceWithOutput edge.query encCallee encNat (fun s => (encCallee s).length)) :
    ComputableInSpaceWithOutput (withBoundedWalk edge start verdict clock fallback ctx).query
      (encState (BoundedWalk.encState encCallee)) encNat
      (fun s => (encState (BoundedWalk.encState encCallee) s).length) :=
  query_inSpace _ ctx W enterWalk _ (BoundedWalk.query_inSpace _ _ _ _ _ encCallee hq)

/-- Detect a terminal tally, including a rejected one, in linear workspace. -/
theorem withBoundedWalk_halted_inSpace (ctx : Context) (encCallee : τ ↪ List Bool) :
    ComputableInSpaceWithOutput (withBoundedWalk edge start verdict clock fallback ctx).halted
      (encState (BoundedWalk.encState encCallee)) encBool
      (fun s => (encState (BoundedWalk.encState encCallee) s).length) :=
  halted_inSpace _ ctx W enterWalk _

/-- Step the composed tally in linear workspace, using the supplied adjacency certificates. -/
theorem withBoundedWalk_next_inSpace (ctx : Context) (encCallee : τ ↪ List Bool)
    (hstart : ComputableInSpaceWithOutput (fun p : Fin N × Fin N => start p.1 p.2)
      (encProd (Fin.valEmbedding.trans encNat) (Fin.valEmbedding.trans encNat)) encCallee
      (fun p => (encProd (Fin.valEmbedding.trans encNat) (Fin.valEmbedding.trans encNat) p).length))
    (hn : ComputableInSpaceWithOutput edge.next (QueryMachine.encStateRead encCallee) encCallee
      (fun p => (QueryMachine.encStateRead encCallee p).length))
    (hh : ComputableInSpaceWithOutput edge.halted encCallee encBool (fun s => (encCallee s).length))
    (hv : ComputableInSpaceWithOutput verdict encCallee encBool (fun s => (encCallee s).length)) :
    let E := encState (BoundedWalk.encState (N := N) encCallee)
    let encStep := encProd E encReadChoice
    ComputableInSpaceWithOutput
      (withBoundedWalk edge start verdict clock fallback ctx).next encStep E
      (fun p => (encStep p).length) :=
  next_inSpace _ ctx W enterWalk _ (enterWalk_inSpace _ _ _ _ _ encCallee)
    (BoundedWalk.next_inSpace _ _ _ _ _ encCallee hstart hn hh hv)
    (BoundedWalk.halted_inSpace _ _ _ _ _ encCallee) (BoundedWalk.remainingFuel_inSpace encCallee)

open NondeterministicQueryMachine in
/-- Compile a tally for fixed graph dimension and adjacency clock. The query parameters come
from the original input. The space budget covers all tally, walk and adjacency branches. -/
theorem withBoundedWalk_exists_routines {α : Type} (enc : α ↪ List Bool) (S : α → ℕ)
    (ctx : Context) (context : α → Context) (encCallee : τ ↪ List Bool)
    (hcontext : ComputableInSpaceWithOutput context enc encContext S)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput (fun p : Fin N × Fin N => start p.1 p.2)
      (encProd (Fin.valEmbedding.trans encNat) (Fin.valEmbedding.trans encNat)) encCallee
      (fun p => (encProd (Fin.valEmbedding.trans encNat) (Fin.valEmbedding.trans encNat) p).length))
    (hq : ComputableInSpaceWithOutput edge.query encCallee encNat (fun s => (encCallee s).length))
    (hn : ComputableInSpaceWithOutput edge.next (QueryMachine.encStateRead encCallee) encCallee
      (fun p => (QueryMachine.encStateRead encCallee p).length))
    (hh : ComputableInSpaceWithOutput edge.halted encCallee encBool (fun s => (encCallee s).length))
    (hv : ComputableInSpaceWithOutput verdict encCallee encBool (fun s => (encCallee s).length))
    (calleeBound : α → ℕ)
    (hcallee : ∀ a (u v : Fin N) t, t ≤ clock →
      (encCallee (edge.runFrom (enc a) (start u v) t)).length ≤ calleeBound a)
    (hstate : ∀ a, boundedWalkStateBound N clock (context a) (calleeBound a) ≤ S a) :
    Nonempty (Routines (withBoundedWalk edge start verdict clock fallback ctx)
      (fun a => initial (context a)) enc S) :=
  (withBoundedWalk edge start verdict clock fallback ctx).exists_routines
    (withBoundedWalk_query_inSpace _ _ _ _ _ _ _ hq)
    (withBoundedWalk_next_inSpace _ _ _ _ _ _ _ hstart hn hh hv)
    (withBoundedWalk_halted_inSpace _ _ _ _ _ _ _) (accept_inSpace _ ctx W enterWalk _) _ S hlog
    (budget_comp_linear (initial_inSpace _) hcontext)
    ⟨1, fun a bits => by
      rw [withBoundedWalk_withInit, Nat.one_mul]
      exact (withBoundedWalk_length_run_le _ _ _ _ _ _ _ _ _ (hcallee a) bits).trans (hstate a)⟩

open NondeterministicQueryMachine in
/-- Native accepting occurrence lists exist exactly for the canonical selectors of
passing typed scans, with one occurrence list per selector list. -/
theorem withBoundedWalk_native_firstHalting_iff {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (ctx : Context) (context : α → Context)
    (R : Routines (withBoundedWalk edge start verdict clock fallback ctx)
      (fun a => initial (context a)) enc S)
    (a : α) (adjacent : Fin N → Fin N → Bool) (source target : Fin N) (radius : ℕ)
    (expected : Tally) (bits : List Bool)
    (hcontext : context a = ⟨N, source.val, target.val, radius, expected⟩)
    (hclock : ∀ u v, edge.halted (edge.runFrom (enc a) (start u v) clock) = true)
    (hedge : ∀ u v, verdict (edge.runFrom (enc a) (start u v) clock) = adjacent u v) :
    (∃! indices, ∃ final,
      Native.replayChoices R.I R.P R.F R.C (R.machine.initCfg (enc a)) indices =
        some (bits, final) ∧ final.Halted ∧ final.output = [true]) ↔
      ∃! branch, bits = selectors (BoundedWalk.selectors clock) branch ∧
        ∃ hit, Scan.run adjacent source target radius expected branch = some hit :=
  native_firstHalting_iff_of_reply R a bits reply (BoundedWalk.selectors clock)
    (BoundedWalk.eq_of_selectors_prefix clock) adjacent source target radius expected
    (fun _ => rfl) fun hit => by
      simpa only [← show (withBoundedWalk edge start verdict clock fallback ctx).withInit
          (initial (context a)) = _ from (withBoundedWalk_withInit ..).trans (congrArg _ hcontext),
        init_withInit, firstHalting_withInit, run_withInit, reply_eq_some_iff] using
        withBoundedWalk_firstHalting_iff edge start verdict clock fallback (enc a) adjacent
          source target radius expected bits hit hclock hedge

end BoundedWalk

end Turing.DoubleCounting.MembershipTally
