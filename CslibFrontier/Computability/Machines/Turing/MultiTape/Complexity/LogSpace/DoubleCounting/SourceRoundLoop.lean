/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.DoubleCounting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Fuel-bounded source controller with same-input calls

A source scan repeatedly calls a supplied round machine. A tied round reports the next
radius. A stable round calls a membership machine with the current radius and tally.
Only the false selector can return from a call. A rejected call or exhausted round fuel
rejects the source scan.

## Main results

* `subsingleton_successful_firstHalting` composes callback occurrence uniqueness.
* `firstHalting_iff_replayRounds` identifies successful selector streams with replay of the
  existing fuel-bounded loop.
* `replayRounds_correct` gives the mathematical verdict of a successful full-fuel replay.
* `haltsWithin` and `length_run_le` charge the retained registers and supplied callback bounds
  on every branch.
* `verdictElimSnd_inSpace` dispatches an optional verdict while retaining encoded caller data.
* `exists_routines` compiles the loop with supplied native callbacks and
  `native_firstHalting_accept_iff` preserves its accepting occurrence lists.
-/

public section

namespace Turing.DoubleCounting.SourceRoundLoop

open Cslib.DoubleCounting MultiTapeTM ComputableInSpaceWithOutput
open NondeterministicQueryMachine (encReadChoice HaltsFrom.mono haltsFrom_call readReply
  replay_call successful_call_iff)
variable {κ ρ μ : Type}

/-- Scalar round registers and data needed to initialize either callback. -/
structure Registers (κ : Type) where
  /-- Source, target and retained graph data for the supplied callbacks. -/
  context : κ
  /-- Remaining number of round calls. -/
  fuel : ℕ
  /-- Radius of the current verified tally. -/
  radius : ℕ
  /-- Current round size and distance sum. -/
  tally : Tally

/-- Frame the retained context and three binary round registers. -/
enc_structure encRegisters (encContext : κ ↪ List Bool) : Registers κ where
  context : encContext, fuel : encNat, radius : encNat, tally : encTally

/-- Enter the controller with only the source in its tally. -/
@[expose] def start (context : κ) (fuel : ℕ) : Registers κ :=
  ⟨context, fuel, 0, ⟨1, 0⟩⟩

/-- Advance to the next radius with the tally returned by the completed round. -/
@[expose] def Registers.advance (r : Registers κ) (next : Tally) : Registers κ :=
  ⟨r.context, r.fuel - 1, r.radius + 1, next⟩

private def verdictView : ControllerVerdict ≃ (ℕ ⊕ Bool) where
  toFun
    | .bad radius => .inl radius
    | .decided answer => .inr answer
  invFun := Sum.elim ControllerVerdict.bad ControllerVerdict.decided
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

/-- One tag followed by the tied radius or the reachability bit. -/
def encVerdict : ControllerVerdict ↪ List Bool :=
  verdictView.toEmbedding.trans (encSum encNat encBool)

/-- Case analysis on an optional verdict retains the caller's first component.
The missing, bad-radius, and decided branches supply their linear-space certificates. -/
theorem verdictElimSnd_inSpace {π ε : Type} {encP : π ↪ List Bool} {encE : ε ↪ List Bool}
    {missing : π → ε} {bad : π × ℕ → ε} {decided : π × Bool → ε}
    (hmissing : ComputableInSpaceWithOutput missing encP encE (fun p => (encP p).length))
    (hbad : ComputableInSpaceWithOutput bad (encProd encP encNat) encE
      (fun p => (encProd encP encNat p).length))
    (hdecided : ComputableInSpaceWithOutput decided (encProd encP encBool) encE
      (fun p => (encProd encP encBool p).length)) :
    let E := encProd encP (encSilentOption encVerdict)
    ComputableInSpaceWithOutput (fun p : π × Option ControllerVerdict =>
      match p.2 with
      | none => missing p.1
      | some (.bad radius) => bad (p.1, radius)
      | some (.decided answer) => decided (p.1, answer))
      E encE (fun p => (E p).length) := by
  exact (optionElimSnd hmissing ((sumElimSnd hbad hdecided).of_encIn_eq
    (encIn' := encProd encP encVerdict)
    (fun p : π × ControllerVerdict => (p.1, verdictView p.2)) (fun _ => rfl))).of_enc_eq fun
    | (_, none) | (_, some (.bad _)) | (_, some (.decided _)) => rfl

/-- A pending round, a pending final membership query, or the terminal verdict. -/
abbrev State (κ ρ μ : Type) :=
  ((Registers κ × ρ) ⊕ (Registers κ × μ)) ⊕ Option ControllerVerdict

/-- Encode the suspended registers with the active callback state. -/
def encState {κ ρ μ : Type} (encContext : κ ↪ List Bool) (encRound : ρ ↪ List Bool)
    (encMember : μ ↪ List Bool) : State κ ρ μ ↪ List Bool :=
  encSum (encSum (encProd (encRegisters encContext) encRound)
    (encProd (encRegisters encContext) encMember)) (encSilentOption encVerdict)

/-- Enter a supplied round, or reject if no round fuel remains. -/
@[expose] def enterRound (roundStart : Registers κ → ρ) (r : Registers κ) : State κ ρ μ :=
  if r.fuel = 0 then .inr none else .inl (.inl (r, roundStart r))

/-- Dispatch the round reply, retaining the current tally for a final membership query. -/
@[expose] def returnRound (roundStart : Registers κ → ρ) (memberStart : Registers κ → μ)
    (r : Registers κ) : Option RoundUpdate → State κ ρ μ
  | none => .inr none
  | some a =>
    if a.bad then .inr (some (.bad (r.radius + 1)))
    else if a.tally.count == r.tally.count then .inl (.inr (r, memberStart r))
    else enterRound roundStart (r.advance a.tally)

/-- Recover the verdict at a successful halt. Live states and rejecting halts have no verdict. -/
@[expose] def reply : State κ ρ μ → Option ControllerVerdict
  | .inr verdict => verdict
  | _ => none

/-- Run the two callbacks on the original input, retaining the outer registers across each
call. A final membership query uses the tally at the current radius. -/
@[expose] def machine {κ ρ μ : Type} (initial : Registers κ)
    (round : NondeterministicQueryMachine ρ) (roundStart : Registers κ → ρ)
    (roundReply : ρ → Option RoundUpdate)
    (member : NondeterministicQueryMachine μ) (memberStart : Registers κ → μ)
    (memberReply : μ → Option Bool) : NondeterministicQueryMachine (State κ ρ μ) where
  init := enterRound roundStart initial
  query
    | .inl (.inl (_, s)) => round.query s
    | .inl (.inr (_, s)) => member.query s
    | .inr _ => 0
  next
    | (.inl (.inl (r, s)), read, choice) =>
      if round.halted s then
        if choice then .inr none else returnRound roundStart memberStart r (roundReply s)
      else .inl (.inl (r, round.next (s, read, choice)))
    | (.inl (.inr (r, s)), read, choice) =>
      if member.halted s then
        .inr (if choice then none else (memberReply s).map ControllerVerdict.decided)
      else .inl (.inr (r, member.next (s, read, choice)))
    | (.inr verdict, _, _) => .inr verdict
  halted
    | .inl _ => false
    | .inr _ => true
  accept s := (reply s).isSome

/-- Re-enter the same transitions with different source or round registers. -/
theorem machine_withInit {κ ρ μ : Type} (r r' : Registers κ)
    (round : NondeterministicQueryMachine ρ) (roundStart : Registers κ → ρ)
    (roundReply : ρ → Option RoundUpdate)
    (member : NondeterministicQueryMachine μ) (memberStart : Registers κ → μ)
    (memberReply : μ → Option Bool) :
    (machine r round roundStart roundReply member memberStart memberReply).withInit
      (machine r' round roundStart roundReply member memberStart memberReply).init =
      machine r' round roundStart roundReply member memberStart memberReply :=
  rfl

section Replay

variable (initial : Registers κ)
  (round : NondeterministicQueryMachine ρ) (roundStart : Registers κ → ρ)
  (roundReply : ρ → Option RoundUpdate)
  (member : NondeterministicQueryMachine μ) (memberStart : Registers κ → μ)
  (memberReply : μ → Option Bool) (input : List Bool)

local notation "M" => machine initial round roundStart roundReply member memberStart memberReply

/-- The loop accepts exactly terminal states that carry a verdict, including a negative
reachability verdict. -/
theorem machine_accept_iff (s : State κ ρ μ) :
    (M).accept s = true ↔ ∃ verdict, s = .inr (some verdict) := by
  rcases s with _ | (_ | verdict) <;> simp [machine, reply]

private abbrev roundState (r : Registers κ) (s : ρ) : State κ ρ μ := .inl (.inl (r, s))

private abbrev memberState (r : Registers κ) (s : μ) : State κ ρ μ := .inl (.inr (r, s))

/-- Replay the existing round loop using the supplied callbacks and a stream of selectors.
On success the result records the verdict and the selector suffix still unused. -/
@[expose] def replayRounds (r : Registers κ) (bits : List Bool) :
    Option (Option ControllerVerdict × List Bool) :=
  (runRoundsWith (m := StateT (List Bool) Option)
    (fun fuel radius tally => readReply round roundReply input
      (roundStart ⟨r.context, fuel, radius, tally⟩))
    (fun fuel radius tally => readReply member memberReply input
      (memberStart ⟨r.context, fuel, radius, tally⟩)) r.fuel r.radius r.tally).run bits

local notation "R" => replayRounds round roundStart roundReply member memberStart memberReply input

section

variable {initial round roundStart roundReply member memberStart memberReply input}

private theorem round_step {r : Registers κ} (s : ρ) (bit : Bool) (h : round.halted s = false) :
    (M).step input (roundState r s) bit = roundState r (round.step input s bit) := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
    machine, roundState, h]

private theorem member_step {r : Registers κ} (s : μ) (bit : Bool) (h : member.halted s = false) :
    (M).step input (memberState r s) bit = memberState r (member.step input s bit) := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
    machine, memberState, h]

private theorem round_return {r : Registers κ} {s : ρ} (bit : Bool) (h : round.halted s = true) :
    (M).step input (roundState r s) bit =
      if bit then .inr none else
        (roundReply s).elim (.inr none) fun a => returnRound roundStart memberStart r (some a) := by
  cases bit <;> cases hr : roundReply s <;>
    simp [NondeterministicQueryMachine.step, machine, returnRound, h, hr]

private theorem member_return {r : Registers κ} {s : μ} (bit : Bool) (h : member.halted s = true) :
    (M).step input (memberState r s) bit =
      .inr (if bit then none else (memberReply s).map ControllerVerdict.decided) := by
  simp [NondeterministicQueryMachine.step, machine, memberState, h]

private theorem enterRound_zero {r : Registers κ} (hf : r.fuel = 0) :
    enterRound (μ := μ) roundStart r = .inr none :=
  ite_eq_left hf

private theorem enterRound_pos {r : Registers κ} (hf : r.fuel ≠ 0) :
    enterRound (μ := μ) roundStart r = roundState r (roundStart r) :=
  ite_eq_right hf

private theorem step_round_return_elim {r : Registers κ} {callBits : List Bool} {bit : Bool}
    (hfirst : round.FirstHalting input callBits (roundStart r))
    {T : State κ ρ μ → Prop} (hnone : T (.inr none))
    (hbad : T (.inr (some (.bad (r.radius + 1)))))
    (hmember : T (memberState r (memberStart r)))
    (hnext : ∀ a, roundReply (round.replay input callBits (roundStart r)) = some a →
      a.bad = false → a.tally.count ≠ r.tally.count →
      T (enterRound roundStart (r.advance a.tally))) :
    T ((M).step input (roundState r (round.replay input callBits (roundStart r))) bit) := by
  rw [round_return bit hfirst.1]
  cases bit
  · cases ha : roundReply (round.replay input callBits (roundStart r)) with
    | none => exact hnone
    | some a =>
      simp only [Bool.false_eq_true, ite_false, Option.elim_some, returnRound]
      split_ifs with hb hc
      · exact hbad
      · exact hmember
      · exact hnext a ha (Bool.eq_false_iff.mpr hb) (by simpa only [beq_iff_eq] using hc)
  · exact hnone

private theorem replayRounds_step {r : Registers κ} {bits : List Bool} (hf : r.fuel ≠ 0) :
    R r bits =
      match readReply round roundReply input (roundStart r) bits with
      | none => none
      | some (a, rest) =>
        if a.bad then some (some (.bad (r.radius + 1)), rest)
        else if a.tally.count == r.tally.count then
          (readReply member memberReply input (memberStart r) rest).map fun (hit, suffix) =>
            (some (.decided hit), suffix)
        else R (r.advance a.tally) rest := by
  rcases r with ⟨context, _ | fuel, radius, tally⟩
  · exact (hf rfl).elim
  · simp only [replayRounds, runRoundsWith, StateT.run, bind, StateT.bind]
    rcases readReply round roundReply input (roundStart ⟨context, fuel + 1, radius, tally⟩) bits
      with _ | ⟨a, rest⟩
    · rfl
    · dsimp only [Option.bind_some]
      split_ifs <;> try rfl
      dsimp only [StateT.bind]
      cases readReply member memberReply input (memberStart ⟨context, fuel + 1, radius, tally⟩) rest
        <;> rfl

private theorem finish_iff (terminal : Option ControllerVerdict) (verdict : ControllerVerdict)
    (bits : List Bool) :
    (M).FirstHalting input bits (.inr terminal) ∧
        (M).replay input bits (.inr terminal) = .inr (some verdict) ↔
      bits = [] ∧ terminal = some verdict := by
  rw [(M).firstHalting_iff_nil_of_halted input bits _ rfl, (M).replay_of_halted input rfl]
  simp only [Sum.inr.injEq]

private theorem member_success_iff (r : Registers κ) (bits : List Bool)
    (verdict : ControllerVerdict) :
    (M).FirstHalting input bits (memberState r (memberStart r)) ∧
        (M).replay input bits (memberState r (memberStart r)) = .inr (some verdict) ↔
      ∃ hit, readReply member memberReply input (memberStart r) bits = some (hit, []) ∧
        ControllerVerdict.decided hit = verdict := by
  rw [successful_call_iff (M) member input (memberState r) memberReply
    (fun hit => .inr (some (.decided hit))) (.inr none) (.inr (some verdict))
    rfl (by simp) (fun _ => rfl) member_step
    (fun t bit hh => by
      rw [member_return bit hh]
      cases bit <;> cases memberReply t <;> rfl)]
  simp only [finish_iff, Option.some.injEq, ← and_assoc, exists_and_right, exists_eq_right]

end

/-- Successful first-halting selectors are exactly the complete selector streams consumed by
the existing round loop. The selector list is kept intact, so equal verdicts from distinct
callback occurrences remain distinct. -/
theorem firstHalting_iff_replayRounds (bits : List Bool) (verdict : ControllerVerdict) :
    (M).FirstHalting input bits (M).init ∧
        (M).run input bits = .inr (some verdict) ↔
      replayRounds round roundStart roundReply member memberStart memberReply input initial bits =
        some (some verdict, []) := by
  have aux (fuel : ℕ) (r : Registers κ) (bits : List Bool) (hf : r.fuel = fuel) :
      (M).FirstHalting input bits (enterRound roundStart r) ∧
          (M).replay input bits (enterRound roundStart r) = .inr (some verdict) ↔
        R r bits = some (some verdict, []) := by
    induction fuel generalizing r bits with
    | zero =>
      rw [enterRound_zero hf, finish_iff, replayRounds, hf, runRoundsWith]
      simp [StateT.run, pure, StateT.pure]
    | succ fuel ih =>
      rw [enterRound_pos (by omega), successful_call_iff (M) round input (roundState r) roundReply
        (fun a => returnRound roundStart memberStart r (some a)) (.inr none) (.inr (some verdict))
        rfl (by simp) (fun _ => rfl) round_step (fun _ bit hh => round_return bit hh),
        replayRounds_step (by omega)]
      rcases readReply round roundReply input (roundStart r) bits with _ | ⟨a, rest⟩
      · simp
      · simp only [Option.some.injEq, Prod.mk.injEq, and_assoc, exists_and_left, exists_eq_left',
          returnRound]
        split_ifs with hbad hcount
        · simp only [finish_iff, Option.some.injEq, Prod.mk.injEq, and_comm]
        · rw [member_success_iff]
          rcases readReply member memberReply input (memberStart r) rest with
            _ | ⟨_ | _, suffix⟩ <;>
            simp [and_comm]
        · exact ih (r.advance a.tally) rest (by simp [Registers.advance, hf])
  exact aux initial.fuel initial bits rfl

/-- A register invariant preserved when a completed round with fuel grows without tying. -/
@[expose] def Closed (P : Registers κ → Prop) : Prop :=
  ∀ r, P r → 0 < r.fuel → ∀ bits a,
    round.FirstHalting input bits (roundStart r) →
    roundReply (round.replay input bits (roundStart r)) = some a →
    a.bad = false → a.tally.count ≠ r.tally.count → P (r.advance a.tally)

/-- Successful round and final membership traces give a successful first halt of the loop.
The invariant must give positive fuel and be preserved by completed rounds that continue. -/
theorem exists_successful_firstHalting (P : Registers κ → Prop) (hp : P initial)
    (hpositive : ∀ r, P r → 0 < r.fuel)
    (hclosed : Closed round roundStart roundReply input P)
    (hround : ∀ r, P r → ∃ bits a, round.FirstHalting input bits (roundStart r) ∧
      roundReply (round.replay input bits (roundStart r)) = some a)
    (hmember : ∀ r, P r → ∃ bits hit, member.FirstHalting input bits (memberStart r) ∧
      memberReply (member.replay input bits (memberStart r)) = some hit) :
    ∃ bits verdict, (M).FirstHalting input bits (M).init ∧
      (M).run input bits = .inr (some verdict) := by
  have aux (fuel : ℕ) (r : Registers κ) (hr : P r) (hf : r.fuel = fuel) :
      ∃ bits verdict, R r bits = some (some verdict, []) := by
    induction fuel generalizing r with
    | zero => exact absurd hf (Nat.ne_of_gt (hpositive r hr))
    | succ fuel ih =>
      obtain ⟨rb, a, hfirst, hreply⟩ := hround r hr
      have hread rest := (round.readReply_iff roundReply input (rb ++ false :: rest) _ a rest).mpr
        ⟨rb, rfl, hfirst, hreply⟩
      cases hbad : a.bad
      · by_cases hc : a.tally.count = r.tally.count
        · obtain ⟨mb, hit, hmf, hmr⟩ := hmember r hr
          exact ⟨rb ++ false :: (mb ++ [false]), .decided hit, by
            rw [replayRounds_step (by omega), hread]
            simp [hbad, hc,
              (member.readReply_iff memberReply input _ _ hit []).mpr ⟨mb, rfl, hmf, hmr⟩]⟩
        · obtain ⟨rest, verdict, hrest⟩ := ih _
            (hclosed r hr (by omega) rb a hfirst hreply hbad hc) (by simp [Registers.advance, hf])
          exact ⟨rb ++ false :: rest, verdict, by
            rw [replayRounds_step (by omega), hread]
            simpa [hbad, hc] using hrest⟩
      · exact ⟨rb ++ [false], .bad (r.radius + 1), by
          rw [replayRounds_step (by omega), hread []]
          simp only [hbad, ite_true]⟩
  obtain ⟨bits, verdict, h⟩ := aux initial.fuel initial hp rfl
  exact ⟨bits, verdict, (firstHalting_iff_replayRounds ..).mpr h⟩

/-- The source loop has at most one successful first-halting selector list if each round and
final membership invocation at an admissible register state has at most one successful list.
The invariant is needed only at the initial state and after a round that continues the loop. -/
theorem subsingleton_successful_firstHalting (P : Registers κ → Prop) (hp : P initial)
    (hclosed : Closed round roundStart roundReply input P)
    (hround : ∀ r, P r → 0 < r.fuel →
      {bits : List Bool | round.FirstHalting input bits (roundStart r) ∧
        (roundReply (round.replay input bits (roundStart r))).isSome}.Subsingleton)
    (hmember : ∀ r, P r → 0 < r.fuel →
      {bits : List Bool | member.FirstHalting input bits (memberStart r) ∧
        (memberReply (member.replay input bits (memberStart r))).isSome}.Subsingleton) :
    {bits : List Bool | (M).FirstHalting input bits (M).init ∧
      (M).accept ((M).run input bits) = true}.Subsingleton := by
  have aux (fuel : ℕ) (r : Registers κ) (hr : P r) (hf : r.fuel = fuel) (left right : List Bool)
      (v v' : ControllerVerdict) (hl : R r left = some (some v, []))
      (hr' : R r right = some (some v', [])) : left = right := by
    induction fuel generalizing r left right v v' with
    | zero => simp [replayRounds, hf, runRoundsWith, StateT.run, pure, StateT.pure] at hl
    | succ fuel ih =>
      rw [replayRounds_step (by omega)] at hl hr'
      rcases h1 : readReply round roundReply input (roundStart r) left with _ | ⟨a, s1⟩
      · simp [h1] at hl
      rcases h2 : readReply round roundReply input (roundStart r) right with _ | ⟨a', s2⟩
      · simp [h2] at hr'
      obtain ⟨cb, rfl, rfl, hfirst, hret, rfl⟩ :=
        round.readReply_commonPrefix roundReply input _ (hround r hr (by omega)) h1 h2
      simp only [h1] at hl
      simp only [h2] at hr'
      congr 2
      split_ifs at hl hr' with hb hc
      · grind
      · obtain ⟨⟨_, _⟩, hread, hout⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨⟨_, _⟩, hread', hout'⟩ := Option.map_eq_some_iff.mp hr'
        have ⟨_, h1', h2', _, _, _⟩ := member.readReply_commonPrefix memberReply input _
          (hmember r hr (by omega)) hread hread'
        grind
      · exact ih _ (hclosed r hr (by omega) cb a hfirst hret (by grind) (by grind))
          (by simp [Registers.advance, hf]) _ _ _ _ hl hr'
  intro left hl right hr
  obtain ⟨v, hv⟩ := (machine_accept_iff ..).mp hl.2
  obtain ⟨v', hv'⟩ := (machine_accept_iff ..).mp hr.2
  exact aux initial.fuel initial hp rfl left right v v'
    ((firstHalting_iff_replayRounds ..).mp ⟨hl.1, hv⟩)
    ((firstHalting_iff_replayRounds ..).mp ⟨hr.1, hv'⟩)

section Verdict

open Relation

variable {n : ℕ} {r : Fin n → Fin n → Prop} {source target : Fin n} (context : κ)
  (hround : ∀ fuel k, (∃! w, Passes r source k w) → ∀ bits a rest,
    readReply round roundReply input (roundStart ⟨context, fuel, k, expected r source k⟩) bits =
      some (a, rest) →
    a.tally = expected r source (k + 1) ∧
      (a.bad = false ↔ ∃! w, Passes r source (k + 1) w))
  (hmember : ∀ fuel k, (∃! w, Passes r source k w) → ∀ bits hit rest,
    readReply member memberReply input (memberStart ⟨context, fuel, k, expected r source k⟩)
      bits = some (hit, rest) → (hit = true ↔ target ∈ Cslib.DoubleCounting.round r source k))

include hround hmember in
/-- With full vertex-count fuel, a successful replay reports the first tied round, or
correctly decides reachability when every round is unique. The callback contracts only
concern successful replies at exact totals and a unique current round. -/
theorem replayRounds_correct {bits rest : List Bool} {verdict : ControllerVerdict}
    (h : replayRounds round roundStart roundReply member memberStart memberReply input
      (start context n) bits = some (some verdict, rest)) :
    verdict.Correct r source target := by
  classical
  let edge (u v : Fin n) : Id Bool := decide (r u v)
  let membership : MembershipScan Id n :=
    fun k _ v => decide (v ∈ Cslib.DoubleCounting.round r source k)
  have aux (fuel k : ℕ) (hpass : ∃! w, Passes r source k w) (bits : List Bool)
      (h : R ⟨context, fuel, k, expected r source k⟩ bits = some (some verdict, rest)) :
      runRounds edge membership target fuel k (expected r source k) = some verdict := by
    induction fuel generalizing k bits with
    | zero => simp [replayRounds, runRoundsWith, StateT.run, pure, StateT.pure] at h
    | succ fuel ih =>
      rw [replayRounds_step (Nat.succ_ne_zero fuel)] at h
      rcases hread : readReply round roundReply input
          (roundStart ⟨context, fuel + 1, k, expected r source k⟩) bits with _ | ⟨a, suffix⟩
      · simp [hread] at h
      · obtain ⟨ha, hab⟩ := hround (fuel + 1) k hpass bits a suffix hread
        obtain ⟨ref, href, ht, hb⟩ := scanNextRound_correct (m := Id) (edge := edge)
          (member := membership) (fun _ _ => rfl) (fun _ => rfl) hpass
        have heq : ref = a := by
          cases ref
          cases a
          grind
        simp only [hread] at h
        simp only [runRounds, runRoundsWith, href, heq, pure_bind]
        split_ifs at h ⊢ with hbad hstable
        · exact congrArg Prod.fst (Option.some.inj h)
        · obtain ⟨⟨hit, tail⟩, hhit, hout⟩ := Option.map_eq_some_iff.mp h
          rw [show membership k (expected r source k) target = pure hit from
            Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hmember _ _ hpass _ _ _ hhit).symm)]
          exact congrArg Prod.fst hout
        · rw [ha] at h ⊢
          exact ih (k + 1) (by grind) suffix h
  obtain ⟨reference, href, hspec⟩ := runController_correct (edge := edge) (member := membership)
    (target := target) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hrun := aux n 0 (existsUnique_passes_zero r source) bits
    (by simpa only [expected_zero, start] using h)
  rw [expected_zero, ← runController, href] at hrun
  exact Option.some.inj hrun ▸ hspec

end Verdict

/-- A round fuel bound, the common round clock and the final membership clock bound every
source branch. Both return selectors and all rejections are charged to the same clock. -/
theorem haltsWithin (P : Registers κ → Prop) (hp : P initial)
    (hclosed : Closed round roundStart roundReply input P) (roundClock memberClock : ℕ)
    (hround : ∀ r, P r → (round.withInit (roundStart r)).HaltsWithin input roundClock)
    (hmember : ∀ r, P r → (member.withInit (memberStart r)).HaltsWithin input memberClock) :
    (M).HaltsWithin input (initial.fuel * (roundClock + 1) + memberClock + 1) := by
  have terminal (v : Option ControllerVerdict) (t : ℕ) : (M).HaltsFrom input (.inr v) t :=
    (M).haltsFrom_of_halted input rfl t
  have aux (fuel : ℕ) (r : Registers κ) (hr : P r) (hf : r.fuel = fuel) :
      (M).HaltsFrom input (enterRound roundStart r)
        (fuel * (roundClock + 1) + memberClock + 1) := by
    induction fuel generalizing r with
    | zero => exact (enterRound_zero hf).symm ▸ terminal _ _
    | succ fuel ih =>
      rw [enterRound_pos (by omega), Nat.succ_mul]
      refine HaltsFrom.mono (haltsFrom_call (M) round input (roundState r) round_step _
        (rest := fuel * (roundClock + 1) + memberClock + 1) (hround r hr)
        fun bits bit hfirst => step_round_return_elim
          (T := fun s => (M).HaltsFrom input s (fuel * (roundClock + 1) + memberClock + 1))
          hfirst (terminal _ _) (terminal _ _)
          ((haltsFrom_call (M) member input (memberState r) member_step _ (rest := 0)
            (hmember r hr) fun _ mbit hmf => (member_return mbit hmf.1).symm ▸ terminal _ _).mono
            (by omega))
          fun a ha hb hc =>
            ih _ (hclosed r hr (by omega) bits a hfirst ha hb hc) (by simp [Registers.advance, hf]))
        (by omega)
  exact aux _ initial hp rfl

/-- The entire controller fits the suspended registers and one live callback state.
The register invariant may be taken from the verified round bounds. -/
theorem length_run_le (encContext : κ ↪ List Bool) (encRound : ρ ↪ List Bool)
    (encMember : μ ↪ List Bool) (P : Registers κ → Prop) (hp : P initial)
    (hclosed : Closed round roundStart roundReply input P)
    (registerBound roundBound memberBound : ℕ)
    (hreg : ∀ r, P r → (encRegisters encContext r).length ≤ registerBound)
    (hround : ∀ r, P r → ∀ bits,
      (encRound (round.replay input bits (roundStart r))).length ≤ roundBound)
    (hmember : ∀ r, P r → ∀ bits,
      (encMember (member.replay input bits (memberStart r))).length ≤ memberBound)
    (choices : List Bool) :
    (encState encContext encRound encMember ((M).run input choices)).length ≤
      2 * registerBound + max roundBound memberBound +
        (encNat (initial.fuel + initial.radius)).length + 4 := by
  let Q (st : State κ ρ μ) : Prop :=
    (encState encContext encRound encMember st).length ≤
      2 * registerBound + max roundBound memberBound +
        (encNat (initial.fuel + initial.radius)).length + 4
  have hterm (v : Option ControllerVerdict) (bits : List Bool)
      (hbad : ∀ k, v = some (.bad k) → k ≤ initial.fuel + initial.radius) :
      Q ((M).replay input bits (.inr v)) := by
    rw [(M).replay_of_halted input rfl]
    rcases v with _ | (k | _)
    · simp [Q, encState, encSilentOption]
    · have := length_encNat_mono (hbad k rfl)
      exact Nat.le_trans (show _ ≤ (encNat k).length + 3 from le_rfl) (by omega)
    · exact Nat.le_trans (show _ ≤ 4 from le_rfl) (by omega)
  have aux (fuel : ℕ) (r : Registers κ) (hr : P r) (hf : r.fuel = fuel)
      (hsum : r.fuel + r.radius = initial.fuel + initial.radius) (bits : List Bool) :
      Q ((M).replay input bits (enterRound roundStart r)) := by
    induction fuel generalizing r bits with
    | zero => exact (enterRound_zero hf).symm ▸ hterm none bits (by simp)
    | succ fuel ih =>
      rw [enterRound_pos (by omega)]
      refine replay_call (M) round input (roundState r) Q round_step _ bits ?_
        fun callBits bit rest _ hfirst =>
          step_round_return_elim (T := fun s => Q ((M).replay input rest s)) hfirst
            (hterm none rest (by simp))
            (hterm _ rest fun _ hk => ControllerVerdict.bad.inj (Option.some.inj hk) ▸ by omega)
            (replay_call (M) member input (memberState r) Q member_step _ rest ?_
              fun _ mbit mrest _ hmfirst =>
                (member_return mbit hmfirst.1).symm ▸ hterm _ mrest
                  (by cases mbit <;> cases memberReply _ <;> simp))
            fun a ha hb hc => ih _ (hclosed r hr (by omega) callBits a hfirst ha hb hc)
              (show r.fuel - 1 = fuel by omega)
              (show r.fuel - 1 + (r.radius + 1) = initial.fuel + initial.radius by omega) rest
      · have := hround r hr bits
        have := hreg r hr
        enc_len [Q, encState]
      · have := hmember r hr rest
        have := hreg r hr
        enc_len [Q, encState]
  exact aux _ initial hp rfl rfl choices

end Replay

section Native

variable (encContext : κ ↪ List Bool) (encRound : ρ ↪ List Bool) (encMember : μ ↪ List Bool)

/-- Load a round-loop entry from encoded caller registers, rejecting exhausted fuel. -/
theorem enterRound_inSpace (roundStart : Registers κ → ρ)
    (hstart : ComputableInSpaceWithOutput roundStart (encRegisters encContext) encRound
      (fun r => (encRegisters encContext r).length)) :
    ComputableInSpaceWithOutput (enterRound roundStart) (encRegisters encContext)
      (encState encContext encRound encMember)
      (fun r => (encRegisters encContext r).length) := by
  space [enterRound, encState]

/-- Decode the optional source verdict in linear workspace. -/
theorem reply_inSpace :
    ComputableInSpaceWithOutput reply (encState encContext encRound encMember)
      (encSilentOption encVerdict)
      (fun s => (encState encContext encRound encMember s).length) := by
  space [reply, encState]

private theorem returnRound_inSpace (roundStart : Registers κ → ρ)
    (memberStart : Registers κ → μ)
    (hr : ComputableInSpaceWithOutput roundStart (encRegisters encContext) encRound
      (fun r => (encRegisters encContext r).length))
    (hm : ComputableInSpaceWithOutput memberStart (encRegisters encContext) encMember
      (fun r => (encRegisters encContext r).length)) :
    ComputableInSpaceWithOutput (fun p : Registers κ × Option RoundUpdate =>
      returnRound roundStart memberStart p.1 p.2)
      (encProd (encRegisters encContext) (encSilentOption encRoundUpdate))
      (encState encContext encRound encMember)
      (fun p => (encProd (encRegisters encContext) (encSilentOption encRoundUpdate) p).length) := by
  have := enterRound_inSpace encContext encRound encMember roundStart hr
  have hbad : ComputableInSpaceWithOutput ControllerVerdict.bad encNat encVerdict
      (fun v => (encNat v).length) :=
    (budget_sumInl (encC := encBool) (budget_id (enc := encNat) (.refl _))).of_enc_eq fun _ => rfl
  simp only [returnRound, Registers.advance, beq_eq_decide]
  space [encState]

variable (initial : Registers κ)
  (round : NondeterministicQueryMachine ρ) (roundStart : Registers κ → ρ)
  (roundReply : ρ → Option RoundUpdate)
  (member : NondeterministicQueryMachine μ) (memberStart : Registers κ → μ)
  (memberReply : μ → Option Bool)

local notation "M" => machine initial round roundStart roundReply member memberStart memberReply

/-- Query the active callback's read position on the unchanged input. -/
theorem query_inSpace
    (hr : ComputableInSpaceWithOutput round.query encRound encNat (fun r => (encRound r).length))
    (hm : ComputableInSpaceWithOutput member.query encMember encNat (fun t => (encMember t).length))
      :
    ComputableInSpaceWithOutput (M).query (encState encContext encRound encMember) encNat
      (fun s => (encState encContext encRound encMember s).length) := by
  space [machine, encState]

/-- The phase tag distinguishes terminal from active rounds and membership calls. -/
theorem halted_inSpace :
    ComputableInSpaceWithOutput (M).halted (encState encContext encRound encMember) encBool
      (fun s => (encState encContext encRound encMember s).length) := by
  space [machine, encState]

/-- Advance one selector, preserving the suspended controller registers across a live call. -/
theorem next_inSpace
    (hroundStart : ComputableInSpaceWithOutput roundStart (encRegisters encContext) encRound
      (fun r => (encRegisters encContext r).length))
    (hmemberStart : ComputableInSpaceWithOutput memberStart (encRegisters encContext) encMember
      (fun r => (encRegisters encContext r).length))
    (hroundReply : ComputableInSpaceWithOutput roundReply encRound (encSilentOption encRoundUpdate)
      (fun s => (encRound s).length))
    (hmemberReply : ComputableInSpaceWithOutput memberReply encMember (encSilentOption encBool)
      (fun s => (encMember s).length))
    (hroundHalt :
      ComputableInSpaceWithOutput round.halted encRound encBool (fun s => (encRound s).length))
    (hmemberHalt : ComputableInSpaceWithOutput member.halted encMember encBool
      (fun s => (encMember s).length))
    (hroundNext : ComputableInSpaceWithOutput round.next (encProd encRound encReadChoice) encRound
      (fun p => (encProd encRound encReadChoice p).length))
    (hmemberNext :
      ComputableInSpaceWithOutput member.next (encProd encMember encReadChoice) encMember
      (fun p => (encProd encMember encReadChoice p).length)) :
    ComputableInSpaceWithOutput (M).next
      (encProd (encState encContext encRound encMember) encReadChoice)
      (encState encContext encRound encMember)
      (fun p => (encProd (encState encContext encRound encMember) encReadChoice p).length) := by
  have := returnRound_inSpace encContext encRound encMember _ _ hroundStart hmemberStart
  have hdecide : ComputableInSpaceWithOutput ControllerVerdict.decided encBool encVerdict
      (fun v => (encBool v).length) :=
    (budget_sumInr (encB := encNat) (budget_id (enc := encBool) (.refl _))).of_enc_eq fun _ => rfl
  space [machine, Option.map, encState]

/-- Compose the callback certificates for query, transition, halt and optional verdict
decoding in workspace linear in the encoded arguments. -/
theorem parts_inSpace
    (hroundStart : ComputableInSpaceWithOutput roundStart (encRegisters encContext) encRound
      (fun r => (encRegisters encContext r).length))
    (hmemberStart : ComputableInSpaceWithOutput memberStart (encRegisters encContext) encMember
      (fun r => (encRegisters encContext r).length))
    (hroundReply : ComputableInSpaceWithOutput roundReply encRound (encSilentOption encRoundUpdate)
      (fun s => (encRound s).length))
    (hmemberReply : ComputableInSpaceWithOutput memberReply encMember (encSilentOption encBool)
      (fun s => (encMember s).length))
    (hroundQuery :
      ComputableInSpaceWithOutput round.query encRound encNat (fun s => (encRound s).length))
    (hmemberQuery :
      ComputableInSpaceWithOutput member.query encMember encNat (fun s => (encMember s).length))
    (hroundHalt :
      ComputableInSpaceWithOutput round.halted encRound encBool (fun s => (encRound s).length))
    (hmemberHalt : ComputableInSpaceWithOutput member.halted encMember encBool
      (fun s => (encMember s).length))
    (hroundNext : ComputableInSpaceWithOutput round.next (encProd encRound encReadChoice) encRound
      (fun p => (encProd encRound encReadChoice p).length))
    (hmemberNext :
      ComputableInSpaceWithOutput member.next (encProd encMember encReadChoice) encMember
      (fun p => (encProd encMember encReadChoice p).length)) :
    let encStep := encProd (encState encContext encRound encMember) encReadChoice
    ComputableInSpaceWithOutput (M).query (encState encContext encRound encMember) encNat
      (fun s => (encState encContext encRound encMember s).length) ∧
      ComputableInSpaceWithOutput (M).next encStep (encState encContext encRound encMember)
        (fun p => (encStep p).length) ∧
      ComputableInSpaceWithOutput (M).halted (encState encContext encRound encMember) encBool
        (fun s => (encState encContext encRound encMember s).length) ∧
      ComputableInSpaceWithOutput reply (encState encContext encRound encMember)
        (encSilentOption encVerdict)
        (fun s => (encState encContext encRound encMember s).length) :=
  ⟨query_inSpace _ _ _ _ _ _ _ _ _ _ hroundQuery hmemberQuery,
    next_inSpace _ _ _ _ _ _ _ _ _ _ hroundStart hmemberStart hroundReply hmemberReply
      hroundHalt hmemberHalt hroundNext hmemberNext,
    halted_inSpace .., reply_inSpace ..⟩

open NondeterministicQueryMachine in
/-- Compile the source loop from native callbacks and an input-dependent register initializer.
The caller supplies a common encoded-state budget for the complete runs. -/
theorem exists_routines {α : Type} (enc : α ↪ List Bool) (S : α → ℕ)
    (registers : α → Registers κ)
    (hregisters : ComputableInSpaceWithOutput registers enc (encRegisters encContext) S)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hroundStart : ComputableInSpaceWithOutput roundStart (encRegisters encContext) encRound
      (fun r => (encRegisters encContext r).length))
    (hmemberStart : ComputableInSpaceWithOutput memberStart (encRegisters encContext) encMember
      (fun r => (encRegisters encContext r).length))
    (hroundReply : ComputableInSpaceWithOutput roundReply encRound (encSilentOption encRoundUpdate)
      (fun s => (encRound s).length))
    (hmemberReply : ComputableInSpaceWithOutput memberReply encMember (encSilentOption encBool)
      (fun s => (encMember s).length))
    (hroundQuery :
      ComputableInSpaceWithOutput round.query encRound encNat (fun s => (encRound s).length))
    (hmemberQuery :
      ComputableInSpaceWithOutput member.query encMember encNat (fun s => (encMember s).length))
    (hroundHalt :
      ComputableInSpaceWithOutput round.halted encRound encBool (fun s => (encRound s).length))
    (hmemberHalt : ComputableInSpaceWithOutput member.halted encMember encBool
      (fun s => (encMember s).length))
    (hroundNext : ComputableInSpaceWithOutput round.next (encProd encRound encReadChoice) encRound
      (fun p => (encProd encRound encReadChoice p).length))
    (hmemberNext :
      ComputableInSpaceWithOutput member.next (encProd encMember encReadChoice) encMember
      (fun p => (encProd encMember encReadChoice p).length))
    (hstates : ∃ c, ∀ a bits,
      (encState encContext encRound encMember
        ((machine (registers a) round roundStart roundReply
          member memberStart memberReply).run (enc a) bits)).length ≤ c * S a) :
    Nonempty (Routines (M) (fun a => enterRound roundStart (registers a)) enc S) := by
  obtain ⟨hq, hn, hh, hreply⟩ := parts_inSpace _ _ _ _ _ _ _ _ _ _ hroundStart hmemberStart
    hroundReply hmemberReply hroundQuery hmemberQuery hroundHalt hmemberHalt hroundNext hmemberNext
  exact (M).exists_routines hq hn hh (budget_optionIsSome hreply) _ S hlog
    (budget_comp_linear (enterRound_inSpace encContext encRound encMember roundStart hroundStart)
      hregisters) hstates

open NondeterministicQueryMachine in
/-- Each successful selector list of the round loop determines exactly one accepting native
occurrence list. The replay specification retains the full source verdict. -/
theorem native_firstHalting_accept_iff {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (registers : α → Registers κ)
    (routines : Routines (M) (fun a => enterRound roundStart (registers a)) enc S)
    (a : α) (bits : List Bool) :
    (∃! indices, ∃ final,
      Native.replayChoices routines.I routines.P routines.F routines.C
        (routines.machine.initCfg (enc a)) indices = some (bits, final) ∧
        final.Halted ∧ final.output = [true]) ↔
      ∃ verdict, replayRounds round roundStart roundReply member memberStart memberReply (enc a)
        (registers a) bits = some (some verdict, []) := by
  rw [routines.existsUnique_accepting_replay_iff, machine_accept_iff, ← exists_and_left]
  refine exists_congr fun verdict => ?_
  have h := firstHalting_iff_replayRounds (registers a) round roundStart roundReply
    member memberStart memberReply (enc a) bits verdict
  rwa [← machine_withInit initial (registers a), init_withInit, firstHalting_withInit,
    run_withInit] at h

end Native

end Turing.DoubleCounting.SourceRoundLoop
