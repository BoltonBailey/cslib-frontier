/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.STCON.SeedScheduler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Same-input seed scheduler

The binary scheduler keeps its frame during each source scan. The callback reads the original
input. Only the false selector resumes the scheduler from a completed scan or advances a
skipped designated root.

## Main definitions

* `SeedSchedulerMachine.State`: pending skip, active scan, or finished search.
* `SeedSchedulerMachine.machine`: compose the scheduler transition with a supplied scan.
* `SeedSchedulerMachine.resume`: continue after a skipped root or a returned verdict.
* `SeedSchedulerMachine.reply`: observe exhaustion or the chosen seed rank and designated answer
  on a successful branch.

## Main results

* `SeedSchedulerMachine.enter_inSpace` and `SeedSchedulerMachine.init_budget`: enter a
  supplied scan or skip phase within the caller's workspace budget.
* `SeedSchedulerMachine.resume_inSpace`: process the scheduler's control result in space
  linear in the paired frame and verdict encoding.
* `SeedSchedulerMachine.next_inSpace`: advance the scheduler in space linear in its encoded
  state, read bit, and selector.
* `SeedSchedulerMachine.observations_inSpace`: query, halt, terminal reply, and acceptance
  use space linear in the encoded state.
* `SeedSchedulerMachine.step_liveScan`: a live scan takes the callback's step on the same input.
* `SeedSchedulerMachine.firstHalting_scan_iff`: split a successful scan and the resumed trace.
* `SeedSchedulerMachine.firstHalting_skip_iff`: split a skipped root's false selector and suffix.
* `SeedSchedulerMachine.exists_successful_firstHalting`: assemble successful scan traces.
* `SeedSchedulerMachine.haltsWithin`: one clock for all branches given the scanner clock.
* `SeedSchedulerMachine.length_run_le`: bound the state size on every selector prefix.
-/

public section

namespace Cslib.Complexity.STCON.SeedSchedulerMachine

open Cslib.DoubleCounting Cslib.Reachability.Hoza
open _root_.Turing _root_.Turing.MultiTapeTM

/-- A selected binary seed and its designated reachability answer. -/
structure Answer where
  /-- Seed rank in increasing binary order. -/
  seed : ℕ
  /-- The answer returned by the designated scan. -/
  reachable : Bool
  deriving DecidableEq

/-- Encode the binary rank and the designated answer. -/
enc_structure encAnswer : Answer where
  seed : encNat, reachable : encBool

/-- The terminal payload records rejection, exhaustion, or a selected answer. -/
abbrev State (σ : Type) :=
  (SeedSchedulerFrame ⊕ (SeedSchedulerFrame × σ)) ⊕ Option (Option Answer)

/-- Frame the active scheduler and callback state, or encode the terminal payload. -/
def encState {σ : Type} (encScan : σ ↪ List Bool) : State σ ↪ List Bool :=
  encSum (encSum encSeedSchedulerFrame (encProd encSeedSchedulerFrame encScan))
    (encSilentOption (encSilentOption encAnswer))

/-- Start the requested scan if needed, or enter the deterministic skip phase. -/
@[expose] def enter {σ : Type} (start : SeedScanRequest → σ) (frame : SeedSchedulerFrame) :
    State σ :=
  if frame.needsScan then .inl (.inr (frame, start frame.request)) else .inl (.inl frame)

/-- Apply the local scheduler transition and enter its next frame or terminal state. -/
@[expose] def resume {σ : Type} (start : SeedScanRequest → σ) (frame : SeedSchedulerFrame)
    (verdict : Option ControllerVerdict) : State σ :=
  match seedSchedulerStep frame verdict with
  | none => .inr none
  | some (.inl next) => enter start next
  | some (.inr answer) => .inr (some (answer.map fun bit => ⟨frame.request.seed, bit⟩))

/-- Read a successful terminal result. The outer option is absent for a live or rejected state.
An exhausted search has a present outer option and no answer. -/
@[expose] def reply {σ : Type} : State σ → Option (Option Answer)
  | .inl _ => none
  | .inr result => result

/-- Scan the designated source and then the indexed roots on the original read-only input.
Accept when the terminal result contains a positive designated answer. -/
def machine {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) :
    NondeterministicQueryMachine (State σ) where
  init := (seedSchedulerCandidate setup 0).elim (.inr (some none)) (enter start)
  query
    | .inl (.inr (_, s)) => scan.query s
    | _ => 0
  next
    | (.inl (.inl frame), _, choice) =>
      if choice then .inr none else resume start frame none
    | (.inl (.inr (frame, s)), read, choice) =>
      if scan.halted s then
        if choice then .inr none else resume start frame (verdict s)
      else .inl (.inr (frame, scan.next (s, read, choice)))
    | (.inr result, _, _) => .inr result
  halted
    | .inl _ => false
    | .inr _ => true
  accept s := ((reply s).join.map Answer.reachable).getD false

/-- The scheduler accepts exactly a returned positive designated answer. -/
theorem machine_accept_iff {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (s : State σ) :
    (machine setup scan start verdict).accept s = true ↔
      ∃ answer, reply s = some (some answer) ∧ answer.reachable = true := by
  rcases s with _ | (_ | (_ | answer)) <;> simp [machine, reply]

/-- Changing the initial setup changes only the scheduler's entry. -/
theorem machine_withInit {σ : Type} (setup next : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) :
    (machine setup scan start verdict).withInit (machine next scan start verdict).init =
      machine next scan start verdict := by
  simp [machine, NondeterministicQueryMachine.withInit]

/-- Changing the initial setup or scan entry leaves query, halt, and acceptance unchanged. -/
theorem observations_eq {σ : Type} (setup next : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start restart : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) :
    let M := machine setup scan start verdict
    let N := machine next scan restart verdict
    M.query = N.query ∧ M.halted = N.halted ∧ M.accept = N.accept :=
  ⟨rfl, rfl, rfl⟩

attribute [local fun_prop] SeedSchedulerFrame.needsScan_budget

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Enter the skip or active phase using a shared budget for the frame and its scanner entry. -/
theorem enter_budget {α σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (encScan : σ ↪ List Bool) (start : α → SeedScanRequest → σ)
    {current : α → SeedSchedulerFrame} (hframe : ComputableInSpaceWithOutput current enc
      encSeedSchedulerFrame S)
    (hentry : ComputableInSpaceWithOutput (fun a => start a (current a).request) enc encScan S) :
    ComputableInSpaceWithOutput (fun a => enter (start a) (current a)) enc (encState encScan) S :=
  by space [enter, encState]

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Enter a skipped root or an active scan within space linear in the encoded frame. -/
theorem enter_inSpace {σ : Type} (encScan : σ ↪ List Bool) (start : SeedScanRequest → σ)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length)) :
    ComputableInSpaceWithOutput (enter start) encSeedSchedulerFrame (encState encScan)
      (fun f => (encSeedSchedulerFrame f).length) :=
  enter_budget encScan (fun _ => start) (by space) (by space)

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Initialize the scheduler within the budget of the setup and context producers.
The scan entry uses both the pending request and the prepared context. -/
theorem init_withContext_budget {α κ σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (encContext : κ ↪ List Bool) (encScan : σ ↪ List Bool) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest × κ → σ) (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start (encProd encSeedScanRequest encContext) encScan
      (fun p => (encProd encSeedScanRequest encContext p).length))
    {setup : α → SeedSearchSetup} {context : α → κ}
    (hsetup : ComputableInSpaceWithOutput setup enc encSeedSearchSetup S)
    (hcontext : ComputableInSpaceWithOutput context enc encContext S) :
    ComputableInSpaceWithOutput (fun a => (machine (setup a) scan (fun r => start (r, context a))
      verdict).init) enc (encState encScan) S :=
  budget_comp_linear (g := fun p : κ × Option SeedSchedulerFrame =>
      p.2.elim (.inr (some none)) (enter fun r => start (r, p.1)))
    (encB := encProd encContext (encSilentOption encSeedSchedulerFrame)) (encC := encState encScan)
    (by space [enter, encState])
    (budget_prod hcontext (seedSchedulerCandidate_budget hsetup (budget_const 0)))

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Construct the scheduler's initial state under the setup producer's workspace budget. -/
theorem init_budget {α σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (encScan : σ ↪ List Bool) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length))
    {setup : α → SeedSearchSetup}
      (hsetup : ComputableInSpaceWithOutput setup enc encSeedSearchSetup S) :
    ComputableInSpaceWithOutput (fun a => (machine (setup a) scan start verdict).init)
      enc (encState encScan) S :=
  init_withContext_budget encUnit encScan scan (fun p => start p.1) verdict
    (by space) hsetup (budget_const ())

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
@[local fun_prop]
private theorem resume_withContext_budget {α κ σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {encContext : κ ↪ List Bool} {encScan : σ ↪ List Bool}
    {start : SeedScanRequest × κ → σ}
    (hstart : ComputableInSpaceWithOutput start (encProd encSeedScanRequest encContext) encScan
      (fun p => (encProd encSeedScanRequest encContext p).length))
    {context : α → κ} {frame : α → SeedSchedulerFrame} {verdict : α → Option ControllerVerdict}
    (hctx : ComputableInSpaceWithOutput context enc encContext S)
    (hf : ComputableInSpaceWithOutput frame enc encSeedSchedulerFrame S)
    (hv : ComputableInSpaceWithOutput verdict enc
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict) S) :
    ComputableInSpaceWithOutput
      (fun a => resume (fun r => start (r, context a)) (frame a) (verdict a))
      enc (encState encScan) S :=
  budget_comp_linear (g := fun p : κ × SeedSchedulerFrame × Option ControllerVerdict =>
      resume (fun r => start (r, p.1)) p.2.1 p.2.2)
    (encB := encProd encContext (encProd encSeedSchedulerFrame
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)))
    (by
      have := seedSchedulerStep_inSpace
      space [resume, enter, Option.map, encState])
    (f := fun a => (context a, frame a, verdict a)) (by space)

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Resume the scheduler in workspace linear in the paired frame and optional verdict.
A completed answer keeps the seed rank from the retained frame. -/
theorem resume_inSpace {σ : Type} (encScan : σ ↪ List Bool) (start : SeedScanRequest → σ)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length)) :
    let E := encProd encSeedSchedulerFrame
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)
    ComputableInSpaceWithOutput (fun p => resume start p.1 p.2) E (encState encScan)
      (fun p => (E p).length) :=
  (resume_withContext_budget (encContext := encUnit) (encScan := encScan)
    (start := fun p => start p.1) (by space) (budget_const ()) (by space) (by space)).of_enc_eq
    fun ⟨_, _⟩ => rfl

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Query, read the phase tag or terminal reply, and test acceptance in space linear in
the encoded scheduler state. Only the active scan's query uses a supplied certificate. -/
theorem observations_inSpace {σ : Type} (encScan : σ ↪ List Bool) (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict)
    (hquery : ComputableInSpaceWithOutput scan.query encScan encNat (fun s => (encScan s).length)) :
    let E := encState encScan
    let M := machine setup scan start verdict
    ComputableInSpaceWithOutput M.query E encNat (fun s => (E s).length) ∧
      ComputableInSpaceWithOutput M.halted E encBool (fun s => (E s).length) ∧
      ComputableInSpaceWithOutput reply E (encSilentOption (encSilentOption encAnswer))
        (fun s => (E s).length) ∧
      ComputableInSpaceWithOutput M.accept E encBool (fun s => (E s).length) := by
  have : ComputableInSpaceWithOutput (fun s => (reply s).join.map Answer.reachable)
      (encState encScan) (encSilentOption encBool) (fun s => (encState encScan s).length) :=
    by space [reply, Option.join, Option.bind, Option.map, encState]
  exact ⟨by space [machine, encState], by space [machine, encState],
    by space [reply, encState], by space [machine]⟩

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput NondeterministicQueryMachine in
/-- A scheduler step uses linear workspace in its encoded state, callback context, and selector.
The context is available when a returning scan or skipped root starts a new scan. -/
theorem next_withContext_inSpace {κ σ : Type} (encContext : κ ↪ List Bool)
    (encScan : σ ↪ List Bool) (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest × κ → σ) (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start (encProd encSeedScanRequest encContext) encScan
      (fun p => (encProd encSeedScanRequest encContext p).length))
    (hhalt : ComputableInSpaceWithOutput scan.halted encScan encBool (fun s => (encScan s).length))
    (hverdict : ComputableInSpaceWithOutput verdict encScan
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)
      (fun s => (encScan s).length))
    (hnext : ComputableInSpaceWithOutput scan.next (encProd encScan encReadChoice) encScan
      (fun p => (encProd encScan encReadChoice p).length)) :
    let E := encState encScan
    let P := encProd E (encProd encContext encReadChoice)
    ComputableInSpaceWithOutput (fun (state, context, input) =>
      (machine setup scan (fun r => start (r, context)) verdict).next (state, input))
      P E (fun p => (P p).length) := by
  space [machine, encState]

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput NondeterministicQueryMachine in
/-- Forward a live scanner transition or resume its caller, using workspace linear in the
encoded scheduler state and the read and selector bits. -/
theorem next_inSpace {σ : Type} (encScan : σ ↪ List Bool) (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length))
    (hhalt : ComputableInSpaceWithOutput scan.halted encScan encBool (fun s => (encScan s).length))
    (hverdict : ComputableInSpaceWithOutput verdict encScan
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)
      (fun s => (encScan s).length))
    (hnext : ComputableInSpaceWithOutput scan.next (encProd encScan encReadChoice) encScan
      (fun p => (encProd encScan encReadChoice p).length)) :
    let E := encState encScan
    let P := encProd E encReadChoice
    ComputableInSpaceWithOutput (machine setup scan start verdict).next P E
      (fun p => (P p).length) :=
  (budget_comp_linear (next_withContext_inSpace encUnit encScan setup scan (fun p => start p.1)
      verdict (by space) hhalt hverdict hnext)
    (f := fun p => (p.1, (), p.2)) (by space)).of_enc_eq fun ⟨_, _⟩ => rfl

/-- The live callback sees the original query answer and selector, and its caller frame
is unchanged by the step. -/
theorem step_liveScan {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict)
    (w : List Bool) (frame : SeedSchedulerFrame) (s : σ) (choice : Bool)
    (hlive : scan.halted s = false) :
    (machine setup scan start verdict).step w (.inl (.inr (frame, s))) choice =
      .inl (.inr (frame, scan.step w s choice)) := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, machine, hlive]

private theorem step_haltedScan {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (input : List Bool)
    (frame : SeedSchedulerFrame) (s : σ) (selector : Bool) (hhalt : scan.halted s = true) :
    (machine setup scan start verdict).step input (.inl (.inr (frame, s))) selector =
      if selector then .inr none else resume start frame (verdict s) := by
  simp [NondeterministicQueryMachine.step, machine, hhalt]

/-- A successful first halt from an active scan consumes its parsed verdict and then
first halts from the resumed scheduler, using the parser's unmodified suffix.
The frame must request a scan, as it does when `enter` selects the active phase. -/
theorem firstHalting_scan_iff {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (w : List Bool)
    (frame : SeedSchedulerFrame) (state : σ) (bits : List Bool) (answer : Option Answer)
    (hscan : frame.needsScan = true) :
    let M := machine setup scan start verdict
    let active : State σ := .inl (.inr (frame, state))
    M.FirstHalting w bits active ∧ M.replay w bits active = .inr (some answer) ↔
      ∃ value rest, scan.readReply verdict w state bits = some (value, rest) ∧
        M.FirstHalting w rest (resume start frame (some value)) ∧
        M.replay w rest (resume start frame (some value)) = .inr (some answer) :=
  NondeterministicQueryMachine.successful_call_iff (machine setup scan start verdict) scan w
    (fun s => .inl (.inr (frame, s))) verdict (fun v => resume start frame (some v))
    (.inr none) (.inr (some answer)) rfl (by simp) (fun _ => rfl)
    (step_liveScan setup scan start verdict w frame) (fun s sel hhalt => by
      rw [step_haltedScan setup scan start verdict w frame s sel hhalt]
      cases verdict s with
      | none => simp [resume, seedSchedulerStep_noReply_of_needsScan frame hscan]
      | some _ => rfl)
    state bits

/-- The initial state enters the zero seed candidate when it exists. -/
theorem machine_init {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) :
    (machine setup scan start verdict).init =
      (seedSchedulerCandidate setup 0).elim (.inr (some none)) (enter start) := by simp [machine]

/-- The scheduler halts precisely in the terminal phase, including rejection and exhaustion. -/
theorem machine_halted {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) (state : State σ) :
    (machine setup scan start verdict).halted state = state.isRight := by
  cases state <;> rfl

/-- A successful first halt from a skipped root consumes exactly one false selector
before continuing the search. -/
theorem firstHalting_skip_iff {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (w : List Bool)
    (frame : SeedSchedulerFrame) (bits : List Bool) (answer : Option Answer) :
    let M := machine setup scan start verdict
    let skip : State σ := .inl (.inl frame)
    M.FirstHalting w bits skip ∧ M.replay w bits skip = .inr (some answer) ↔
      ∃ rest, bits = false :: rest ∧ M.FirstHalting w rest (resume start frame none) ∧
        M.replay w rest (resume start frame none) = .inr (some answer) := by
  intro M skip
  cases bits with
  | nil => simp [skip]
  | cons sel bits =>
    rw [M.firstHalting_cons_iff, M.replay_cons, show M.halted skip = false from rfl,
      show M.step w skip sel = if sel then .inr none else resume start frame none from rfl]
    cases sel <;> simp [M.replay_of_halted w (s := .inr none) rfl]

private def offset (f : SeedSchedulerFrame) : ℕ :=
  if f.answer.isSome then f.cursor + 1 else 0

private def remaining (f : SeedSchedulerFrame) : ℕ :=
  let size := f.request.setup.parameters.search
  (size.seedLimit - f.request.seed) * (size.subdivision.originalCount + 1) - offset f

private theorem offset_lt {f : SeedSchedulerFrame} (hf : f.Valid) :
    offset f < f.request.setup.parameters.search.subdivision.originalCount + 1 := by
  cases h : f.answer <;> simp only [offset, SeedSchedulerFrame.Valid, h, Option.isSome_none,
    Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at hf ⊢ <;> omega

private theorem remaining_pos {f : SeedSchedulerFrame} (hf : f.Valid) : 0 < remaining f := by
  have := Nat.mul_le_mul_right (f.request.setup.parameters.search.subdivision.originalCount + 1)
    (Nat.sub_pos_of_lt hf.seed_lt)
  have := offset_lt hf
  simp only [remaining, Nat.one_mul] at *
  omega

private theorem remaining_lt {f g : SeedSchedulerFrame} {reply : Option ControllerVerdict}
    (hf : f.Valid) (h : seedSchedulerStep f reply = some (.inl g)) :
    remaining g < remaining f := by
  obtain ⟨hg, hsetup, hprogress⟩ := seedSchedulerStep_progress hf h
  have hpos := remaining_pos hg
  simp only [remaining, hsetup] at hpos ⊢
  rcases hprogress with hseed | ⟨hseed, hcursor⟩
  · have := Nat.succ_mul .. ▸ Nat.mul_le_mul_right
      (f.request.setup.parameters.search.subdivision.originalCount + 1)
      (Nat.sub_lt_sub_left hf.seed_lt hseed)
    have := offset_lt hf
    omega
  · rw [hseed] at hpos ⊢
    cases ha : f.answer <;> cases hb : g.answer <;>
      simp only [offset, SeedSchedulerFrame.Valid, ha, hb, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false, true_and,
        false_or] at hg hcursor hpos ⊢ <;> omega

private theorem scheduler_ind {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) {Q : State σ → Prop} {P : SeedSchedulerFrame → Prop}
    (hnone : Q (.inr (some none)))
    (hsome : ∀ f, f.request.setup = setup → f.Valid → f.request.seed = 0 → P f → Q (enter start f))
    (hstep : ∀ f : SeedSchedulerFrame, f.request.setup = setup → f.Valid →
      (∀ reply g, seedSchedulerStep f reply = some (.inl g) → P g) → P f) :
    Q (machine setup scan start verdict).init := by
  rw [machine_init]
  cases hc : seedSchedulerCandidate setup 0 with
  | none => exact hnone
  | some f =>
    obtain ⟨hf, hs, hz⟩ := seedSchedulerCandidate_valid hc
    refine hsome f hs hf hz ?_
    clear hc hz
    induction hr : remaining f using Nat.strongRecOn generalizing f with
    | ind _ ih =>
      exact hstep f hs hf fun _ g hg =>
        have ⟨hv, hsame, _⟩ := seedSchedulerStep_progress hf hg
        ih _ (hr ▸ remaining_lt hf hg) g hv (hsame.trans hs) rfl

private theorem afterStep_cases {σ : Type} {start : SeedScanRequest → σ}
    {f : SeedSchedulerFrame} {Q : State σ → Prop}
    (hterm : ∀ r : Option (Option Answer),
      (∀ a, r = some (some a) → a.seed = f.request.seed) → Q (.inr r))
    (hnext : ∀ rep g, seedSchedulerStep f rep = some (.inl g) → Q (enter start g))
    (sel : Bool) (rep : Option ControllerVerdict) :
    Q (if sel then .inr none else resume start f rep) := by
  cases sel with
  | true => exact hterm none (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, resume]
    match he : seedSchedulerStep f rep with
    | none | some (.inr none) | some (.inr (some _)) => exact hterm _ (by simp)
    | some (.inl next) => exact hnext rep next he

/-- One scanner clock for each valid requested scan bounds all scheduler branches. Each
remaining seed has at most one designated frame and one frame per original root, with one
additional selector per frame for a skip or return. -/
theorem haltsWithin {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) (input : List Bool)
    (clock : ℕ)
    (hscan : ∀ frame : SeedSchedulerFrame,
      frame.request.setup = setup → frame.Valid → frame.needsScan = true →
      (scan.withInit (start frame.request)).HaltsWithin input clock) :
    (machine setup scan start verdict).HaltsWithin input
      (setup.parameters.search.seedLimit *
        ((1 + setup.parameters.search.subdivision.originalCount) * (clock + 1))) := by
  let M := machine setup scan start verdict
  refine scheduler_ind setup scan start verdict
    (Q := fun st => M.HaltsFrom input st (setup.parameters.search.seedLimit *
      ((1 + setup.parameters.search.subdivision.originalCount) * (clock + 1))))
    (P := fun f => M.HaltsFrom input (enter start f) (remaining f * (clock + 1)))
    (M.haltsFrom_of_halted input rfl _) (fun f hs _ hz h => h.mono (Nat.mul_assoc .. ▸
      Nat.mul_le_mul_right _ (by
        simpa only [remaining, hs, hz, Nat.sub_zero, Nat.add_comm 1] using Nat.sub_le _ _)))
    fun f hsetup hf ih => ?_
  have hafter := afterStep_cases (start := start) (f := f)
    (Q := fun st => M.HaltsFrom input st ((remaining f - 1) * (clock + 1)))
    (fun _ _ => M.haltsFrom_of_halted input rfl _) fun rep g he =>
      (ih rep g he).mono (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (remaining_lt hf he)))
  rw [show remaining f * (clock + 1) = clock + 1 + (remaining f - 1) * (clock + 1) by
    rw [Nat.add_comm (clock + 1), ← Nat.add_one_mul, Nat.sub_add_cancel (remaining_pos hf)], enter]
  split_ifs with hneeds
  · exact NondeterministicQueryMachine.haltsFrom_call M scan input _
      (step_liveScan setup scan start verdict input f) _ (hscan f hsetup hf hneeds) fun _ sel h =>
        (step_haltedScan setup scan start verdict input f _ sel h.1).symm ▸ hafter sel _
  · exact (M.haltsFrom_succ input (s := .inl (.inl f)) (hafter · none)).mono (by omega)

/-- Every selector prefix of the same-input scheduler, including rejecting branches,
uses at most the uniform scanner state bound plus a linear allowance for the retained
setup and frame. The scanner bound applies to valid frames that request a scan on the
original input. -/
theorem length_run_le {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (encScan : σ ↪ List Bool)
    (w : List Bool) (scanBound : ℕ)
    (hsource : setup.sourceID < setup.parameters.search.subdivision.vertexCount)
    (hroot : ∀ j < setup.parameters.search.subdivision.originalCount,
      setup.originalSourceID j < setup.parameters.search.subdivision.vertexCount)
    (hscan : ∀ f : SeedSchedulerFrame, f.request.setup = setup → f.Valid →
      f.needsScan = true → ∀ bits,
        (encScan (scan.replay w bits (start f.request))).length ≤ scanBound)
    (bits : List Bool) :
    (encState encScan ((machine setup scan start verdict).run w bits)).length ≤
      24 * (encSeedSearchSetup setup).length + scanBound + 21 := by
  let M := machine setup scan start verdict
  let P (st : State σ) :=
    (encState encScan st).length ≤ 24 * (encSeedSearchSetup setup).length + scanBound + 21
  let Q (st : State σ) := ∀ rest, P (M.replay w rest st)
  have hterm (r) (hseed : ∀ a, r = some (some a) → a.seed < setup.parameters.search.seedLimit) :
      Q (.inr r) := fun rest => by
    rw [M.replay_of_halted w rfl]
    match r with
    | none | some none => simp [P, encState]
    | some (some a) =>
      have hlength := (length_encNat_mono (hseed a rfl).le).trans <|
        (encSeedSearchSize_seedLimit_length_le _).trans <|
          (encSeedSearchParameters_search_length_le _).trans
            (encSeedSearchSetup_parameters_length_le setup)
      enc_len [P, encState, encAnswer_apply]
  refine scheduler_ind setup scan start verdict (Q := Q) (P := fun f => Q (enter start f))
    (hterm (some none) (by simp)) (fun _ _ _ _ h => h) (fun f hs hf ih rest => ?_) bits
  have hframe : (encSeedSchedulerFrame f).length ≤ 12 * (encSeedSearchSetup setup).length + 9 :=
    hs ▸ hf.length_le (hs.symm ▸ hsource) (hs.symm ▸ hroot)
  have hafter (suf) := afterStep_cases (start := start) (f := f)
    (Q := fun st => P (M.replay w suf st))
    (fun r hr => hterm r (fun a ha => hr a ha ▸ hs ▸ hf.seed_lt) suf) (ih · · · suf)
  rw [enter]
  split_ifs with hneeds
  · exact NondeterministicQueryMachine.replay_call M scan w (fun s => .inl (.inr (f, s))) P
      (step_liveScan setup scan start verdict w f) (start f.request) rest
      (by have := hscan f hs hf hneeds rest
          enc_len [P, encState]) fun _ sel suf _ h =>
        (step_haltedScan setup scan start verdict w f _ sel h.1).symm ▸ hafter suf sel _
  · cases rest with
    | nil => exact (M.replay_nil w _).symm ▸ by enc_len [P, encState]
    | cons sel suf => exact hafter suf sel none

/-- If each requested scan from a valid frame has a first-halting replay with a verdict,
the initialized scheduler has a first-halting replay with a result. The result can be a
selected seed with either decision, or exhaustion. -/
theorem exists_successful_firstHalting {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (input : List Bool)
    (hscan : ∀ f : SeedSchedulerFrame,
      f.request.setup = setup → f.Valid → f.needsScan = true →
      ∃ bits, scan.FirstHalting input bits (start f.request) ∧
        (verdict (scan.replay input bits (start f.request))).isSome) :
    let M := machine setup scan start verdict
    ∃ bits, M.FirstHalting input bits M.init ∧ (reply (M.run input bits)).isSome := by
  let M := machine setup scan start verdict
  let Q (st : State σ) := ∃ bits a, M.FirstHalting input bits st ∧
    M.replay input bits st = .inr (some a)
  have terminal (a : Option Answer) : Q (.inr (some a)) :=
    ⟨[], a, (M.firstHalting_iff_nil_of_halted input [] _ rfl).mpr rfl, M.replay_nil input _⟩
  obtain ⟨bits, _, hfirst, hreply⟩ := scheduler_ind setup scan start verdict (Q := Q)
    (P := fun f => Q (enter start f)) (terminal none) (fun _ _ _ _ h => h) fun f hs hf ih => by
      have hafter (ret) (hret : f.needsScan = true → ret.isSome) : Q (resume start f ret) := by
        obtain ⟨next | _, hstep⟩ :=
          Option.isSome_iff_exists.mp (seedSchedulerStep_isSome f ret hret)
        · simpa only [resume, hstep] using ih ret next hstep
        · simpa only [resume, hstep] using terminal _
      cases hneeds : f.needsScan with
      | true =>
        obtain ⟨pre, hfirst, hpres⟩ := hscan f hs hf hneeds
        obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hpres
        obtain ⟨rest, a, hsuf⟩ := hafter (some val) (fun _ => rfl)
        exact ⟨pre ++ false :: rest, a, by
          simpa only [enter, hneeds, ↓reduceIte] using
            (firstHalting_scan_iff setup scan start verdict input f _ _ a hneeds).mpr ⟨val, rest,
              (scan.readReply_iff verdict input _ _ _ _).mpr ⟨pre, rfl, hfirst, hval⟩, hsuf⟩⟩
      | false =>
        obtain ⟨rest, a, hsuf⟩ := hafter none (by simp [hneeds])
        exact ⟨false :: rest, a, by
          simpa only [enter, hneeds, Bool.false_eq_true, ↓reduceIte] using
            (firstHalting_skip_iff setup scan start verdict input f _ a).mpr ⟨rest, rfl, hsuf⟩⟩
  exact ⟨bits, hfirst, show (reply (M.replay input bits M.init)).isSome = true from hreply ▸ rfl⟩

end Cslib.Complexity.STCON.SeedSchedulerMachine
