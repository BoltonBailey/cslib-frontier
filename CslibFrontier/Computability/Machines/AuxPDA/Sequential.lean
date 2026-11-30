/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.Counting

/-!
# Sequencing and repeating counting auxiliary pushdown automata

Run the second phase on the exact tapes and stack left by the first phase. The first phase's
halting transition transfers control directly to the second, preserving its occurrence index.
A guarded loop uses the same occurrence indices within each iteration, with one transition
per guard visit. A decreasing rank supplies a single clock for all branches.
-/

@[expose] public section

namespace Turing.CountingAuxPDA

variable {k : ℕ} {Symbol StackSym First Second : Type*} {input : List Symbol}

private theorem step?_map_actions
    (source : CountingAuxPDA k Symbol StackSym First)
    (target : CountingAuxPDA k Symbol StackSym Second)
    (embed : AuxPDA.Cfg k Symbol StackSym First input → AuxPDA.Cfg k Symbol StackSym Second input)
    (lift : AuxPDA.Action k Symbol StackSym First → AuxPDA.Action k Symbol StackSym Second)
    (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (actions_eq : target.actions (embed cfg) = (source.actions cfg).map lift)
    (apply_eq : ∀ act, (lift act).apply? (embed cfg) = (act.apply? cfg).map embed)
    (i : ℕ) :
    target.step? (embed cfg) i = (source.step? cfg i).map embed := by
  simp only [step?, actions_eq, List.getElem?_map, Option.bind_map]
  cases (source.actions cfg)[i]? with
  | none => rfl
  | some act => exact apply_eq act

private theorem runBranch_map_of_live
    (source : CountingAuxPDA k Symbol StackSym First)
    (target : CountingAuxPDA k Symbol StackSym Second)
    (embed : AuxPDA.Cfg k Symbol StackSym First input → AuxPDA.Cfg k Symbol StackSym Second input)
    (step_eq : ∀ cfg, ¬ cfg.Halted → ∀ i, target.step? (embed cfg) i =
      (source.step? cfg i).map embed)
    {cfg out : AuxPDA.Cfg k Symbol StackSym First input} {indices : List ℕ}
    (hr : source.runBranch cfg indices = some out) :
    target.runBranch (embed cfg) indices = some (embed out) := by
  induction indices generalizing cfg with
  | nil =>
    exact congrArg (some ∘ embed) (Option.some.inj hr)
  | cons i rest ih =>
    obtain ⟨next, hs, ht⟩ := Option.bind_eq_some_iff.mp hr
    have live : ¬ cfg.Halted := fun hh => by simp [source.step?_of_halted hh] at hs
    simp only [runBranch_cons, step_eq cfg live, hs, Option.map_some, Option.bind_some]
    exact ih ht

private theorem haltsWithin_map_actions
    (source : CountingAuxPDA k Symbol StackSym First)
    (target : CountingAuxPDA k Symbol StackSym Second)
    (embed : AuxPDA.Cfg k Symbol StackSym First input → AuxPDA.Cfg k Symbol StackSym Second input)
    (lift : AuxPDA.Action k Symbol StackSym First → AuxPDA.Action k Symbol StackSym Second)
    (actions_eq : ∀ cfg, ¬ cfg.Halted → target.actions (embed cfg) = (source.actions cfg).map lift)
    (apply_eq : ∀ cfg act, (lift act).apply? (embed cfg) = (act.apply? cfg).map embed)
    {cfg : AuxPDA.Cfg k Symbol StackSym First input} {fuel bound : ℕ}
    (h : source.HaltsWithin fuel cfg)
    (hcontinuation : ∀ indices out, source.runBranch cfg indices = some out →
      out.Halted → target.HaltsWithin bound (embed out)) :
    target.HaltsWithin (fuel + bound) (embed cfg) := by
  induction h with
  | @halt fuel cfg hh =>
    exact (hcontinuation [] cfg rfl hh).mono (Nat.le_add_left _ _)
  | @step fuel cfg hnonempty hvalid hnext ih =>
    have hlive : ¬ cfg.Halted := fun hh => hnonempty (source.actions_of_halted hh)
    have ha := actions_eq cfg hlive
    have hlen : (target.actions (embed cfg)).length = (source.actions cfg).length := by simp [ha]
    rw [Nat.succ_add]
    refine .step (by simpa only [ha, ne_eq, List.map_eq_nil_iff] using hnonempty) ?_ ?_
    · intro i
      have hv := hvalid (i.cast hlen)
      simpa only [ha, List.getElem_map, Fin.val_cast, apply_eq, Option.isSome_map] using hv
    · intro i next hstep
      have hmap : (((source.actions cfg)[(i.cast hlen).val]).apply? cfg).map embed =
          some next := by
        simpa only [ha, List.getElem_map, Fin.val_cast, apply_eq] using hstep
      obtain ⟨next', hn, rfl⟩ := Option.map_eq_some_iff.mp hmap
      refine ih (i.cast hlen) next' hn fun indices out hr hh => ?_
      have hstep' := (source.step?_eq_some_iff cfg next' i.val).mpr ⟨(i.cast hlen).isLt, hn⟩
      exact hcontinuation (i.val :: indices) out (by simp [runBranch_cons, hstep', hr]) hh

private theorem unique_complete_prefix
    (source : CountingAuxPDA k Symbol StackSym First)
    (target : CountingAuxPDA k Symbol StackSym Second)
    (embed : AuxPDA.Cfg k Symbol StackSym First input → AuxPDA.Cfg k Symbol StackSym Second input)
    (embed_live : ∀ cfg, ¬ (embed cfg).Halted)
    (step_eq : ∀ cfg, ¬ cfg.Halted → ∀ i, target.step? (embed cfg) i =
      (source.step? cfg i).map embed)
    (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (final : AuxPDA.Cfg k Symbol StackSym Second input) (hf : final.Halted)
    (indices : List ℕ) (hr : target.runBranch (embed cfg) indices = some final) :
    ∃! before : List ℕ, ∃ middle after,
      indices = before ++ after ∧ source.runBranch cfg before = some middle ∧ middle.Halted ∧
        target.runBranch (embed middle) after = some final := by
  induction indices generalizing cfg with
  | nil =>
    obtain rfl : embed cfg = final := Option.some.inj hr
    exact (embed_live cfg hf).elim
  | cons i rest ih =>
    by_cases hhalt : cfg.Halted
    · refine ⟨[], ⟨cfg, i :: rest, rfl, rfl, hhalt, hr⟩, ?_⟩
      rintro before ⟨middle, after, _, hb, _, _⟩
      by_contra hnonempty
      simp [source.runBranch_of_halted hhalt, hnonempty] at hb
    · simp only [runBranch_cons, step_eq cfg hhalt] at hr
      cases hs : source.step? cfg i with
      | none => simp [hs] at hr
      | some next =>
        obtain ⟨before, ⟨middle, after, ht, hb, hm, ha⟩, hu⟩ :=
          ih next (by simpa only [hs, Option.map_some, Option.bind_some] using hr)
        refine ⟨i :: before, ⟨middle, after, congrArg (i :: ·) ht, ?_, hm, ha⟩, ?_⟩
        · simp [runBranch_cons, hs, hb]
        · rintro other ⟨out, suffix, he, hbefore, hout, hafter⟩
          cases other with
          | nil =>
            have he' : cfg = out := Option.some.inj hbefore
            exact (hhalt (he' ▸ hout)).elim
          | cons j tail =>
            obtain ⟨rfl, ht⟩ := List.cons.inj he
            have hb' : source.runBranch next tail = some out := by
              simpa only [runBranch_cons, hs, Option.bind_some] using hbefore
            rw [hu tail ⟨out, suffix, ht, hb', hout, hafter⟩]

namespace Sequential

/-- A first-phase configuration, dispatching its halt to the second phase. -/
def left (second : CountingAuxPDA k Symbol StackSym Second)
    (cfg : AuxPDA.Cfg k Symbol StackSym First input) :
    AuxPDA.Cfg k Symbol StackSym (First ⊕ Second) input :=
  ⟨cfg.tapes.mapState (fun q => some (q.elim (.inr second.q₀) .inl)), cfg.stack⟩

/-- The second phase starts on the complete state of the tapes and stack left by the first. -/
def start (second : CountingAuxPDA k Symbol StackSym Second)
    (cfg : AuxPDA.Cfg k Symbol StackSym First input) :
    AuxPDA.Cfg k Symbol StackSym Second input :=
  ⟨cfg.tapes.withState (some second.q₀), cfg.stack⟩

/-- A second-phase configuration embedded in the combined control states. -/
def right (cfg : AuxPDA.Cfg k Symbol StackSym Second input) :
    AuxPDA.Cfg k Symbol StackSym (First ⊕ Second) input :=
  ⟨cfg.tapes.mapState (Option.map .inr), cfg.stack⟩

/-- Redirect a first-phase halt to the entry of the second phase. -/
private def leftAction (next : Second) (act : AuxPDA.Action k Symbol StackSym First) :
    AuxPDA.Action k Symbol StackSym (First ⊕ Second) :=
  ⟨{act.tape with state := some (act.tape.state.elim (.inr next) .inl)}, act.stackOp⟩

/-- Embed an action from the second phase, preserving halting. -/
private def rightAction (act : AuxPDA.Action k Symbol StackSym Second) :
    AuxPDA.Action k Symbol StackSym (First ⊕ Second) :=
  ⟨{act.tape with state := act.tape.state.map .inr}, act.stackOp⟩

theorem left_halted (second : CountingAuxPDA k Symbol StackSym Second)
    (cfg : AuxPDA.Cfg k Symbol StackSym First input) (h : cfg.Halted) :
    left second cfg = right (start second cfg) := by
  simp [left, right, start, Cfg.mapState, Cfg.withState, show cfg.tapes.state = none from h]

end Sequential

open Sequential

/-- Sequence two counting phases while retaining tapes, stack and occurrence order. -/
@[no_expose]
def seq (first : CountingAuxPDA k Symbol StackSym First)
    (second : CountingAuxPDA k Symbol StackSym Second) :
    CountingAuxPDA k Symbol StackSym (First ⊕ Second) where
  q₀ := .inl first.q₀
  tr q inp work top := match q with
    | .inl q => (first.tr q inp work top).map (leftAction second.q₀)
    | .inr q => (second.tr q inp work top).map rightAction

variable (first : CountingAuxPDA k Symbol StackSym First)
  (second : CountingAuxPDA k Symbol StackSym Second)

/-- A sequence enters the first machine's initial state. -/
@[simp] theorem seq_q₀ : (first.seq second).q₀ = .inl first.q₀ := by simp [seq]

/-- Sequencing preserves the property that at most one occurrence is offered at each step. -/
theorem seq_actions_length_le_one
    (hfirst : ∀ cfg : AuxPDA.Cfg k Symbol StackSym First input, (first.actions cfg).length ≤ 1)
    (hsecond : ∀ cfg : AuxPDA.Cfg k Symbol StackSym Second input, (second.actions cfg).length ≤ 1)
    (cfg : AuxPDA.Cfg k Symbol StackSym (First ⊕ Second) input) :
    ((first.seq second).actions cfg).length ≤ 1 := by
  rcases hs : cfg.tapes.state with _ | (q | q)
  · simp [actions, hs]
  · have h := hfirst ⟨cfg.tapes.withState (some q), cfg.stack⟩
    simp only [actions, hs, seq, Cfg.withState, List.length_map] at h ⊢
    exact h
  · have h := hsecond ⟨cfg.tapes.withState (some q), cfg.stack⟩
    simp only [actions, hs, seq, Cfg.withState, List.length_map] at h ⊢
    exact h

namespace Sequential

private theorem actions_left (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (h : ¬ cfg.Halted) :
    (first.seq second).actions (left second cfg) = (first.actions cfg).map
      (leftAction second.q₀) := by
  cases hs : cfg.tapes.state with
  | none => exact (h hs).elim
  | some q =>
    have hl : (left second cfg).tapes.state = some (.inl q) := by simp [left, Cfg.mapState, hs]
    rw [actions, actions, hl, hs]
    rfl

private theorem actions_right (cfg : AuxPDA.Cfg k Symbol StackSym Second input) :
    (first.seq second).actions (right cfg) = (second.actions cfg).map
      (rightAction (First := First)) := by
  cases hs : cfg.tapes.state with
  | none => simp [actions, right, Cfg.mapState, hs]
  | some q =>
    have hr : (right (First := First) cfg).tapes.state = some (.inr q) := by
      simp [right, Cfg.mapState, hs]
    rw [actions, actions, hr, hs]
    rfl

private theorem apply_leftAction (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (act : AuxPDA.Action k Symbol StackSym First) :
    (leftAction second.q₀ act).apply? (left second cfg) =
      (act.apply? cfg).map (left second) := by
  unfold AuxPDA.Action.apply?
  change ((act.stackOp.apply? cfg.stack).map _) = _
  cases act.stackOp.apply? cfg.stack <;> rfl

private theorem apply_rightAction (cfg : AuxPDA.Cfg k Symbol StackSym Second input)
    (act : AuxPDA.Action k Symbol StackSym Second) :
    (rightAction (First := First) act).apply? (right cfg) = (act.apply? cfg).map right := by
  unfold AuxPDA.Action.apply?
  change ((act.stackOp.apply? cfg.stack).map _) = _
  cases act.stackOp.apply? cfg.stack <;> rfl

private theorem step_left (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (h : ¬ cfg.Halted) (i : ℕ) :
    (first.seq second).step? (left second cfg) i =
      (first.step? cfg i).map (left second) :=
  step?_map_actions first (first.seq second) (left second) (leftAction second.q₀)
    cfg (actions_left first second cfg h) (apply_leftAction second cfg) i

private theorem step_right (cfg : AuxPDA.Cfg k Symbol StackSym Second input) (i : ℕ) :
    (first.seq second).step? (right cfg) i = (second.step? cfg i).map right :=
  step?_map_actions second (first.seq second) right (rightAction (First := First))
    cfg (actions_right first second cfg) (apply_rightAction cfg) i

private theorem runBranch_left {cfg final : AuxPDA.Cfg k Symbol StackSym First input}
    {indices : List ℕ} (h : first.runBranch cfg indices = some final) :
    (first.seq second).runBranch (left second cfg) indices = some (left second final) :=
  runBranch_map_of_live first (first.seq second) (left second) (step_left first second) h

/-- A trace in the right phase has the same effect as running the second machine alone. -/
theorem runBranch_right (cfg : AuxPDA.Cfg k Symbol StackSym Second input) (indices : List ℕ) :
    (first.seq second).runBranch (right cfg) indices =
      (second.runBranch cfg indices).map right := by
  induction indices generalizing cfg with
  | nil => rfl
  | cons i rest ih =>
    simp only [runBranch_cons, step_right first second]
    cases second.step? cfg i <;> simp [ih]

/-- Concatenating the phase traces runs both phases with no added occurrence at handoff. -/
theorem runBranch_append {cfg middle : AuxPDA.Cfg k Symbol StackSym First input}
    {final : AuxPDA.Cfg k Symbol StackSym Second input} {before after : List ℕ}
    (hfirst : first.runBranch cfg before = some middle) (hhalt : middle.Halted)
    (hsecond : second.runBranch (start second middle) after = some final) :
    (first.seq second).runBranch (left second cfg) (before ++ after) = some (right final) := by
  rw [CountingAuxPDA.runBranch_append, runBranch_left first second hfirst, Option.bind_some,
    left_halted second middle hhalt, runBranch_right first second, hsecond, Option.map_some]

private theorem right_injective :
    Function.Injective (right (k := k) (Symbol := Symbol) (StackSym := StackSym)
      (First := First) (Second := Second) (input := input)) := by
  intro cfg next h
  have ht := congrArg AuxPDA.Cfg.tapes h
  have hs := congrArg Cfg.state ht
  have hstate : cfg.tapes.state = next.tapes.state :=
    Option.map_injective Sum.inr_injective hs
  have hpos := congrArg Cfg.inputPos ht
  have htapes := congrArg Cfg.workTapes ht
  have hheads := congrArg Cfg.workTapePos ht
  have hout := congrArg Cfg.output ht
  have hstack := congrArg AuxPDA.Cfg.stack h
  exact AuxPDA.Cfg.ext (Cfg.ext hstate hpos htapes hheads hout) hstack

/-- A complete composite trace splits uniquely at the first phase's halting transition.
The prefix determines the intermediate configuration, and removing it determines the suffix. -/
theorem runBranch_eq_some_iff_unique_prefix
    (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (final : AuxPDA.Cfg k Symbol StackSym Second input) (hfinal : final.Halted)
    (indices : List ℕ) :
    (first.seq second).runBranch (left second cfg) indices = some (right final) ↔
      ∃! before : List ℕ, ∃ middle after,
        indices = before ++ after ∧ first.runBranch cfg before = some middle ∧ middle.Halted ∧
          second.runBranch (start second middle) after = some final := by
  constructor
  · intro h
    have hlive (c : AuxPDA.Cfg k Symbol StackSym First input) : ¬ (left second c).Halted := by
      intro hh
      change some _ = none at hh
      contradiction
    have hs := unique_complete_prefix first (first.seq second) (left second)
      hlive (step_left first second) cfg (right final)
      (by
        have hh : final.tapes.state = none := hfinal
        change (right final).tapes.state = none
        simp [right, Cfg.mapState, hh]) indices h
    refine (existsUnique_congr fun before => ?_).mp hs
    apply exists_congr
    intro middle
    apply exists_congr
    intro after
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hm => ?_
    rw [left_halted second middle hm, runBranch_right first second, Option.map_eq_some_iff]
    exact ⟨fun ⟨_, hr, he⟩ => right_injective he ▸ hr, fun hr => ⟨final, hr, rfl⟩⟩
  · rintro ⟨before, ⟨middle, after, rfl, hfirst, hm, hsecond⟩, -⟩
    exact runBranch_append first second hfirst hm hsecond

/-- The second phase keeps its original all-branches clock in the combined machine. -/
theorem haltsWithin_right {cfg : AuxPDA.Cfg k Symbol StackSym Second input} {fuel : ℕ}
    (h : second.HaltsWithin fuel cfg) :
    (first.seq second).HaltsWithin fuel (right cfg) := by
  suffices (first.seq second).HaltsWithin (fuel + 0) (right cfg) from this
  refine haltsWithin_map_actions second (first.seq second) right rightAction
    (fun c _ => actions_right first second c) (fun c act => apply_rightAction c act) h ?_
  intro _ out _ hh
  have he : out.tapes.state = none := hh
  exact .halt (by change (right out).tapes.state = none; simp [right, Cfg.mapState, he])

/-- A uniform bound on each reachable continuation gives the sum of the phase clocks. -/
theorem haltsWithin_left {cfg : AuxPDA.Cfg k Symbol StackSym First input} {fuel bound : ℕ}
    (h : first.HaltsWithin fuel cfg)
    (hcontinuation : ∀ indices middle, first.runBranch cfg indices = some middle →
      middle.Halted → second.HaltsWithin bound (start second middle)) :
    (first.seq second).HaltsWithin (fuel + bound) (left second cfg) := by
  refine haltsWithin_map_actions first (first.seq second) (left second) (leftAction second.q₀)
    (actions_left first second) (apply_leftAction second) h ?_
  intro indices middle hr hh
  rw [left_halted second middle hh]
  exact haltsWithin_right first second (hcontinuation indices middle hr hh)

end Sequential

section Loop

variable {State : Type*}
variable (body : CountingAuxPDA k Symbol StackSym State)
  (guard : Option Symbol → (Fin k → Option Symbol) → Option StackSym → Bool)

namespace Loop

/-- Interpret the guard at the local view of a configuration. -/
def test (guard : Option Symbol → (Fin k → Option Symbol) → Option StackSym → Bool)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) : Bool :=
  guard cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym

/-- A body configuration in the loop. A halted body returns to the guard state. -/
private def embed (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    AuxPDA.Cfg k Symbol StackSym (Option State) input :=
  ⟨cfg.tapes.mapState some, cfg.stack⟩

/-- Position the loop's control at the guard while preserving all tapes and the stack. -/
def check (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    AuxPDA.Cfg k Symbol StackSym (Option State) input :=
  ⟨cfg.tapes.withState (some none), cfg.stack⟩

/-- Enter the body with a fresh control state and the existing tapes and stack. -/
def enter (body : CountingAuxPDA k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    AuxPDA.Cfg k Symbol StackSym State input :=
  ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩

/-- The halted loop configuration, retaining all data from the last iteration. -/
def finish (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    AuxPDA.Cfg k Symbol StackSym (Option State) input :=
  ⟨cfg.tapes.withState none, cfg.stack⟩

/-- Embed a body action, returning a halt to the loop guard. -/
private def liftAction (act : AuxPDA.Action k Symbol StackSym State) :
    AuxPDA.Action k Symbol StackSym (Option State) :=
  ⟨{act.tape with state := some act.tape.state}, act.stackOp⟩

end Loop

/-- Execute a counting phase while a test of the current local view is true. Each guard visit
uses one deterministic transition. The body returns directly to the guard when it halts. -/
@[no_expose]
def repeatWhile : CountingAuxPDA k Symbol StackSym (Option State) where
  q₀ := none
  tr q inp work top := match q with
    | none =>
      [⟨⟨0, fun _ => (none, 0), none, if guard inp work top then some (some body.q₀) else none⟩,
        .stay⟩]
    | some state => (body.tr state inp work top).map Loop.liftAction

/-- The loop begins by checking the guard. -/
@[simp] theorem repeatWhile_q₀ : (body.repeatWhile guard).q₀ = none := by simp [repeatWhile]

namespace Loop

private theorem actions_check (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    (body.repeatWhile guard).actions (check cfg) =
      [⟨⟨0, fun _ => (none, 0), none, if test guard cfg then some (some body.q₀) else none⟩,
        .stay⟩] := rfl

private theorem actions_embed (cfg : AuxPDA.Cfg k Symbol StackSym State input)
    (live : ¬ cfg.Halted) :
    (body.repeatWhile guard).actions (embed cfg) = (body.actions cfg).map liftAction := by
  cases hs : cfg.tapes.state with
  | none => exact (live hs).elim
  | some q =>
    have he : (embed cfg).tapes.state = some (some q) := by simp [embed, Cfg.mapState, hs]
    rw [actions, actions, he, hs]
    rfl

private theorem apply_liftAction (act : AuxPDA.Action k Symbol StackSym State)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    (liftAction act).apply? (embed cfg) = (act.apply? cfg).map embed := by
  unfold AuxPDA.Action.apply?
  change ((act.stackOp.apply? cfg.stack).map _) = _
  cases act.stackOp.apply? cfg.stack <;> rfl

private theorem step_embed (cfg : AuxPDA.Cfg k Symbol StackSym State input)
    (live : ¬ cfg.Halted) (i : ℕ) :
    (body.repeatWhile guard).step? (embed cfg) i = (body.step? cfg i).map embed :=
  step?_map_actions body (body.repeatWhile guard) embed liftAction cfg
    (actions_embed body guard cfg live) (fun act => apply_liftAction act cfg) i

private theorem step_check (cfg : AuxPDA.Cfg k Symbol StackSym State input) :
    (body.repeatWhile guard).step? (check cfg) 0 =
      some (if test guard cfg then embed (enter body cfg) else finish cfg) := by
  rw [step?, actions_check]
  cases ht : test guard cfg <;>
    simp [AuxPDA.Action.apply?, Turing.Action.apply, embed, enter, finish, check,
      Cfg.mapState, Cfg.withState]

private theorem embed_halted (cfg : AuxPDA.Cfg k Symbol StackSym State input) (hh : cfg.Halted) :
    embed cfg = check cfg := by
  simp [embed, check, Cfg.mapState, Cfg.withState, show cfg.tapes.state = none from hh]

private theorem runBranch_embed {cfg out : AuxPDA.Cfg k Symbol StackSym State input}
    {indices : List ℕ} (hr : body.runBranch cfg indices = some out) :
    (body.repeatWhile guard).runBranch (embed cfg) indices = some (embed out) :=
  runBranch_map_of_live body (body.repeatWhile guard) embed (step_embed body guard) hr

/-- A true guard, one complete body trace, and a suffix execute as consecutive portions of
the loop trace. The guard uses occurrence zero and body occurrence indices are unchanged. -/
theorem runBranch_iteration {cfg middle : AuxPDA.Cfg k Symbol StackSym State input}
    {indices : List ℕ} (htrue : test guard cfg = true)
    (hr : body.runBranch (enter body cfg) indices = some middle) (hh : middle.Halted)
    (suffix : List ℕ) :
    (body.repeatWhile guard).runBranch (check cfg) (0 :: (indices ++ suffix)) =
      (body.repeatWhile guard).runBranch (check middle) suffix := by
  simp only [runBranch_cons, step_check, htrue, ite_true, Option.bind_some]
  rw [CountingAuxPDA.runBranch_append, runBranch_embed body guard hr, Option.bind_some,
    embed_halted middle hh]

/-- A false guard halts in a single zero-labelled transition. -/
theorem runBranch_done (cfg : AuxPDA.Cfg k Symbol StackSym State input)
    (hfalse : test guard cfg = false) :
    (body.repeatWhile guard).runBranch (check cfg) [0] = some (finish cfg) := by
  simp [runBranch_cons, step_check, hfalse]

private theorem step_check_succ (cfg : AuxPDA.Cfg k Symbol StackSym State input) (i : ℕ) :
    (body.repeatWhile guard).step? (check cfg) (i + 1) = none := by
  simp [step?, actions_check]

/-- With a true guard, a halting loop trace starts with the guard occurrence and uniquely
splits into a complete body trace followed by the remainder of the loop. -/
theorem runBranch_eq_some_iff_of_test_true
    (cfg : AuxPDA.Cfg k Symbol StackSym State input)
    (final : AuxPDA.Cfg k Symbol StackSym (Option State) input) (hf : final.Halted)
    (indices : List ℕ) (ht : test guard cfg = true) :
    (body.repeatWhile guard).runBranch (check cfg) indices = some final ↔
      ∃! before : List ℕ, ∃ middle after,
        indices = 0 :: (before ++ after) ∧
          body.runBranch (enter body cfg) before = some middle ∧ middle.Halted ∧
          (body.repeatWhile guard).runBranch (check middle) after = some final := by
  constructor
  · intro hr
    cases indices with
    | nil =>
      obtain rfl : check cfg = final := Option.some.inj hr
      change some none = none at hf
      contradiction
    | cons i rest =>
      cases i with
      | succ i => simp [runBranch_cons, step_check_succ] at hr
      | zero =>
        simp only [runBranch_cons, step_check body guard, ht, ite_true, Option.bind_some] at hr
        have hlive (c : AuxPDA.Cfg k Symbol StackSym State input) : ¬ (embed c).Halted := by
          intro hh
          change some _ = none at hh
          contradiction
        have hs := unique_complete_prefix body (body.repeatWhile guard) embed
          hlive (step_embed body guard) (enter body cfg) final hf rest hr
        simp only [List.cons.injEq, true_and]
        refine (existsUnique_congr fun before => ?_).mp hs
        apply exists_congr
        intro middle
        apply exists_congr
        intro after
        exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hm => by
          rw [embed_halted middle hm]
  · rintro ⟨before, ⟨middle, after, rfl, hb, hm, ha⟩, -⟩
    rw [runBranch_iteration body guard ht hb hm, ha]

/-- With a false guard, the unique complete trace is the closing zero-labelled test. -/
theorem runBranch_eq_some_iff_of_test_false
    (cfg : AuxPDA.Cfg k Symbol StackSym State input)
    (final : AuxPDA.Cfg k Symbol StackSym (Option State) input) (hf : final.Halted)
    (indices : List ℕ) (ht : test guard cfg = false) :
    (body.repeatWhile guard).runBranch (check cfg) indices = some final ↔
      indices = [0] ∧ final = finish cfg := by
  constructor
  · intro hr
    cases indices with
    | nil =>
      obtain rfl : check cfg = final := Option.some.inj hr
      change some none = none at hf
      contradiction
    | cons i rest =>
      cases i with
      | succ i => simp [runBranch_cons, step_check_succ] at hr
      | zero =>
        have hstop : (finish cfg).Halted := rfl
        simp only [runBranch_cons, step_check body guard, ht, Bool.false_eq_true, ite_false,
          Option.bind_some, (body.repeatWhile guard).runBranch_of_halted hstop] at hr
        split at hr
        · rename_i he
          subst rest
          exact ⟨rfl, (Option.some.inj hr).symm⟩
        · contradiction
  · rintro ⟨rfl, rfl⟩
    exact runBranch_done body guard cfg ht

private theorem haltsWithin_check (cfg : AuxPDA.Cfg k Symbol StackSym State input)
    (fuel : ℕ)
    (h : (body.repeatWhile guard).HaltsWithin fuel
      (if test guard cfg then embed (enter body cfg) else finish cfg)) :
    (body.repeatWhile guard).HaltsWithin (fuel + 1) (check cfg) := by
  obtain ⟨_, hstep⟩ := ((body.repeatWhile guard).step?_eq_some_iff _ _ _).mp
    (step_check body guard cfg)
  have hzero (i : Fin ((body.repeatWhile guard).actions (check cfg)).length) : i.val = 0 := by
    have hi := i.isLt
    simp [actions_check] at hi
    omega
  refine .step (by simp [actions_check]) ?_ ?_
  · intro i
    simp only [hzero i, hstep, Option.isSome_some]
  · intro i next hnext
    simp only [hzero i, hstep, Option.some.injEq] at hnext
    exact hnext ▸ h

private theorem haltsWithin_embed {cfg : AuxPDA.Cfg k Symbol StackSym State input}
    {fuel bound : ℕ} (h : body.HaltsWithin fuel cfg)
    (hcontinuation : ∀ indices middle, body.runBranch cfg indices = some middle →
      middle.Halted → (body.repeatWhile guard).HaltsWithin bound (check middle)) :
    (body.repeatWhile guard).HaltsWithin (fuel + bound) (embed cfg) := by
  refine haltsWithin_map_actions body (body.repeatWhile guard) embed liftAction
    (actions_embed body guard) (fun c act => apply_liftAction act c) h ?_
  intro indices out hr hh
  rw [embed_halted out hh]
  exact hcontinuation indices out hr hh

/-- If every complete iteration decreases a natural rank, the loop halts within
`rank cfg * (bound + 1) + 1` steps. Each iteration is charged one guard transition,
and the last step checks the false guard. The invariant holds at every guard visit. -/
theorem haltsWithin_of_rank
    (valid : AuxPDA.Cfg k Symbol StackSym State input → Prop)
    (rank : AuxPDA.Cfg k Symbol StackSym State input → ℕ) (bound : ℕ)
    (hbody : ∀ cfg, valid cfg → test guard cfg = true →
      body.HaltsWithin bound (enter body cfg))
    (hdecrease : ∀ cfg, valid cfg → test guard cfg = true → ∀ indices out,
      body.runBranch (enter body cfg) indices = some out → out.Halted →
        valid out ∧ rank out < rank cfg)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (hcfg : valid cfg) :
    (body.repeatWhile guard).HaltsWithin (rank cfg * (bound + 1) + 1) (check cfg) := by
  generalize hn : rank cfg = n
  induction n using Nat.strong_induction_on generalizing cfg with
  | ind n ih =>
    cases ht : test guard cfg with
    | false =>
      have hh : (body.repeatWhile guard).HaltsWithin 0 (finish cfg) := .halt rfl
      exact (haltsWithin_check body guard cfg 0 (by simpa only [ht, Bool.false_eq_true,
        ite_false] using hh)).mono (Nat.le_add_left _ _)
    | true =>
      have hclock := hbody cfg hcfg ht
      obtain ⟨trace, hTrace⟩ := hclock.branches_nonempty
      obtain ⟨_, out, hRun, hHalt⟩ := (mem_branches_iff _ _ _ _).mp hTrace
      have hDecrease := (hdecrease cfg hcfg ht trace out hRun hHalt).2
      have hnonzero : 0 < n := hn ▸ (Nat.zero_le (rank out)).trans_lt hDecrease
      have hnext (indices : List ℕ) (out : AuxPDA.Cfg k Symbol StackSym State input)
          (hr : body.runBranch (enter body cfg) indices = some out) (hh : out.Halted) :
          (body.repeatWhile guard).HaltsWithin ((n - 1) * (bound + 1) + 1) (check out) := by
        obtain ⟨hout, hd⟩ := hdecrease cfg hcfg ht indices out hr hh
        exact (ih _ (hn ▸ hd) out hout rfl).mono (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (by omega)) _)
      have hb := haltsWithin_embed body guard hclock hnext
      have htotal := haltsWithin_check body guard cfg _ (by simpa only [ht, ite_true] using hb)
      have hmul : n * (bound + 1) = (n - 1) * (bound + 1) + (bound + 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.add_mul, Nat.one_mul]
      convert htotal using 1
      omega

end Loop

end Loop

end Turing.CountingAuxPDA
