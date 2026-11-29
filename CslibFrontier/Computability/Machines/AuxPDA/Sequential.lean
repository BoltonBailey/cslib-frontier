/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.Counting

/-!
# Sequencing counting auxiliary pushdown automata

Run the second phase on the exact tapes and stack left by the first phase. The first phase's
halting transition transfers control directly to the second, preserving its occurrence index.
This is the auxiliary-stack analogue of the sequential multi-tape machine construction.
-/

@[expose] public section

namespace Turing.CountingAuxPDA

variable {k : ℕ} {Symbol StackSym First Second : Type*} {input : List Symbol}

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
      (first.step? cfg i).map (left second) := by
  simp only [step?, actions_left first second cfg h, List.getElem?_map, Option.bind_map]
  cases (first.actions cfg)[i]? with
  | none => rfl
  | some act => exact apply_leftAction second cfg act

private theorem step_right (cfg : AuxPDA.Cfg k Symbol StackSym Second input) (i : ℕ) :
    (first.seq second).step? (right cfg) i = (second.step? cfg i).map right := by
  simp only [step?, actions_right first second cfg, List.getElem?_map, Option.bind_map]
  cases (second.actions cfg)[i]? with
  | none => rfl
  | some act => exact apply_rightAction cfg act

private theorem runBranch_left {cfg final : AuxPDA.Cfg k Symbol StackSym First input}
    {indices : List ℕ} (h : first.runBranch cfg indices = some final) :
    (first.seq second).runBranch (left second cfg) indices = some (left second final) := by
  induction indices generalizing cfg with
  | nil =>
    exact congrArg (some ∘ left second) (Option.some.inj h)
  | cons i rest ih =>
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
    have hlive : ¬ cfg.Halted := fun hh => by simp [first.step?_of_halted hh] at hstep
    simp only [runBranch_cons, step_left first second cfg hlive, hstep, Option.map_some,
      Option.bind_some]
    exact ih hrest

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
    induction indices generalizing cfg with
    | nil =>
      have he := congrArg (fun c => c.map AuxPDA.Cfg.tapes |>.map Cfg.state) h
      change some (left second cfg).tapes.state = some (right final).tapes.state at he
      cases hs : cfg.tapes.state <;>
        simp [left, right, Cfg.mapState, hs, show final.tapes.state = none from hfinal] at he
    | cons i rest ih =>
      by_cases hhalt : cfg.Halted
      · rw [left_halted second cfg hhalt, runBranch_right first second,
          Option.map_eq_some_iff] at h
        obtain ⟨output, hrun, he⟩ := h
        obtain rfl := right_injective he
        refine ⟨[], ⟨cfg, i :: rest, rfl, rfl, hhalt, hrun⟩, ?_⟩
        rintro before ⟨middle, after, _, hb, _, _⟩
        by_contra hnonempty
        simp [first.runBranch_of_halted hhalt, hnonempty] at hb
      · simp only [runBranch_cons, step_left first second cfg hhalt] at h
        cases hstep : first.step? cfg i with
        | none => simp [hstep] at h
        | some next =>
          obtain ⟨before, ⟨middle, after, he, hbefore, hm, hafter⟩, hu⟩ :=
            ih next (by simpa only [hstep, Option.map_some, Option.bind_some] using h)
          refine ⟨i :: before, ⟨middle, after, congrArg (i :: ·) he, ?_, hm, hafter⟩, ?_⟩
          · simp [runBranch_cons, hstep, hbefore]
          · rintro other ⟨intermediate, remaining, he', hfirst, hmid, hsecond⟩
            cases other with
            | nil =>
              have he : cfg = intermediate := Option.some.inj hfirst
              exact (hhalt (he ▸ hmid)).elim
            | cons j tail =>
              obtain ⟨rfl, ht⟩ := List.cons.inj he'
              have hr : first.runBranch next tail = some intermediate := by
                simpa only [runBranch_cons, hstep, Option.bind_some] using hfirst
              rw [hu tail ⟨intermediate, remaining, ht, hr, hmid, hsecond⟩]
  · rintro ⟨before, ⟨middle, after, rfl, hfirst, hm, hsecond⟩, -⟩
    exact runBranch_append first second hfirst hm hsecond

/-- The second phase keeps its original all-branches clock in the combined machine. -/
theorem haltsWithin_right {cfg : AuxPDA.Cfg k Symbol StackSym Second input} {fuel : ℕ}
    (h : second.HaltsWithin fuel cfg) :
    (first.seq second).HaltsWithin fuel (right cfg) := by
  induction h with
  | @halt fuel cfg hh =>
    have he : cfg.tapes.state = none := hh
    exact .halt (by change (right cfg).tapes.state = none; simp [right, Cfg.mapState, he])
  | @step fuel cfg hnonempty hvalid hnext ih =>
    have ha := actions_right first second cfg
    have hlen : ((first.seq second).actions (right cfg)).length =
        (second.actions cfg).length := by simp [ha]
    refine .step (by simpa only [ha, ne_eq, List.map_eq_nil_iff] using hnonempty) ?_ ?_
    · intro i
      have hv := hvalid (i.cast hlen)
      simpa only [ha, List.getElem_map, Fin.val_cast, apply_rightAction, Option.isSome_map] using hv
    · intro i next hstep
      have hmap : (((second.actions cfg)[(i.cast hlen).val]).apply? cfg).map
          (right (First := First)) = some next := by
        simpa only [ha, List.getElem_map, Fin.val_cast, apply_rightAction] using hstep
      obtain ⟨next', hn, rfl⟩ := Option.map_eq_some_iff.mp hmap
      exact ih (i.cast hlen) next' hn

/-- A uniform bound on each reachable continuation gives the sum of the phase clocks. -/
theorem haltsWithin_left {cfg : AuxPDA.Cfg k Symbol StackSym First input} {fuel bound : ℕ}
    (h : first.HaltsWithin fuel cfg)
    (hcontinuation : ∀ indices middle, first.runBranch cfg indices = some middle →
      middle.Halted → second.HaltsWithin bound (start second middle)) :
    (first.seq second).HaltsWithin (fuel + bound) (left second cfg) := by
  induction h with
  | @halt fuel cfg hh =>
    rw [left_halted second cfg hh]
    exact (haltsWithin_right first second (hcontinuation [] cfg rfl hh)).mono (Nat.le_add_left _ _)
  | @step fuel cfg hnonempty hvalid hnext ih =>
    have hlive : ¬ cfg.Halted := fun hh => hnonempty (first.actions_of_halted hh)
    have ha := actions_left first second cfg hlive
    have hlen : ((first.seq second).actions (left second cfg)).length =
        (first.actions cfg).length := by simp [ha]
    rw [Nat.succ_add]
    refine .step (by simpa only [ha, ne_eq, List.map_eq_nil_iff] using hnonempty) ?_ ?_
    · intro i
      have hv := hvalid (i.cast hlen)
      simpa only [ha, List.getElem_map, Fin.val_cast, apply_leftAction, Option.isSome_map] using hv
    · intro i next hstep
      have hmap : (((first.actions cfg)[(i.cast hlen).val]).apply? cfg).map
          (left second) = some next := by
        simpa only [ha, List.getElem_map, Fin.val_cast, apply_leftAction] using hstep
      obtain ⟨next', hn, rfl⟩ := Option.map_eq_some_iff.mp hmap
      refine ih (i.cast hlen) next' hn fun indices middle hr hh => ?_
      have hstep' := (first.step?_eq_some_iff cfg next' i.val).mpr ⟨(i.cast hlen).isLt, hn⟩
      exact hcontinuation (i.val :: indices) middle (by simp [runBranch_cons, hstep', hr]) hh

end Sequential

end Turing.CountingAuxPDA
