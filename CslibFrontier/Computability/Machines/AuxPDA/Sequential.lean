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

private theorem haltsWithin_single_action
    (machine : CountingAuxPDA k Symbol StackSym First)
    {cfg next : AuxPDA.Cfg k Symbol StackSym First input} {fuel : ℕ}
    (hlen : (machine.actions cfg).length = 1)
    (hzero : machine.step? cfg 0 = some next) (h : machine.HaltsWithin fuel next) :
    machine.HaltsWithin (fuel + 1) cfg := by
  obtain ⟨_, hstep⟩ := (machine.step?_eq_some_iff _ _ _).mp hzero
  have hi (i : Fin (machine.actions cfg).length) : i.val = 0 := by
    have := i.isLt
    omega
  refine .step (by intro he; simp [he] at hlen) ?_ ?_
  · intro i
    simp only [hi i, hstep, Option.isSome_some]
  · intro i out hout
    simp only [hi i, hstep, Option.some.injEq] at hout
    exact hout ▸ h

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

/-- A predicate on work-head positions holds through the sequence if it holds on
every first-phase prefix and on every second-phase prefix from a completed first phase. -/
theorem runBranch_workTapePos
    (cfg : AuxPDA.Cfg k Symbol StackSym First input) (P : (Fin k → ℤ) → Prop)
    (hfirst : ∀ indices out, first.runBranch cfg indices = some out → P out.tapes.workTapePos)
    (hsecond : ∀ before middle, first.runBranch cfg before = some middle → middle.Halted →
      ∀ after out, second.runBranch (start second middle) after = some out →
        P out.tapes.workTapePos)
    {indices : List ℕ} {out : AuxPDA.Cfg k Symbol StackSym (First ⊕ Second) input}
    (h : (first.seq second).runBranch (left second cfg) indices = some out) :
    P out.tapes.workTapePos := by
  induction indices generalizing cfg with
  | nil =>
    obtain rfl := Option.some.inj h
    exact hfirst [] cfg rfl
  | cons i rest ih =>
    by_cases hh : cfg.Halted
    · rw [left_halted second cfg hh, runBranch_right, Option.map_eq_some_iff] at h
      obtain ⟨final, hr, rfl⟩ := h
      exact hsecond [] cfg rfl hh (i :: rest) final hr
    · obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h
      rw [step_left first second cfg hh, Option.map_eq_some_iff] at hstep
      obtain ⟨mid, hi, rfl⟩ := hstep
      exact ih mid (fun js final hr => hfirst (i :: js) final (by
        rw [runBranch_cons, hi, Option.bind_some]
        exact hr)) (fun js middle hr hm after final ht =>
          hsecond (i :: js) middle (by
            rw [runBranch_cons, hi, Option.bind_some]
            exact hr) hm after final ht) hrest

/-- A short deterministic first phase adds at most its clock to the entry head bound.
The sequence stays within the larger of that bound and the second phase's head bound. -/
theorem abs_workTapePos_le_of_deterministic_first
    {start mid : AuxPDA.Cfg k Symbol StackSym First input} {trace : List ℕ} {r n q : ℕ}
    (hdet : ∀ cfg : AuxPDA.Cfg k Symbol StackSym First input, (first.actions cfg).length ≤ 1)
    (htrace : first.runBranch start trace = some mid) (hhalt : mid.Halted)
    (hlen : trace.length ≤ n) (hstart : ∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ))
    (hnext : ∀ indices out, second.runBranch (Sequential.start second mid) indices = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ))
    {indices out} (h : (first.seq second).runBranch (Sequential.left second start) indices =
      some out) : ∀ i, |out.tapes.workTapePos i| ≤ (max (r + n) q : ℕ) := by
  have hc := haltsWithin_of_runBranch_of_actions_length_le_one first hdet htrace hhalt
  apply Sequential.runBranch_workTapePos first second start
    (P := fun pos => ∀ i, |pos i| ≤ (max (r + n) q : ℕ)) _ _ h
  · intro before middle hr i
    exact (abs_workTapePos_le_of_length_le hr hstart ((hc.length_le hr).trans hlen) i).trans
      (Int.ofNat_le.mpr (le_max_left _ _))
  · intro before middle hr hh after final hf i
    have he := runBranch_unique_of_actions_length_le_one first hdet hr htrace hh hhalt
    rw [he, htrace, Option.some.injEq] at hr
    subst middle
    exact (hnext after final hf i).trans (Int.ofNat_le.mpr (le_max_right _ _))

/-- A bounded second phase adds at most its clock to a head bound that holds throughout
a deterministic first phase. -/
theorem abs_workTapePos_le_of_short_second
    {start mid : AuxPDA.Cfg k Symbol StackSym First input} {trace : List ℕ} {r n : ℕ}
    (hdet : ∀ cfg : AuxPDA.Cfg k Symbol StackSym First input, (first.actions cfg).length ≤ 1)
    (htrace : first.runBranch start trace = some mid) (hhalt : mid.Halted)
    (hfirst : ∀ indices out, first.runBranch start indices = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ))
    (hsecond : second.HaltsWithin n (Sequential.start second mid))
    {indices out} (h : (first.seq second).runBranch (left second start) indices = some out) :
    ∀ i, |out.tapes.workTapePos i| ≤ (r + n : ℕ) := by
  apply runBranch_workTapePos first second start
    (P := fun pos => ∀ i, |pos i| ≤ (r + n : ℕ)) _ _ h
  · intro before middle hr i
    exact (hfirst before middle hr i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
  · intro before middle hr hh after final hf
    have he := runBranch_unique_of_actions_length_le_one first hdet hr htrace hh hhalt
    rw [he, htrace, Option.some.injEq] at hr
    subst middle
    exact abs_workTapePos_le_of_length_le hf (hfirst trace mid htrace) (hsecond.length_le hf)

/-- Once the first phase has halted along a trace, the remaining occurrences replay
exactly in the second phase. -/
theorem runBranch_suffix {cfg middle : AuxPDA.Cfg k Symbol StackSym First input}
    {before : List ℕ} (hfirst : first.runBranch cfg before = some middle)
    (hhalt : middle.Halted) (after : List ℕ) :
    (first.seq second).runBranch (left second cfg) (before ++ after) =
      (second.runBranch (start second middle) after).map right := by
  rw [CountingAuxPDA.runBranch_append, runBranch_left first second hfirst, Option.bind_some,
    left_halted second middle hhalt, runBranch_right]

/-- Concatenating the phase traces runs both phases with no added occurrence at handoff. -/
theorem runBranch_append {cfg middle : AuxPDA.Cfg k Symbol StackSym First input}
    {final : AuxPDA.Cfg k Symbol StackSym Second input} {before after : List ℕ}
    (hfirst : first.runBranch cfg before = some middle) (hhalt : middle.Halted)
    (hsecond : second.runBranch (start second middle) after = some final) :
    (first.seq second).runBranch (left second cfg) (before ++ after) = some (right final) := by
  rw [runBranch_suffix first second hfirst hhalt after, hsecond, Option.map_some]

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

/-- Recover both completed phases and the occurrence split of a halted sequential run. -/
theorem exists_runBranch_split
    (first : CountingAuxPDA k Symbol StackSym First)
    (second : CountingAuxPDA k Symbol StackSym Second)
    {cfg : AuxPDA.Cfg k Symbol StackSym First input}
    {trace : List ℕ} {out : AuxPDA.Cfg k Symbol StackSym (First ⊕ Second) input}
    (hRun : (first.seq second).runBranch (left second cfg) trace = some out)
    (hHalt : out.Halted) :
    ∃ before middle after final,
      trace = before ++ after ∧ first.runBranch cfg before = some middle ∧ middle.Halted ∧
      second.runBranch (start second middle) after = some final ∧ final.Halted ∧
      out = right final := by
  let final : AuxPDA.Cfg k Symbol StackSym Second input := ⟨out.tapes.withState none, out.stack⟩
  have hEnd : right (First := First) final = out :=
    AuxPDA.Cfg.ext (Cfg.ext (show out.tapes.state = none from hHalt).symm rfl rfl rfl rfl) rfl
  rw [← hEnd] at hRun
  obtain ⟨before, ⟨middle, after, hSplit, hBefore, hDone, hAfter⟩, _⟩ :=
    (runBranch_eq_some_iff_unique_prefix first second cfg final rfl trace).mp hRun
  exact ⟨before, middle, after, final, hSplit, hBefore, hDone, hAfter, rfl, hEnd.symm⟩

/-- A deterministic prefix with a complete trace reduces the composite run to a
suffix run of the continuation from that prefix's endpoint. -/
theorem runBranch_eq_some_iff_after_deterministic_first
    {cfg middle : AuxPDA.Cfg k Symbol StackSym First input} {before : List ℕ}
    (hdet : ∀ c : AuxPDA.Cfg k Symbol StackSym First input, (first.actions c).length ≤ 1)
    (hbefore : first.runBranch cfg before = some middle) (hmiddle : middle.Halted)
    (final : AuxPDA.Cfg k Symbol StackSym Second input) (hfinal : final.Halted) (indices : List ℕ) :
    (first.seq second).runBranch (left second cfg) indices = some (right final) ↔
      ∃ after, indices = before ++ after ∧
        second.runBranch (start second middle) after = some final := by
  constructor
  · intro hr
    obtain ⟨before', ⟨mid, after, he, hb, hm, hf⟩, _⟩ :=
      (runBranch_eq_some_iff_unique_prefix first second cfg final hfinal indices).mp hr
    have hp := runBranch_unique_of_actions_length_le_one first hdet hb hbefore hm hmiddle
    subst before'
    have hd := Option.some.inj (hb.symm.trans hbefore)
    exact ⟨after, he, hd ▸ hf⟩
  · rintro ⟨after, rfl, hf⟩
    exact runBranch_append first second hbefore hmiddle hf

/-- When the first phase has a unique complete trace, sequencing prepends it to the
complete traces of the continuation, with the continuation's own clock. -/
theorem branches_of_unique_first {cfg middle : AuxPDA.Cfg k Symbol StackSym First input}
    {before : List ℕ} (hrun : first.runBranch cfg before = some middle) (hh : middle.Halted)
    (hunique : ∀ indices out, first.runBranch cfg indices = some out → out.Halted →
      indices = before) (fuel : ℕ) :
    (first.seq second).branches (before.length + fuel) (left second cfg) =
      (second.branches fuel (start second middle)).image (before ++ ·) := by
  ext indices
  simp only [Finset.mem_image, mem_branches_iff]
  constructor
  · rintro ⟨hlen, out, hfull, hhalt⟩
    let final : AuxPDA.Cfg k Symbol StackSym Second input := ⟨out.tapes.withState none, out.stack⟩
    have hout : right final = out := by
      have hs : out.tapes.state = none := hhalt
      exact AuxPDA.Cfg.ext (Cfg.ext hs.symm rfl rfl rfl rfl) rfl
    rw [← hout] at hfull
    obtain ⟨before', ⟨mid, after, rfl, hprefix, hmid, hafter⟩, _⟩ :=
      (runBranch_eq_some_iff_unique_prefix first second cfg final rfl indices).mp hfull
    have hp := hunique before' mid hprefix hmid
    subst before'
    rw [hrun, Option.some.injEq] at hprefix
    subst mid
    have hafterLen : after.length ≤ fuel := by
      simpa only [List.length_append, Nat.add_le_add_iff_left] using hlen
    exact ⟨after, ⟨hafterLen, final, hafter, rfl⟩, rfl⟩
  · rintro ⟨after, ⟨hlen, out, hafter, hhalt⟩, rfl⟩
    have hs : out.tapes.state = none := hhalt
    exact ⟨by simpa only [List.length_append, Nat.add_le_add_iff_left] using hlen,
      right out, runBranch_append first second hrun hh hafter, Option.map_eq_none_iff.mpr hs⟩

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

/-- Appending a deterministic continuation with a uniform halting clock preserves the
multiplicity of completed first-phase traces. The correspondence appends the continuation
on the exact tapes and stack reached by each trace. -/
theorem branches_equiv_of_deterministic_second (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    {fuel bound : ℕ} (hfirst : first.HaltsWithin fuel cfg)
    (hdet : ∀ c : AuxPDA.Cfg k Symbol StackSym Second input, (second.actions c).length ≤ 1)
    (hsecond : ∀ indices middle, first.runBranch cfg indices = some middle →
      middle.Halted → second.HaltsWithin bound (start second middle)) :
    ∃ correspondence : ↥(first.branches fuel cfg) ≃
        ↥((first.seq second).branches (fuel + bound) (left second cfg)),
      ∀ before, ∃ middle after final,
        first.runBranch cfg before.val = some middle ∧ middle.Halted ∧
        second.runBranch (start second middle) after = some final ∧ final.Halted ∧
        (correspondence before).val = before.val ++ after := by
  classical
  have next (before : ↥(first.branches fuel cfg)) :
      ∃ middle after final, before.val.length ≤ fuel ∧ after.length ≤ bound ∧
        first.runBranch cfg before.val = some middle ∧ middle.Halted ∧
        second.runBranch (start second middle) after = some final ∧ final.Halted := by
    obtain ⟨hlen, mid, hrun, hhalt⟩ :=
      (mem_branches_iff first cfg fuel before.val).mp before.property
    obtain ⟨after, ha⟩ := (hsecond before.val mid hrun hhalt).branches_nonempty
    obtain ⟨hlen', final, hr, hh⟩ :=
      (mem_branches_iff second (start second mid) bound after).mp ha
    exact ⟨mid, after, final, hlen, hlen', hrun, hhalt, hr, hh⟩
  choose middle after final hlen hlen' hrun hhalt hafter hdone using next
  let joined (before : ↥(first.branches fuel cfg)) :=
    before.val ++ after before
  have hcomplete (before : ↥(first.branches fuel cfg)) :
      (first.seq second).runBranch (left second cfg) (joined before) =
        some (right (final before)) :=
    runBranch_append first second (hrun before) (hhalt before) (hafter before)
  have hterminal (before : ↥(first.branches fuel cfg)) :
      (right (First := First) (final before)).Halted :=
    Option.map_eq_none_iff.mpr (hdone before)
  let lift (before : ↥(first.branches fuel cfg)) :
      ↥((first.seq second).branches (fuel + bound) (left second cfg)) :=
    ⟨joined before, (mem_branches_iff _ _ _ _).mpr
      ⟨by simpa only [joined, List.length_append] using Nat.add_le_add (hlen before) (hlen' before),
        _, hcomplete before, hterminal before⟩⟩
  have hinjective : Function.Injective lift := by
    intro a b he
    have hs : joined a = joined b := congrArg Subtype.val he
    have hf : final a = final b := by
      have hu := hcomplete a
      rw [hs, hcomplete b, Option.some.injEq] at hu
      exact right_injective hu.symm
    apply Subtype.ext
    obtain ⟨_, _, hu⟩ :=
      (runBranch_eq_some_iff_unique_prefix first second cfg (final a) (hdone a)
        (joined a)).mp (hcomplete a)
    exact (hu a.val ⟨middle a, after a, rfl, hrun a, hhalt a, hafter a⟩).trans
      (hu b.val ⟨middle b, after b, hs, hrun b, hhalt b, hf.symm ▸ hafter b⟩).symm
  have hsurjective : Function.Surjective lift := by
    intro whole
    obtain ⟨_, out, hr, hh⟩ := (mem_branches_iff _ _ _ _).mp whole.property
    let dest : AuxPDA.Cfg k Symbol StackSym Second input :=
      ⟨out.tapes.withState none, out.stack⟩
    have hdest : right (First := First) dest = out := by
      exact AuxPDA.Cfg.ext (Cfg.ext hh.symm rfl rfl rfl rfl) rfl
    rw [← hdest] at hr
    obtain ⟨before, ⟨mid, suffix, hs, ht, hm, hu⟩, _⟩ :=
      (runBranch_eq_some_iff_unique_prefix first second cfg dest rfl whole.val).mp hr
    let original : ↥(first.branches fuel cfg) :=
      ⟨before, (mem_branches_iff _ _ _ _).mpr ⟨hfirst.length_le ht, mid, ht, hm⟩⟩
    have he : mid = middle original := Option.some.inj (ht.symm.trans (hrun original))
    have hu' : second.runBranch (start second (middle original)) suffix = some dest := he ▸ hu
    have htrail := runBranch_unique_of_actions_length_le_one second hdet
      (hafter original) hu' (hdone original) (show dest.Halted from rfl)
    refine ⟨original, Subtype.ext ?_⟩
    exact (congrArg (before ++ ·) htrail).trans hs.symm
  exact ⟨Equiv.ofBijective lift ⟨hinjective, hsurjective⟩, fun before =>
    ⟨middle before, after before, final before, hrun before, hhalt before,
      hafter before, hdone before, rfl⟩⟩

end Sequential

/-! ## Selecting a phase from the current local view -/

section Dispatch

variable {Tag : Type*} {State : Tag → Type*}
variable (phase : (tag : Tag) → CountingAuxPDA k Symbol StackSym (State tag))
  (select : Option Symbol → (Fin k → Option Symbol) → Option StackSym → Tag)

namespace Dispatch

/-- The selector state with the caller's tapes and stack. -/
def entry (State : Tag → Type*) (cfg : AuxPDA.Cfg k Symbol StackSym First input) :
    AuxPDA.Cfg k Symbol StackSym (Option (Σ tag, State tag)) input :=
  ⟨cfg.tapes.withState (some none), cfg.stack⟩

/-- The tag obtained by inspecting just the symbols available to a native instruction. -/
def selected (select : Option Symbol → (Fin k → Option Symbol) → Option StackSym → Tag)
    (cfg : AuxPDA.Cfg k Symbol StackSym First input) : Tag :=
  select cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym

/-- Start the selected phase on the caller's tapes and stack. -/
def start (phase : (tag : Tag) → CountingAuxPDA k Symbol StackSym (State tag)) (tag : Tag)
    (cfg : AuxPDA.Cfg k Symbol StackSym First input) :
    AuxPDA.Cfg k Symbol StackSym (State tag) input :=
  ⟨cfg.tapes.withState (some (phase tag).q₀), cfg.stack⟩

/-- Tag a configuration with its phase, preserving halting and all machine data. -/
def embed (tag : Tag) (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input) :
    AuxPDA.Cfg k Symbol StackSym (Option (Σ tag, State tag)) input :=
  ⟨cfg.tapes.mapState (Option.map fun state => some ⟨tag, state⟩), cfg.stack⟩

/-- Tag a phase instruction without changing its stack or tape effects. -/
def action (tag : Tag) (act : AuxPDA.Action k Symbol StackSym (State tag)) :
    AuxPDA.Action k Symbol StackSym (Option (Σ tag, State tag)) :=
  ⟨{act.tape with state := act.tape.state.map fun state => some ⟨tag, state⟩}, act.stackOp⟩

end Dispatch

/-- Select a phase without moving heads, editing tapes or changing the stack. -/
def Dispatch.entryAction (tag : Tag) :
    AuxPDA.Action k Symbol StackSym (Option (Σ tag, State tag)) :=
  ⟨⟨0, fun _ => (none, 0), none, some (some ⟨tag, (phase tag).q₀⟩)⟩, .stay⟩

/-- Offer one initial occurrence for each phase selected by the current local view.
The chosen phase runs on the original tapes and stack with its original occurrence order. -/
def dispatchMany
    (choices : Option Symbol → (Fin k → Option Symbol) → Option StackSym → List Tag) :
    CountingAuxPDA k Symbol StackSym (Option (Σ tag, State tag)) where
  q₀ := none
  tr q inp work top := match q with
    | none => (choices inp work top).map (Dispatch.entryAction phase)
    | some ⟨tag, state⟩ => ((phase tag).tr state inp work top).map (Dispatch.action tag)

/-- A singleton transition chooses a phase from the local view. -/
def dispatch : CountingAuxPDA k Symbol StackSym (Option (Σ tag, State tag)) :=
  dispatchMany phase (fun inp work top => [select inp work top])

namespace Dispatch

variable (choices : Option Symbol → (Fin k → Option Symbol) → Option StackSym → List Tag)

private theorem actions_many_embed (tag : Tag)
    (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input) :
    (dispatchMany phase choices).actions (embed tag cfg) =
      ((phase tag).actions cfg).map (action tag) := by
  cases hs : cfg.tapes.state with
  | none => simp [actions, embed, Cfg.mapState, hs]
  | some q =>
    have he : (embed tag cfg).tapes.state = some (some ⟨tag, q⟩) := by
      simp [embed, Cfg.mapState, hs]
    rw [actions, actions, he, hs]
    rfl

private theorem apply_action (tag : Tag) (act : AuxPDA.Action k Symbol StackSym (State tag))
    (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input) :
    (action tag act).apply? (embed tag cfg) = (act.apply? cfg).map (embed tag) := by
  unfold AuxPDA.Action.apply?
  change ((act.stackOp.apply? cfg.stack).map _) = _
  cases act.stackOp.apply? cfg.stack <;> rfl

private theorem step_many_embed (tag : Tag) (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input)
    (index : ℕ) :
    (dispatchMany phase choices).step? (embed tag cfg) index =
      ((phase tag).step? cfg index).map (embed tag) := by
  simp only [step?, actions_many_embed phase choices, List.getElem?_map, Option.bind_map]
  cases ((phase tag).actions cfg)[index]? with
  | none => rfl
  | some act => exact apply_action tag act cfg

private theorem actions_embed (tag : Tag) (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input) :
    (dispatch phase select).actions (embed tag cfg) =
      ((phase tag).actions cfg).map (action tag) :=
  actions_many_embed phase (fun inp work top => [select inp work top]) tag cfg

private theorem actions_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input) :
    (dispatch phase select).actions (entry State cfg) =
      let tag := selected select cfg
      [⟨⟨0, fun _ => (none, 0), none, some (some ⟨tag, (phase tag).q₀⟩)⟩, .stay⟩] := rfl

private theorem step_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input) :
    let tag := selected select cfg
    (dispatch phase select).step? (entry State cfg) 0 = some (embed tag (start phase tag cfg)) := by
  rw [step?, actions_entry]
  simp [AuxPDA.Action.apply?, Turing.Action.apply, entry, start, embed, Cfg.mapState, Cfg.withState]

/-- Dispatch preserves determinism when every selectable phase is deterministic. -/
theorem actions_length_le_one
    (hdet : ∀ tag (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input),
      ((phase tag).actions cfg).length ≤ 1)
    (cfg : AuxPDA.Cfg k Symbol StackSym (Option (Σ tag, State tag)) input) :
    ((dispatch phase select).actions cfg).length ≤ 1 := by
  rcases hc : cfg.tapes.state with _ | (_ | ⟨tag, q⟩)
  · simp [actions, hc]
  · simp [actions, hc, dispatch, dispatchMany]
  · let small : AuxPDA.Cfg k Symbol StackSym (State tag) input :=
      ⟨cfg.tapes.withState (some q), cfg.stack⟩
    have hsmall : embed tag small = cfg :=
      AuxPDA.Cfg.ext (Cfg.ext hc.symm rfl rfl rfl rfl) rfl
    rw [← hsmall, actions_embed phase select, List.length_map]
    exact hdet tag small

/-- Replaying inside a phase changes only the control encoding of its endpoint. -/
theorem runBranch_many_embed (tag : Tag) (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input)
    (indices : List ℕ) :
    (dispatchMany phase choices).runBranch (embed tag cfg) indices =
      ((phase tag).runBranch cfg indices).map (embed tag) := by
  induction indices generalizing cfg with
  | nil => rfl
  | cons index rest ih =>
    simp only [runBranch_cons, step_many_embed phase choices]
    cases (phase tag).step? cfg index <;> simp [ih]

/-- Replaying in a selected phase changes only the control encoding of its endpoint. -/
theorem runBranch_embed (tag : Tag) (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input)
    (indices : List ℕ) :
    (dispatch phase select).runBranch (embed tag cfg) indices =
      ((phase tag).runBranch cfg indices).map (embed tag) :=
  runBranch_many_embed phase (fun inp work top => [select inp work top]) tag cfg indices

private theorem step_many_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input) (index : ℕ) :
    (dispatchMany phase choices).step? (entry State cfg) index =
      (choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym)[index]?.map
        (fun tag => embed tag (start phase tag cfg)) := by
  change ((choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym).map
    (Dispatch.entryAction phase))[index]?.bind (fun act => act.apply? (entry State cfg)) = _
  rw [List.getElem?_map]
  cases (choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym)[index]? with
  | none => rfl
  | some tag =>
    simp [Dispatch.entryAction, AuxPDA.Action.apply?, Turing.Action.apply, entry, start, embed,
      Cfg.mapState, Cfg.withState]

/-- The first occurrence selects a phase by its position in the offered list. The remaining
indices replay the phase itself. Out-of-range initial indices fail. -/
theorem runBranch_many_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (index : ℕ) (indices : List ℕ) :
    (dispatchMany phase choices).runBranch (entry State cfg) (index :: indices) =
      ((choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym)[index]?).bind fun tag =>
        ((phase tag).runBranch (start phase tag cfg) indices).map (embed tag) := by
  rw [CountingAuxPDA.runBranch_cons, step_many_entry]
  cases (choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym)[index]? with
  | none => rfl
  | some tag => exact runBranch_many_embed phase choices tag _ indices

/-- After the singleton selector transition, the remaining trace is a trace of exactly the
chosen phase. A nonzero occurrence at the selector fails. -/
theorem runBranch_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input)
    (index : ℕ) (indices : List ℕ) :
    let tag := selected select cfg
    (dispatch phase select).runBranch (entry State cfg) (index :: indices) =
      if index = 0 then ((phase tag).runBranch (start phase tag cfg) indices).map (embed tag)
      else none := by
  have h := runBranch_many_entry phase (fun inp work top => [select inp work top]) cfg index indices
  cases index with
  | zero =>
    simpa only [dispatch, selected, List.getElem?_cons_zero, Option.bind_some, ite_true] using h
  | succ index =>
    simpa only [dispatch, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_none,
      Nat.succ_ne_zero, ite_false] using h

/-- Tagging a case configuration preserves whether it has halted. -/
theorem embed_halted_iff (tag : Tag)
    (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input) :
    (embed tag cfg).Halted ↔ cfg.Halted := by
  cases hs : cfg.tapes.state <;> simp [AuxPDA.Cfg.Halted, Cfg.Halted, embed, Cfg.mapState, hs]

/-- Tagging a running phase leaves its complete occurrence traces unchanged. -/
theorem branches_embed (tag : Tag) (cfg : AuxPDA.Cfg k Symbol StackSym (State tag) input)
    (fuel : ℕ) :
    (dispatch phase select).branches fuel (embed tag cfg) = (phase tag).branches fuel cfg := by
  ext indices
  simp only [mem_branches_iff, runBranch_embed, Option.map_eq_some_iff]
  constructor
  · rintro ⟨hlen, _, ⟨out, hr, rfl⟩, hh⟩
    exact ⟨hlen, out, hr, (embed_halted_iff tag out).mp hh⟩
  · rintro ⟨hlen, out, hr, hh⟩
    exact ⟨hlen, embed tag out, ⟨out, hr, rfl⟩, (embed_halted_iff tag out).mpr hh⟩

/-- The selector adds the same initial occurrence to every complete trace, preserving
branch multiplicity. -/
theorem branches_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input) (fuel : ℕ) :
    let tag := selected select cfg
    (dispatch phase select).branches (fuel + 1) (entry State cfg) =
      ((phase tag).branches fuel (start phase tag cfg)).image (List.cons 0) := by
  ext indices
  cases indices with
  | nil =>
    simp [entry, Cfg.withState, AuxPDA.Cfg.Halted, Cfg.Halted]
  | cons i rest =>
    cases i with
    | succ i =>
      simp [cons_mem_branches, step?, actions_entry phase select]
    | zero =>
      simp only [cons_mem_branches, step_entry phase select, Option.some.injEq]
      simp [branches_embed phase select]

/-- A nonempty choice list with a common bound on the available phases gives an
all-branches clock with one additional step for phase selection. -/
theorem haltsWithin_many_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input) (fuel : ℕ)
    (hne : choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym ≠ [])
    (h : ∀ tag ∈ choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym,
      (phase tag).HaltsWithin fuel (start phase tag cfg)) :
    (dispatchMany phase choices).HaltsWithin (fuel + 1) (entry State cfg) := by
  let offered := choices cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym
  let machine := dispatchMany phase choices
  have hlen : (machine.actions (entry State cfg)).length = offered.length :=
    List.length_map (Dispatch.entryAction phase)
  have hstep (index : Fin (machine.actions (entry State cfg)).length) :
      let tag := offered[index.cast hlen]
      ((machine.actions (entry State cfg))[index.val]).apply? (entry State cfg) =
        some (embed tag (start phase tag cfg)) := by
    intro tag
    have he : machine.step? (entry State cfg) index.val =
        some (embed tag (start phase tag cfg)) := by
      rw [step_many_entry]
      change offered[index.val]?.map (fun tag => embed tag (start phase tag cfg)) = _
      rw [List.getElem?_eq_getElem (show index.val < offered.length from (index.cast hlen).isLt)]
      rfl
    exact ((machine.step?_eq_some_iff _ _ _).mp he).2
  change machine.HaltsWithin (fuel + 1) (entry State cfg)
  refine .step ?_ (fun i => by rw [hstep i]; rfl) ?_
  · intro he
    exact hne (List.length_eq_zero_iff.mp (by rw [← hlen, he, List.length_nil]))
  · intro i out he
    rw [hstep i, Option.some.injEq] at he
    subst out
    let tag := offered[i.cast hlen]
    have ht := h tag (List.getElem_mem (i.cast hlen).isLt)
    have hl := haltsWithin_map_actions (phase tag) machine (embed tag) (action tag) (bound := 0)
      (fun c _ => actions_many_embed phase choices tag c) (fun c act => apply_action tag act c)
      ht (fun _ out _ hh => .halt ((embed_halted_iff tag out).mpr hh))
    simpa only [Nat.add_zero] using hl

/-- If the selected phase obeys a clock, dispatch adds one transition to that clock. -/
theorem haltsWithin_entry (cfg : AuxPDA.Cfg k Symbol StackSym First input) (fuel : ℕ)
    (h : (phase (selected select cfg)).HaltsWithin fuel (start phase (selected select cfg) cfg)) :
    (dispatch phase select).HaltsWithin (fuel + 1) (entry State cfg) := by
  refine haltsWithin_many_entry phase (fun inp work top => [select inp work top]) cfg fuel
    (List.cons_ne_nil _ _) ?_
  intro tag htag
  rw [List.mem_singleton] at htag
  exact htag.symm ▸ h

end Dispatch

end Dispatch

/-! ## Repeated phases -/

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
  exact haltsWithin_single_action (body.repeatWhile guard) (by simp [actions_check])
    (step_check body guard cfg) h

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

/-- A work-head invariant at each guard visit and throughout each body iteration
holds for every finite occurrence prefix of the loop. -/
theorem runBranch_workTapePos_of_invariant
    (valid : AuxPDA.Cfg k Symbol StackSym State input → Prop) {P : Fin k → ℤ → Prop}
    (hvalid : ∀ c, valid c → ∀ i, P i (c.tapes.workTapePos i))
    (hprefix : ∀ c, valid c → test guard c = true → ∀ indices out,
      body.runBranch (enter body c) indices = some out → ∀ i, P i (out.tapes.workTapePos i))
    (hnext : ∀ c, valid c → test guard c = true → ∀ indices out,
      body.runBranch (enter body c) indices = some out → out.Halted → valid out)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (hcfg : valid cfg)
    {indices : List ℕ} {out : AuxPDA.Cfg k Symbol StackSym (Option State) input}
    (hr : (body.repeatWhile guard).runBranch (check cfg) indices = some out) :
    ∀ i, P i (out.tapes.workTapePos i) := by
  let invariant (c : AuxPDA.Cfg k Symbol StackSym (Option State) input) : Prop :=
    (∃ entry, valid entry ∧ c = check entry) ∨
    (∃ entry, valid entry ∧ c = finish entry) ∨
    ∃ entry indices out, valid entry ∧ test guard entry = true ∧
      body.runBranch (enter body entry) indices = some out ∧ ¬out.Halted ∧ c = embed out
  have hinvariant {c d} {i : ℕ} (hc : invariant c)
      (hs : (body.repeatWhile guard).step? c i = some d) : invariant d := by
    rcases hc with ⟨entry, hv, rfl⟩ | ⟨entry, _, rfl⟩ |
      ⟨entry, indices, out, hv, ht, hr, hnot, rfl⟩
    · cases i with
      | succ i => simp [step_check_succ] at hs
      | zero =>
        rw [step_check] at hs
        cases ht : test guard entry with
        | false =>
          simp only [ht, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
          exact Or.inr (Or.inl ⟨entry, hv, hs.symm⟩)
        | true =>
          simp only [ht, ite_true, Option.some.injEq] at hs
          exact Or.inr (Or.inr ⟨entry, [], enter body entry, hv, ht, rfl,
            (by simp [enter, Cfg.withState, AuxPDA.Cfg.Halted]), hs.symm⟩)
    · rw [(body.repeatWhile guard).step?_of_halted (show (finish entry).Halted from rfl)] at hs
      contradiction
    · rw [step_embed body guard out hnot, Option.map_eq_some_iff] at hs
      obtain ⟨next, hi, rfl⟩ := hs
      have hn : body.runBranch (enter body entry) (indices ++ [i]) = some next := by
        simp [runBranch_append, hr, runBranch_cons, hi]
      by_cases hh : next.Halted
      · exact Or.inl ⟨next, hnext entry hv ht _ _ hn hh, embed_halted next hh⟩
      · exact Or.inr (Or.inr ⟨entry, indices ++ [i], next, hv, ht, hn, hh, rfl⟩)
  have hreach {c out} {indices} (hc : invariant c)
      (hr : (body.repeatWhile guard).runBranch c indices = some out) : invariant out := by
    induction indices generalizing c with
    | nil => exact (Option.some.inj hr) ▸ hc
    | cons i rest ih =>
      obtain ⟨mid, hs, hr'⟩ := Option.bind_eq_some_iff.mp hr
      exact ih (hinvariant hc hs) hr'
  intro i
  rcases hreach (Or.inl ⟨cfg, hcfg, rfl⟩) hr with ⟨entry, hv, rfl⟩ | ⟨entry, hv, rfl⟩ |
    ⟨entry, indices', mid, hv, ht, hb, _, rfl⟩
  · exact hvalid entry hv i
  · exact hvalid entry hv i
  · exact hprefix entry hv ht indices' mid hb i

/-- Fixed work-tape cell sets bound the entire loop, including partial visits. The guard
does not move work heads, so one bound for the body prefixes applies to every iteration. -/
theorem space_le_of_invariant
    (valid : AuxPDA.Cfg k Symbol StackSym State input → Prop) (cells : Fin k → Finset ℤ)
    (hvalid : ∀ c, valid c → ∀ i, c.tapes.workTapePos i ∈ cells i)
    (hprefix : ∀ c, valid c → test guard c = true → ∀ indices out,
      body.runBranch (enter body c) indices = some out →
      ∀ i, out.tapes.workTapePos i ∈ cells i)
    (hnext : ∀ c, valid c → test guard c = true → ∀ indices out,
      body.runBranch (enter body c) indices = some out → out.Halted → valid out)
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (hcfg : valid cfg)
    (p : (body.repeatWhile guard).toAuxPDA.RunPath input) (hhead : p.head = check cfg) :
    p.space ≤ ∑ i, (cells i).card := by
  apply (body.repeatWhile guard).space_le_of_runBranch p cells
  intro indices out hr
  rw [hhead] at hr
  exact runBranch_workTapePos_of_invariant body guard valid hvalid hprefix hnext cfg hcfg hr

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

/-- A halted loop reached the false guard at a configuration satisfying the iteration
invariant. The halted configuration retains its tapes and stack. -/
theorem exists_finish_of_runBranch
    (body : CountingAuxPDA k Symbol StackSym State)
    (guard : Option Symbol → (Fin k → Option Symbol) → Option StackSym → Bool)
    (valid : AuxPDA.Cfg k Symbol StackSym State input → Prop)
    (hNext : ∀ c, valid c → test guard c = true → ∀ trace next,
      body.runBranch (enter body c) trace = some next → next.Halted → valid next)
    {cfg : AuxPDA.Cfg k Symbol StackSym State input} (hValid : valid cfg)
    {trace : List ℕ} {out : AuxPDA.Cfg k Symbol StackSym (Option State) input}
    (hRun : (body.repeatWhile guard).runBranch (check cfg) trace = some out)
    (hHalt : out.Halted) :
    ∃ last, valid last ∧ test guard last = false ∧ out = finish last := by
  generalize hLength : trace.length = n
  induction n using Nat.strong_induction_on generalizing trace cfg with
  | ind n ih =>
    cases hGuard : test guard cfg with
    | false =>
      exact ⟨cfg, hValid, hGuard,
        ((runBranch_eq_some_iff_of_test_false body guard cfg out hHalt trace hGuard).mp hRun).2⟩
    | true =>
      obtain ⟨before, ⟨next, after, hSplit, hBefore, hDone, hAfter⟩, _⟩ :=
        (runBranch_eq_some_iff_of_test_true body guard cfg out hHalt trace hGuard).mp hRun
      have hShort : after.length < n := by
        rw [← hLength, hSplit, List.length_cons, List.length_append]
        omega
      exact ih after.length hShort (hNext cfg hValid hGuard before next hBefore hDone) hAfter rfl

/-- A decreasing loop whose iterations have one trace that either continues or reaches a
selected terminal configuration itself has a unique selected trace. Each selected endpoint
satisfies the terminal invariant. -/
theorem existsUnique_selectedTrace
    (body : CountingAuxPDA k Symbol StackSym State)
    (guard : Option Symbol → (Fin k → Option Symbol) → Option StackSym → Bool)
    (selected : AuxPDA.Cfg k Symbol StackSym (Option State) input → Bool)
    (completed : AuxPDA.Cfg k Symbol StackSym (Option State) input → Prop)
    (active : AuxPDA.Cfg k Symbol StackSym State input → ℕ → Prop)
    (hGuard : ∀ c r, active c r → test guard c = true)
    (hStep : ∀ c r, active c r →
      (∃! trace, ∃ out, body.runBranch (enter body c) trace = some out ∧ out.Halted ∧
        (test guard out || selected (finish out)) = true) ∧
      ∀ trace out, body.runBranch (enter body c) trace = some out → out.Halted →
        (test guard out || selected (finish out)) = true →
        if test guard out then ∃ r' < r, active out r'
        else completed (finish out))
    (cfg : AuxPDA.Cfg k Symbol StackSym State input) (rank : ℕ) (h : active cfg rank) :
    let accepts (c : AuxPDA.Cfg k Symbol StackSym State input) (trace : List ℕ) : Prop :=
      ∃ out, (body.repeatWhile guard).runBranch (check c) trace = some out ∧
        out.Halted ∧ selected out = true
    (∃! trace, accepts cfg trace) ∧
      ∀ trace out, (body.repeatWhile guard).runBranch (check cfg) trace = some out →
        out.Halted → selected out = true → completed out := by
  intro accepts
  induction rank using Nat.strong_induction_on generalizing cfg with
  | ind rank ih =>
    have hTrue := hGuard cfg rank h
    obtain ⟨⟨before, ⟨mid, hRun, hHalt, hProgress⟩, hBefore⟩, hDecrease⟩ := hStep cfg rank h
    have hEffect := hDecrease before mid hRun hHalt hProgress
    have hSuffix : (∃! trace, accepts mid trace) ∧
        ∀ trace out, (body.repeatWhile guard).runBranch (check mid) trace = some out →
          out.Halted → selected out = true →
          completed out := by
      cases hg : test guard mid with
      | true =>
        rw [ite_eq_left hg] at hEffect
        obtain ⟨r', hRank, hActive⟩ := hEffect
        exact ih r' hRank mid hActive
      | false =>
        have hFlag : selected (finish mid) = true := by
          simpa only [hg, Bool.false_or] using hProgress
        simp only [hg, Bool.false_eq_true, ite_false] at hEffect
        refine ⟨⟨[0], ⟨finish mid, runBranch_done body guard mid hg, rfl, hFlag⟩, ?_⟩,
          ?_⟩
        · rintro suffix ⟨out, hr, hh, _⟩
          exact ((runBranch_eq_some_iff_of_test_false body guard mid out hh suffix hg).mp hr).1
        · intro suffix out hr hh _
          rw [((runBranch_eq_some_iff_of_test_false body guard mid out hh suffix hg).mp hr).2]
          exact hEffect
    obtain ⟨⟨after, ⟨out, hTail, hOut, hFlag⟩, hAfter⟩, hResult⟩ := hSuffix
    have hWinner := (runBranch_iteration body guard hTrue hRun hHalt after).trans hTail
    have hUnique : ∀ trace, accepts cfg trace → trace = 0 :: (before ++ after) := by
      rintro trace ⟨final, hEnd, hFinal, hTagged⟩
      obtain ⟨first, ⟨middle, last, hSplit, hr, hh, hs⟩, _⟩ :=
        (runBranch_eq_some_iff_of_test_true body guard cfg final hFinal trace hTrue).mp hEnd
      have hChosen : (test guard middle || selected (finish middle)) = true := by
        cases hg : test guard middle with
        | true => rfl
        | false =>
          obtain ⟨_, hFinish⟩ :=
            (runBranch_eq_some_iff_of_test_false body guard middle final hFinal last hg).mp hs
          simpa only [hg, Bool.false_or, ← hFinish] using hTagged
      have hEq : first = before := hBefore first ⟨middle, hr, hh, hChosen⟩
      subst first
      have hMid : middle = mid := Option.some.inj (hr.symm.trans hRun)
      subst middle
      exact hSplit.trans (congrArg (fun t => 0 :: (before ++ t))
        (hAfter last ⟨final, hs, hFinal, hTagged⟩))
    refine ⟨⟨0 :: (before ++ after), ⟨out, hWinner, hOut, hFlag⟩, hUnique⟩, ?_⟩
    intro trace final hRunFinal hHaltFinal hTagged
    have ht := hUnique trace ⟨final, hRunFinal, hHaltFinal, hTagged⟩
    rw [ht, hWinner, Option.some.injEq] at hRunFinal
    exact hRunFinal ▸ hResult after out hTail hOut hFlag

end Loop

end Loop

/-- A fixed execution prefix and an exact characterization of halted runs preserve
the number of complete occurrence traces. -/
theorem branches_equiv_of_prefix {m : ℕ} {Symbol Stack S T : Type*}
    {input : List Symbol} (source : CountingAuxPDA m Symbol Stack S)
    (target : CountingAuxPDA m Symbol Stack T)
    (first : AuxPDA.Cfg m Symbol Stack S input) (start : AuxPDA.Cfg m Symbol Stack T input)
    (fuel clock : ℕ) (fixed : List ℕ)
    (lift : AuxPDA.Cfg m Symbol Stack S input → AuxPDA.Cfg m Symbol Stack T input)
    (hFirst : source.HaltsWithin fuel first) (hStart : target.HaltsWithin clock start)
    (hHalted : ∀ c, (lift c).Halted ↔ c.Halted)
    (hExact : ∀ trace out, out.Halted → (target.runBranch start trace = some out ↔
      ∃ after reached, trace = fixed ++ after ∧ source.runBranch first after = some reached ∧
        out = lift reached)) :
    ∃ traces : ↥(source.branches fuel first) ≃ ↥(target.branches clock start),
      ∀ trace, (traces trace).val = fixed ++ trace.val := by
  classical
  let extend (trace : ↥(source.branches fuel first)) : ↥(target.branches clock start) := by
    refine ⟨fixed ++ trace.val, ?_⟩
    obtain ⟨_, reached, hr, hh⟩ := (mem_branches_iff _ _ _ _).mp trace.property
    have hd := (hHalted reached).mpr hh
    have hRun := (hExact (fixed ++ trace.val) (lift reached) hd).mpr
      ⟨trace.val, reached, rfl, hr, rfl⟩
    exact (mem_branches_iff _ _ _ _).mpr ⟨hStart.length_le hRun, lift reached, hRun, hd⟩
  refine ⟨Equiv.ofBijective extend ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro left right he
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val he))
  · intro trace
    obtain ⟨_, out, hr, hh⟩ := (mem_branches_iff _ _ _ _).mp trace.property
    obtain ⟨after, reached, ht, ha, rfl⟩ := (hExact trace.val out hh).mp hr
    have hm := (mem_branches_iff _ _ _ _).mpr
      ⟨hFirst.length_le ha, reached, ha, (hHalted reached).mp hh⟩
    exact ⟨⟨after, hm⟩, Subtype.ext ht.symm⟩

end Turing.CountingAuxPDA
