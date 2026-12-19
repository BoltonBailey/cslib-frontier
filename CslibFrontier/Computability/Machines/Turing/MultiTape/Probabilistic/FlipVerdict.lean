/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary

/-!
# Exact space- and time-preserving verdict negation on fair-coin machines

Provides `Turing.MultiTapePTM.flipVerdict`, which simulates a binary fair-coin multi-tape Turing
machine `machine : Turing.MultiTapePTM k Bool State` on the exact same `k` work tapes while
tracking `Turing.OutputSummary` in the finite control state `State × Option Bool`, suppressing
intermediate output, and emitting `[false]` on halting when `machine` outputs `[true]` and `[true]`
otherwise. This preserves work-tape head trajectories (hence exact work space `s`) and halting
times `t` identically while complementing acceptance (`[true]` vs. non-`[true]`).

## Main definitions

* `Turing.MultiTapePTM.flipVerdict`: exact space- and time-preserving `[true]`/`[false]` verdict
  negation.

## Main results

* `Turing.MultiTapePTM.runsInSpace_toNTM_flipVerdict`: exact work-space preservation.
* `Turing.MultiTapePTM.runsInTime_toNTM_flipVerdict_iff`: exact halting-time equivalence.
* `Turing.MultiTapePTM.output_stepCoins_flipVerdict_of_halted`: complemented output on any halted
  coin replay.
* `Turing.MultiTapePTM.eval_runClosed_flipVerdict_false`,
  `Turing.MultiTapePTM.le_eval_runClosed_flipVerdict_true`: exact and lower-bound verdict
  probabilities for `flipVerdict`.
-/

public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeMachine
open scoped ENNReal

section FlipVerdict

variable {k : ℕ} {State : Type} {input : List Bool}

private def flipVerdictAction (o : Option Bool) (a : Turing.Action k Bool State) :
    Turing.Action k Bool (State × Option Bool) where
  inputTape := a.inputTape
  workTapes := a.workTapes
  output :=
    if a.state.isNone = true then
      some (decide ((OutputSummary.ofList (o.toList ++ a.output.toList)).toOption ≠ some true))
    else none
  state := a.state.map fun q =>
    (q, (OutputSummary.ofList (o.toList ++ a.output.toList)).toOption)

/-- **Exact verdict negation for a fair-coin decider**: runs `machine` on the same `k` work tapes
while tracking `Turing.OutputSummary` in the finite control state, emitting `[false]` on halting
when `machine` outputs `[true]` and `[true]` otherwise. Preserves work-tape space and halting
time identically. -/
def flipVerdict (machine : MultiTapePTM k Bool State) :
    MultiTapePTM k Bool (State × Option Bool) where
  initial := (machine.initial, none)
  tr q symbol work answer bit :=
    match machine.tr q.1 symbol work answer bit with
    | .step a querySymbol move => .step (flipVerdictAction q.2 a) querySymbol move
    | .query op _ => op.elim

private def flipVerdictEmbed (c : Cfg k Bool State input) :
    Cfg k Bool (State × Option Bool) input where
  state := c.state.map fun q => (q, (OutputSummary.ofList c.output).toOption)
  inputPos := c.inputPos
  workTapes := c.workTapes
  workTapePos := c.workTapePos
  output := if c.state.isNone = true then [decide (c.output ≠ [true])] else []

private theorem flipVerdictEmbed_initCfg (machine : MultiTapePTM k Bool State) :
    flipVerdictEmbed (machine.toNTM.initCfg input) = machine.flipVerdict.toNTM.initCfg input :=
  rfl

private theorem step_withCoin_flipVerdict (machine : MultiTapePTM k Bool State) (bit : Bool)
    (c : Cfg k Bool State input) :
    (machine.flipVerdict.withCoin bit).toTM.step (flipVerdictEmbed c) =
      flipVerdictEmbed ((machine.withCoin bit).toTM.step c) := by
  cases hs : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt (by simp [flipVerdictEmbed, hs]), MultiTapeTM.step_of_halt hs]
  | some q =>
    have hstate : (flipVerdictEmbed c).state =
        some (q, (OutputSummary.ofList c.output).toOption) := by simp [flipVerdictEmbed, hs]
    have hin : (flipVerdictEmbed c).inputSymbol = c.inputSymbol := rfl
    have hwork : (flipVerdictEmbed c).workTapeSymbols = c.workTapeSymbols := rfl
    rw [MultiTapeTM.step_of_state hstate, MultiTapeTM.step_of_state hs]
    cases htr : machine.tr q c.inputSymbol c.workTapeSymbols Empty.elim bit with
    | query op _ => exact op.elim
    | step a _ _ =>
      have htr1 : (machine.withCoin bit).toTM.tr q c.inputSymbol c.workTapeSymbols = a := by
        rw [← MultiTapeTM.tr_iff]
        simp [MultiTapeMachine.toTM, MultiTapeTM.ofTr, withCoin, htr]
      have htr2 : (machine.flipVerdict.withCoin bit).toTM.tr
            (q, (OutputSummary.ofList c.output).toOption)
            (flipVerdictEmbed c).inputSymbol (flipVerdictEmbed c).workTapeSymbols =
          flipVerdictAction (OutputSummary.ofList c.output).toOption a := by
        rw [← MultiTapeTM.tr_iff]
        simp [MultiTapeMachine.toTM, MultiTapeTM.ofTr, withCoin, flipVerdict, hin, hwork, htr]
      rw [htr1, htr2]
      refine Cfg.ext ?_ rfl rfl rfl ?_
      · simp only [flipVerdictAction, flipVerdictEmbed, Turing.Action.apply_state,
          Turing.Action.apply_output, OutputSummary.ofList_toOption_append]
      · simp only [flipVerdictAction, flipVerdictEmbed, Turing.Action.apply_output,
          Turing.Action.apply_state, hs, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, OutputSummary.ofList_toOption_append, ne_eq,
          OutputSummary.toOption_eq_some_true_iff, OutputSummary.ofList_eq_accept_iff]
        split_ifs <;> rfl

private theorem stepCoins_flipVerdict (machine : MultiTapePTM k Bool State) (coins : List Bool)
    (c : Cfg k Bool State input) :
    machine.flipVerdict.stepCoins coins (flipVerdictEmbed c) =
      flipVerdictEmbed (machine.stepCoins coins c) := by
  induction coins generalizing c with
  | nil => rfl
  | cons bit coins ih => rw [stepCoins_cons, stepCoins_cons, step_withCoin_flipVerdict, ih]

private theorem exists_runPath_of_flipVerdict (machine : MultiTapePTM k Bool State)
    (p : machine.flipVerdict.toNTM.RunPath input) {c : Cfg k Bool State input}
    (hhead : p.head = flipVerdictEmbed c) :
    ∃ q : machine.toNTM.RunPath input, q.head = c ∧ p.last = flipVerdictEmbed q.last ∧
      ∀ i, MultiTapeNTM.RunPath.visitedByTapeHead p i =
        MultiTapeNTM.RunPath.visitedByTapeHead q i := by
  induction p using RelSeries.inductionOn' with
  | singleton x =>
    subst hhead
    refine ⟨RelSeries.singleton _ c, rfl, rfl, fun i => ?_⟩
    ext z
    simp [MultiTapeNTM.RunPath.mem_visitedByTapeHead, RelSeries.mem_def, RelSeries.singleton,
      flipVerdictEmbed]
  | snoc p d hd ih =>
    obtain ⟨q, hqhead, hplast, hqvis⟩ := ih (by simpa using hhead)
    change machine.flipVerdict.toNTM.Step p.last d at hd
    rw [hplast, step_toNTM_iff] at hd
    obtain ⟨bit, rfl⟩ := hd
    refine ⟨q.snoc ((machine.withCoin bit).toTM.step q.last)
        ((machine.step_toNTM_iff).mpr ⟨bit, rfl⟩),
      by simpa using hqhead, by simpa using step_withCoin_flipVerdict machine bit q.last,
      fun i => ?_⟩
    rw [MultiTapeNTM.RunPath.visitedByTapeHead_snoc,
      MultiTapeNTM.RunPath.visitedByTapeHead_snoc, step_withCoin_flipVerdict, hqvis i]
    rfl

/-- **`flipVerdict` preserves space bounds identically.** -/
theorem runsInSpace_toNTM_flipVerdict (machine : MultiTapePTM k Bool State) {s : ℕ}
    (hs : machine.toNTM.RunsInSpace input s) :
    machine.flipVerdict.toNTM.RunsInSpace input s := fun p => by
  obtain ⟨q, hqhead, -, hqvis⟩ :=
    exists_runPath_of_flipVerdict machine p.toRunPath
      (p.head_eq.trans (flipVerdictEmbed_initCfg machine).symm)
  have hspace : MultiTapeNTM.RunPath.space p.toRunPath = MultiTapeNTM.RunPath.space q := by
    simp only [MultiTapeNTM.RunPath.space, MultiTapeNTM.RunPath.spaceUsedByTape, hqvis]
  rw [MultiTapeNTM.ComputationPath.space, hspace]
  exact hs ⟨q, hqhead⟩

/-- **`flipVerdict` preserves halting times identically.** -/
@[simp, scoped grind =]
theorem runsInTime_toNTM_flipVerdict_iff (machine : MultiTapePTM k Bool State) {t : ℕ} :
    machine.flipVerdict.toNTM.RunsInTime input t ↔ machine.toNTM.RunsInTime input t := by
  rw [runsInTime_iff_stepCoins, runsInTime_iff_stepCoins]
  refine forall_congr' fun coins => imp_congr_right fun _ => ?_
  rw [← flipVerdictEmbed_initCfg, stepCoins_flipVerdict]
  simp [Cfg.Halted, flipVerdictEmbed]

/-- On any coin string where `machine` halts, `machine.flipVerdict` outputs `[false]` when
`machine` outputs `[true]` and `[true]` otherwise. -/
theorem output_stepCoins_flipVerdict_of_halted (machine : MultiTapePTM k Bool State)
    {coins : List Bool} (hhalt : (machine.stepCoins coins (machine.toNTM.initCfg input)).Halted) :
    (machine.flipVerdict.stepCoins coins (machine.flipVerdict.toNTM.initCfg input)).output =
      [decide ((machine.stepCoins coins (machine.toNTM.initCfg input)).output ≠ [true])] := by
  rw [← flipVerdictEmbed_initCfg, stepCoins_flipVerdict]
  simp only [flipVerdictEmbed,
    show (machine.stepCoins coins (machine.toNTM.initCfg input)).state = none from hhalt,
    Option.isNone_none, ↓reduceIte]

private theorem runClosedCoins_flipVerdict_of_halted (machine : MultiTapePTM k Bool State)
    {t : ℕ} (ht : machine.toNTM.RunsInTime input t) {coins : List Bool} (hlen : coins.length = t) :
    machine.flipVerdict.runClosedCoins coins input =
      [decide (machine.runClosedCoins coins input ≠ [true])] := by
  rw [runClosedCoins, tapes_runClosedConfigFromCoins, ← initCfg_toNTM,
    output_stepCoins_flipVerdict_of_halted machine (machine.halted_stepCoins ht hlen.ge),
    runClosedCoins, tapes_runClosedConfigFromCoins, ← initCfg_toNTM]

/-- Once every branch halts within `t` steps, `machine.flipVerdict` outputs `[false]` with the
exact probability that `machine` outputs `[true]`. -/
theorem eval_runClosed_flipVerdict_false (machine : MultiTapePTM k Bool State) {t : ℕ}
    (ht : machine.toNTM.RunsInTime input t) :
    ProbComp.eval (machine.flipVerdict.runClosed t input) [false] =
      ProbComp.eval (machine.runClosed t input) [true] := by
  classical
  rw [eval_runClosed_eq_map_coins, eval_runClosed_eq_map_coins,
    BitString.uniformList_map_apply, BitString.uniformList_map_apply]
  refine congrArg (fun n : ℕ => (n : ℝ≥0∞) / 2 ^ t) (congrArg Finset.card ?_)
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    runClosedCoins_flipVerdict_of_halted machine ht (List.length_ofFn (f := w)),
    List.cons.injEq, and_true, decide_eq_false_iff_not, not_not]

/-- Once every branch halts within `t` steps, `machine.flipVerdict` outputs `[true]` with
probability at least the probability that `machine` outputs `[false]`. -/
theorem le_eval_runClosed_flipVerdict_true (machine : MultiTapePTM k Bool State) {t : ℕ}
    (ht : machine.toNTM.RunsInTime input t) :
    ProbComp.eval (machine.runClosed t input) [false] ≤
      ProbComp.eval (machine.flipVerdict.runClosed t input) [true] := by
  classical
  rw [eval_runClosed_eq_map_coins, eval_runClosed_eq_map_coins,
    BitString.uniformList_map_apply, BitString.uniformList_map_apply]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun w hw => ?_)) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    runClosedCoins_flipVerdict_of_halted machine ht (List.length_ofFn (f := w)),
    List.cons.injEq, and_true, decide_eq_true_eq] at hw ⊢
  rw [hw]
  decide

end FlipVerdict

end Turing.MultiTapePTM
