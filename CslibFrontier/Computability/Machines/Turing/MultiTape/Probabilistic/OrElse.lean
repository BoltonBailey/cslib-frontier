/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential.CoinTape

import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Running a second fair-coin machine when the first does not accept

`first.orElse second` runs `first` on its own block of work tapes, with its output suppressed and
summarized in the control state by `Turing.OutputSummary`. If `first` halts with
output `[true]`, the machine outputs `true` and halts. Otherwise it moves the input head back to
the first input symbol and runs `second` on a separate, blank block of work tapes, with fresh coins.
One more work tape holds a flag recording that `first` accepted; the two phases are joined by
`Turing.MultiTapePTM.seq`. Both machines use the Boolean alphabet over an arbitrary oracle
operation signature `Operation : Type` (`Empty` for closed machines, leaving no external query
channels; for open-oracle executions, query channels need only be clean on fallback outcomes
(every output word other than `[true]`, such as `[]`, `[false]`, or `[true, true]`) where
`second` is invoked, while `[true]` outcomes return immediately without requiring clean channels or
invoking `second`).

If `first` halts within `t₁` steps and (on fallback outcomes other than `[true]`) `second` halts
within `t₂` steps on an input of length `n`, then `first.orElse second` halts on every branch within
`t₁ + (n + 2 + t₂)` steps: rewinding the input head takes at most `n + 2` steps. Its output
distribution is that of the program "run `first`; if it outputs `[true]`, output `[true]`, and
otherwise run `second`".
Since each invoked phase halts, this is exact, not a bound. Every work-tape head stays within the
cells that `first` or `second` alone would use, so a space bound for both machines gives one for
the combination.

The halting and output-distribution theorems are proved in the general open-oracle setting
(`orElse_runOracle_halted`, `eval_runOracle_orElse`), and the closed `runClosed` theorems
(`orElse_halted`, `eval_runClosed_orElse`) follow by specializing `Operation := Empty` via
`runOracleConfigFrom_empty` and `runOracle_eq_sample_runClosed`. Closed replay simulation
(`runClosedConfigFromCoins_map`, `eval_runClosedConfigFrom_map`,
`eval_runClosedConfigFrom_succ_of_step`) supports invariant and work-tape space reasoning.

## Main definitions

* `Turing.MultiTapePTM.orElse`: run `second` if `first` does not accept.

## Main results

* `Turing.MultiTapePTM.runClosedConfigFromCoins_map`,
  `Turing.MultiTapePTM.eval_runClosedConfigFrom_map`: one-step simulation of coin replays and of
  configuration distributions.
* `Turing.MultiTapePTM.eval_runClosedConfigFrom_succ_of_step`: a step that does not depend on the
  coin is taken with certainty.
* `Turing.MultiTapePTM.step_withCoin_seq_left`, `Turing.MultiTapePTM.step_withCoin_seq_right`:
  steps of a sequential machine under a fixed coin.
* `Turing.MultiTapePTM.orElse_halted`, `Turing.MultiTapePTM.orElse_runOracle_halted`: the
  combined closed and open-oracle halting time bounds.
* `Turing.MultiTapePTM.eval_runClosed_orElse`, `Turing.MultiTapePTM.eval_runOracle_orElse`: the
  combined closed and open-oracle joint output distributions.
* `Turing.MultiTapePTM.runsInSpace_toNTM_orElse`: the space bound of the nondeterministic view.

## References

Repeating a one-sided-error algorithm and accepting when some run accepts is the standard error
reduction for one-sided error [Arora and Barak, Section 7.4.1][AroraBarak09]; see
`Cslib.Complexity.mem_RL_iff_error_le` for its use in randomized logarithmic space.
-/

public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

section Simulation

variable {k k' : ℕ} {Symbol S S' : Type} {input : List Symbol}

/-- A map of configurations that commutes with each coin's step commutes with every replay. -/
theorem runClosedConfigFromCoins_map (M : MultiTapePTM k Symbol S)
    (N : MultiTapePTM k' Symbol S')
    (f : Config k Symbol S Empty input → Config k' Symbol S' Empty input)
    (h : ∀ bit c, (N.withCoin bit).step (f c) = f ((M.withCoin bit).step c))
    (coins : List Bool) (c : Config k Symbol S Empty input) :
    N.runClosedConfigFromCoins coins (f c) = f (M.runClosedConfigFromCoins coins c) := by
  induction coins generalizing c with
  | nil => rfl
  | cons bit coins ih => simpa only [runClosedConfigFromCoins, List.foldl_cons, h] using ih _

/-- **One-step simulation.** A map of configurations that commutes with each coin's step maps the
closed configuration distribution. -/
theorem eval_runClosedConfigFrom_map (M : MultiTapePTM k Symbol S)
    (N : MultiTapePTM k' Symbol S')
    (f : Config k Symbol S Empty input → Config k' Symbol S' Empty input)
    (h : ∀ bit c, (N.withCoin bit).step (f c) = f ((M.withCoin bit).step c))
    (fuel : ℕ) (c : Config k Symbol S Empty input) :
    ProbComp.eval (N.runClosedConfigFrom fuel (f c)) =
      (ProbComp.eval (M.runClosedConfigFrom fuel c)).map f := by
  rw [eval_runClosedConfigFrom_eq_map_coins, eval_runClosedConfigFrom_eq_map_coins, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun coins => runClosedConfigFromCoins_map M N f h coins c)

/-- A step that does not depend on the coin is taken with certainty. -/
theorem eval_runClosedConfigFrom_succ_of_step (N : MultiTapePTM k' Symbol S')
    {c c' : Config k' Symbol S' Empty input} (h : ∀ bit, (N.withCoin bit).step c = c')
    (fuel : ℕ) :
    ProbComp.eval (N.runClosedConfigFrom (fuel + 1) c) =
      ProbComp.eval (N.runClosedConfigFrom fuel c') := by
  rw [eval_runClosedConfigFrom_succ]
  simp only [h, PMF.bind_const]


end Simulation

namespace OrElse

variable {k₁ k₂ : ℕ}

/-! ### Tape layout -/

/-- The work tapes of the combined machine: those of the first machine, those of the second
machine, and one flag tape recording that the first machine accepted. -/
private def layout {α : Type*} (w₁ : Fin k₁ → α) (w₂ : Fin k₂ → α) (f : α) :
    Fin (k₁ + k₂ + 1) → α :=
  Fin.append (Fin.append w₁ w₂) fun _ => f

/-- The tape of the combined machine holding tape `i` of the first machine. -/
private def tape₁ (k₂ : ℕ) (i : Fin k₁) : Fin (k₁ + k₂ + 1) := Fin.castAdd 1 (Fin.castAdd k₂ i)

/-- The tape of the combined machine holding tape `j` of the second machine. -/
private def tape₂ (k₁ : ℕ) (j : Fin k₂) : Fin (k₁ + k₂ + 1) := Fin.castAdd 1 (Fin.natAdd k₁ j)

/-- The flag tape. -/
private def flagTape (k₁ k₂ : ℕ) : Fin (k₁ + k₂ + 1) := Fin.natAdd (k₁ + k₂) 0

variable {α : Type*} {w₁ : Fin k₁ → α} {w₂ : Fin k₂ → α} {f : α}

@[simp] private theorem layout_tape₁ (i : Fin k₁) : layout w₁ w₂ f (tape₁ k₂ i) = w₁ i := by
  simp [layout, tape₁]

@[simp] private theorem layout_tape₂ (j : Fin k₂) : layout w₁ w₂ f (tape₂ k₁ j) = w₂ j := by
  simp [layout, tape₂]

@[simp] private theorem layout_flagTape : layout w₁ w₂ f (flagTape k₁ k₂) = f := by
  simp [layout, flagTape]

private theorem funext_layout {g h : Fin (k₁ + k₂ + 1) → α}
    (h₁ : ∀ i, g (tape₁ k₂ i) = h (tape₁ k₂ i))
    (h₂ : ∀ j, g (tape₂ k₁ j) = h (tape₂ k₁ j)) (hf : g (flagTape k₁ k₂) = h (flagTape k₁ k₂)) :
    g = h := by
  exact funext <| Fin.addCases (Fin.addCases h₁ h₂) fun i => Fin.fin_one_eq_zero i ▸ hf

/-! ### The first phase -/

variable {S₁ S₂ Operation : Type} {input : List Bool}

/-- The flag tape after the first machine has accepted. -/
private def flagWord : ℤ → Option Bool := Function.update (fun _ => none) 0 (some true)

/-- An action of the first machine on its block of tapes, with the output suppressed and its
`Turing.OutputSummary` kept in the control state as an `Option Bool`. A halting action that
accepts writes the flag. -/
private def trackAction (o : Option Bool) (a : Turing.Action k₁ Bool S₁) :
    Turing.Action (k₁ + k₂ + 1) Bool (S₁ × Option Bool) where
  inputTape := a.inputTape
  workTapes := layout a.workTapes (fun _ => (none, 0))
    (if a.state.isNone = true ∧
        (OutputSummary.ofList (o.toList ++ a.output.toList)).toOption = some true then
      (some (some true), 0) else (none, 0))
  output := none
  state := a.state.map fun q =>
    (q, (OutputSummary.ofList (o.toList ++ a.output.toList)).toOption)

/-- The first phase: run `first` on its block of tapes, tracking the class of its output instead
of writing it, and record acceptance on the flag tape. -/
private def track (first : MultiTapePTM k₁ Bool S₁ Operation) (k₂ : ℕ) :
    MultiTapePTM (k₁ + k₂ + 1) Bool (S₁ × Option Bool) Operation where
  initial := (first.initial, none)
  tr q symbol work answer bit :=
    match first.tr q.1 symbol (fun i => work (tape₁ k₂ i)) answer bit with
    | .step a querySymbol move => .step (trackAction q.2 a) querySymbol move
    | .query channel next => .query channel (next, q.2)

/-- The flag tape left by the first phase on reaching `c`: set exactly when `c` has halted with
output `[true]`. -/
private def flagOf (c : Cfg k₁ Bool S₁ input) : ℤ → Option Bool :=
  if c.state.isNone = true ∧ c.output = [true] then flagWord else fun _ => none

/-- A configuration of the first machine as a configuration of the first phase. -/
private def embed₁ (k₂ : ℕ) (c : Cfg k₁ Bool S₁ input) :
    Cfg (k₁ + k₂ + 1) Bool (S₁ × Option Bool) input where
  state := c.state.map fun q => (q, (OutputSummary.ofList c.output).toOption)
  inputPos := c.inputPos
  workTapes := layout c.workTapes (fun _ _ => none) (flagOf c)
  workTapePos := layout c.workTapePos (fun _ => 0) 0
  output := []

private theorem workTapeSymbols_embed₁ (c : Cfg k₁ Bool S₁ input) (i : Fin k₁) :
    (embed₁ k₂ c).workTapeSymbols (tape₁ k₂ i) = c.workTapeSymbols i := by
  simp [Cfg.workTapeSymbols, embed₁]

private theorem apply_trackAction (c : Cfg k₁ Bool S₁ input) (hc : c.state.isSome = true)
    (a : Turing.Action k₁ Bool S₁) :
    (trackAction (k₂ := k₂) (OutputSummary.ofList c.output).toOption a).apply (embed₁ k₂ c) =
      embed₁ k₂ (a.apply c) := by
  have hnone : c.state.isNone = false := by
    simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hc
  refine Cfg.ext (by simp [trackAction, embed₁, OutputSummary.ofList_toOption_append]) rfl ?_ ?_
    (by simp [trackAction, embed₁])
  · refine funext_layout (fun _ => by simp [trackAction, embed₁, Turing.Action.apply_workTapes])
      (fun _ => by simp [trackAction, embed₁, Turing.Action.apply_workTapes]) ?_
    simp only [trackAction, embed₁, flagOf, Turing.Action.apply_workTapes, layout_flagTape,
      hnone, Bool.false_eq_true, false_and, ite_false, Turing.Action.apply_state,
      Turing.Action.apply_output, OutputSummary.ofList_toOption_append,
      OutputSummary.toOption_eq_some_true_iff, OutputSummary.ofList_eq_accept_iff]
    split_ifs <;> rfl
  · apply funext_layout <;> simp only [trackAction, embed₁, Turing.Action.apply_workTapePos,
      layout_tape₁, layout_tape₂, layout_flagTape] <;> (try split_ifs) <;> simp

/-- Lift a map of tapes to configurations preserving external oracle channels. -/
private def liftCfg {k k' : ℕ} {S S' Op : Type} (f : Cfg k Bool S input → Cfg k' Bool S' input)
    (c : Config k Bool S Op input) : Config k' Bool S' Op input :=
  { tapes := f c.tapes, channels := c.channels }

private theorem step_track (first : MultiTapePTM k₁ Bool S₁) (bit : Bool)
    (c : Config k₁ Bool S₁ Empty input) :
    ((track first k₂).withCoin bit).step (liftCfg (embed₁ k₂) c) =
      liftCfg (embed₁ k₂) ((first.withCoin bit).step c) := by
  rw [Config.eq_iff_tapes_eq]
  cases hs : c.tapes.state with
  | none => simp [MultiTapeMachine.step, liftCfg, embed₁, hs]
  | some q =>
    have hstate : (liftCfg (embed₁ k₂) c).tapes.state =
        some (q, (OutputSummary.ofList c.tapes.output).toOption) := by
      simp [liftCfg, embed₁, hs]
    have hwork : (fun i => (liftCfg (embed₁ k₂) c).tapes.workTapeSymbols (tape₁ k₂ i)) = _ :=
      funext (workTapeSymbols_embed₁ c.tapes)
    have hin : (liftCfg (embed₁ k₂) c).tapes.inputSymbol = c.tapes.inputSymbol := rfl
    simp only [MultiTapeMachine.step, hstate, hs, withCoin, track,
      Subsingleton.elim (liftCfg (embed₁ k₂) c).answerSymbols c.answerSymbols, hwork, hin]
    cases first.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
    | step a _ _ => exact apply_trackAction c.tapes (by simp [hs]) a
    | query op _ => exact op.elim

/-! ### The second phase -/

/-- Read the flag: accept if it is set, and otherwise start rewinding the input head. -/
private def checkAction (flag : Option Bool) : Turing.Action (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) :=
  if flag = some true then
    { inputTape := 0, workTapes := fun _ => (none, 0), output := some true, state := none }
  else
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none, state := some (.inl true) }

/-- Move the input head left until it reads the left end marker, then step onto the first input
symbol and start the second machine. -/
private def rewindAction (initial : S₂) (symbol : Option Bool) :
    Turing.Action (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) :=
  match symbol with
  | none =>
    { inputTape := 1, workTapes := fun _ => (none, 0), output := none,
      state := some (.inr initial) }
  | some _ =>
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none, state := some (.inl true) }

/-- An action of the second machine on its block of tapes. -/
private def secondAction (a : Turing.Action k₂ Bool S₂) :
    Turing.Action (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) where
  inputTape := a.inputTape
  workTapes := layout (fun _ => (none, 0)) a.workTapes (none, 0)
  output := a.output
  state := a.state.map .inr

/-- The second phase: accept if the flag is set, and otherwise rewind the input head and run
`second` on its block of tapes. -/
private def cont (second : MultiTapePTM k₂ Bool S₂ Operation) (k₁ : ℕ) :
    MultiTapePTM (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) Operation where
  initial := .inl false
  tr q symbol work answer bit := match q with
    | .inl false => .step (checkAction (work (flagTape k₁ k₂))) (fun _ => none) (fun _ => 0)
    | .inl true => .step (rewindAction second.initial symbol) (fun _ => none) (fun _ => 0)
    | .inr q => match second.tr q symbol (fun j => work (tape₂ k₁ j)) answer bit with
      | .step a querySymbol move => .step (secondAction a) querySymbol move
      | .query channel next => .query channel (.inr next)

/-- A configuration of the second machine as one of the second phase, with the first block of
tapes and the flag tape frozen. -/
private def embed₂ (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)
    (c : Cfg k₂ Bool S₂ input) : Cfg (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) input where
  state := c.state.map .inr
  inputPos := c.inputPos
  workTapes := layout W c.workTapes F
  workTapePos := layout P c.workTapePos 0
  output := c.output

/-- A control configuration of the second phase, before the second machine starts. -/
private def ctrl (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)
    (state : Option Bool) (pos : Fin (input.length + 2)) (out : List Bool) :
    Cfg (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) input where
  state := state.map .inl
  inputPos := pos
  workTapes := layout W (fun _ _ => none) F
  workTapePos := layout P (fun _ => 0) 0
  output := out

variable (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ) (F : ℤ → Option Bool)

private theorem apply_secondAction (c : Cfg k₂ Bool S₂ input) (a : Turing.Action k₂ Bool S₂) :
    (secondAction (k₁ := k₁) a).apply (embed₂ W P F c) = embed₂ W P F (a.apply c) := by
  refine Cfg.ext (by simp [secondAction, embed₂]) rfl ?_ ?_ (by simp [secondAction, embed₂])
  · apply funext_layout <;> simp [secondAction, embed₂, Turing.Action.apply_workTapes]
  · apply funext_layout <;> simp [secondAction, embed₂]

private theorem step_cont_embed₂ (second : MultiTapePTM k₂ Bool S₂) (bit : Bool)
    (c : Config k₂ Bool S₂ Empty input) :
    ((cont second k₁).withCoin bit).step (liftCfg (embed₂ W P F) c) =
      liftCfg (embed₂ W P F) ((second.withCoin bit).step c) := by
  rw [Config.eq_iff_tapes_eq]
  cases hs : c.tapes.state with
  | none => simp [MultiTapeMachine.step, liftCfg, embed₂, hs]
  | some q =>
    have hstate : (liftCfg (embed₂ W P F) c).tapes.state = some (.inr q) := by
      simp [liftCfg, embed₂, hs]
    have hwork : (fun j => (liftCfg (embed₂ W P F) c).tapes.workTapeSymbols (tape₂ k₁ j)) =
        c.tapes.workTapeSymbols := funext fun _ => by simp [liftCfg, embed₂, Cfg.workTapeSymbols]
    have hin : (liftCfg (embed₂ W P F) c).tapes.inputSymbol = c.tapes.inputSymbol := rfl
    simp only [MultiTapeMachine.step, hstate, hs, withCoin, cont,
      Subsingleton.elim (liftCfg (embed₂ W P F) c).answerSymbols c.answerSymbols, hwork, hin]
    cases second.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
    | step a _ _ => exact apply_secondAction W P F c.tapes a
    | query op _ => exact op.elim

private theorem step_cont_check (second : MultiTapePTM k₂ Bool S₂) (bit : Bool)
    (pos : Fin (input.length + 2)) (out : List Bool) :
    ((cont second k₁).withCoin bit).step
        ({ tapes := ctrl W P F (some false) pos out } : Config _ Bool _ Empty input) =
      { tapes := if F 0 = some true then ctrl W P F none pos (out ++ [true])
          else ctrl W P F (some true) (moveInputPos pos (-1)) out } := by
  rw [Config.eq_iff_tapes_eq]
  change (checkAction ((ctrl (S₂ := S₂) W P F (some false) pos out).workTapeSymbols
    (flagTape k₁ k₂))).apply _ = _
  simp only [ctrl, Cfg.workTapeSymbols, layout_flagTape, checkAction]
  split_ifs <;> tm_step [ctrl]

private theorem step_cont_rewind (second : MultiTapePTM k₂ Bool S₂) (bit : Bool)
    (pos : Fin (input.length + 2)) (out : List Bool) :
    ((cont second k₁).withCoin bit).step
        ({ tapes := ctrl W P F (some true) pos out } : Config _ Bool _ Empty input) =
      match (ctrl (k₂ := k₂) (S₂ := S₂) W P F (some true) pos out).inputSymbol with
      | none => { tapes := embed₂ W P F (Cfg.mk (some second.initial) (moveInputPos pos 1)
          (fun _ _ => none) (fun _ => 0) out) }
      | some _ => { tapes := ctrl W P F (some true) (moveInputPos pos (-1)) out } := by
  rw [Config.eq_iff_tapes_eq]
  change (rewindAction second.initial
    (ctrl (k₂ := k₂) (S₂ := S₂) W P F (some true) pos out).inputSymbol).apply _ = _
  cases (ctrl (k₂ := k₂) (S₂ := S₂) W P F (some true) pos out).inputSymbol <;>
    tm_step [ctrl, embed₂, rewindAction]

private theorem moveInputPos_zero_one {n : ℕ} : moveInputPos (0 : Fin (n + 2)) 1 = 1 :=
  Fin.ext (by simp [moveInputPos])

end OrElse

variable {k₁ k₂ : ℕ} {S₁ S₂ Operation : Type}

/-- **Run a second machine if the first does not accept.** The machine runs `first` on its own
work tapes, with its output suppressed and summarized in the control state. If `first` halts
with output `[true]`, it outputs `true` and halts. Otherwise it moves the input head back to the
first input symbol and runs `second` on fresh work tapes, with fresh coins. One additional work
tape holds a flag recording the outcome of `first`. -/
noncomputable def orElse (first : MultiTapePTM k₁ Bool S₁ Operation)
    (second : MultiTapePTM k₂ Bool S₂ Operation) :
    MultiTapePTM (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ (Bool ⊕ S₂)) Operation :=
  (OrElse.track first k₂).seq (OrElse.cont second k₁)

namespace OrElse

private theorem initialConfig_orElse (first : MultiTapePTM k₁ Bool S₁ Operation)
    (second : MultiTapePTM k₂ Bool S₂ Operation) (input : List Bool) :
    (first.orElse second).initialConfig input = Sequential.left (cont second k₁)
      (liftCfg (embed₁ k₂) (first.initialConfig input)) := by
  refine Config.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl
  · apply funext_layout <;> simp [liftCfg, embed₁, flagOf, initialConfig, Sequential.left,
      Cfg.mapState]
  · apply funext_layout <;> simp [liftCfg, embed₁, initialConfig, Sequential.left, Cfg.mapState]

section Oracle

variable {OracleState : Type} [DecidableEq Operation] {input : List Bool}

omit [DecidableEq Operation] in
private theorem step_of_channels {k : ℕ} {S : Type} (c : Cfg k Bool S input)
    (ch : Operation → Channel Bool) (a : Turing.Action k Bool S) :
    ({ tapes := c, channels := ch } : Config k Bool S Operation input).step
        a (fun _ => none) (fun _ => 0) =
      { tapes := a.apply c, channels := ch } :=
  Config.ext rfl (funext fun op => by cases hop : ch op; simp [Config.step, hop])

private theorem runOracleConfigFrom_track (first : MultiTapePTM k₁ Bool S₁ Operation)
    (fuel : ℕ) (c : Config k₁ Bool S₁ Operation input) :
    (track first k₂).runOracleConfigFrom fuel (liftCfg (embed₁ k₂) c) =
      liftCfg (embed₁ k₂) <$> first.runOracleConfigFrom fuel c := by
  have hsim := MultiTapeMachine.runConfigFrom_map first (track first k₂)
    (fun ch => ch <$> ProbOracleComp.sample
      (spec := fun _ : Operation × List Bool => List Bool) (ProbComp.uniform Bool))
    (fun ch => ch <$> ProbOracleComp.sample
      (spec := fun _ : Operation × List Bool => List Bool) (ProbComp.uniform Bool))
    (fun op w => ProbOracleComp.query (op, w))
    (fun op w => ProbOracleComp.query (op, w)) (liftCfg (embed₁ k₂))
    (fun cfg => by
      cases hs : cfg.tapes.state with
      | none => simp [MultiTapeMachine.runConfigFrom, liftCfg, embed₁, hs]
      | some q =>
        have hst : (liftCfg (embed₁ k₂) cfg).tapes.state =
            some (q, (OutputSummary.ofList cfg.tapes.output).toOption) := by
          simp [liftCfg, embed₁, hs]
        have hwk : (fun i => (liftCfg (embed₁ k₂) cfg).tapes.workTapeSymbols (tape₁ k₂ i)) =
            cfg.tapes.workTapeSymbols := funext (workTapeSymbols_embed₁ cfg.tapes)
        have hin : (liftCfg (embed₁ k₂) cfg).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
        have hch : (liftCfg (embed₁ k₂) cfg).channels = cfg.channels := rfl
        have hans : (liftCfg (embed₁ k₂) cfg).answerSymbols = cfg.answerSymbols := rfl
        simp only [MultiTapeMachine.runConfigFrom, hst, hs, bind_map_left, map_bind]
        congr 1 with bit : 1
        dsimp only [track]
        rw [hin, hwk, hans]
        cases htr : first.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols bit with
        | step a qs mv =>
          simp only [map_pure]
          exact congrArg pure (Config.ext (apply_trackAction cfg.tapes (by simp [hs]) a) rfl)
        | query op next =>
          simp only [hch, map_bind]
          refine congrArg (_ >>= ·) (funext fun ans => ?_)
          simp only [map_pure]
          exact congrArg pure
            (Config.ext (by simp [liftCfg, embed₁, Config.receive, flagOf, hs]) rfl))
    fuel c
  exact hsim

private theorem runOracleConfigFrom_cont_embed₂ (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ)
    (F : ℤ → Option Bool) (second : MultiTapePTM k₂ Bool S₂ Operation) (fuel : ℕ)
    (c : Config k₂ Bool S₂ Operation input) :
    (cont second k₁).runOracleConfigFrom fuel (liftCfg (embed₂ W P F) c) =
      liftCfg (embed₂ W P F) <$> second.runOracleConfigFrom fuel c := by
  have hsim := MultiTapeMachine.runConfigFrom_map second (cont second k₁)
    (fun ch => ch <$> ProbOracleComp.sample
      (spec := fun _ : Operation × List Bool => List Bool) (ProbComp.uniform Bool))
    (fun ch => ch <$> ProbOracleComp.sample
      (spec := fun _ : Operation × List Bool => List Bool) (ProbComp.uniform Bool))
    (fun op w => ProbOracleComp.query (op, w))
    (fun op w => ProbOracleComp.query (op, w)) (liftCfg (embed₂ W P F))
    (fun cfg => by
      cases hs : cfg.tapes.state with
      | none => simp [MultiTapeMachine.runConfigFrom, liftCfg, embed₂, hs]
      | some q =>
        have hst : (liftCfg (embed₂ W P F) cfg).tapes.state = some (.inr q) := by
          simp [liftCfg, embed₂, hs]
        have hwk : (fun j => (liftCfg (embed₂ W P F) cfg).tapes.workTapeSymbols
            (tape₂ k₁ j)) = cfg.tapes.workTapeSymbols :=
          funext fun _ => by simp [liftCfg, embed₂, Cfg.workTapeSymbols]
        have hin : (liftCfg (embed₂ W P F) cfg).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
        have hch : (liftCfg (embed₂ W P F) cfg).channels = cfg.channels := rfl
        have hans : (liftCfg (embed₂ W P F) cfg).answerSymbols = cfg.answerSymbols := rfl
        simp only [MultiTapeMachine.runConfigFrom, hst, hs, bind_map_left, map_bind]
        congr 1 with bit : 1
        dsimp only [cont]
        rw [hin, hwk, hans]
        cases htr : second.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols bit with
        | step a qs mv =>
          simp only [map_pure]
          exact congrArg pure (Config.ext (apply_secondAction W P F cfg.tapes a) rfl)
        | query op next =>
          simp only [hch, map_bind]
          refine congrArg (_ >>= ·) (funext fun ans => ?_)
          simp only [map_pure]
          exact congrArg pure (Config.ext (by simp [liftCfg, embed₂, Config.receive]) rfl))
    fuel c
  exact hsim

private theorem eval_runOracle_cont_rewind (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ)
    (F : ℤ → Option Bool) (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (ch : Operation → Channel Bool) (out : List Bool) (m : ℕ) (s : OracleState) :
    ∀ (q : ℕ) (pos : Fin (input.length + 2)), pos.val = q → q ≤ input.length →
      ProbOracleComp.runWith oracle ((cont second k₁).runOracleConfigFrom (m + (q + 1))
        { tapes := ctrl W P F (some true) pos out, channels := ch }) s =
      ProbOracleComp.runWith oracle ((cont second k₁).runOracleConfigFrom m
        { tapes := embed₂ W P F (Cfg.mk (some second.initial) 1 (fun _ _ => none) (fun _ => 0)
          out), channels := ch }) s
  | 0, pos, hpos, _ => by
    obtain rfl : pos = 0 := Fin.ext hpos
    rw [run_interpret_runOracleConfigFrom_succ_step _ _ _ _ s rfl fun _ => rfl]
    rw [show (({ tapes := ctrl W P F (some true) 0 out, channels := ch } :
        Config (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) Operation input).step
        (rewindAction second.initial (ctrl W P F (some true) 0 out).inputSymbol)
        (fun _ => none) (fun _ => 0)) =
      { tapes := embed₂ W P F (Cfg.mk (some second.initial) 1 (fun _ _ => none) (fun _ => 0) out),
        channels := ch } from by
      rw [step_of_channels]
      refine Config.ext ?_ rfl
      tm_step [Cfg.inputSymbol, ctrl, rewindAction, embed₂]]
  | q + 1, pos, hpos, hq => by
    have hsym : (ctrl (k₂ := k₂) (S₂ := S₂) W P F (some true) pos out).inputSymbol =
        some input[q] :=
      inputSymbolInner q (by simp only [ctrl, hpos]; omega) hq
    have hne : pos ≠ 0 := fun h => by simp [h] at hpos
    rw [← Nat.add_assoc m (q + 1) 1,
      run_interpret_runOracleConfigFrom_succ_step _ _ _ _ s rfl fun _ => rfl]
    rw [show (({ tapes := ctrl W P F (some true) pos out, channels := ch } :
        Config (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) Operation input).step
        (rewindAction second.initial (ctrl W P F (some true) pos out).inputSymbol)
        (fun _ => none) (fun _ => 0)) =
      { tapes := ctrl W P F (some true) (moveInputPos pos .neg) out, channels := ch } from by
      rw [step_of_channels, hsym]
      refine Config.ext ?_ rfl
      tm_step [ctrl, rewindAction]]
    refine eval_runOracle_cont_rewind W P F second oracle ch out m s q _ ?_ (by omega)
    simp only [moveInputPos_neg_of_ne_left pos hne]; omega

private theorem eval_runOracle_cont_of_flag (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ)
    (F : ℤ → Option Bool) (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (ch : Operation → Channel Bool) (hF : F 0 = some true)
    (pos : Fin (input.length + 2)) (out : List Bool) (m : ℕ) (s : OracleState) :
    ProbOracleComp.runWith oracle ((cont second k₁).runOracleConfigFrom (m + 1)
        { tapes := ctrl W P F (some false) pos out, channels := ch }) s =
      PMF.pure ({ tapes := ctrl W P F none pos (out ++ [true]), channels := ch }, s) := by
  rw [run_interpret_runOracleConfigFrom_succ_step _ _ _ _ s rfl fun _ => rfl]
  have hstep : ({ tapes := ctrl W P F (some false) pos out, channels := ch } :
      Config (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) Operation input).step
      (checkAction (F 0)) (fun _ => none) (fun _ => 0) =
      { tapes := ctrl W P F none pos (out ++ [true]), channels := ch } := by
    rw [step_of_channels]
    refine Config.ext ?_ rfl
    tm_step [checkAction, hF, ctrl]
  have hsym : ({ tapes := ctrl W P F (some false) pos out, channels := ch } :
      Config (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) Operation input).tapes.workTapeSymbols
      (flagTape k₁ k₂) = F 0 := by
    simp [Cfg.workTapeSymbols, ctrl]
  rw [hsym, hstep, runOracleConfigFrom, MultiTapePTM.runConfigFrom,
    MultiTapeMachine.runConfigFrom_halted _ _ _ _ _ rfl, ProbOracleComp.runWith_pure]

private theorem eval_runOracle_cont_of_not_flag (W : Fin k₁ → ℤ → Option Bool) (P : Fin k₁ → ℤ)
    (F : ℤ → Option Bool) (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (ch : Operation → Channel Bool) (hF : F 0 ≠ some true)
    (pos : Fin (input.length + 2)) (t : ℕ) (s : OracleState)
    (ht : ∀ final ∈ (ProbOracleComp.runWith oracle (second.runOracleConfigFrom t
        { tapes := (second.initialConfig input).tapes, channels := ch }) s).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle ((cont second k₁).runOracleConfigFrom (input.length + 2 + t)
        { tapes := ctrl W P F (some false) pos [], channels := ch }) s =
      (ProbOracleComp.runWith oracle (second.runOracleConfigFrom t
        { tapes := (second.initialConfig input).tapes, channels := ch }) s).map
        (Prod.map (liftCfg (embed₂ W P F)) id) := by
  set q := (moveInputPos pos (-1)).val with hq
  have hqle : q ≤ input.length := by
    have hmv := val_moveInputPos_eq pos (-1)
    simp only [SignType.cast] at hmv; omega
  have hfuel : input.length + 2 + t = t + (input.length - q) + (q + 1) + 1 := by omega
  rw [hfuel, run_interpret_runOracleConfigFrom_succ_step _ _ _ _ s rfl fun _ => rfl]
  have hsym : ({ tapes := ctrl W P F (some false) pos [], channels := ch } :
      Config (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) Operation input).tapes.workTapeSymbols
      (flagTape k₁ k₂) = F 0 := by
    simp [Cfg.workTapeSymbols, ctrl]
  rw [hsym, step_of_channels, show (checkAction (F 0)).apply (ctrl W P F (some false) pos []) =
    ctrl W P F (some true) (moveInputPos pos (-1)) [] from by
      tm_step [checkAction, ite_eq_right hF, ctrl]]
  rw [eval_runOracle_cont_rewind W P F second oracle ch [] _ _ q _ hq.symm hqle]
  change ProbOracleComp.runWith oracle ((cont second k₁).runOracleConfigFrom _
    (liftCfg (embed₂ W P F) { tapes := (second.initialConfig input).tapes, channels := ch })) s = _
  rw [runOracleConfigFrom_cont_embed₂, ProbOracleComp.runWith_map,
    run_interpret_runOracleConfigFrom_eq_of_halted second oracle _ (Nat.le_add_right _ _) s ht]

private noncomputable def contOracleResult (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (t : ℕ)
    (r : Config k₁ Bool S₁ Operation input × OracleState) :
    PMF (Config (k₁ + k₂ + 1) Bool (Bool ⊕ S₂) Operation input × OracleState) :=
  if r.1.tapes.output = [true] then
    PMF.pure ({
      tapes := ctrl r.1.tapes.workTapes r.1.tapes.workTapePos (flagOf r.1.tapes) none
        r.1.tapes.inputPos [true],
      channels := r.1.channels }, r.2)
  else
    (ProbOracleComp.runWith oracle (second.runOracleConfigFrom t
      { tapes := (second.initialConfig input).tapes, channels := r.1.channels }) r.2).map
      (Prod.map (liftCfg (embed₂ r.1.tapes.workTapes r.1.tapes.workTapePos (flagOf r.1.tapes))) id)

private theorem second_halted_of_fallback (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (t₂ : ℕ) (r : Config k₁ Bool S₁ Operation input × OracleState)
    (hnot : r.1.tapes.output ≠ [true])
    (hch : r.1.tapes.output ≠ [true] → r.1.channels = (second.initialConfig input).channels)
    (h₂ : r.1.tapes.output ≠ [true] → ∀ final ∈ (ProbOracleComp.runWith oracle
        (second.runOracleConfigFrom t₂ (second.initialConfig input)) r.2).support,
      final.1.tapes.state = none) :
    ∀ final ∈ (ProbOracleComp.runWith oracle (second.runOracleConfigFrom t₂
        { tapes := (second.initialConfig input).tapes, channels := r.1.channels }) r.2).support,
      final.1.tapes.state = none := by
  have hEq : ({ tapes := (second.initialConfig input).tapes, channels := r.1.channels } :
      Config k₂ Bool S₂ Operation input) = second.initialConfig input :=
    Config.ext rfl (hch hnot)
  rw [hEq]
  exact h₂ hnot

private theorem eval_runOracle_cont_start (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (t : ℕ)
    (r : Config k₁ Bool S₁ Operation input × OracleState) (hc : r.1.tapes.state = none)
    (ht : r.1.tapes.output ≠ [true] →
      ∀ final ∈ (ProbOracleComp.runWith oracle (second.runOracleConfigFrom t
        { tapes := (second.initialConfig input).tapes, channels := r.1.channels }) r.2).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle ((cont second k₁).runOracleConfigFrom (input.length + 2 + t)
      (Sequential.start (cont second k₁) (liftCfg (embed₁ k₂) r.1))) r.2 =
      contOracleResult second oracle t r := by
  change ProbOracleComp.runWith oracle ((cont second k₁).runOracleConfigFrom _
    { tapes := ctrl r.1.tapes.workTapes r.1.tapes.workTapePos (flagOf r.1.tapes) (some false)
        r.1.tapes.inputPos [], channels := r.1.channels }) r.2 = _
  unfold contOracleResult
  split_ifs with hacc
  · rw [Nat.add_right_comm (input.length + 1) 1 t]
    exact eval_runOracle_cont_of_flag _ _ _ second oracle r.1.channels
      (by simp [flagOf, hc, hacc, flagWord]) _ _ _ r.2
  · exact eval_runOracle_cont_of_not_flag _ _ _ second oracle r.1.channels
      (by simp [flagOf, hacc]) _ t r.2 (ht hacc)

private theorem halted_of_mem_support_contOracleResult (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (t : ℕ)
    (r : Config k₁ Bool S₁ Operation input × OracleState)
    (ht : r.1.tapes.output ≠ [true] →
      ∀ final ∈ (ProbOracleComp.runWith oracle (second.runOracleConfigFrom t
        { tapes := (second.initialConfig input).tapes, channels := r.1.channels }) r.2).support,
      final.1.tapes.state = none)
    {final} (hfinal : final ∈ (contOracleResult second oracle t r).support) :
    final.1.tapes.state = none := by
  unfold contOracleResult at hfinal
  split_ifs at hfinal with hacc
  · simp_all [ctrl]
  · obtain ⟨c₂, hc₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    simp [liftCfg, embed₂, ht hacc c₂ hc₂]

private theorem eval_runOracleConfigFrom_orElse (first : MultiTapePTM k₁ Bool S₁ Operation)
    (second : MultiTapePTM k₂ Bool S₂ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool))
    (input : List Bool) (t₁ t₂ : ℕ) (s : OracleState)
    (h₁ : ∀ r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).support,
      r.1.tapes.state = none)
    (hch : ∀ r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).support,
      r.1.tapes.output ≠ [true] → r.1.channels = (second.initialConfig input).channels)
    (h₂ : ∀ r ∈ (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).support,
      r.1.tapes.output ≠ [true] →
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (second.runOracleConfigFrom t₂ (second.initialConfig input)) r.2).support,
        final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle ((first.orElse second).runOracleConfigFrom
      (t₁ + (input.length + 2 + t₂)) ((first.orElse second).initialConfig input)) s =
      (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).bind fun r =>
          (contOracleResult second oracle t₂ r).map (Prod.map Sequential.right id) := by
  have hP1 : ProbOracleComp.runWith oracle ((track first k₂).runOracleConfigFrom t₁
      (liftCfg (embed₁ k₂) (first.initialConfig input))) s =
      (ProbOracleComp.runWith oracle
        (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).map
        (Prod.map (liftCfg (embed₁ k₂)) id) := by
    rw [runOracleConfigFrom_track, ProbOracleComp.runWith_map]
  have ht₂ : ∀ r ∈ (ProbOracleComp.runWith oracle
      (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).support,
      r.1.tapes.output ≠ [true] →
      ∀ final ∈ (ProbOracleComp.runWith oracle (second.runOracleConfigFrom t₂
        { tapes := (second.initialConfig input).tapes, channels := r.1.channels }) r.2).support,
        final.1.tapes.state = none := fun r hr hnot =>
    second_halted_of_fallback second oracle t₂ r hnot (hch r hr) (h₂ r hr)
  rw [initialConfig_orElse, orElse,
    run_interpret_runOracleConfigFrom_seq _ _ _ _ t₁ _ s ?hfirst ?hsecond, hP1, PMF.bind_map]
  case hfirst =>
    intro r hr
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hP1 ▸ hr)
    simp [liftCfg, embed₁, h₁ c hc]
  case hsecond =>
    intro r hr final hfinal
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hP1 ▸ hr)
    exact halted_of_mem_support_contOracleResult second oracle t₂ c (ht₂ c hc)
      (eval_runOracle_cont_start second oracle t₂ c (h₁ c hc) (ht₂ c hc) ▸ hfinal)
  exact Probability.PMF.bind_congr_on_support _ _ _ fun r hr =>
    congrArg (PMF.map (Prod.map Sequential.right id))
      (eval_runOracle_cont_start second oracle t₂ r (h₁ r hr) (ht₂ r hr))

end Oracle

/-! ### Space -/

section Space

variable (first : MultiTapePTM k₁ Bool S₁) (second : MultiTapePTM k₂ Bool S₂)
  (input : List Bool)

/-- The configuration of a machine after replaying `coins` from its initial configuration. -/
private abbrev reach {k : ℕ} {S : Type} (M : MultiTapePTM k Bool S) (input : List Bool)
    (coins : List Bool) : Config k Bool S Empty input :=
  M.runClosedConfigFromCoins coins (M.initialConfig input)

private theorem reach_append {k : ℕ} {S : Type} (M : MultiTapePTM k Bool S) (coins : List Bool)
    (bit : Bool) : reach M input (coins ++ [bit]) = (M.withCoin bit).step (reach M input coins) :=
  List.foldl_append ..

/-- Every configuration reachable by `first.orElse second`, phase by phase: the first phase, the
control states of the second phase, its accepting halt, and the second machine. -/
private def Reachable
    (c : Config (k₁ + k₂ + 1) Bool ((S₁ × Option Bool) ⊕ (Bool ⊕ S₂)) Empty input) : Prop :=
  (∃ coins, c = Sequential.left (cont second k₁) (liftCfg (embed₁ k₂) (reach first input coins)))
  ∨ (∃ coins W F b pos, c = Sequential.right
      { tapes := ctrl W (reach first input coins).tapes.workTapePos F (some b) pos [] } ∧
      (b = true → pos.val ≤ input.length))
  ∨ (∃ coins W F pos out, c = Sequential.right
      { tapes := ctrl W (reach first input coins).tapes.workTapePos F none pos out })
  ∨ (∃ coins W F coins₂, c = Sequential.right (liftCfg
      (embed₂ W (reach first input coins).tapes.workTapePos F) (reach second input coins₂)))

private theorem reachable_ctrl_step (bit : Bool) (coins : List Bool) (W : Fin k₁ → ℤ → Option Bool)
    (F : ℤ → Option Bool) (b : Bool) (pos : Fin (input.length + 2))
    (hpos : b = true → pos.val ≤ input.length) :
    Reachable first second input (((first.orElse second).withCoin bit).step (Sequential.right
      { tapes := ctrl W (reach first input coins).tapes.workTapePos F (some b) pos [] })) := by
  rw [orElse, step_withCoin_seq_right]
  cases b with
  | false =>
    rw [step_cont_check]
    split_ifs
    · exact .inr (.inr (.inl ⟨coins, W, F, pos, _, rfl⟩))
    · refine .inr (.inl ⟨coins, W, F, true, _, rfl, fun _ => ?_⟩)
      have hmv := val_moveInputPos_eq pos (-1)
      simp only [SignType.cast] at hmv; omega
  | true =>
    rw [step_cont_rewind]
    by_cases h0 : pos = 0
    · subst h0
      simp only [Cfg.inputSymbol, ctrl, Fin.val_zero, moveInputPos_zero_one]
      exact .inr (.inr (.inr ⟨coins, W, F, [], rfl⟩))
    · have hp := hpos rfl
      have hne : pos.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hsym : (ctrl (k₂ := k₂) (S₂ := S₂) W (reach first input coins).tapes.workTapePos F
          (some true) pos []).inputSymbol = some input[pos.val - 1] :=
        inputSymbolInner _ (by simp only [ctrl]; omega)
          (by omega)
      rw [hsym]
      refine .inr (.inl ⟨coins, W, F, true, _, rfl, fun _ => ?_⟩)
      change (moveInputPos pos .neg).val ≤ input.length
      simp only [moveInputPos_neg_of_ne_left pos h0]; omega

private theorem reachable_step (bit : Bool) {c} (hc : Reachable first second input c) :
    Reachable first second input (((first.orElse second).withCoin bit).step c) := by
  rcases hc with ⟨coins, rfl⟩ | ⟨coins, W, F, b, pos, rfl, hpos⟩ | ⟨coins, W, F, pos, out, rfl⟩ |
    ⟨coins, W, F, coins₂, rfl⟩
  · by_cases hrun : (reach first input coins).tapes.state = none
    · rw [Sequential.left_halted _ _ (by simp [liftCfg, embed₁, hrun]),
        show Sequential.start (cont second k₁) (liftCfg (embed₁ k₂) (reach first input coins)) =
          { tapes := ctrl (reach first input coins).tapes.workTapes
              (reach first input coins).tapes.workTapePos
              (flagOf (reach first input coins).tapes) (some false)
              (reach first input coins).tapes.inputPos [] } from Config.eq_iff_tapes_eq.mpr rfl]
      exact reachable_ctrl_step first second input bit coins _ _ false _ (by simp)
    · exact .inl ⟨coins ++ [bit], by
        rw [orElse, step_withCoin_seq_left _ _ _ _ (by simpa [liftCfg, embed₁] using hrun),
          step_track, reach_append]⟩
  · exact reachable_ctrl_step first second input bit coins W F b pos hpos
  · exact .inr (.inr (.inl ⟨coins, W, F, pos, out,
      by simp [MultiTapeMachine.step, Sequential.right, Cfg.mapState, ctrl]⟩))
  · exact .inr (.inr (.inr ⟨coins, W, F, coins₂ ++ [bit],
      by rw [orElse, step_withCoin_seq_right, step_cont_embed₂, reach_append]⟩))

private theorem reachable_runClosedConfigFromCoins (coins : List Bool) :
    ∀ c, Reachable first second input c →
      Reachable first second input ((first.orElse second).runClosedConfigFromCoins coins c) := by
  induction coins with
  | nil => exact fun _ hc => hc
  | cons bit coins ih => exact fun c hc => ih _ (reachable_step first second input bit hc)

private theorem reachable_initialConfig :
    Reachable first second input ((first.orElse second).initialConfig input) :=
  Or.inl ⟨[], initialConfig_orElse first second input⟩

private theorem forall_layout {p : Fin (k₁ + k₂ + 1) → Prop} (h₁ : ∀ i, p (tape₁ k₂ i))
    (h₂ : ∀ j, p (tape₂ k₁ j)) (hf : p (flagTape k₁ k₂)) (i : Fin (k₁ + k₂ + 1)) : p i := by
  exact Fin.addCases (Fin.addCases h₁ h₂) (fun i => Fin.fin_one_eq_zero i ▸ hf) i

private theorem workTapePos_mem_window_of_reachable {s₁ s₂ : ℕ}
    (hs₁ : first.toNTM.RunsInSpace input s₁) (hs₂ : second.toNTM.RunsInSpace input s₂) {c}
    (hc : Reachable first second input c) (i : Fin (k₁ + k₂ + 1)) :
    c.tapes.workTapePos i ∈ window (max s₁ s₂) := by
  have h₁ (coins : List Bool) (i : Fin k₁) :
      ((reach first input coins).tapes.workTapePos i).natAbs ≤ max s₁ s₂ :=
    (mem_window.mp (workTapePos_runClosedCoins_mem_window first hs₁ coins i)).trans (le_max_left ..)
  have h₂ (coins : List Bool) (j : Fin k₂) :
      ((reach second input coins).tapes.workTapePos j).natAbs ≤ max s₁ s₂ :=
    (mem_window.mp (workTapePos_runClosedCoins_mem_window second hs₂ coins j)).trans
      (le_max_right ..)
  revert i
  rcases hc with ⟨coins, rfl⟩ | ⟨coins, W, F, b, pos, rfl, -⟩ | ⟨coins, W, F, pos, out, rfl⟩ |
    ⟨coins, W, F, coins₂, rfl⟩ <;> refine forall_layout ?_ ?_ ?_ <;>
    simp [Sequential.left, Sequential.right, Cfg.mapState, liftCfg, embed₁, embed₂, ctrl,
      h₁, h₂, mem_window]

end Space

private theorem runClosed_oracle_halted {k : ℕ} {S : Type} (M : MultiTapePTM k Bool S)
    {input : List Bool} {t : ℕ}
    (hM : ∀ final ∈ (ProbComp.eval (M.runClosedConfigFrom t (M.initialConfig input))).support,
      final.tapes.state = none) :
    ∀ r ∈ (ProbOracleComp.runWith (fun q : Empty × List Bool => q.1.elim)
        (M.runOracleConfigFrom t (M.initialConfig input)) ()).support,
      r.1.tapes.state = none := by
  intro r hr
  rw [runOracleConfigFrom_empty, ProbOracleComp.runWith_sample, PMF.mem_support_map_iff] at hr
  obtain ⟨c, hc, rfl⟩ := hr
  exact hM c hc

end OrElse

/-- **Space of `first.orElse second`.** If every computation path of `first` and of `second`
visits at most `s₁` and `s₂` work-tape cells, then every head of the combined machine stays in the
window `[-max s₁ s₂, max s₁ s₂]`, so each of its `k₁ + k₂ + 1` work tapes uses at most
`2 * max s₁ s₂ + 1` cells. -/
theorem runsInSpace_toNTM_orElse {k₁ k₂ : ℕ} {S₁ S₂ : Type} (first : MultiTapePTM k₁ Bool S₁)
    (second : MultiTapePTM k₂ Bool S₂) {input : List Bool} {s₁ s₂ : ℕ}
    (hs₁ : first.toNTM.RunsInSpace input s₁) (hs₂ : second.toNTM.RunsInSpace input s₂) :
    (first.orElse second).toNTM.RunsInSpace input ((k₁ + k₂ + 1) * (2 * max s₁ s₂ + 1)) := by
  intro p
  apply MultiTapeNTM.RunPath.InWindow.space_le
  rintro _ ⟨j, rfl⟩ i
  obtain ⟨coins, -, hcoins⟩ := ((first.orElse second).exists_runPath_toNTM_iff).mp
    ⟨p.toRunPath.take j, RelSeries.head_take _ _, rfl,
      RelSeries.last_take _ _⟩
  rw [← hcoins, p.head_eq, initCfg_toNTM, ← tapes_runClosedConfigFromCoins]
  exact OrElse.workTapePos_mem_window_of_reachable first second input hs₁ hs₂
    (OrElse.reachable_runClosedConfigFromCoins first second input coins _
      (OrElse.reachable_initialConfig first second input)) i

section MainOracle

variable {k₁ k₂ : ℕ} {S₁ S₂ Operation OracleState : Type} [DecidableEq Operation]
  (first : MultiTapePTM k₁ Bool S₁ Operation) (second : MultiTapePTM k₂ Bool S₂ Operation)
  (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (input : List Bool)
  (t₁ t₂ : ℕ) (s : OracleState)
  (h₁ : ∀ r ∈ (ProbOracleComp.runWith oracle
      (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).support,
    r.1.tapes.state = none)
  (hch : ∀ r ∈ (ProbOracleComp.runWith oracle
      (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).support,
    r.1.tapes.output ≠ [true] → r.1.channels = (second.initialConfig input).channels)
  (h₂ : ∀ r ∈ (ProbOracleComp.runWith oracle
      (first.runOracleConfigFrom t₁ (first.initialConfig input)) s).support,
    r.1.tapes.output ≠ [true] →
    ∀ final ∈ (ProbOracleComp.runWith oracle
        (second.runOracleConfigFrom t₂ (second.initialConfig input)) r.2).support,
      final.1.tapes.state = none)

include h₁ hch h₂

/-- `first.orElse second` halts on every oracle-execution branch within `t₁ + (n + 2 + t₂)`
steps when `first` halts within `t₁` and on every fallback output other than `[true]` (such as
`[]`, `[false]`, or `[true, true]`) it leaves clean channels and `second` halts within `t₂`. -/
theorem orElse_runOracle_halted :
    ∀ final ∈ (ProbOracleComp.runWith oracle ((first.orElse second).runOracleConfigFrom
      (t₁ + (input.length + 2 + t₂)) ((first.orElse second).initialConfig input)) s).support,
      final.1.tapes.state = none := by
  intro final hfinal
  rw [OrElse.eval_runOracleConfigFrom_orElse first second oracle input t₁ t₂ s h₁ hch h₂]
    at hfinal
  supp_cases hfinal with ⟨r, hr, d, hd, rfl⟩
  have ht₂ : r.1.tapes.output ≠ [true] → ∀ fin ∈ (ProbOracleComp.runWith oracle
      (second.runOracleConfigFrom t₂
        { tapes := (second.initialConfig input).tapes, channels := r.1.channels }) r.2).support,
      fin.1.tapes.state = none :=
    fun hnot => OrElse.second_halted_of_fallback second oracle t₂ r hnot (hch r hr) (h₂ r hr)
  simp [Sequential.right, Cfg.mapState,
    OrElse.halted_of_mem_support_contOracleResult second oracle t₂ r ht₂ hd]

/-- **The oracle-execution output distribution of `first.orElse second`**: run `first`; if it
outputs `[true]`, output `[true]` preserving the oracle state, and otherwise (on any output other
than `[true]`, such as `[]`, `[false]`, or `[true, true]`) run `second` from that oracle state.
Clean channels and halting for `second` are required only on fallback outcomes other than `[true]`.
-/
theorem eval_runOracle_orElse :
    ProbOracleComp.runWith oracle ((first.orElse second).runOracle
      (t₁ + (input.length + 2 + t₂)) input) s =
      (ProbOracleComp.runWith oracle (first.runOracle t₁ input) s).bind fun (word, s') =>
        if word = [true] then PMF.pure ([true], s')
        else ProbOracleComp.runWith oracle (second.runOracle t₂ input) s' := by
  rw [runOracle_eq_map, ProbOracleComp.runWith_map,
    OrElse.eval_runOracleConfigFrom_orElse first second oracle input t₁ t₂ s h₁ hch h₂,
    runOracle_eq_map, ProbOracleComp.runWith_map, PMF.bind_map, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  rcases r with ⟨c₁, s₁⟩
  simp only [Function.comp_apply, Prod.map_apply, OrElse.contOracleResult, PMF.map_comp]
  split_ifs with hacc
  · rw [PMF.pure_map]; rfl
  · have hEq : ({ tapes := (second.initialConfig input).tapes, channels := c₁.channels } :
        Config k₂ Bool S₂ Operation input) = second.initialConfig input :=
      Config.ext rfl (hch (c₁, s₁) hr hacc)
    rw [hEq, runOracle_eq_map, ProbOracleComp.runWith_map, PMF.map_comp]
    rfl

end MainOracle

section Main

variable {k₁ k₂ : ℕ} {S₁ S₂ : Type} (first : MultiTapePTM k₁ Bool S₁)
  (second : MultiTapePTM k₂ Bool S₂) (input : List Bool) (t₁ t₂ : ℕ)
  (h₁ : ∀ final ∈ (ProbComp.eval
    (first.runClosedConfigFrom t₁ (first.initialConfig input))).support,
    final.tapes.state = none)
  (h₂ : ∀ final ∈ (ProbComp.eval
    (second.runClosedConfigFrom t₂ (second.initialConfig input))).support,
    final.tapes.state = none)

include h₁ h₂

/-- `first.orElse second` halts on every branch within `t₁ + (n + 2 + t₂)` steps when `first`
halts within `t₁` and `second` within `t₂` steps, where `n` is the input length. -/
theorem orElse_halted :
    ∀ final ∈ (ProbComp.eval ((first.orElse second).runClosedConfigFrom
      (t₁ + (input.length + 2 + t₂)) ((first.orElse second).initialConfig input))).support,
      final.tapes.state = none := by
  intro final hfinal
  have hmem : (final, ()) ∈ (ProbOracleComp.runWith (fun q : Empty × List Bool => q.1.elim)
      ((first.orElse second).runOracleConfigFrom (t₁ + (input.length + 2 + t₂))
        ((first.orElse second).initialConfig input)) ()).support := by
    rw [runOracleConfigFrom_empty, ProbOracleComp.runWith_sample, PMF.mem_support_map_iff]
    exact ⟨final, hfinal, rfl⟩
  exact orElse_runOracle_halted first second (fun q => q.1.elim) input t₁ t₂ ()
    (OrElse.runClosed_oracle_halted first h₁)
    (fun _ _ _ => funext fun op => op.elim)
    (fun r _ _ => OrElse.runClosed_oracle_halted second h₂)
    (final, ()) hmem

/-- **The output distribution of `first.orElse second`**: run `first`; if it outputs `[true]`,
output `[true]`, and otherwise run `second` with fresh coins. Both machines must halt on every
branch within their clocks. -/
theorem eval_runClosed_orElse :
    ProbComp.eval ((first.orElse second).runClosed (t₁ + (input.length + 2 + t₂)) input) =
      (do
        let word ← ProbComp.eval (first.runClosed t₁ input)
        if word = [true] then pure [true] else ProbComp.eval (second.runClosed t₂ input)) := by
  have hor := congrArg (PMF.map Prod.fst)
    (eval_runOracle_orElse first second (fun q : Empty × List Bool => q.1.elim) input t₁ t₂ ()
      (OrElse.runClosed_oracle_halted first h₁)
      (fun _ _ _ => funext fun op => op.elim)
      (fun r _ _ => OrElse.runClosed_oracle_halted second h₂))
  simp only [runOracle_eq_sample_runClosed, ProbOracleComp.runWith_sample, PMF.map_comp,
    Function.comp_def, PMF.map_bind, PMF.bind_map, apply_ite (PMF.map Prod.fst),
    PMF.pure_map] at hor
  have hid : (fun x : List Bool => x) = id := rfl
  simp_rw [hid, PMF.map_id] at hor
  simpa only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure] using hor

end Main

end Turing.MultiTapePTM
