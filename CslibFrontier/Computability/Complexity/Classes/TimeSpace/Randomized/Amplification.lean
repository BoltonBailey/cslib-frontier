/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Space
import CslibFrontier.Foundations.Analysis.ENNRealFraction
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Space-preserving majority-vote error amplification on fair-coin machines

Given a fair-coin multi-tape Turing machine `machine : Turing.MultiTapePTM k Bool State` halting
within time `T` and work space `S`, `Turing.MultiTapePTM.repeatMajority` executes `m` independent
trials on disjoint `k`-tape slices (`m * k` work tapes total), rewinding the input head between
trials in at most `T + 2` steps (independently of the input length), counting accepting runs in
the finite control state `Fin (m + 1)`, and emitting `[true]` iff strictly more than `threshold`
trials accept [Arora and Barak, Section 7.4.1][AroraBarak09].

With `m = 2 * (6 * r)` and `threshold = 6 * r`, `Cslib.card_filter_card_filter_le_le` reduces
two-sided error `≤ 1 / 3` to `≤ 2 ^ (-r)` in time `(2 * (6 * r)) * (2 * T + 2)` and work space
`(2 * (6 * r) * k) * (2 * S + 1)`, preserving both sublinear time and sublinear space bounds up to
a constant factor depending only on `r` and `k`.

## Main definitions

* `Turing.MultiTapePTM.MajorityState`: finite control states for `repeatMajority`.
* `Turing.MultiTapePTM.repeatMajority`: space-preserving `m`-trial majority-vote repetition.

## Main results

* `Turing.MultiTapePTM.runsInSpace_toNTM_repeatMajority`: work-space preservation.
* `Turing.MultiTapePTM.eval_runClosed_repeatMajority`: exact output distribution of `m` independent
  trials for any threshold.
* `Turing.MultiTapePTM.repeatMajority_amplifies`: halting time and `≤ 2 ^ (-r)` error bound.
* `Turing.MultiTapePTM.two_mul_two_pow_le_acceptCoins_of_eval`,
  `Turing.MultiTapePTM.three_mul_acceptCoins_le_two_pow_of_eval`: `2 / 3` evaluation-to-coin-count
  bridges.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.4.1][AroraBarak09]
-/

public section

open Cslib.ForMathlib.ENNReal (two_div_three_le_natCast_div_two_pow_iff)

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeMachine
open scoped ENNReal

variable {k : ℕ} {State : Type} {input : List Bool}

/-- Control states for `repeatMajority`. -/
inductive MajorityState (State : Type) (m : ℕ) : Type
  | run (trial : Fin m) (acc : Fin (m + 1)) (q : State) (out : Option Bool)
  | rewind (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool)
  deriving DecidableEq

instance [Finite State] (m : ℕ) : Finite (MajorityState State m) :=
  Finite.of_equiv ((Fin m × Fin (m + 1) × State × Option Bool) ⊕ (Fin m × Fin (m + 1) × Bool))
    { toFun
        | .inl (t, a, q, o) => .run t a q o
        | .inr (t, a, b) => .rewind t a b
      invFun
        | .run t a q o => .inl (t, a, q, o)
        | .rewind t a b => .inr (t, a, b)
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def sliceUpdate {m : ℕ} {β : Type*} (W : Fin (m * k) → β) (trial : Fin m)
    (v : Fin k → β) : Fin (m * k) → β :=
  fun l => if (finProdFinEquiv.symm l).1 = trial then v (finProdFinEquiv.symm l).2 else W l

private def sliceAction {m : ℕ} (trial : Fin m) (v : Fin k → Option (Option Bool) × SignType) :
    Fin (m * k) → Option (Option Bool) × SignType :=
  fun l => if (finProdFinEquiv.symm l).1 = trial then v (finProdFinEquiv.symm l).2 else (none, 0)

private def nextAcc {m : ℕ} (acc : Fin (m + 1)) (inc : Bool) : Fin (m + 1) :=
  if inc then ⟨min (acc.val + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ else acc

private def majorityStepAction {m : ℕ} (threshold : ℕ) (trial : Fin m) (acc : Fin (m + 1))
    (o : Option Bool) (a : Turing.Action k Bool State) :
    Turing.Action (m * k) Bool (MajorityState State m) :=
  let nextOut := (OutputSummary.ofList (o.toList ++ a.output.toList)).toOption
  match a.state with
  | some q' =>
    ⟨a.inputTape, sliceAction trial a.workTapes, none, some (.run trial acc q' nextOut)⟩
  | none =>
    let acc' := nextAcc acc (decide (nextOut = some true))
    if h : trial.val + 1 < m then
      ⟨a.inputTape, sliceAction trial a.workTapes, none,
        some (.rewind ⟨trial.val + 1, h⟩ acc' false)⟩
    else
      ⟨a.inputTape, sliceAction trial a.workTapes, some (decide (threshold < acc'.val)), none⟩

/-- **Space-preserving majority-vote repetition**: runs `machine` independently `m` times on
disjoint `k`-tape slices, rewinding the input head between trials in `≤ T + 2` steps (with no
dependence on input length), counting accepting runs in finite control, and emitting `[true]` iff
strictly more than `threshold` trials accept. -/
def repeatMajority (machine : MultiTapePTM k Bool State) (m threshold : ℕ) (hm : 0 < m) :
    MultiTapePTM (m * k) Bool (MajorityState State m) where
  initial := .run ⟨0, hm⟩ 0 machine.initial none
  tr state symbol work _ bit :=
    match state with
    | .run trial acc q out =>
      let a := Action.emptyOracleEquiv
        (machine.tr q symbol (fun i => work (finProdFinEquiv (trial, i))) Empty.elim bit)
      .step (majorityStepAction threshold trial acc out a) Empty.elim Empty.elim
    | .rewind trial acc false =>
      .step ⟨-1, fun _ => (none, 0), none, some (.rewind trial acc true)⟩ Empty.elim Empty.elim
    | .rewind trial acc true =>
      match symbol with
      | some _ =>
        .step ⟨-1, fun _ => (none, 0), none, some (.rewind trial acc true)⟩ Empty.elim Empty.elim
      | none =>
        .step ⟨1, fun _ => (none, 0), none, some (.run trial acc machine.initial none)⟩
          Empty.elim Empty.elim

private def majEmbed {m : ℕ} (threshold : ℕ) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1)) (c : Cfg k Bool State input) :
    Cfg (m * k) Bool (MajorityState State m) input :=
  let acc' := nextAcc acc (decide (c.output = [true]))
  match c.state with
  | some q =>
    ⟨some (.run trial acc q (OutputSummary.ofList c.output).toOption), c.inputPos,
      sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos, []⟩
  | none =>
    if h : trial.val + 1 < m then
      ⟨some (.rewind ⟨trial.val + 1, h⟩ acc' false), c.inputPos,
        sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos, []⟩
    else
      ⟨none, c.inputPos, sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos,
        [decide (threshold < acc'.val)]⟩

private def majConfig {m : ℕ} (threshold : ℕ) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1))
    (c : Config k Bool State Empty input) :
    Config (m * k) Bool (MajorityState State m) Empty input :=
  ⟨majEmbed threshold W P trial acc c.tapes, Empty.elim⟩

private theorem majEmbed_inputPos {m : ℕ} (threshold : ℕ) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1)) (c : Cfg k Bool State input) :
    (majEmbed threshold W P trial acc c).inputPos = c.inputPos := by
  cases h : c.state <;> simp [majEmbed, h]
  split_ifs <;> rfl

private theorem majEmbed_workTapes {m : ℕ} (threshold : ℕ) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1)) (c : Cfg k Bool State input) :
    (majEmbed threshold W P trial acc c).workTapes = sliceUpdate W trial c.workTapes := by
  cases h : c.state <;> simp [majEmbed, h]
  split_ifs <;> rfl

private theorem majEmbed_workTapePos {m : ℕ} (threshold : ℕ) (W : Fin (m * k) → ℤ → Option Bool)
    (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1)) (c : Cfg k Bool State input) :
    (majEmbed threshold W P trial acc c).workTapePos = sliceUpdate P trial c.workTapePos := by
  cases h : c.state <;> simp [majEmbed, h]
  split_ifs <;> rfl

private theorem majorityStepAction_inputTape {m : ℕ} (threshold : ℕ) (trial : Fin m)
    (acc : Fin (m + 1)) (o : Option Bool) (a : Turing.Action k Bool State) :
    (majorityStepAction threshold trial acc o a).inputTape = a.inputTape := by
  cases h : a.state <;> simp [majorityStepAction, h]
  split_ifs <;> rfl

private theorem majorityStepAction_workTapes {m : ℕ} (threshold : ℕ) (trial : Fin m)
    (acc : Fin (m + 1)) (o : Option Bool) (a : Turing.Action k Bool State) :
    (majorityStepAction threshold trial acc o a).workTapes = sliceAction trial a.workTapes := by
  cases h : a.state <;> simp [majorityStepAction, h]
  split_ifs <;> rfl

private theorem apply_majorityStepAction {m : ℕ} (threshold : ℕ)
    (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1))
    (c : Cfg k Bool State input) (q : State) (a : Turing.Action k Bool State) :
    (majorityStepAction threshold trial acc (OutputSummary.ofList c.output).toOption a).apply
        ⟨some (.run trial acc q (OutputSummary.ofList c.output).toOption), c.inputPos,
          sliceUpdate W trial c.workTapes, sliceUpdate P trial c.workTapePos, []⟩ =
      majEmbed threshold W P trial acc (a.apply c) := by
  have hout_eq : decide ((OutputSummary.ofList ((OutputSummary.ofList c.output).toOption.toList ++
        a.output.toList)).toOption = some true) =
      decide (c.output ++ a.output.toList = [true]) := by
    simp only [OutputSummary.ofList_toOption_append, OutputSummary.toOption_eq_some_true_iff,
      OutputSummary.ofList_eq_accept_iff]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_
  · cases ha : a.state with
    | some q' => simp [majorityStepAction, majEmbed, ha, OutputSummary.ofList_toOption_append]
    | none =>
      by_cases hlt : trial.val + 1 < m <;> simp [majorityStepAction, majEmbed, ha, hlt, hout_eq]
  · simp [Turing.Action.apply_inputPos, majorityStepAction_inputTape, majEmbed_inputPos]
  · funext l z
    simp only [Turing.Action.apply_workTapes, majorityStepAction_workTapes, majEmbed_workTapes,
      sliceAction, sliceUpdate]
    split_ifs
    · cases (a.workTapes (finProdFinEquiv.symm l).2).1 <;> rfl
    · rfl
  · funext l
    simp only [Turing.Action.apply_workTapePos, majorityStepAction_workTapes, majEmbed_workTapePos,
      sliceAction, sliceUpdate]
    split_ifs <;> simp
  · cases ha : a.state with
    | some q' => simp [majorityStepAction, majEmbed, ha]
    | none =>
      by_cases hlt : trial.val + 1 < m <;> simp [majorityStepAction, majEmbed, ha, hlt, hout_eq]

private theorem step_repeatMajority_run {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) {c : Config k Bool State Empty input} {q : State}
    (hs : c.tapes.state = some q) (bit : Bool) :
    ((repeatMajority machine m threshold hm).withCoin bit).step
        (majConfig threshold W P trial acc c) =
      majConfig threshold W P trial acc ((machine.withCoin bit).step c) := by
  have hm_step := step_withCoin_of_state machine hs bit
  have hwork : (fun i : Fin k => (majEmbed threshold W P trial acc c.tapes).workTapeSymbols
      (finProdFinEquiv (trial, i))) = c.tapes.workTapeSymbols :=
    funext fun i => by simp [Cfg.workTapeSymbols, majEmbed, hs, sliceUpdate]
  have hin : (majEmbed threshold W P trial acc c.tapes).inputSymbol = c.tapes.inputSymbol := by
    simp [Cfg.inputSymbol, majEmbed, hs]
  have hstep := step_withCoin_of_state (repeatMajority machine m threshold hm)
    (c := majConfig threshold W P trial acc c)
    (q := .run trial acc q (OutputSummary.ofList c.tapes.output).toOption)
    (by simp [majConfig, majEmbed, hs]) bit
  rw [Config.eq_iff_tapes_eq, hstep]
  simp only [repeatMajority, majConfig, hin, hwork, Action.emptyOracleEquiv_step, hm_step]
  rw [show majEmbed threshold W P trial acc c.tapes =
      ⟨some (.run trial acc q (OutputSummary.ofList c.tapes.output).toOption), c.tapes.inputPos,
        sliceUpdate W trial c.tapes.workTapes, sliceUpdate P trial c.tapes.workTapePos, []⟩ by
    simp [majEmbed, hs]]
  exact apply_majorityStepAction threshold W P trial acc c.tapes q _

private theorem step_repeatMajority_rewind_left {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool) (p : Fin (input.length + 2))
    (hcond : moved = false ∨ ∃ b, (⟨some (.rewind trial acc true), p, W, P, []⟩ :
      Cfg (m * k) Bool (MajorityState State m) input).inputSymbol = some b) (bit : Bool) :
    ((repeatMajority machine m threshold hm).withCoin bit).step
        ⟨⟨some (.rewind trial acc moved), p, W, P, []⟩, Empty.elim⟩ =
      ⟨⟨some (.rewind trial acc true), moveInputPos p (-1), W, P, []⟩, Empty.elim⟩ := by
  have hact : (⟨-1, fun _ => (none, 0), none, some (.rewind trial acc true)⟩ :
      Turing.Action (m * k) Bool (MajorityState State m)).apply
        ⟨some (.rewind trial acc moved), p, W, P, []⟩ =
      ⟨some (.rewind trial acc true), moveInputPos p (-1), W, P, []⟩ :=
    Cfg.ext rfl rfl (by funext l z; simp [Turing.Action.apply_workTapes])
      (by funext l; simp [Turing.Action.apply_workTapePos]) (by simp)
  rw [Config.eq_iff_tapes_eq, step_withCoin_of_state _ rfl]
  rcases hcond with rfl | ⟨b, hsym⟩
  · simpa only [repeatMajority, Action.emptyOracleEquiv_step] using hact
  · cases moved with
    | false => simpa only [repeatMajority, Action.emptyOracleEquiv_step] using hact
    | true => simpa only [repeatMajority, hsym, Action.emptyOracleEquiv_step] using hact

private theorem step_repeatMajority_rewind_done {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) (bit : Bool) :
    ((repeatMajority machine m threshold hm).withCoin bit).step
        (⟨⟨some (.rewind trial acc true), 0, W, P, []⟩, Empty.elim⟩ :
          Config (m * k) Bool (MajorityState State m) Empty input) =
      ⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩ := by
  rw [Config.eq_iff_tapes_eq, step_withCoin_of_state _ rfl]
  have hsym : (⟨some (.rewind trial acc true), (0 : Fin (input.length + 2)), W, P, []⟩ :
      Cfg (m * k) Bool (MajorityState State m) input).inputSymbol = none := by
    rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    simp
  simp only [repeatMajority, hsym, Action.emptyOracleEquiv_step]
  exact Cfg.ext rfl (Fin.ext (by simp [MultiTapeTM.val_moveInputPos_pos]))
    (by funext l z; simp [Turing.Action.apply_workTapes])
    (by funext l; simp [Turing.Action.apply_workTapePos]) (by simp)

private theorem eval_repeatMajority_rewind_walk {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) (rem : ℕ) :
    ∀ (p : Fin (input.length + 2)), p.val ≤ input.length →
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom (p.val + 1 + rem)
        ⟨⟨some (.rewind trial acc true), p, W, P, []⟩, Empty.elim⟩) =
      ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rem
        ⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩) := by
  intro p hp
  induction hj : p.val generalizing p with
  | zero =>
    obtain rfl : p = 0 := Fin.ext hj
    rw [show 0 + 1 + rem = rem + 1 by omega]
    exact eval_runClosedConfigFrom_succ_of_step _
      (step_repeatMajority_rewind_done machine threshold hm W P trial acc) rem
  | succ j ih =>
    rw [show j + 1 + 1 + rem = (j + 1 + rem) + 1 by omega]
    have hsym : (⟨some (.rewind trial acc true), p, W, P, []⟩ :
        Cfg (m * k) Bool (MajorityState State m) input).inputSymbol = some input[j] := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
      simp [hj, List.getElem?_eq_getElem (by omega : j < input.length)]
    rw [eval_runClosedConfigFrom_succ_of_step _
      (step_repeatMajority_rewind_left machine threshold hm W P trial acc true p
        (Or.inr ⟨input[j], hsym⟩))]
    exact ih (moveInputPos p (-1)) (by simp [hj]; omega) (by simp [hj])

private theorem eval_repeatMajority_rewind {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) (p : Fin (input.length + 2)) (rem : ℕ) :
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
        (p.val - 1 + 2 + rem) ⟨⟨some (.rewind trial acc false), p, W, P, []⟩, Empty.elim⟩) =
      ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rem
        ⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩) := by
  have hp_lt := p.isLt
  rw [show p.val - 1 + 2 + rem = (p.val - 1 + 1 + rem) + 1 by omega,
    eval_runClosedConfigFrom_succ_of_step _
      (step_repeatMajority_rewind_left machine threshold hm W P trial acc false p (Or.inl rfl)),
    ← MultiTapeTM.val_moveInputPos_neg p]
  exact eval_repeatMajority_rewind_walk machine threshold hm W P trial acc rem _ (by simp; omega)

private theorem majConfig_init_eq {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ)
    (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ) (trial : Fin m) (acc : Fin (m + 1))
    (hblank : ∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) :
    (⟨⟨some (.run trial acc machine.initial none), 1, W, P, []⟩, Empty.elim⟩ :
      Config (m * k) Bool (MajorityState State m) Empty input) =
      majConfig threshold W P trial acc (machine.initialConfig input) := by
  rw [Config.eq_iff_tapes_eq]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext l
    simp only [majConfig, majEmbed, MultiTapeMachine.initialConfig, Cfg.init, sliceUpdate]
    split_ifs with hl
    · exact (hblank l (by rw [hl])).1
    · rfl
  · funext l
    simp only [majConfig, majEmbed, MultiTapeMachine.initialConfig, Cfg.init, sliceUpdate]
    split_ifs with hl
    · exact (hblank l (by rw [hl])).2
    · rfl

private theorem repeatMajority_initialConfig_eq {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) :
    (repeatMajority machine m threshold hm).initialConfig input =
      majConfig threshold (fun _ _ => none) (fun _ => 0) ⟨0, hm⟩ 0
        (machine.initialConfig input) := by
  rw [← majConfig_init_eq (input := input) machine threshold (fun _ _ => none) (fun _ => 0)
    ⟨0, hm⟩ 0 fun _ _ => ⟨rfl, rfl⟩, Config.eq_iff_tapes_eq]
  rfl

private theorem sliceUpdate_blank_succ {m : ℕ} {W : Fin (m * k) → ℤ → Option Bool}
    {P : Fin (m * k) → ℤ} {trial : Fin m}
    (hblank : ∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0)
    (hlt : trial.val + 1 < m) (wt : Fin k → ℤ → Option Bool) (wp : Fin k → ℤ) :
    ∀ l, (⟨trial.val + 1, hlt⟩ : Fin m).val ≤ (finProdFinEquiv.symm l).1.val →
      sliceUpdate W trial wt l = (fun _ => none) ∧ sliceUpdate P trial wp l = 0 := by
  intro l hl
  have hne : (finProdFinEquiv.symm l).1 ≠ trial := fun heq => by
    rw [heq] at hl
    exact Nat.not_succ_le_self trial.val hl
  simpa only [sliceUpdate, hne, ↓reduceIte] using hblank l ((Nat.le_succ trial.val).trans hl)

private theorem nextAcc_val_of_lt {m : ℕ} {acc : Fin (m + 1)} (h : acc.val < m) (b : Bool) :
    (nextAcc acc b).val = if b then acc.val + 1 else acc.val := by
  cases b <;> simp [nextAcc, Nat.min_eq_left (by omega : acc.val + 1 ≤ m)]

private theorem repeatMajority_trial {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (trial : Fin m) (acc : Fin (m + 1)) :
    ∀ (fuel rest : ℕ) (c : Config k Bool State Empty input),
    (∀ fin ∈ (ProbComp.eval (machine.runClosedConfigFrom fuel c)).support,
      fin.tapes.state = none ∧
      ∀ fin' ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rest
          (majConfig threshold W P trial acc fin))).support,
        fin'.tapes.state = none) →
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom (fuel + rest)
        (majConfig threshold W P trial acc c)) =
      (ProbComp.eval (machine.runClosedConfigFrom fuel c)).bind fun fin =>
        ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom rest
          (majConfig threshold W P trial acc fin))
  | 0, _, _, _ => by simp [runClosedConfigFrom, runConfigFrom]
  | fuel + 1, rest, c, hfin => by
    cases hs : c.tapes.state with
    | none =>
      have hc0 : ProbComp.eval (machine.runClosedConfigFrom (fuel + 1) c) = PMF.pure c :=
        (machine.eval_runClosedConfigFrom_eq_of_halted c (Nat.zero_le (fuel + 1))
          (by simp [runClosedConfigFrom, runConfigFrom, hs])).trans
          (by simp [runClosedConfigFrom, runConfigFrom])
      rw [hc0, PMF.pure_bind]
      exact (repeatMajority machine m threshold hm).eval_runClosedConfigFrom_eq_of_halted _
        (Nat.le_add_left rest _) (hfin c (by simp [hc0])).2
    | some q =>
      rw [show fuel + 1 + rest = (fuel + rest) + 1 by omega,
        eval_runClosedConfigFrom_succ, eval_runClosedConfigFrom_succ, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun bit => ?_)
      rw [step_repeatMajority_run machine threshold hm W P trial acc hs bit]
      exact repeatMajority_trial machine threshold hm W P trial acc fuel rest _ fun fin hmem =>
        hfin fin (by
          rw [eval_runClosedConfigFrom_succ, PMF.mem_support_bind_iff]
          exact ⟨bit, by simp, hmem⟩)

private noncomputable def countTrials (p : PMF Bool) : ℕ → ℕ → PMF ℕ
  | 0, acc => PMF.pure acc
  | n + 1, acc => p.bind fun b => countTrials p n (if b then acc + 1 else acc)

private theorem countTrials_eq_map {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → Bool)
    (m acc : ℕ) :
    countTrials ((PMF.uniformOfFintype Ω).map f) m acc =
      (PMF.uniformOfFintype (Fin m → Ω)).map fun ω =>
        acc + (Finset.univ.filter fun i => f (ω i) = true).card := by
  induction m generalizing acc with
  | zero => simp [countTrials, PMF.map, Function.comp_def]
  | succ m ih =>
    rw [countTrials, PMF.bind_map]
    trans (PMF.uniformOfFintype (Ω × (Fin m → Ω))).map fun p =>
      acc + (Finset.univ.filter fun i : Fin (m + 1) =>
        f (Fin.consEquiv (fun _ => Ω) p i) = true).card
    · rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      dsimp only [Function.comp_apply]
      rw [ih, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun rest => ?_)
      dsimp only [Function.comp_apply]
      rw [Fin.consEquiv_apply, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      cases f x
      · simp
      · simp
        omega
    · relabel_uniform (Fin.consEquiv fun _ => Ω)

private theorem inputPos_runClosedConfigFromCoins_le (machine : MultiTapePTM k Bool State) :
    ∀ (l : List Bool) (c : Config k Bool State Empty input),
      (machine.runClosedConfigFromCoins l c).tapes.inputPos.val ≤
        c.tapes.inputPos.val + l.length
  | [], _ => by simp [runClosedConfigFromCoins]
  | b :: l, c => by
    have h1 := inputPos_runClosedConfigFromCoins_le machine l ((machine.withCoin b).step c)
    have h2 : ((machine.withCoin b).step c).tapes.inputPos.val ≤ c.tapes.inputPos.val + 1 := by
      rw [step_toTM]
      simpa only [MultiTapeTM.runFrom_one] using
        MultiTapeTM.inputPos_runFrom_le (machine.withCoin b).toTM c.tapes 1
    simp only [runClosedConfigFromCoins, List.foldl_cons, List.length_cons] at h1 ⊢
    omega

private theorem inputPos_le_of_mem_support_runClosed (machine : MultiTapePTM k Bool State) (T : ℕ)
    {fin : Config k Bool State Empty input}
    (hfin : fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support) :
    fin.tapes.inputPos.val ≤ T + 1 := by
  rw [eval_runClosedConfigFrom_eq_map_coins, PMF.mem_support_map_iff] at hfin
  obtain ⟨cs, hcs, rfl⟩ := hfin
  have hlen := BitString.mem_support_uniformList_iff.mp hcs
  have h0 := inputPos_runClosedConfigFromCoins_le machine cs (machine.initialConfig input)
  have hi : (machine.initialConfig input).tapes.inputPos.val = 1 := by
    simp [MultiTapeMachine.initialConfig, Cfg.init,
      Nat.mod_eq_of_lt (by omega : 1 < input.length + 2)]
  omega

private theorem eval_repeatMajority_to_nextTrial {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) {T nextFuel : ℕ} {trial : Fin m} (hlt : trial.val + 1 < m)
    (acc : Fin (m + 1)) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (hblank : ∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0)
    {fin : Config k Bool State Empty input} (hst : fin.tapes.state = none)
    (hp : fin.tapes.inputPos.val ≤ T + 1)
    (hnext_halt : ∀ c ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
        nextFuel (majConfig threshold (sliceUpdate W trial fin.tapes.workTapes)
          (sliceUpdate P trial fin.tapes.workTapePos) ⟨trial.val + 1, hlt⟩
          (nextAcc acc (decide (fin.tapes.output = [true])))
          (machine.initialConfig input)))).support,
      c.tapes.state = none) :
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
        ((T + 2) + nextFuel) (majConfig threshold W P trial acc fin)) =
      ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom nextFuel
        (majConfig threshold (sliceUpdate W trial fin.tapes.workTapes)
          (sliceUpdate P trial fin.tapes.workTapePos) ⟨trial.val + 1, hlt⟩
          (nextAcc acc (decide (fin.tapes.output = [true]))) (machine.initialConfig input))) := by
  have hfuel : fin.tapes.inputPos.val - 1 + 2 +
      ((T + 2 - (fin.tapes.inputPos.val - 1 + 2)) + nextFuel) = (T + 2) + nextFuel := by omega
  have hmaj : majConfig threshold W P trial acc fin =
      ⟨⟨some (.rewind ⟨trial.val + 1, hlt⟩ (nextAcc acc (decide (fin.tapes.output = [true])))
        false), fin.tapes.inputPos, sliceUpdate W trial fin.tapes.workTapes,
        sliceUpdate P trial fin.tapes.workTapePos, []⟩, Empty.elim⟩ := by
    simp [majConfig, majEmbed, hst, hlt]
  rw [hmaj, ← hfuel, eval_repeatMajority_rewind,
    majConfig_init_eq machine threshold _ _ ⟨trial.val + 1, hlt⟩ _
      (sliceUpdate_blank_succ hblank hlt _ _),
    (repeatMajority machine m threshold hm).eval_runClosedConfigFrom_eq_of_halted _
      (Nat.le_add_left _ _) hnext_halt]

private theorem repeatMajority_from {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) {T : ℕ}
    (hhalt : ∀ fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support,
      fin.tapes.state = none) :
    ∀ (rem : ℕ) (trial : Fin m), trial.val + rem = m → ∀ (acc : Fin (m + 1)),
      acc.val ≤ trial.val → ∀ (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ),
      (∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) →
      (∀ fin ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
          (rem * (2 * T + 2))
          (majConfig threshold W P trial acc (machine.initialConfig input)))).support,
        fin.tapes.state = none) ∧
      (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
          (rem * (2 * T + 2))
          (majConfig threshold W P trial acc (machine.initialConfig input)))).map
          (fun c => c.tapes.output) =
        (countTrials ((ProbComp.eval (machine.runClosedConfigFrom T
            (machine.initialConfig input))).map fun c => decide (c.tapes.output = [true]))
          rem acc.val).map fun cnt => [decide (threshold < cnt)]
  | 0, trial, hrem, _, _, _, _, _ => by omega
  | rem + 1, trial, hrem, acc, hacc, W, P, hblank => by
    let M' := repeatMajority machine m threshold hm
    let p := (ProbComp.eval (machine.runClosedConfigFrom T (machine.initialConfig input))).map
      fun c => decide (c.tapes.output = [true])
    let q (fin : Config k Bool State Empty input) :=
      ProbComp.eval (M'.runClosedConfigFrom ((T + 2) + rem * (2 * T + 2))
        (majConfig threshold W P trial acc fin))
    have hcont fin (hfin : fin ∈ (ProbComp.eval
        (machine.runClosedConfigFrom T (machine.initialConfig input))).support) :
        (∀ c ∈ (q fin).support, c.tapes.state = none) ∧
        (q fin).map (fun c => c.tapes.output) =
          (countTrials p rem
            (if decide (fin.tapes.output = [true]) then acc.val + 1 else acc.val)).map
            fun cnt => [decide (threshold < cnt)] := by
      have hst := hhalt fin hfin
      have hacc_val := nextAcc_val_of_lt (by omega : acc.val < m)
        (decide (fin.tapes.output = [true]))
      rcases Nat.eq_zero_or_pos rem with rfl | hrem_pos
      · have hnot : ¬ trial.val + 1 < m := by omega
        dsimp only [q]
        rw [M'.eval_runClosedConfigFrom_eq_of_halted _ (Nat.zero_le _)
          (by simp [runClosedConfigFrom, runConfigFrom, majConfig, majEmbed, hst, hnot])]
        simp [runClosedConfigFrom, runConfigFrom, majConfig, majEmbed, hst, hnot, countTrials,
          hacc_val]
      · have hlt : trial.val + 1 < m := by omega
        have hrec := repeatMajority_from machine threshold hm hhalt rem ⟨trial.val + 1, hlt⟩
          (by simp; omega) (nextAcc acc (decide (fin.tapes.output = [true])))
          (by dsimp only; rw [hacc_val]; split_ifs <;> omega)
          (sliceUpdate W trial fin.tapes.workTapes)
          (sliceUpdate P trial fin.tapes.workTapePos) (sliceUpdate_blank_succ hblank hlt _ _)
        dsimp only [q]
        rw [eval_repeatMajority_to_nextTrial machine threshold hm hlt acc
          W P hblank hst (inputPos_le_of_mem_support_runClosed machine T hfin) hrec.1]
        exact ⟨hrec.1, by simpa only [hacc_val] using hrec.2⟩
    rw [show (rem + 1) * (2 * T + 2) = T + ((T + 2) + rem * (2 * T + 2)) by ring,
      repeatMajority_trial machine threshold hm W P trial acc T _ _
        (fun fin hfin => ⟨hhalt fin hfin, (hcont fin hfin).1⟩)]
    refine ⟨fun fin' hfin' => ?_, ?_⟩
    · rw [PMF.mem_support_bind_iff] at hfin'
      obtain ⟨fin, hfin, hmem⟩ := hfin'
      exact (hcont fin hfin).1 fin' hmem
    · rw [PMF.map_bind, countTrials, PMF.map_bind, PMF.bind_map]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun fin hfin => (hcont fin hfin).2

/-- **Exact output distribution of `repeatMajority`**: for any `m > 0` and `threshold`, running
`repeatMajority machine m threshold hm` for `m * (2 * T + 2)` steps halts on every branch and
outputs `[true]` with the exact probability that strictly more than `threshold` of `m` independent
`T`-step runs of `machine` output `[true]`. -/
theorem eval_runClosed_repeatMajority {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) {T : ℕ}
    (hhalt : ∀ fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support,
      fin.tapes.state = none) :
    (∀ fin ∈ (ProbComp.eval ((repeatMajority machine m threshold hm).runClosedConfigFrom
        (m * (2 * T + 2)) ((repeatMajority machine m threshold hm).initialConfig input))).support,
      fin.tapes.state = none) ∧
    ProbComp.eval ((repeatMajority machine m threshold hm).runClosed (m * (2 * T + 2)) input) =
      (PMF.uniformOfFintype (Fin m → (Fin T → Bool))).map fun ω =>
        [decide (threshold < (Finset.univ.filter fun i =>
          decide (machine.runClosedCoins (List.ofFn (ω i)) input = [true]) = true).card)] := by
  have hrun := repeatMajority_from machine threshold hm hhalt m ⟨0, hm⟩ (by simp) 0 (Nat.zero_le _)
    (fun _ _ => none) (fun _ => 0) fun _ _ => ⟨rfl, rfl⟩
  rw [← repeatMajority_initialConfig_eq machine threshold hm] at hrun
  refine ⟨hrun.1, ?_⟩
  have hp_eq : (ProbComp.eval (machine.runClosedConfigFrom T (machine.initialConfig input))).map
        (fun c => decide (c.tapes.output = [true])) =
      (PMF.uniformOfFintype (Fin T → Bool)).map
        fun c => decide (machine.runClosedCoins (List.ofFn c) input = [true]) := by
    rw [eval_runClosedConfigFrom_eq_map_coins, BitString.uniformList, PMF.map_comp, PMF.map_comp]
    rfl
  rw [runClosed_eq_map, ProbComp.eval_map, hrun.2, hp_eq, countTrials_eq_map, PMF.map_comp]
  simp only [Function.comp_def, Fin.val_zero, Nat.zero_add]

private def MajReach {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ) (S : ℕ)
    (d : Config (m * k) Bool (MajorityState State m) Empty input) : Prop :=
  (∀ l, d.tapes.workTapePos l ∈ window S) ∧
  ((∃ (trial : Fin m) (acc : Fin (m + 1)) (W : Fin (m * k) → ℤ → Option Bool)
      (P : Fin (m * k) → ℤ) (coins : List Bool),
      (∀ l, P l ∈ window S) ∧
      (∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) ∧
      d = majConfig threshold W P trial acc
        (machine.runClosedConfigFromCoins coins (machine.initialConfig input))) ∨
   (∃ (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool) (p : Fin (input.length + 2))
      (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ),
      (moved = true → p.val ≤ input.length) ∧
      (∀ l, P l ∈ window S) ∧
      (∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0) ∧
      d = ⟨⟨some (.rewind trial acc moved), p, W, P, []⟩, Empty.elim⟩) ∨
   d.tapes.state = none)

private theorem majReach_step_rewind {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ)
    (hm : 0 < m) {S : ℕ} (trial : Fin m) (acc : Fin (m + 1)) (moved : Bool)
    (p : Fin (input.length + 2)) (W : Fin (m * k) → ℤ → Option Bool) (P : Fin (m * k) → ℤ)
    (hple : moved = true → p.val ≤ input.length) (hP : ∀ l, P l ∈ window S)
    (hblank : ∀ l, trial.val ≤ (finProdFinEquiv.symm l).1.val → W l = (fun _ => none) ∧ P l = 0)
    (bit : Bool) :
    MajReach machine threshold S (((repeatMajority machine m threshold hm).withCoin bit).step
      ⟨⟨some (.rewind trial acc moved), p, W, P, []⟩, Empty.elim⟩) := by
  have hneg_le : (moveInputPos p (-1)).val ≤ input.length := by
    have := p.isLt
    simp only [MultiTapeTM.val_moveInputPos_neg]
    omega
  cases moved with
  | false =>
    rw [step_repeatMajority_rewind_left machine threshold hm W P trial acc false p (Or.inl rfl)]
    exact ⟨hP, Or.inr (Or.inl ⟨trial, acc, true, _, W, P, fun _ => hneg_le, hP, hblank, rfl⟩)⟩
  | true =>
    cases hsym : (⟨some (.rewind trial acc true), p, W, P, []⟩ :
        Cfg (m * k) Bool (MajorityState State m) input).inputSymbol with
    | some b =>
      rw [step_repeatMajority_rewind_left machine threshold hm W P trial acc true p
        (Or.inr ⟨b, hsym⟩)]
      exact ⟨hP, Or.inr (Or.inl ⟨trial, acc, true, _, W, P, fun _ => hneg_le, hP, hblank, rfl⟩)⟩
    | none =>
      have hp0 : p = 0 := by
        have hle := hple rfl
        rw [Cfg.inputSymbol_eq_inputAt, inputAt] at hsym
        split_ifs at hsym with h0
        · exact Fin.ext h0
        · have hge : input.length ≤ p.val - 1 := List.getElem?_eq_none_iff.mp hsym
          have : 0 < p.val := Nat.pos_of_ne_zero h0
          omega
      subst hp0
      rw [step_repeatMajority_rewind_done machine threshold hm W P trial acc bit]
      exact ⟨hP, Or.inl ⟨trial, acc, W, P, [], hP, hblank,
        majConfig_init_eq machine threshold W P trial acc hblank⟩⟩

private theorem majReach_step {m : ℕ} (machine : MultiTapePTM k Bool State) (threshold : ℕ)
    (hm : 0 < m) {S : ℕ} (hs : machine.toNTM.RunsInSpace input S) (bit : Bool)
    {d : Config (m * k) Bool (MajorityState State m) Empty input}
    (hd : MajReach machine threshold S d) :
    MajReach machine threshold S
      (((repeatMajority machine m threshold hm).withCoin bit).step d) := by
  have hwin_slice (P : Fin (m * k) → ℤ) (hP : ∀ l, P l ∈ window S) (trial : Fin m)
      (coins : List Bool) (l : Fin (m * k)) :
      sliceUpdate P trial
        (machine.runClosedConfigFromCoins coins (machine.initialConfig input)).tapes.workTapePos
        l ∈ window S := by
    simp only [sliceUpdate]
    split_ifs
    · exact workTapePos_runClosedCoins_mem_window machine hs coins _
    · exact hP l
  rcases hd with ⟨hwin, ⟨trial, acc, W, P, coins, hP, hblank, rfl⟩ |
    ⟨trial, acc, moved, p, W, P, hple, hP, hblank, rfl⟩ | hst⟩
  · set c := machine.runClosedConfigFromCoins coins (machine.initialConfig input)
    cases hcs : c.tapes.state with
    | some q =>
      rw [step_repeatMajority_run machine threshold hm W P trial acc hcs bit,
        show (machine.withCoin bit).step c =
          machine.runClosedConfigFromCoins (coins ++ [bit]) (machine.initialConfig input) from
          (replay_append machine coins [bit] _).symm]
      refine ⟨fun l => ?_, Or.inl ⟨trial, acc, W, P, coins ++ [bit], hP, hblank, rfl⟩⟩
      rw [majConfig, majEmbed_workTapePos]
      exact hwin_slice P hP trial (coins ++ [bit]) l
    | none =>
      by_cases hlt : trial.val + 1 < m
      · have hrew : majConfig threshold W P trial acc c =
            ⟨⟨some (.rewind ⟨trial.val + 1, hlt⟩ (nextAcc acc (decide (c.tapes.output = [true])))
              false), c.tapes.inputPos, sliceUpdate W trial c.tapes.workTapes,
              sliceUpdate P trial c.tapes.workTapePos, []⟩, Empty.elim⟩ := by
          simp [majConfig, majEmbed, hcs, hlt]
        rw [hrew]
        exact majReach_step_rewind machine threshold hm ⟨trial.val + 1, hlt⟩ _ false
          c.tapes.inputPos _ _ (by simp) (hwin_slice P hP trial coins)
          (sliceUpdate_blank_succ hblank hlt _ _) bit
      · have hst' : (majConfig threshold W P trial acc c).tapes.state = none := by
          simp [majConfig, majEmbed, hcs, hlt]
        rw [show ((repeatMajority machine m threshold hm).withCoin bit).step
            (majConfig threshold W P trial acc c) = majConfig threshold W P trial acc c by
          rw [Config.eq_iff_tapes_eq, step_toTM, MultiTapeTM.step_of_halt hst']]
        exact ⟨hwin, Or.inr (Or.inr hst')⟩
  · exact majReach_step_rewind machine threshold hm trial acc moved p W P hple hP hblank bit
  · rw [show ((repeatMajority machine m threshold hm).withCoin bit).step d = d by
      rw [Config.eq_iff_tapes_eq, step_toTM, MultiTapeTM.step_of_halt hst]]
    exact ⟨hwin, Or.inr (Or.inr hst)⟩

/-- `repeatMajority` preserves work space up to the constant factor `(m * k) * (2 * S + 1)`. -/
theorem runsInSpace_toNTM_repeatMajority {m : ℕ} (machine : MultiTapePTM k Bool State)
    (threshold : ℕ) (hm : 0 < m) {S : ℕ} (hs : machine.toNTM.RunsInSpace input S) :
    (repeatMajority machine m threshold hm).toNTM.RunsInSpace input ((m * k) * (2 * S + 1)) := by
  intro p
  apply MultiTapeNTM.RunPath.InWindow.space_le
  rintro _ ⟨j, rfl⟩ l
  obtain ⟨coins, -, hcoins⟩ := ((repeatMajority machine m threshold hm).exists_runPath_toNTM_iff).mp
    ⟨p.toRunPath.take j, RelSeries.head_take _ _, rfl, RelSeries.last_take _ _⟩
  rw [← hcoins, p.head_eq, initCfg_toNTM, ← tapes_runClosedConfigFromCoins]
  have hreach : ∀ cs d, MajReach machine threshold S d →
      MajReach machine threshold S
        ((repeatMajority machine m threshold hm).runClosedConfigFromCoins cs d) := fun cs => by
    induction cs with
    | nil => exact fun _ h => h
    | cons b cs ih => exact fun d hd => ih _ (majReach_step machine threshold hm hs b hd)
  have hinit : MajReach machine threshold S
      ((repeatMajority machine m threshold hm).initialConfig input) :=
    ⟨fun _ => by simp [MultiTapeMachine.initialConfig, Cfg.init, mem_window],
      Or.inl ⟨⟨0, hm⟩, 0, fun _ _ => none, fun _ => 0, [], fun _ => by simp [mem_window],
        fun _ _ => ⟨rfl, rfl⟩, repeatMajority_initialConfig_eq machine threshold hm⟩⟩
  exact (hreach coins _ hinit).1 l

private theorem majority_eval_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {r : ℕ}
    (f : Ω → Bool) (b : Bool) (G : Finset Ω) (hG : 2 * Fintype.card Ω ≤ 3 * G.card)
    (hsub : ∀ ω : Fin (2 * (6 * r)) → Ω,
      decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) ≠ b →
        (Finset.univ.filter fun i => ω i ∈ G).card ≤ 6 * r) :
    ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r ≤
      ((PMF.uniformOfFintype (Fin (2 * (6 * r)) → Ω)).map fun ω =>
        [decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card)]) [b] := by
  classical
  have hpow : 2 ^ r * 8 ^ (6 * r) ≤ 9 ^ (6 * r) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) r
  set N := Fintype.card (Fin (2 * (6 * r)) → Ω)
  have hN : N = Fintype.card Ω ^ (2 * (6 * r)) := by simp [N]
  set good := Finset.univ.filter fun ω : Fin (2 * (6 * r)) → Ω =>
    decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) = b
  set bad := Finset.univ.filter fun ω : Fin (2 * (6 * r)) → Ω =>
    decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) ≠ b
  have hbad_le : bad.card ≤ (Finset.univ.filter fun ω : Fin (2 * (6 * r)) → Ω =>
      (Finset.univ.filter fun i => ω i ∈ G).card ≤ 6 * r).card :=
    Finset.card_le_card fun ω hω => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub ω (Finset.mem_filter.mp hω).2⟩
  have hbad_mul : 2 ^ r * bad.card ≤ N := by
    have h1 : 9 ^ (6 * r) * (2 ^ r * bad.card) ≤ 9 ^ (6 * r) * N := by
      calc 9 ^ (6 * r) * (2 ^ r * bad.card)
          = 2 ^ r * (9 ^ (6 * r) * bad.card) := by ring
        _ ≤ 2 ^ r * (8 ^ (6 * r) * Fintype.card Ω ^ (2 * (6 * r))) :=
            Nat.mul_le_mul_left _
              ((Nat.mul_le_mul_left _ hbad_le).trans
                (Cslib.card_filter_card_filter_le_le G hG (6 * r)))
        _ = (2 ^ r * 8 ^ (6 * r)) * N := by rw [hN]; ring
        _ ≤ 9 ^ (6 * r) * N := Nat.mul_le_mul_right _ hpow
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hgood_mul : (2 ^ r - 1) * N ≤ good.card * 2 ^ r := by
    have hsum : good.card + bad.card = N := by
      simpa [good, bad, N] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * (6 * r)) → Ω)))
        (fun ω => decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card) = b)
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
    have hmul : 2 ^ r * good.card + 2 ^ r * bad.card = 2 ^ r * N := by
      rw [← Nat.mul_add, hsum]
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm good.card]
    omega
  have hmap : ((PMF.uniformOfFintype (Fin (2 * (6 * r)) → Ω)).map fun ω =>
        [decide (6 * r < (Finset.univ.filter fun i => f (ω i) = true).card)]) [b] =
      (good.card : ℝ≥0∞) / N := by
    rw [PMF.map_apply]
    simp only [tsum_fintype, List.cons.injEq, and_true, PMF.uniformOfFintype_apply,
      eq_comm (a := b)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hmap]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ENNReal.natCast_div_le_natCast_div_iff (b := 2 ^ r) (by positivity) Fintype.card_ne_zero).mpr
      hgood_mul

/-- **Majority-vote amplification on `MultiTapePTM`**: repeating `machine` `2 * (6 * r)` times and
taking a strict majority amplifies two-sided error `≤ 1 / 3` to error `≤ 2 ^ (-r)` in time
`(2 * (6 * r)) * (2 * T + 2)`. -/
theorem repeatMajority_amplifies (machine : MultiTapePTM k Bool State) {T r : ℕ} (hr : 1 ≤ r)
    (hhalt : ∀ fin ∈ (ProbComp.eval
      (machine.runClosedConfigFrom T (machine.initialConfig input))).support,
      fin.tapes.state = none) :
    let hm : 0 < 2 * (6 * r) := by omega
    let M' := repeatMajority machine (2 * (6 * r)) (6 * r) hm
    let T' := (2 * (6 * r)) * (2 * T + 2)
    (∀ fin ∈ (ProbComp.eval (M'.runClosedConfigFrom T' (M'.initialConfig input))).support,
      fin.tapes.state = none) ∧
    (2 * 2 ^ T ≤ 3 * machine.acceptCoins input T →
      ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r ≤ ProbComp.eval (M'.runClosed T' input) [true]) ∧
    (3 * machine.acceptCoins input T ≤ 2 ^ T →
      ((2 ^ r - 1 : ℕ) : ℝ≥0∞) / 2 ^ r ≤ ProbComp.eval (M'.runClosed T' input) [false]) := by
  classical
  have hm : 0 < 2 * (6 * r) := by omega
  obtain ⟨hhalt', heval_eq⟩ := eval_runClosed_repeatMajority machine (6 * r) hm hhalt
  let f : (Fin T → Bool) → Bool := fun c =>
    decide (machine.runClosedCoins (List.ofFn c) input = [true])
  have hacc_card : (Finset.univ.filter fun c : Fin T → Bool => f c = true).card =
      machine.acceptCoins input T := by
    have hntm := (machine.runsInTime_toNTM_iff).mpr hhalt
    rw [acceptCoins]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq,
      runClosedCoins, tapes_runClosedConfigFromCoins]
    exact (and_iff_right_of_imp fun _ =>
      machine.halted_stepCoins (coins := List.ofFn c) hntm (by simp)).symm
  have hcard_Ω : Fintype.card (Fin T → Bool) = 2 ^ T := by simp
  refine ⟨hhalt', fun hyes => ?_, fun hno => ?_⟩
  · rw [heval_eq]
    refine majority_eval_bound f true (Finset.univ.filter fun c => f c = true)
      (by rwa [hcard_Ω, hacc_card]) fun ω hω => ?_
    simp only [ne_eq, decide_eq_true_eq, not_lt] at hω
    simpa [Finset.mem_filter] using hω
  · rw [heval_eq]
    refine majority_eval_bound f false (Finset.univ.filter fun c => f c = false) ?_ fun ω hω => ?_
    · have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin T → Bool))) (fun c => f c = true)
      simp only [Finset.card_univ, hcard_Ω, hacc_card, Bool.not_eq_true] at hsum
      omega
    · simp only [ne_eq, decide_eq_false_iff_not, not_not] at hω
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * (6 * r))))) (fun i => f (ω i) = true)
      simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hsum
      have heq : (Finset.univ.filter fun i => ω i ∈ Finset.univ.filter fun c => f c = false) =
          Finset.univ.filter fun i => f (ω i) = false := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]
      omega

/-- On an input where every `t`-step branch halts and `[true]` occurs with probability at least
`2 / 3`, at least `2 / 3` of all `2 ^ t` coin strings accept. -/
theorem two_mul_two_pow_le_acceptCoins_of_eval {machine : MultiTapePTM k Bool State}
    {t : ℕ} (ht : machine.toNTM.RunsInTime input t)
    (hprob : (2 / 3 : ℝ≥0∞) ≤ ProbComp.eval (machine.runClosed t input) [true]) :
    2 * 2 ^ t ≤ 3 * machine.acceptCoins input t := by
  have hacc := machine.acceptCoins_eq_mul_eval ht
  have hdiv : ProbComp.eval (machine.runClosed t input) [true] =
      (machine.acceptCoins input t : ℝ≥0∞) / 2 ^ t := by
    rw [hacc, div_eq_mul_inv, mul_comm (2 ^ t : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  rw [hdiv] at hprob
  exact two_div_three_le_natCast_div_two_pow_iff.mp hprob

/-- On an input where every `t`-step branch halts and `[false]` occurs with probability at least
`2 / 3`, at most `1 / 3` of all `2 ^ t` coin strings accept. -/
theorem three_mul_acceptCoins_le_two_pow_of_eval {machine : MultiTapePTM k Bool State}
    {t : ℕ} (ht : machine.toNTM.RunsInTime input t)
    (hprob : (2 / 3 : ℝ≥0∞) ≤ ProbComp.eval (machine.runClosed t input) [false]) :
    3 * machine.acceptCoins input t ≤ 2 ^ t := by
  have hsum : ProbComp.eval (machine.runClosed t input) [true] +
      ProbComp.eval (machine.runClosed t input) [false] ≤ 1 := by
    have hpair : ∑ x ∈ ({[true], [false]} : Finset (List Bool)),
        ProbComp.eval (machine.runClosed t input) x ≤ 1 := by
      rw [← (ProbComp.eval (machine.runClosed t input)).tsum_coe]
      exact sum_le_tsum _
    simpa [Finset.sum_pair (by decide : ([true] : List Bool) ≠ [false])] using hpair
  have h3p : (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] ≤ 1 := by
    have h3 : (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] +
        3 * (2 / 3 : ℝ≥0∞) ≤ 3 := by
      calc (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] + 3 * (2 / 3 : ℝ≥0∞)
          ≤ 3 * ProbComp.eval (machine.runClosed t input) [true] +
            3 * ProbComp.eval (machine.runClosed t input) [false] := by gcongr
        _ = 3 * (ProbComp.eval (machine.runClosed t input) [true] +
            ProbComp.eval (machine.runClosed t input) [false]) := by rw [← mul_add]
        _ ≤ 3 * 1 := by gcongr
        _ = 3 := mul_one 3
    have h32 : (3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞) = 2 := by
      rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        mul_one]
    rw [h32] at h3
    have hle : (3 : ℝ≥0∞) * ProbComp.eval (machine.runClosed t input) [true] + 2 ≤ 1 + 2 := by
      norm_num at h3 ⊢
      exact h3
    exact (ENNReal.add_le_add_iff_right (by norm_num)).mp hle
  have hmul : (3 * machine.acceptCoins input t : ℝ≥0∞) ≤ (2 ^ t : ℝ≥0∞) := by
    calc (3 * machine.acceptCoins input t : ℝ≥0∞)
        = 3 * (2 ^ t * ProbComp.eval (machine.runClosed t input) [true]) := by
          rw [machine.acceptCoins_eq_mul_eval ht]
      _ = 2 ^ t * (3 * ProbComp.eval (machine.runClosed t input) [true]) := by ring
      _ ≤ 2 ^ t * 1 := by gcongr
      _ = 2 ^ t := mul_one _
  exact_mod_cast hmul

end Turing.MultiTapePTM
