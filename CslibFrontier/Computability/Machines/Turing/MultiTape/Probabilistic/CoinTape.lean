/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
public import CslibFrontier.Probability.BitString
import Cslib.Foundations.Control.Monad.IsMonadHom.List

/-!
# Execution with saved coins

Replay is a fold of one-step calls to the shared interpreter, with each supplied coin returned
by a pure program. Exhausting the list retains the complete current configuration; a halted
machine ignores the remaining coins. Query handlers can still have effects.

Sampling all coins in advance preserves the joint final configuration and private oracle state,
provided the original coin program denotes a stateless fair bit. The query handler may be
randomized and share state across its operations. This is a semantic equality; a deterministic
machine implementing replay from an encoded input and coin tape needs a separate certificate.

## Notation

This module defines no custom term syntax; it registers scoped `grind` rewrite rules in the
namespace `Turing.MultiTapePTM`. Activate them with `open scoped Turing.MultiTapePTM` (or
`open Turing.MultiTapePTM`):

* `Turing.MultiTapePTM.withCoin_initial` (`@[simp, scoped grind =]`): preserves the initial state.
* `Turing.MultiTapePTM.withCoin_tr` (`@[scoped grind =]`): selects the fixed coin branch of `tr`.

```lean
open scoped Turing.MultiTapePTM

-- Enables `grind` to unfold `(machine.withCoin bit).initial` and `(machine.withCoin bit).tr`.
```

## Main definitions

* `Turing.MultiTapePTM.runConfigFromCoins`, `Turing.MultiTapePTM.runFromCoins`,
  `Turing.MultiTapePTM.runCoins`: oracle-aware replay from a configuration or blank tapes.
* `Turing.MultiTapePTM.withCoin`: fix one Boolean coin branch of a fair-coin table.
* `Turing.MultiTapePTM.runClosedConfigFromCoins`, `Turing.MultiTapePTM.runClosedCoins`:
  deterministic closed replay from saved coins.

## Main results

* `Turing.MultiTapePTM.runConfigFromCoins_append`: pause and resume at a tape boundary.
* `Turing.MultiTapePTM.runConfigFrom_withCoin`, `Turing.MultiTapePTM.run_withCoin`: running
  `withCoin bit` deterministically equals running the fair-coin machine with coin program
  `pure bit`.
* `Turing.MultiTapePTM.step_withCoin_of_state`: fixed-coin tape transition from a live control
  state.
* `Turing.MultiTapePTM.replay_append`: concatenating closed coin replays runs them consecutively.
* `Turing.MultiTapePTM.run_interpret_runConfigFrom_eq_coins`,
  `Turing.MultiTapePTM.interpret_runConfigFrom_eq_coins`: average fixed-coin runs, with or
  without private oracle state.
* `Turing.MultiTapePTM.eval_runClosedConfigFrom_eq_map_coins`,
  `Turing.MultiTapePTM.eval_runClosed_eq_map_coins`: closed fair-coin runs as deterministic maps
  of a uniform saved coin tape.
* `Turing.MultiTapePTM.eval_runClosedConfigFrom_succ`,
  `Turing.MultiTapePTM.eval_runClosedConfigFrom_one`: one-step fair-coin expansion of closed
  configuration runs.
* `Turing.MultiTapePTM.replay_ofDeterministic`,
  `Turing.MultiTapePTM.runClosedCoins_ofDeterministic`: replaying a deterministic machine runs it
  for as many steps as there are coins.

## References

Adapted from the cslib `crypto` branch's
Computability/Machines/Turing/MultiTape/Probabilistic/CoinTape.lean at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the common interpreter and typed program API.
-/

@[expose] public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability MultiTapeMachine

variable {k : ℕ} {Symbol State Oracle Query : Type} {spec : OracleSpec.{0, 0} Query}
  {input : List Symbol} [DecidableEq Oracle]

/-! ### Oracle-aware coin replay -/

/-- Replay the shared interpreter with a supplied coin per step. Only the query handler can
have effects; the replay itself does not draw randomness. -/
def runConfigFromCoins (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (coins : List Bool) (cfg : Config k Symbol State Oracle input) :
    OracleComp spec (Config k Symbol State Oracle input) :=
  coins.foldlM (fun cfg bit => machine.runConfigFrom (pure bit) query 1 cfg) cfg

/-- Replaying an empty coin tape returns the current configuration without taking a step. -/
@[simp] theorem runConfigFromCoins_nil (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (cfg : Config k Symbol State Oracle input) :
    machine.runConfigFromCoins query [] cfg = pure cfg := rfl

/-- The first coin supplies one instruction before replay resumes on the tail. -/
theorem runConfigFromCoins_cons (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (bit : Bool) (coins : List Bool) (cfg : Config k Symbol State Oracle input) :
    machine.runConfigFromCoins query (bit :: coins) cfg =
      (machine.runConfigFrom (pure bit) query 1 cfg >>= machine.runConfigFromCoins query coins) :=
  List.foldlM_cons

/-- A halted machine ignores all remaining coins and performs no further queries. -/
@[simp] theorem runConfigFromCoins_halted (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (coins : List Bool) (cfg : Config k Symbol State Oracle input)
    (h : cfg.tapes.state = none) : machine.runConfigFromCoins query coins cfg = pure cfg := by
  induction coins with
  | nil => rfl
  | cons bit coins ih =>
    simp [runConfigFromCoins_cons, runConfigFrom, MultiTapeMachine.runConfigFrom_halted, h, ih]

/-- Concatenating tapes agrees with pausing and resuming, as an equality of typed programs. -/
theorem runConfigFromCoins_append (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (coins more : List Bool) (cfg : Config k Symbol State Oracle input) :
    machine.runConfigFromCoins query (coins ++ more) cfg =
      (machine.runConfigFromCoins query coins cfg >>= machine.runConfigFromCoins query more) :=
  List.foldlM_append

/-- Interpretation commutes with the replay fold, without resetting any handler state. -/
theorem interpret_runConfigFromCoins {m : Type → Type*} [Monad m] [LawfulMonad m]
    (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (oracle : (q : Query) → m (spec q)) (coins : List Bool)
    (cfg : Config k Symbol State Oracle input) :
    OracleComp.interpret oracle (machine.runConfigFromCoins query coins cfg) =
      coins.foldlM (fun cfg bit =>
        OracleComp.interpret oracle (machine.runConfigFrom (pure bit) query 1 cfg)) cfg :=
  (PFunctor.FreeM.isMonadHom_liftM (P := ⟨Query, spec⟩) oracle).map_listFoldlM _ _ _

/-- A single instruction can use a pre-sampled coin when the coin program is stateless and fair.
The entire query handler state is retained. -/
theorem run_interpret_runConfigFrom_one {OracleState : Type}
    (machine : MultiTapePTM k Symbol State Oracle) (coin : OracleComp spec Bool)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (hcoin : ∀ s, (OracleComp.interpret oracle coin).run s =
      (PMF.uniformOfFintype Bool).map (fun bit => (bit, s)))
    (cfg : Config k Symbol State Oracle input) (s : OracleState) :
    (OracleComp.interpret oracle (machine.runConfigFrom coin query 1 cfg)).run s =
      (PMF.uniformOfFintype Bool).bind (fun bit =>
        (OracleComp.interpret oracle (machine.runConfigFrom (pure bit) query 1 cfg)).run s) := by
  cases hs : cfg.tapes.state <;>
    simp [runConfigFrom, MultiTapeMachine.runConfigFrom, hs, bind_map_left,
      OracleComp.interpret_bind, StateT.run_bind, hcoin, PMF.bind_map, Function.comp_def]

/-- Sampling the entire private coin tape in advance preserves the joint configuration and
private oracle state, including randomized query handlers sharing that state. -/
theorem run_interpret_runConfigFrom_eq_coins {OracleState : Type}
    (machine : MultiTapePTM k Symbol State Oracle) (coin : OracleComp spec Bool)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (oracle : (q : Query) → StateT OracleState PMF (spec q))
    (hcoin : ∀ s, (OracleComp.interpret oracle coin).run s =
      (PMF.uniformOfFintype Bool).map (fun bit => (bit, s)))
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) (s : OracleState) :
    (OracleComp.interpret oracle (machine.runConfigFrom coin query fuel cfg)).run s =
      (BitString.uniformList fuel).bind (fun coins =>
        (OracleComp.interpret oracle (machine.runConfigFromCoins query coins cfg)).run s) := by
  induction fuel generalizing cfg s with
  | zero => simp [runConfigFrom]
  | succ fuel ih =>
    rw [BitString.uniformList_succ, show fuel + 1 = 1 + fuel by lia, runConfigFrom,
      MultiTapeMachine.runConfigFrom_add]
    change (OracleComp.interpret oracle
      (machine.runConfigFrom coin query 1 cfg >>= machine.runConfigFrom coin query fuel)).run s = _
    simp only [OracleComp.interpret_bind, StateT.run_bind, PMF.monad_bind_eq_bind,
      run_interpret_runConfigFrom_one machine coin query oracle hcoin, PMF.bind_bind, ih,
      PMF.bind_map, Function.comp_def, runConfigFromCoins_cons]
    congr 1 with bit : 1
    exact PMF.bind_comm _ _ _

/-- Without private state, the clocked run is the average of its fixed-coin programs. -/
theorem interpret_runConfigFrom_eq_coins
    (machine : MultiTapePTM k Symbol State Oracle) (coin : OracleComp spec Bool)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (oracle : (q : Query) → PMF (spec q))
    (hcoin : OracleComp.interpret oracle coin = PMF.uniformOfFintype Bool)
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) :
    OracleComp.interpret oracle (machine.runConfigFrom coin query fuel cfg) =
      (BitString.uniformList fuel).bind (fun coins =>
        OracleComp.interpret oracle (machine.runConfigFromCoins query coins cfg)) := by
  have h := run_interpret_runConfigFrom_eq_coins machine coin query
    (fun q (s : Unit) => (fun a => (a, s)) <$> oracle q)
    (fun s => by rw [OracleComp.run_interpret_stateless, hcoin]; rfl) fuel cfg ()
  simp_rw [OracleComp.run_interpret_stateless] at h
  have hout := congrArg (PMF.map Prod.fst) h
  simpa [PMF.map, PMF.bind_bind, Function.comp_def] using hout

/-- Observe the output of a replay program, retaining any effects of its query handler. -/
def runFromCoins (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (coins : List Bool) (cfg : Config k Symbol State Oracle input) :
    OracleComp spec (List Symbol) :=
  (fun final => final.tapes.output) <$> machine.runConfigFromCoins query coins cfg

/-- Replay from blank work and communication tapes. -/
def runCoins (machine : MultiTapePTM k Symbol State Oracle)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (coins : List Bool) (input : List Symbol) : OracleComp spec (List Symbol) :=
  machine.runFromCoins query coins (machine.initialConfig input)

/-! ### Fixing a coin branch and closed replay -/

omit [DecidableEq Oracle] in
/-- Fix one Boolean branch of a fair-coin table, retaining its original states, tapes, and oracle
channels. -/
def withCoin (machine : MultiTapePTM k Symbol State Oracle) (bit : Bool) :
    MultiTapeMachine k Symbol State Oracle Id where
  initial := machine.initial
  tr state symbol work answer := machine.tr state symbol work answer bit

omit [DecidableEq Oracle] in
/-- Fixing a coin bit preserves the initial control state. -/
@[simp, scoped grind =]
theorem withCoin_initial (machine : MultiTapePTM k Symbol State Oracle) (bit : Bool) :
    (machine.withCoin bit).initial = machine.initial := rfl

omit [DecidableEq Oracle] in
/-- Fixing a coin bit selects that coin branch of the transition table. -/
@[scoped grind =]
theorem withCoin_tr (machine : MultiTapePTM k Symbol State Oracle) (bit : Bool)
    (state : State) (symbol : Option Symbol) (work : Fin k → Option Symbol)
    (answer : Oracle → Option Symbol) :
    (machine.withCoin bit).tr state symbol work answer =
      machine.tr state symbol work answer bit := rfl

/-- Running `withCoin bit` deterministically produces the same `OracleComp` tree as running the
fair-coin machine with coin program `pure bit`. -/
theorem runConfigFrom_withCoin (machine : MultiTapePTM k Symbol State Oracle) (bit : Bool)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (fuel : ℕ) (cfg : Config k Symbol State Oracle input) :
    (machine.withCoin bit).runConfigFrom pure query fuel cfg =
      machine.runConfigFrom (pure bit) query fuel cfg := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    cases hs : cfg.tapes.state with
    | none => simp [runConfigFrom, MultiTapeMachine.runConfigFrom, hs]
    | some state =>
      simp only [runConfigFrom, MultiTapeMachine.runConfigFrom, hs, withCoin_tr,
        map_pure, pure_bind]
      cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action symbol move => exact ih _
      | query op next =>
        exact congrArg (query op (cfg.channels op).queryBuffer >>= ·) (funext fun answer => ih _)

/-- Output-level form of `runConfigFrom_withCoin`. -/
theorem run_withCoin (machine : MultiTapePTM k Symbol State Oracle) (bit : Bool)
    (query : Oracle → List Symbol → OracleComp spec (List Symbol))
    (fuel : ℕ) (input : List Symbol) :
    (machine.withCoin bit).run pure query fuel input =
      machine.run (pure bit) query fuel input := by
  simp only [MultiTapeMachine.run, MultiTapeMachine.runFrom, run, runFrom,
    MultiTapeMachine.initialConfig, withCoin_initial, runConfigFrom_withCoin]

/-- Fixed-coin tape transition from a live control state. -/
theorem step_withCoin_of_state (machine : MultiTapePTM k Symbol State)
    {c : Config k Symbol State Empty input} {q : State} (hs : c.tapes.state = some q) (bit : Bool) :
    ((machine.withCoin bit).step c).tapes =
      (Action.emptyOracleEquiv
        (machine.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols Empty.elim bit)).apply
        c.tapes := by
  rw [step_toTM, MultiTapeTM.step_of_state hs, MultiTapeMachine.toTM, MultiTapeTM.tr_ofTr]
  rfl

/-- Closed replay is a deterministic fold of the selected one-step transition tables. -/
def runClosedConfigFromCoins (machine : MultiTapePTM k Symbol State)
    (coins : List Bool) (cfg : Config k Symbol State Empty input) :
    Config k Symbol State Empty input :=
  coins.foldl (fun cfg bit => (machine.withCoin bit).step cfg) cfg

/-- Running a sequential concatenation of coin sequences is equivalent to
running them consecutively. -/
theorem replay_append (machine : MultiTapePTM k Symbol State)
    (before after : List Bool) (cfg : Config k Symbol State Empty input) :
    machine.runClosedConfigFromCoins (before ++ after) cfg =
      machine.runClosedConfigFromCoins after (machine.runClosedConfigFromCoins before cfg) :=
  List.foldl_append

/-- A closed one-step program with a fixed coin is a pure deterministic transition. -/
theorem runConfigFrom_pure_coin (machine : MultiTapePTM k Symbol State) (bit : Bool)
    (cfg : Config k Symbol State Empty input) :
    machine.runConfigFrom (spec := spec) (pure bit) Empty.elim 1 cfg =
      pure ((machine.withCoin bit).step cfg) := by
  cases hs : cfg.tapes.state with
  | none => simp [runConfigFrom, MultiTapeMachine.runConfigFrom, MultiTapeMachine.step, hs]
  | some state =>
    simp only [runConfigFrom, MultiTapeMachine.runConfigFrom, MultiTapeMachine.step,
      withCoin_tr, hs, map_pure, pure_bind]
    cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols bit with
    | step action symbol move => rfl
    | query oracle _ => exact oracle.elim

/-- With no oracle channels, the entire fixed-coin program is pure. -/
theorem runConfigFromCoins_closed (machine : MultiTapePTM k Symbol State)
    (coins : List Bool) (cfg : Config k Symbol State Empty input) :
    machine.runConfigFromCoins (spec := spec) Empty.elim coins cfg =
      pure (machine.runClosedConfigFromCoins coins cfg) := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp [runConfigFromCoins_cons, runConfigFrom_pure_coin, ih, runClosedConfigFromCoins]

/-- The output of a closed replay from blank tapes, as a deterministic function. -/
def runClosedCoins (machine : MultiTapePTM k Symbol State)
    (coins : List Bool) (input : List Symbol) : List Symbol :=
  (machine.runClosedConfigFromCoins coins (machine.initialConfig input)).tapes.output

/-- The complete closed configuration is a deterministic function of uniform saved coins. -/
theorem eval_runClosedConfigFrom_eq_map_coins (machine : MultiTapePTM k Symbol State)
    (fuel : ℕ) (cfg : Config k Symbol State Empty input) :
    ProbComp.eval (machine.runClosedConfigFrom fuel cfg) =
      (BitString.uniformList fuel).map
        (fun coins => machine.runClosedConfigFromCoins coins cfg) := by
  have hcoin : OracleComp.interpret ProbComp.unifOracle (ProbComp.uniform Bool) =
      PMF.uniformOfFintype Bool := by
    rw [← OracleComp.evalWith_eq_interpret]
    exact ProbComp.eval_uniform Bool
  rw [runClosedConfigFrom, ProbComp.eval, OracleComp.evalWith_eq_interpret,
    interpret_runConfigFrom_eq_coins machine _ _ _ hcoin]
  simp [runConfigFromCoins_closed, PMF.map, Function.comp_def]

/-- One-step fair-coin expansion of a closed configuration distribution. -/
theorem eval_runClosedConfigFrom_succ (machine : MultiTapePTM k Symbol State) (fuel : ℕ)
    (cfg : Config k Symbol State Empty input) :
    ProbComp.eval (machine.runClosedConfigFrom (fuel + 1) cfg) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        ProbComp.eval (machine.runClosedConfigFrom fuel ((machine.withCoin bit).step cfg)) := by
  rw [eval_runClosedConfigFrom_eq_map_coins, BitString.uniformList_succ, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun bit => ?_)
  rw [eval_runClosedConfigFrom_eq_map_coins, PMF.map_comp]
  rfl

/-- One closed step draws a fair coin and takes the step selected by it. -/
theorem eval_runClosedConfigFrom_one (machine : MultiTapePTM k Symbol State)
    (cfg : Config k Symbol State Empty input) :
    ProbComp.eval (machine.runClosedConfigFrom 1 cfg) =
      (PMF.uniformOfFintype Bool).map fun bit => (machine.withCoin bit).step cfg := by
  rw [eval_runClosedConfigFrom_succ machine 0 cfg]
  simp only [runClosedConfigFrom, runConfigFrom, MultiTapeMachine.runConfigFrom,
    ProbComp.eval_pure]
  exact PMF.bind_pure_comp _ _

/-- A closed fair-coin run is a deterministic function of a uniform tape of clock length. -/
theorem eval_runClosed_eq_map_coins (machine : MultiTapePTM k Symbol State)
    (fuel : ℕ) (input : List Symbol) :
    ProbComp.eval (machine.runClosed fuel input) =
      (BitString.uniformList fuel).map (fun coins => machine.runClosedCoins coins input) := by
  rw [runClosed_eq_map, ProbComp.eval_map, eval_runClosedConfigFrom_eq_map_coins, PMF.map_comp]
  rfl

/-- Every saved tape yields a supported configuration at the corresponding clock. -/
theorem runClosedConfigFromCoins_mem_support (machine : MultiTapePTM k Symbol State)
    (coins : List Bool) (cfg : Config k Symbol State Empty input) :
    machine.runClosedConfigFromCoins coins cfg ∈
      (ProbComp.eval (machine.runClosedConfigFrom coins.length cfg)).support := by
  rw [eval_runClosedConfigFrom_eq_map_coins]
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨coins, BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩

/-- Every saved tape yields a supported output, including inputs that run to the clock cutoff. -/
theorem runClosedCoins_mem_support (machine : MultiTapePTM k Symbol State)
    (coins : List Bool) (input : List Symbol) :
    machine.runClosedCoins coins input ∈
      (ProbComp.eval (machine.runClosed coins.length input)).support := by
  rw [eval_runClosed_eq_map_coins]
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨coins, BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩

/-- Replaying a deterministic embedding ignores the coins and runs the deterministic machine for
as many steps as there are coins. -/
theorem replay_ofDeterministic (machine : MultiTapeTM k Symbol State)
    (coins : List Bool) (initial : Config k Symbol State Empty input) :
    (ofDeterministic machine).runClosedConfigFromCoins coins initial =
      { initial with tapes := machine.runFrom initial.tapes coins.length } := by
  have h := (ofDeterministic machine).runClosedConfigFromCoins_mem_support coins initial
  simpa only [eval_runClosedConfigFrom_ofDeterministic, PMF.support_pure,
    Set.mem_singleton_iff] using h

/-- The closed replay output of a deterministic embedding is the output of the deterministic
machine after as many steps as there are coins. -/
theorem runClosedCoins_ofDeterministic (machine : MultiTapeTM k Symbol State)
    (coins : List Bool) (input : List Symbol) :
    (ofDeterministic machine).runClosedCoins coins input =
      (machine.runFrom (machine.initCfg input) coins.length).output := by
  rw [runClosedCoins, replay_ofDeterministic]
  rfl

end Turing.MultiTapePTM
