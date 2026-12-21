/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Foundations.Data.List.FilterMap

/-!
# Oracle execution traces, query logs, and fine-grained Turing reduction structures

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH`.
Defines the public saved-coin query log (`Cslib.Complexity.oracleQueryLogFrom`,
`Cslib.Complexity.oracleQueryLog`), its bridge to canonical deterministic replay
(`Cslib.Complexity.oracleQueryLog_replicate_false`), the adaptive deterministic and zero-error
fine-grained Turing reduction structures (`Cslib.Complexity.FineGrainedOracleReduction`,
`Cslib.Complexity.ZeroErrorFineGrainedOracleReduction`) with non-vacuity witnesses, and the
internal final-configuration evaluator `Cslib.Complexity.NondeterministicSETH.oracleFinalCfg`
with its `simp` API.

## Main definitions

* `Cslib.Complexity.oracleQueryLogFrom`, `Cslib.Complexity.oracleQueryLog`: coin-indexed
  `(query, answer)` log of a saved-coin `MultiTapePTM` execution.
* `Cslib.Complexity.FineGrainedOracleReduction`,
  `Cslib.Complexity.ZeroErrorFineGrainedOracleReduction`: adaptive deterministic and zero-error
  fine-grained Turing reductions on canonical `Turing.MultiTapePTM`.

## Main results

* `Cslib.Complexity.oracleQueryLog_replicate_false`: exact agreement of `oracleQueryLog` on
  all-`false` coins with `Turing.MultiTapePTM.oracleReplies` and `replayPrefix`.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open Cslib.ForMathlib.List (sum_map_filterMap)

/-- The sequence of `(query, answer)` pairs asked during a saved-coin execution of a `Unit`-oracle
`MultiTapePTM` from configuration `cfg` against one-bit oracle `g`.

Unlike `Turing.MultiTapePTM.oracleReplies` in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` (which
fixes every coin to `false`), this records queries along arbitrary saved coin sequences `coins`
needed for zero-error (Las Vegas) oracle reductions. On all-`false` coins
`List.replicate fuel false`, it agrees with `Turing.MultiTapePTM.oracleReplies`
(`oracleQueryLog_replicate_false`). -/
@[expose] def oracleQueryLogFrom {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) :
    List Bool → Config k Bool State Unit input → List (List Bool × Bool)
  | [], _ => []
  | bit :: coins, cfg =>
    match cfg.tapes.state with
    | none => []
    | some state =>
      match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step action sym move =>
        oracleQueryLogFrom machine g coins (cfg.step action sym move)
      | .query () next =>
        let q := (cfg.channels ()).queryBuffer
        let ans := g q
        (q, ans) :: oracleQueryLogFrom machine g coins (cfg.receive () next [ans])

/-- The sequence of `(query, answer)` pairs asked during a saved-coin execution of a `Unit`-oracle
`MultiTapePTM` from `machine.initialConfig input` against one-bit oracle `g`. -/
@[expose] def oracleQueryLog {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins input : List Bool) : List (List Bool × Bool) :=
  oracleQueryLogFrom machine g coins (machine.initialConfig input)

/-- Base equation for `oracleQueryLogFrom` on empty coins. -/
@[simp, local grind =]
theorem oracleQueryLogFrom_nil {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (cfg : Config k Bool State Unit input) :
    oracleQueryLogFrom machine g [] cfg = [] := rfl

/-- Halted-configuration equation for `oracleQueryLogFrom` on a non-empty coin list. -/
@[simp, local grind =]
theorem oracleQueryLogFrom_cons_none {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    {bit : Bool} {coins : List Bool}
    {cfg : Config k Bool State Unit input} (hs : cfg.tapes.state = none) :
    oracleQueryLogFrom machine g (bit :: coins) cfg = [] := by
  simp [oracleQueryLogFrom, hs]

namespace NondeterministicSETH

/-- Final configuration reached by executing a `Unit`-oracle `MultiTapePTM` on a saved coin list
`coins` against one-bit oracle `g`. -/
@[expose] def oracleFinalCfg {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) :
    List Bool → Config k Bool State Unit input → Config k Bool State Unit input
  | [], cfg => cfg
  | bit :: coins, cfg =>
    match cfg.tapes.state with
    | none => cfg
    | some state =>
      match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step action sym move =>
        oracleFinalCfg machine g coins (cfg.step action sym move)
      | .query () next =>
        oracleFinalCfg machine g coins (cfg.receive () next [g (cfg.channels ()).queryBuffer])

section TraceAPI

variable {k : ℕ} {State : Type} {input : List Bool}
  (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)

/-- Base equation for `oracleFinalCfg` on empty coins. -/
@[simp, local grind =]
theorem oracleFinalCfg_nil (cfg : Config k Bool State Unit input) :
    oracleFinalCfg machine g [] cfg = cfg := rfl

/-- Halted-configuration equation for `oracleFinalCfg` on a non-empty coin list. -/
@[simp, local grind =]
theorem oracleFinalCfg_cons_none {bit : Bool} {coins : List Bool}
    {cfg : Config k Bool State Unit input} (hs : cfg.tapes.state = none) :
    oracleFinalCfg machine g (bit :: coins) cfg = cfg := by
  simp [oracleFinalCfg, hs]

/-- Every `(q, ans)` recorded in `oracleQueryLogFrom` satisfies `ans = g q`. -/
theorem oracleQueryLogFrom_mem_snd (coins : List Bool) (cfg : Config k Bool State Unit input)
    {q : List Bool} {ans : Bool} (he : (q, ans) ∈ oracleQueryLogFrom machine g coins cfg) :
    ans = g q := by
  induction coins generalizing cfg with
  | nil => exact nomatch he
  | cons b cs ih =>
    rcases hs : cfg.tapes.state with _ | st
    · simp [hs] at he
    · simp only [oracleQueryLogFrom, hs] at he
      rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols b with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
      · simp only [ht] at he
        exact ih _ he
      · simp only [ht] at he
        rcases List.mem_cons.mp he with h | he'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rfl
        · exact ih _ he'

/-- `oracleFinalCfg` matches `MultiTapePTM.runConfigFromCoins` interpreted against `g`. -/
theorem oracleFinalCfg_eq_interpret_runConfigFromCoins (coins : List Bool)
    (cfg : Config k Bool State Unit input) :
    oracleFinalCfg machine g coins cfg =
      OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [g q.2])
        (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w)) coins cfg) := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp only [MultiTapePTM.runConfigFromCoins_cons, OracleComp.interpret_bind,
      MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom]
    rcases hs : cfg.tapes.state with _ | st
    · simp only [oracleFinalCfg_cons_none _ _ hs, OracleComp.interpret_pure, pure_bind]
      clear ih
      induction coins with
      | nil => rfl
      | cons _ _ ihc =>
        simpa only [MultiTapePTM.runConfigFromCoins_cons, MultiTapePTM.runConfigFrom,
          MultiTapeMachine.runConfigFrom, hs, pure_bind] using ihc
    · simp only [oracleFinalCfg, hs, map_pure, pure_bind]
      rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
      · simpa only [ht, OracleComp.interpret_pure, pure_bind] using ih (cfg.step action sym move)
      · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure]
        exact ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])

/-- The number of queries recorded in `oracleQueryLogFrom` is bounded by `coins.length`. -/
theorem length_oracleQueryLogFrom_le (coins : List Bool) (cfg : Config k Bool State Unit input) :
    (oracleQueryLogFrom machine g coins cfg).length ≤ coins.length := by
  induction coins generalizing cfg with
  | nil => simp
  | cons bit coins ih =>
    rcases hs : cfg.tapes.state with _ | st
    · simp [hs]
    · simp only [oracleQueryLogFrom, hs]
      rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
      · exact (ih _).trans (Nat.le_succ _)
      · simpa only [List.length_cons] using Nat.succ_le_succ (ih _)

/-- Aggregate length of all queries recorded in `oracleQueryLogFrom`, plus the remaining query
buffer length, is bounded by initial query buffer length plus step count. -/
theorem sum_queryLength_oracleQueryLogFrom_le (coins : List Bool)
    (cfg : Config k Bool State Unit input) :
    ((oracleQueryLogFrom machine g coins cfg).map fun qa => qa.1.length).sum +
      ((oracleFinalCfg machine g coins cfg).channels ()).queryBuffer.length ≤
        (cfg.channels ()).queryBuffer.length + coins.length := by
  induction coins generalizing cfg with
  | nil => simp
  | cons bit coins ih =>
    rcases hs : cfg.tapes.state with _ | st
    · simp [hs]
    · simp only [oracleQueryLogFrom, oracleFinalCfg, hs]
      rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
      · have h := ih (cfg.step action sym move)
        have hbuf : ((cfg.step action sym move).channels ()).queryBuffer.length ≤
            (cfg.channels ()).queryBuffer.length + 1 := by
          cases sym () <;> simp [Config.step]
        simp only [List.length_cons]
        omega
      · have h := ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])
        have hq0 :
            ((cfg.receive () next [g (cfg.channels ()).queryBuffer]).channels ()).queryBuffer.length
              = 0 := by simp [Config.receive]
        rw [hq0, zero_add] at h
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega

private theorem oracleRun_replicate_of_halted (t₁ t₂ : ℕ) (cfg : Config k Bool State Unit input)
    (h₂ : (oracleFinalCfg machine g (List.replicate t₂ false) cfg).tapes.state = none) :
    oracleQueryLogFrom machine g (List.replicate t₁ false) cfg <+:
      oracleQueryLogFrom machine g (List.replicate t₂ false) cfg ∧
    ((oracleFinalCfg machine g (List.replicate t₁ false) cfg).tapes.state = none →
      oracleFinalCfg machine g (List.replicate t₁ false) cfg =
        oracleFinalCfg machine g (List.replicate t₂ false) cfg) := by
  induction t₁ generalizing t₂ cfg with
  | zero =>
    refine ⟨List.nil_prefix, fun h₁ => ?_⟩
    cases t₂ <;> grind
  | succ t₁ ih =>
    cases t₂ with
    | zero => grind
    | succ t₂ =>
      simp only [List.replicate_succ] at h₂ ⊢
      rcases hs : cfg.tapes.state with _ | st
      · grind
      · simp only [oracleQueryLogFrom, oracleFinalCfg, hs] at h₂ ⊢
        rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
        · simp only [ht] at h₂ ⊢
          exact ih t₂ _ h₂
        · simp only [ht] at h₂ ⊢
          obtain ⟨hp, heq⟩ := ih t₂ _ h₂
          exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, heq⟩

end TraceAPI

private theorem answerStep_iterate_eq_oracleRun_replicate_false
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (finite : FiniteConfig k Bool State Unit)
    (cfg : Config k Bool State Unit finite.tapes.input) (h : finite.Represents cfg) :
    ((machine.answerStep (fun q => [g q.2]))^[fuel] finite).tapes.state =
      (oracleFinalCfg machine g (List.replicate fuel false) cfg).tapes.state ∧
    ((machine.answerStep (fun q => [g q.2]))^[fuel] finite).tapes.output =
      (oracleFinalCfg machine g (List.replicate fuel false) cfg).tapes.output ∧
    oracleQueryLogFrom machine g (List.replicate fuel false) cfg =
      (List.range fuel).filterMap fun i =>
        let cur := (machine.answerStep (fun q => [g q.2]))^[i] finite
        if (machine.pendingQuery cur).isSome then
          some (machine.pendingRequest cur, g (machine.pendingRequest cur))
        else none := by
  induction fuel generalizing finite cfg with
  | zero => exact ⟨h.tapes.state, h.tapes.output, rfl⟩
  | succ fuel ih =>
    simp only [List.replicate_succ, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    rcases hs : cfg.tapes.state with _ | st
    · have hfs : finite.tapes.state = none := h.tapes.state.trans hs
      have hiter (m : ℕ) : (machine.answerStep (fun q => [g q.2]))^[m] finite = finite :=
        Function.iterate_fixed (by simp [MultiTapePTM.answerStep, hfs]) m
      have hpq : machine.pendingQuery finite = none := by simp [MultiTapePTM.pendingQuery, hfs]
      refine ⟨by simpa [hs, hiter] using h.tapes.state, by simpa [hs, hiter] using h.tapes.output,
        ?_⟩
      simp only [oracleQueryLogFrom_cons_none _ _ hs, Function.iterate_zero_apply, hpq,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact (List.filterMap_eq_nil_iff.mpr fun i _ => by simp [hiter, hpq]).symm
    · have hfs : finite.tapes.state = some st := h.tapes.state.trans hs
      simp only [oracleFinalCfg, oracleQueryLogFrom, hs]
      rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
      · have hstep : machine.answerStep (fun q => [g q.2]) finite = finite.step action sym move :=
          by simp [MultiTapePTM.answerStep, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht]
        have hpq : machine.pendingQuery finite = none := by
          simp [MultiTapePTM.pendingQuery, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht]
        obtain ⟨hst', hout', hlog'⟩ := ih _ _ (h.step action sym move)
        simp only [Function.iterate_succ_apply, hstep, Function.iterate_zero_apply, hpq,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hst', hout', hlog'.trans (List.filterMap_congr rfl fun _ _ => by
          simp only [Function.comp_apply, Function.iterate_succ_apply, hstep])⟩
      · have hq : (finite.channels ()).1 = (cfg.channels ()).queryBuffer := h.queries ()
        have hstep : machine.answerStep (fun q => [g q.2]) finite =
            finite.receive () next [g (cfg.channels ()).queryBuffer] := by
          simp [MultiTapePTM.answerStep, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht, hq]
        have hpq : machine.pendingQuery finite = some ((), next) := by
          simp [MultiTapePTM.pendingQuery, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht]
        have hpr : machine.pendingRequest finite = (cfg.channels ()).queryBuffer := by
          simp [MultiTapePTM.pendingRequest, hpq, hq]
        obtain ⟨hst', hout', hlog'⟩ := ih _ _ (h.receive () next [g (cfg.channels ()).queryBuffer])
        simp only [Function.iterate_succ_apply, hstep, Function.iterate_zero_apply, hpq,
          Option.isSome_some, ↓reduceIte, hpr]
        exact ⟨hst', hout', congrArg _ (hlog'.trans (List.filterMap_congr rfl fun _ _ => by
          simp only [Function.comp_apply, Function.iterate_succ_apply, hstep]))⟩

private theorem replayConfig_oracleReplies_eq_oracleFinalCfg_replicate_false
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) :
    (machine.replayConfig input (machine.oracleReplies g fuel input)).tapes.state =
      (oracleFinalCfg machine g (List.replicate fuel false)
        (machine.initialConfig input)).tapes.state ∧
    machine.replayOutput input (machine.oracleReplies g fuel input) =
      (oracleFinalCfg machine g (List.replicate fuel false)
        (machine.initialConfig input)).tapes.output := by
  obtain ⟨hst, hout, _⟩ := answerStep_iterate_eq_oracleRun_replicate_false machine g fuel
    (FiniteConfig.init machine.initial input) (machine.initialConfig input)
    (FiniteConfig.represents_init machine.initial input)
  rw [MultiTapePTM.replayOutput, machine.replayConfig_oracleReplies]
  exact ⟨hst, hout⟩

end NondeterministicSETH

open NondeterministicSETH

/-- **Bridge to canonical deterministic oracle replay:**
on an all-`false` coin sequence of length `fuel`, `oracleQueryLog` records the exact
`(pendingRequest, reply)` pairs observed at query steps along `Turing.MultiTapePTM.oracleReplies`
and `Turing.MultiTapePTM.replayPrefix`. -/
theorem oracleQueryLog_replicate_false {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) :
    oracleQueryLog machine g (List.replicate fuel false) input =
      let answers := machine.oracleReplies g fuel input
      (List.range fuel).filterMap fun i =>
        let cfg := machine.replayPrefix input answers i
        if (machine.pendingQuery cfg).isSome then
          some (machine.pendingRequest cfg, answers.getD i false)
        else none := by
  obtain ⟨_, _, h⟩ := answerStep_iterate_eq_oracleRun_replicate_false machine g fuel
    (FiniteConfig.init machine.initial input) (machine.initialConfig input)
    (FiniteConfig.represents_init machine.initial input)
  refine h.trans (List.filterMap_congr rfl fun i hi => ?_)
  have hi_lt : i < fuel := List.mem_range.mp hi
  have hpre : machine.replayPrefix input (machine.oracleReplies g fuel input) i =
      (machine.answerStep (fun q => [g q.2]))^[i] (FiniteConfig.init machine.initial input) :=
    (machine.replayPrefix_oracleReplies ..).trans (by rw [Nat.min_eq_left hi_lt.le])
  have hget := machine.getD_oracleReplies g fuel input i hi_lt
  dsimp only at hget ⊢
  rw [hpre] at hget ⊢
  split_ifs with hq
  · simp only [hq, ↓reduceIte] at hget
    rw [hget]
  · rfl

private theorem sum_oracleQueryLog_replicate_false {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) (f : List Bool → ℝ) :
    ((oracleQueryLog machine g (List.replicate fuel false) input).map fun qa => f qa.1).sum =
      ((List.range fuel).map fun i =>
        if (machine.pendingQuery (machine.replayPrefix input
            (machine.oracleReplies g fuel input) i)).isSome then
          f (machine.pendingRequest (machine.replayPrefix input
            (machine.oracleReplies g fuel input) i))
        else 0).sum := by
  rw [oracleQueryLog_replicate_false, sum_map_filterMap]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  dsimp only
  split_ifs <;> rfl

open Classical in
/-- An adaptive deterministic fine-grained Turing reduction from `(A, encA, μA)` to `(B, encB)` at
exponential rate `δ` with aggregate query verification budget `T_B`
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Definition 1, `≤_FGR`; cf. ECCC
TR15-148, Section 3.1 / Definition 3.1), stated directly through the canonical coin-fixed oracle
replay API (`Turing.MultiTapePTM.oracleReplies`, `replayConfig`, `replayPrefix`, `replayOutput`,
`pendingQuery`, `pendingRequest` in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`).

**Formal differences from Definition 1.** The source defines `(L_1, T_1) ≤_FGR (L_2, T_2)` on RAMs
by quantifying over every `ε > 0` to obtain `δ > 0` and a deterministic oracle machine running in
time `T_1(n)^{1-δ}` with query bound `∑_q (T_2(|q|))^{1-ε} ≤ T_1(n)^{1-δ}`. Here we fix a single
multi-tape oracle machine at exponential rate `δ` (`O(2 ^ (δ * μA a) * poly(|encA a|))`) against a
target query-verification budget `T_B` (already encoding any `1 - ε` savings in `B`). -/
structure FineGrainedOracleReduction {α β : Type} (A : Set α) (encA : α ↪ List Bool)
    (μA : α → ℕ) (B : Set β) (encB : β ↪ List Bool) (T_B : β → ℝ) (δ : ℝ) where
  /-- Number of work tapes of the oracle machine. -/
  k : ℕ
  /-- Finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finite_state : Finite State
  /-- The adaptive `Unit`-oracle Turing machine (executed deterministically with `false` coins). -/
  machine : MultiTapePTM k Bool State Unit
  /-- Per-instance step budget. -/
  stepBound : α → ℕ
  /-- Constant factor in the runtime and aggregate query budget. -/
  c : ℕ
  /-- Polynomial degree in `|encA a| + 1`. -/
  e : ℕ
  /-- The step budget is bounded by `O(2 ^ (δ * μA a) * (|encA a| + 1) ^ e)`. -/
  stepBound_le : ∀ a,
    (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c
  /-- Against `B`'s language oracle, the canonical `oracleReplies` run halts within `stepBound a`
  steps with `replayOutput` equal to `[indicator A a]`. -/
  halts_and_decides : ∀ a,
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    (machine.replayConfig (encA a) answers).tapes.state = none ∧
      machine.replayOutput (encA a) answers = [MultiTapeTM.indicator A a]
  /-- Every query submitted along the canonical `oracleReplies` run on `encA a` is a valid
  `encB`-encoding of some instance of `B`. -/
  queries_valid : ∀ a i, i < stepBound a →
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    let cfg := machine.replayPrefix (encA a) answers i
    (machine.pendingQuery cfg).isSome →
    ∃ y : β, encB y = machine.pendingRequest cfg
  /-- Aggregate verification budget `∑_j T_B(y_j)` across all adaptive queries made on `a`. -/
  aggregate_cost_le : ∀ a,
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    (((List.range (stepBound a)).map fun i =>
      let cfg := machine.replayPrefix (encA a) answers i
      if (machine.pendingQuery cfg).isSome then
        Function.extend encB T_B (fun _ => (0 : ℝ)) (machine.pendingRequest cfg)
      else 0).sum : ℝ) ≤
      c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c

open Classical in
/-- An adaptive **zero-error** (Las Vegas) fine-grained Turing reduction from `(A, encA, μA)` to
`(B, encB)` at exponential rate `δ` with aggregate query verification budget `T_B`
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Definition 2, `≤_rFGR^s`, and
Theorem 3 discussion of deterministic and zero-error probabilistic fine-grained reductions; cf.
ECCC TR15-148, Section 3.2 / Definition 3.2), stated on canonical `Turing.MultiTapePTM` via
`Turing.MultiTapePTM.runConfigFromCoins` and `oracleQueryLog`: every halted coin run against `B`'s
oracle outputs the exact indicator of `A` (zero error), every query asked along any coin run is a
valid `encB`-encoding, and every instance `a` admits a single halting coin sequence
(`exists_good_coins`) of length at most `stepBound a` with aggregate `T_B`-cost within
`O(2 ^ (δ * μA a) * poly(|encA a|))`.

**Formal differences from Definition 2 / Theorem 3.** The source states probabilistic fine-grained
reductions on RAMs across all `ε > 0` for general time bounds `(T_1, T_2)`. Here we fix a single
multi-tape `MultiTapePTM` at exponential rate `δ`, and `exists_good_coins` requires only one good
halting coin sequence within budget rather than an expected-time bound (strictly weaker as a
hypothesis by Markov's inequality, making the transfer theorems stronger). -/
structure ZeroErrorFineGrainedOracleReduction {α β : Type} (A : Set α) (encA : α ↪ List Bool)
    (μA : α → ℕ) (B : Set β) (encB : β ↪ List Bool) (T_B : β → ℝ) (δ : ℝ) where
  /-- Number of work tapes of the oracle machine. -/
  k : ℕ
  /-- Finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finite_state : Finite State
  /-- The adaptive zero-error `Unit`-oracle Turing machine. -/
  machine : MultiTapePTM k Bool State Unit
  /-- Per-instance step budget for a good halting coin sequence. -/
  stepBound : α → ℕ
  /-- Constant factor in the runtime and aggregate query budget. -/
  c : ℕ
  /-- Polynomial degree in `|encA a| + 1`. -/
  e : ℕ
  /-- The step budget is bounded by `O(2 ^ (δ * μA a) * (|encA a| + 1) ^ e)`. -/
  stepBound_le : ∀ a,
    (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c
  /-- Zero-error soundness: whenever a saved-coin execution against `B`'s language oracle halts,
  its output tape equals `[indicator A a]`. -/
  zero_error_sound : ∀ a (coins : List Bool),
    let final := OracleComp.interpret (m := Id)
      (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
      (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w)) coins
        (machine.initialConfig (encA a)))
    final.tapes.state = none → final.tapes.output = [MultiTapeTM.indicator A a]
  /-- Every query submitted along any saved-coin run on `encA a` is a valid `encB`-encoding. -/
  queries_valid_all : ∀ a (coins : List Bool) q,
    q ∈ (oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst →
    ∃ y : β, encB y = q
  /-- For every instance `a`, there exists a halting coin sequence of length at most `stepBound a`
  whose aggregate query verification budget `∑_j T_B(y_j)` is within budget. -/
  exists_good_coins : ∀ a, ∃ coins : List Bool, coins.length ≤ stepBound a ∧
    (OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
      (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w)) coins
        (machine.initialConfig (encA a)))).tapes.state = none ∧
    (((oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map
        fun qa => Function.extend encB T_B (fun _ => (0 : ℝ)) qa.1).sum : ℝ) ≤
      c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c

private def detMachine {k : ℕ} {State : Type} (m : MultiTapePTM k Bool State Unit) :
    MultiTapePTM k Bool State Unit where
  initial := m.initial
  tr s i w a _ := m.tr s i w a false

private theorem oracleRun_detMachine {k : ℕ} {State : Type} {input : List Bool}
    (m : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) (coins : List Bool)
    (cfg : Config k Bool State Unit input) :
    oracleFinalCfg (detMachine m) g coins cfg =
      oracleFinalCfg m g (List.replicate coins.length false) cfg ∧
    oracleQueryLogFrom (detMachine m) g coins cfg =
      oracleQueryLogFrom m g (List.replicate coins.length false) cfg := by
  induction coins generalizing cfg with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ coins ih =>
    rcases hs : cfg.tapes.state with _ | st
    · simp [List.replicate_succ, hs]
    · simp only [oracleFinalCfg, oracleQueryLogFrom, List.length_cons, List.replicate_succ, hs,
        detMachine]
      rcases ht : m.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          false with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩
      · exact ih (cfg.step action sym move)
      · exact ⟨(ih _).1, congrArg _ (ih _).2⟩

section ToZeroError

variable {α β : Type} {A : Set α} {encA : α ↪ List Bool} {μA : α → ℕ}
  {B : Set β} {encB : β ↪ List Bool} {T_B : β → ℝ} {δ : ℝ}
  (R : FineGrainedOracleReduction A encA μA B encB T_B δ)

open Classical in
private theorem toZeroError_halted (a : α) :
    let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
    (oracleFinalCfg R.machine g (List.replicate (R.stepBound a) false)
      (R.machine.initialConfig (encA a))).tapes.state = none ∧
    (oracleFinalCfg R.machine g (List.replicate (R.stepBound a) false)
      (R.machine.initialConfig (encA a))).tapes.output = [MultiTapeTM.indicator A a] :=
  let hrep := replayConfig_oracleReplies_eq_oracleFinalCfg_replicate_false
    R.machine (fun w => decide (w ∈ encB '' B)) (R.stepBound a) (encA a)
  ⟨hrep.1.symm.trans (R.halts_and_decides a).1, hrep.2.symm.trans (R.halts_and_decides a).2⟩

open Classical in
private theorem toZeroError_sound (a : α) (coins : List Bool) :
    let final := OracleComp.interpret (m := Id)
      (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
      ((detMachine R.machine).runConfigFromCoins (fun op w => OracleComp.query (op, w)) coins
        ((detMachine R.machine).initialConfig (encA a)))
    final.tapes.state = none → final.tapes.output = [MultiTapeTM.indicator A a] := by
  let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
  have hinit : (detMachine R.machine).initialConfig (encA a) =
      R.machine.initialConfig (encA a) := rfl
  dsimp only
  rw [← oracleFinalCfg_eq_interpret_runConfigFromCoins (g := g),
    (oracleRun_detMachine R.machine g coins _).1, hinit]
  intro hhalt
  rw [(oracleRun_replicate_of_halted R.machine g coins.length (R.stepBound a)
    (R.machine.initialConfig (encA a)) (toZeroError_halted R a).1).2 hhalt,
    (toZeroError_halted R a).2]

open Classical in
private theorem toZeroError_queries_valid (a : α) (coins : List Bool) (q : List Bool)
    (hq : q ∈ (oracleQueryLog (detMachine R.machine)
      (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst) :
    ∃ y : β, encB y = q := by
  let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
  have hinit : (detMachine R.machine).initialConfig (encA a) =
      R.machine.initialConfig (encA a) := rfl
  rw [oracleQueryLog, (oracleRun_detMachine R.machine g coins _).2, hinit] at hq
  obtain ⟨pair, hp_mem, rfl⟩ := List.mem_map.mp hq
  have hmem_log : pair ∈ oracleQueryLog R.machine g (List.replicate (R.stepBound a) false)
      (encA a) :=
    (oracleRun_replicate_of_halted R.machine g coins.length (R.stepBound a)
      (R.machine.initialConfig (encA a)) (toZeroError_halted R a).1).1.subset hp_mem
  rw [oracleQueryLog_replicate_false] at hmem_log
  obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hmem_log
  dsimp only at hi_eq
  split_ifs at hi_eq with hq_isSome
  rw [← congrArg Prod.fst (Option.some.inj hi_eq)]
  exact R.queries_valid a i (List.mem_range.mp hi_mem) hq_isSome

open Classical in
private theorem toZeroError_exists_good_coins (a : α) :
    ∃ coins : List Bool, coins.length ≤ R.stepBound a ∧
      (OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
        ((detMachine R.machine).runConfigFromCoins (fun op w => OracleComp.query (op, w)) coins
          ((detMachine R.machine).initialConfig (encA a)))).tapes.state = none ∧
      (((oracleQueryLog (detMachine R.machine) (fun w => decide (w ∈ encB '' B)) coins
          (encA a)).map fun qa => Function.extend encB T_B (fun _ => (0 : ℝ)) qa.1).sum : ℝ) ≤
        R.c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ R.e) + R.c := by
  let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
  have hinit : (detMachine R.machine).initialConfig (encA a) =
      R.machine.initialConfig (encA a) := rfl
  refine ⟨List.replicate (R.stepBound a) false, by simp, ?_, ?_⟩
  · rw [← oracleFinalCfg_eq_interpret_runConfigFromCoins (g := g),
      (oracleRun_detMachine R.machine g _ _).1, hinit, List.length_replicate]
    exact (toZeroError_halted R a).1
  · rw [oracleQueryLog, (oracleRun_detMachine R.machine g _ _).2, hinit,
      List.length_replicate, ← oracleQueryLog, sum_oracleQueryLog_replicate_false]
    exact R.aggregate_cost_le a

/-- Embed any deterministic fine-grained oracle reduction into `ZeroErrorFineGrainedOracleReduction`
by fixing every coin bit of its machine to `false`. -/
noncomputable def NondeterministicSETH.toZeroError :
    ZeroErrorFineGrainedOracleReduction A encA μA B encB T_B δ where
  k := R.k
  State := R.State
  finite_state := R.finite_state
  machine := detMachine R.machine
  stepBound := R.stepBound
  c := R.c
  e := R.e
  stepBound_le := R.stepBound_le
  zero_error_sound := toZeroError_sound R
  queries_valid_all := toZeroError_queries_valid R
  exists_good_coins := toZeroError_exists_good_coins R

end ToZeroError

/-! ### Non-vacuity witnesses for `FineGrainedOracleReduction` and
`ZeroErrorFineGrainedOracleReduction` -/

section NonVacuity

private def oracleForwarderPTM : MultiTapePTM 0 Bool Bool Unit where
  initial := false
  tr
    | false, some b, _, _, _ =>
      .step ⟨1, Fin.elim0, none, some false⟩ (fun () => some b) (fun () => 0)
    | false, none, _, _, _ => .query () true
    | true, _, _, ans, _ =>
      .step ⟨0, Fin.elim0, some ((ans ()).getD false), none⟩ (fun () => none) (fun () => 0)

private def oracleForwarderCfg (input : List Bool) (i : ℕ) (hi : i ≤ input.length) :
    Config 0 Bool Bool Unit input where
  tapes := { Cfg.init false input with inputPos := ⟨i + 1, by omega⟩ }
  channels _ := { queryBuffer := input.take i }

private theorem oracleForwarderCfg_zero (input : List Bool) :
    oracleForwarderCfg input 0 (Nat.zero_le _) = oracleForwarderPTM.initialConfig input := by
  refine Config.ext (Cfg.ext_zero_tapes rfl (Fin.ext ?_) rfl) (funext fun () => rfl)
  simp [oracleForwarderCfg, MultiTapeMachine.initialConfig, Cfg.init]

private theorem oracleForwarderPTM_exec (g : List Bool → Bool) (input coins : List Bool)
    (i : ℕ) (hi : i ≤ input.length) :
    let final := oracleFinalCfg oracleForwarderPTM g coins (oracleForwarderCfg input i hi)
    (final.tapes.state = none ↔ input.length - i + 2 ≤ coins.length) ∧
    (final.tapes.state = none → final.tapes.output = [g input]) ∧
    oracleQueryLogFrom oracleForwarderPTM g coins (oracleForwarderCfg input i hi) =
      if input.length - i + 1 ≤ coins.length then [(input, g input)] else [] := by
  induction coins generalizing i with
  | nil => simp [oracleFinalCfg, oracleQueryLogFrom, oracleForwarderCfg, Cfg.init]
  | cons bit cs ih =>
    by_cases hlt : i < input.length
    · have hinp : (oracleForwarderCfg input i hi).tapes.inputSymbol = some input[i] :=
        inputSymbolInner i (by
          simp only [oracleForwarderCfg]
          omega) hlt
      have hstep_cfg :
          (oracleForwarderCfg input i hi).step ⟨1, Fin.elim0, none, some false⟩
            (fun () => some input[i]) (fun () => 0) = oracleForwarderCfg input (i + 1) hlt := by
        refine Config.ext (Cfg.ext_zero_tapes rfl ?_ rfl)
          (funext fun () => Channel.ext ?_ rfl (by simp [Config.step, oracleForwarderCfg]))
        · simp only [Config.step, Action.apply, oracleForwarderCfg]
          exact moveInputPos_pos_of_ne_right _ (Nat.succ_ne_succ_iff.mpr hlt.ne)
        · simp [Config.step, oracleForwarderCfg]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) hlt
      have hst : (oracleForwarderCfg input i hi).tapes.state = some false := rfl
      simp only [oracleFinalCfg, oracleQueryLogFrom, hst, hinp, oracleForwarderPTM,
        List.length_cons]
      rw [hstep_cfg]
      refine ⟨h1.trans (by omega), h2, h3.trans ?_⟩
      simp only [show input.length - (i + 1) + 1 ≤ cs.length ↔
        input.length - i + 1 ≤ cs.length + 1 by omega]
    · have hi_eq : i = input.length := by omega
      subst hi_eq
      have hinp : (oracleForwarderCfg input input.length hi).tapes.inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr rfl)
      have hbuf : ((oracleForwarderCfg input input.length hi).channels ()).queryBuffer = input := by
        simp [oracleForwarderCfg]
      have hst : (oracleForwarderCfg input input.length hi).tapes.state = some false := rfl
      cases cs with
      | nil =>
        simp [oracleFinalCfg, oracleQueryLogFrom, hst, hinp, hbuf, oracleForwarderPTM,
          Config.receive]
      | cons bit2 cs2 =>
        set cfg1 := (oracleForwarderCfg input input.length hi).receive () true [g input]
        have hst1 : cfg1.tapes.state = some true := rfl
        have hans1 : cfg1.answerSymbols () = some (g input) := by
          simp [cfg1, Config.receive, Config.answerSymbols, Channel.answerSymbol]
        set cfg2 := cfg1.step ⟨0, Fin.elim0, some (g input), none⟩ (fun () => none) (fun () => 0)
        have hcfg2 : cfg2.tapes.state = none ∧ cfg2.tapes.output = [g input] := by
          simp [cfg2, cfg1, Config.step, Config.receive, oracleForwarderCfg, Cfg.init, Action.apply]
        cases cs2 <;>
          simp [oracleFinalCfg, oracleQueryLogFrom, hst, hinp, hbuf, oracleForwarderPTM,
            ← show cfg1 = (oracleForwarderCfg input input.length hi).receive () true [g input]
              from rfl,
            hst1, hans1,
            ← show cfg2 = cfg1.step ⟨0, Fin.elim0, some (g input), none⟩ (fun () => none)
              (fun () => 0) from rfl,
            hcfg2.1, hcfg2.2]

private example :
    Nonempty (FineGrainedOracleReduction {n : ℕ | n % 2 = 0} encUnary (fun _ => 0)
      {n : ℕ | n % 2 = 0} encUnary (fun n => ((encUnary n).length : ℝ)) 0) ∧
    Nonempty (ZeroErrorFineGrainedOracleReduction {n : ℕ | n % 2 = 0} encUnary (fun _ => 0)
      {n : ℕ | n % 2 = 0} encUnary (fun n => ((encUnary n).length : ℝ)) 0) := by
  classical
  let A : Set ℕ := {n | n % 2 = 0}
  let g : List Bool → Bool := fun w => decide (w ∈ encUnary '' A)
  have hg (n : ℕ) : g (encUnary n) = MultiTapeTM.indicator A n := by
    by_cases hn : n ∈ A <;> simp [g, MultiTapeTM.indicator, hn, Set.mem_image]
  have hlog' (n : ℕ) : oracleQueryLog oracleForwarderPTM g
      (List.replicate ((encUnary n).length + 2) false) (encUnary n) =
      [(encUnary n, g (encUnary n))] := by
    rw [oracleQueryLog, ← oracleForwarderCfg_zero]
    obtain ⟨_, _, h⟩ := oracleForwarderPTM_exec g (encUnary n)
      (List.replicate ((encUnary n).length + 2) false) 0 (Nat.zero_le _)
    simpa only [Nat.sub_zero, List.length_replicate,
      show (encUnary n).length + 1 ≤ (encUnary n).length + 2 by omega, ↓reduceIte] using h
  have hdet : FineGrainedOracleReduction A encUnary (fun _ => 0)
      A encUnary (fun n => ((encUnary n).length : ℝ)) 0 := by
    refine ⟨0, Bool, inferInstance, oracleForwarderPTM, fun n => (encUnary n).length + 2, 2, 1,
      fun n => by
        simp only [zero_mul, Real.rpow_zero, one_mul, pow_one, Nat.cast_add, Nat.cast_ofNat]
        linarith [Nat.cast_nonneg (α := ℝ) (encUnary n).length],
      fun n => ?_, fun n i hi hq => ?_, fun n => ?_⟩
    · have hrep := replayConfig_oracleReplies_eq_oracleFinalCfg_replicate_false
        oracleForwarderPTM g ((encUnary n).length + 2) (encUnary n)
      obtain ⟨h1, h2, _⟩ := oracleForwarderPTM_exec g (encUnary n)
        (List.replicate ((encUnary n).length + 2) false) 0 (Nat.zero_le _)
      rw [oracleForwarderCfg_zero] at h1 h2
      have hhalt : (oracleFinalCfg oracleForwarderPTM g
          (List.replicate ((encUnary n).length + 2) false)
          (oracleForwarderPTM.initialConfig (encUnary n))).tapes.state = none :=
        h1.mpr (by simp)
      exact ⟨hrep.1.trans hhalt, hrep.2.trans ((h2 hhalt).trans (by rw [hg]))⟩
    · have hmem : (oracleForwarderPTM.pendingRequest (oracleForwarderPTM.replayPrefix (encUnary n)
            (oracleForwarderPTM.oracleReplies g ((encUnary n).length + 2) (encUnary n)) i),
          (oracleForwarderPTM.oracleReplies g ((encUnary n).length + 2) (encUnary n)).getD i
            false) ∈
          oracleQueryLog oracleForwarderPTM g (List.replicate ((encUnary n).length + 2) false)
            (encUnary n) := by
        rw [oracleQueryLog_replicate_false]
        exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by
          dsimp only [g] at hq ⊢
          simp only [hq, ↓reduceIte]⟩
      rw [hlog' n, List.mem_singleton] at hmem
      exact ⟨n, (congrArg Prod.fst hmem).symm⟩
    · dsimp only
      rw [← sum_oracleQueryLog_replicate_false, hlog' n]
      simp only [List.map_singleton, List.sum_singleton, encUnary.injective.extend_apply,
        zero_mul, Real.rpow_zero, one_mul, pow_one, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) (encUnary n).length]
  exact ⟨⟨hdet⟩, ⟨NondeterministicSETH.toZeroError hdet⟩⟩

end NonVacuity

end Cslib.Complexity
