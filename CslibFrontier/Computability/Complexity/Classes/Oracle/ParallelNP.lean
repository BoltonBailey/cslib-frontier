/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPPpath
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ThresholdSearch
public import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.FewQueries
import CslibFrontier.Computability.Complexity.Classes.PP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Power
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buss–Hay Parallel-Query Collapse (`Θ₂P`) and Wagner `OddMaxSAT` Completeness

Formalizes the polynomial-time parallel-query oracle class `P^{NP||}`
(`Cslib.Complexity.PNPParallel`) and proves the **Buss–Hay** collapse
`P^{NP[O(log n)]} = P^{NP||}` (`Cslib.Complexity.PNPLog_eq_PNPParallel`, completing
`BH ⊆ PNPLog = PNPParallel ⊆ Δ₂P ⊆ Σ₂P ∩ Π₂P` together with `BooleanHierarchy_subset_PNPLog`,
`PNPLog_subset_PWithOracle`, and `PNPLog_subset_SigmaP_two_inter_PiP_two`)
[BussHay1991] [HemaspaandraOgihara2002, Section 1.2], and **Wagner's** completeness theorem for
clause-count parity `OddMaxSAT` (`Cslib.Complexity.OddMaxSAT_PNPLogComplete`)
[Wagner1987] [Wagner1990].

1. **Adaptive `O(log n)` queries simulate in parallel (`PNPLog ⊆ PNPParallel`):**
   An oracle machine making at most `c * log₂ |enc a| + c` queries has at most
   `2 ^ (c * log₂ |enc a| + c) ≤ 2 ^ c * (|enc a| + 1) ^ c` possible oracle-answer bitstrings.
   Tracing `machine` deterministically across every candidate answer bitstring collects all
   reachable queries into one polynomial-length parallel query list `gen a`; post-processing
   filters the `true`-answered words into a finite list oracle and replays `machine` against it
   via `Turing.MultiTapePTM.listReplyStep` and `replayOutput`.
2. **Parallel `NP` queries simulate in `O(log n)` adaptive queries (`PNPParallel ⊆ PNPLog`):**
   Given a parallel query generator `gen` and post-processor `dec` for an oracle `A ∈ NP`,
   bisection (`computableInPolyTimeWithOracleQueries_bisect`) over the `NP` census language
   `{(qs, t) | t ≤ qs.countP (· ∈ A)}` (routed to `encCNF '' SAT` via `CookLevin.SAT_npHard`)
   recovers the exact YES-count `c*` in `(gen a).length.size = O(log |enc a|)` queries, and one
   final `SAT` query checks existence of `c*` valid `A`-witnesses whose indicator mask makes
   `dec` accept.
3. **Wagner completeness of `OddMaxSAT` (`OddMaxSAT_mem_PNPLog`, `OddMaxSAT_PNPLogComplete`):**
   Bisecting `MaxSATThreshold` on `[1, φ.length + 1)` without assignment recovery decides
   `OddMaxSAT` in `φ.length.size ≤ Nat.log 2 |encCNF φ| + 1` queries. For hardness, any
   `L ∈ PNPLog = PNPParallel` compiles via a single Cook–Levin call into `2 * m + 2` CNFs whose
   satisfiable count is `2 * c* + 1` iff `a ∈ L` and `2 * c* + 2` otherwise; `gapBoost` turns
   each satisfiable CNF into a `+1` clause-score bump over disjoint variable blocks, padded by
   one unit clause to fix base parity.

## Main definitions

* `Cslib.Complexity.PWithParallelQueries`: problems decided in polynomial time by one non-adaptive
  round of parallel queries to a fixed oracle language `A`.
* `Cslib.Complexity.PNPParallel`: `P^{NP||}`, the union of `PWithParallelQueries A` over
  `A ∈ NP encBits`.
* `Cslib.Complexity.OddMaxSAT`: CNF formulas whose maximum number of simultaneously satisfiable
  clauses (`MaxSAT.maxClauseScore`) is odd (clause-count parity MaxSAT, complete for `Θ₂P`).

## Main results

* `Cslib.Complexity.PNPLog_eq_PNPParallel`: **Buss–Hay** collapse
  `P^{NP[O(log n)]} = P^{NP||}` [BussHay1991].
* `Cslib.Complexity.OddMaxSAT_mem_PNPLog`: `OddMaxSAT ∈ PNPLog encCNF`.
* `Cslib.Complexity.OddMaxSAT_PNPLogComplete`: **Wagner** completeness of `OddMaxSAT` for
  `PNPLog` under polynomial-time many-one reductions [Wagner1987] [Wagner1990].
* `Cslib.Complexity.PNPLog_subset_PP`: `P^{NP[O(log n)]} ⊆ PP` via `PNPLog = PNPParallel` and
  Fortnow–Reingold truth-table closure of `PP` [FortnowReingold1996].
* `Cslib.Complexity.OddMaxSAT_mem_BPPpath`, `Cslib.Complexity.PNPLog_subset_BPPpath`:
  `OddMaxSAT ∈ BPPpath` and `P^{NP[O(log n)]} ⊆ BPPpath` via exponential parity-weighted `#P`
  threshold counts [HanHemaspaandraThierauf1997].

## References

* [S. R. Buss, L. Hay, *On Truth-Table Reducibility to SAT*][BussHay1991]
* [J.-Y. Cai et al., *The Boolean Hierarchy I: Structural Properties*][CaiEtAl1988]
* [L. Fortnow, N. Reingold, *PP is closed under truth-table reductions*][FortnowReingold1996]
* [Y. Han, L. A. Hemaspaandra, T. Thierauf, *Threshold computation and cryptographic
  security*][HanHemaspaandraThierauf1997]
* [L. A. Hemaspaandra, M. Ogihara, *The Complexity Theory Companion*, Section
  1.2][HemaspaandraOgihara2002]
* [J. Kadin, *P^{NP[O(log n)]} and sparse Turing-complete sets for NP*][Kadin1989]
* [K. W. Wagner, *More Complicated Questions About Maxima and Minima, and Some Closures of
  NP*][Wagner1987]
* [K. W. Wagner, *Bounded Query Classes*][Wagner1990]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Logic.PL Probability _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Parallel-query oracle classes and `OddMaxSAT` -/

open Classical in
/-- Problems decided in polynomial time with a single non-adaptive round of parallel queries to
the oracle language `A`: `gen` computes a polynomial-length list of query words, and `dec`
computes the decision bit from the instance and the vector of oracle answers. -/
@[expose] def PWithParallelQueries {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ (gen : α → List (List Bool)) (dec : α × List Bool → Bool),
    ComputableInPolyTime gen enc (encList encBits) ∧
    ComputableInPolyTime dec (encProd enc encBits) encBool ∧
    ∀ a, a ∈ L ↔ dec (a, (gen a).map (fun q => decide (q ∈ A))) = true}

/-- **`P^{NP||}` (`Θ₂P`)**: problems decided in polynomial time with one non-adaptive round of
parallel queries to some oracle language in `NP`. -/
@[expose] def PNPParallel {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, PWithParallelQueries A enc

/-- **`OddMaxSAT`**: CNF formulas over `ℕ` whose maximum number of simultaneously satisfiable
clauses (`MaxSAT.maxClauseScore`) is odd. -/
@[expose] def OddMaxSAT : Set (CNF ℕ) :=
  {φ | Odd (MaxSAT.maxClauseScore φ)}

theorem mem_PNPParallel {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ PNPParallel enc ↔ ∃ A ∈ NP encBits, L ∈ PWithParallelQueries A enc := by
  simp only [PNPParallel, Set.mem_iUnion, exists_prop]

theorem mem_OddMaxSAT {φ : CNF ℕ} :
    φ ∈ OddMaxSAT ↔ Odd (MaxSAT.maxClauseScore φ) :=
  Iff.rfl

/-! ### Part 1: `PNPLog ⊆ PNPParallel` via bounded-query trace enumeration and list replay -/

/-- Deterministic coin-fixed trace state: configuration, remaining answers, and logged queries. -/
private structure PopTraceState (k : ℕ) (Control Operation : Type) where
  /-- Current finite machine configuration. -/
  cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation
  /-- Remaining oracle answer bits to supply. -/
  answers : List Bool
  /-- Logged oracle query words emitted so far. -/
  queries : List (List Bool)

noncomputable section

variable {k : ℕ} {Control Operation : Type} [Finite Control] [Fintype Operation]

private enc_structure encPopTraceState : PopTraceState k Control Operation where
  cfg : (encFiniteConfig (k := k) (State := Control) (Oracle := Operation)),
  answers : encBits,
  queries : (encList encBits)

end

attribute [local fun_prop] encPopTraceState_cfg_polyTime encPopTraceState_answers_polyTime
  encPopTraceState_queries_polyTime encPopTraceState_mk_polyTime

section LogToParallel

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]

/-- Execute one coin-fixed instruction against a list of remaining answers while logging every
submitted query word. -/
private def popTraceStep (machine : MultiTapePTM k Bool Control Operation)
    (st : PopTraceState k Control Operation) : PopTraceState k Control Operation :=
  if (machine.pendingQuery st.cfg).isSome then
    ⟨machine.receiveBit (st.cfg, st.answers.headD false), st.answers.tail,
      st.queries ++ [machine.pendingRequest st.cfg]⟩
  else
    ⟨machine.localStep st.cfg, st.answers, st.queries⟩

/-- List of oracle answer bits received at actual query instructions during a `fuel`-step coin-fixed
run from `cfg` against `g`. -/
private def queryAnswersFrom (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Operation → ℕ → List Bool
  | _, 0 => []
  | cfg, fuel + 1 =>
    let next := machine.answerStep (fun q => [g q.2]) cfg
    if (machine.pendingQuery cfg).isSome then
      g (machine.pendingRequest cfg) :: queryAnswersFrom machine g next fuel
    else
      queryAnswersFrom machine g next fuel

/-- List of query words submitted during a `fuel`-step coin-fixed run from `cfg` against `g`. -/
private def queryWordsFrom (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) :
    MultiTapeMachine.FiniteConfig k Bool Control Operation → ℕ → List (List Bool)
  | _, 0 => []
  | cfg, fuel + 1 =>
    let next := machine.answerStep (fun q => [g q.2]) cfg
    if (machine.pendingQuery cfg).isSome then
      machine.pendingRequest cfg :: queryWordsFrom machine g next fuel
    else
      queryWordsFrom machine g next fuel

omit [DecidableEq Operation] in
private theorem countStep_freeM {β : Type} (answer : Operation × List Bool → List Bool)
    (p : WordQueryComp Operation β) (n : ℕ) :
    ((OracleComp.interpret (m := StateM ℕ) (fun q cnt => (answer q, cnt + 1)) p).run n).2 =
      n + (OracleComp.queriesWith answer p).length := by
  induction p using PFunctor.FreeM.induction generalizing n with
  | pure b => rfl
  | lift_bind q cont ih =>
    erw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.queriesWith_query_bind]
    rw [List.length_cons]
    exact (ih (answer q) (n + 1)).trans (by omega)

omit [DecidableEq Operation] in
private theorem fst_run_interpret_unit {β : Type} (answer : Operation × List Bool → List Bool)
    (p : WordQueryComp Operation β) :
    ((OracleComp.interpret (m := StateM Unit) (fun q _ => (answer q, ())) p).run ()).1 =
      OracleComp.interpret (m := Id) answer p := by
  induction p using PFunctor.FreeM.induction with
  | pure b => rfl
  | lift_bind q cont ih =>
    erw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.interpret_id_query_bind]
    exact ih (answer q)

private theorem countStep_finiteStep (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation) (n : ℕ) :
    (OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
      (MultiTapeMachine.finiteStep machine
        (fun choices => choices <$> (pure false : OracleComp _ Bool))
        (fun op word => OracleComp.query (op, word)) cfg)).run n =
      (machine.answerStep (fun q => [g q.2]) cfg,
        if (machine.pendingQuery cfg).isSome then n + 1 else n) := by
  cases hs : cfg.tapes.state with
  | none =>
    simp only [MultiTapeMachine.finiteStep, hs, MultiTapePTM.answerStep, MultiTapePTM.pendingQuery,
      Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      OracleComp.interpret_pure]
    rfl
  | some control =>
    cases ht : machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
      cfg.answerSymbols false with
    | step action symbol move =>
      simp only [MultiTapeMachine.finiteStep, hs, ht, MultiTapePTM.answerStep,
        MultiTapePTM.pendingQuery, Option.map_some, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, map_pure, pure_bind, OracleComp.interpret_pure]
      rfl
    | query op next =>
      simp only [MultiTapeMachine.finiteStep, hs, ht, MultiTapePTM.answerStep,
        MultiTapePTM.pendingQuery, Option.map_some, Option.isSome_some, ↓reduceIte, map_pure,
        pure_bind]
      rfl

private theorem countStep_run (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (fuel : ℕ) (input : List Bool) (n : ℕ) :
    ((OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
      (machine.run (pure false) (fun op word => OracleComp.query (op, word)) fuel input)).run n).2 =
      n + (queryAnswersFrom machine g
        (MultiTapeMachine.FiniteConfig.init machine.initial input) fuel).length := by
  change ((OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
    (MultiTapeMachine.run machine (fun choices => choices <$> (pure false : OracleComp _ Bool))
      (fun op word => OracleComp.query (op, word)) fuel input)).run n).2 = _
  rw [← MultiTapeMachine.finiteRunFrom_init, MultiTapeMachine.finiteRunFrom,
    OracleComp.interpret_map, StateT.run_map]
  suffices ∀ (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation) (m : ℕ),
      (OracleComp.interpret (m := StateM ℕ) (fun q cnt => ([g q.2], cnt + 1))
        (OracleComp.iterate fuel
          (MultiTapeMachine.finiteStep machine
            (fun choices => choices <$> (pure false : OracleComp _ Bool))
            (fun op word => OracleComp.query (op, word))) cfg)).run m =
        ((machine.answerStep (fun q => [g q.2]))^[fuel] cfg,
          m + (queryAnswersFrom machine g cfg fuel).length) by
    rw [this]
    rfl
  induction fuel with
  | zero =>
    intro cfg m
    simp only [OracleComp.iterate_zero, OracleComp.interpret_pure, Function.iterate_zero, id_eq,
      queryAnswersFrom, List.length_nil, add_zero]
    rfl
  | succ fuel ih =>
    intro cfg m
    rw [OracleComp.iterate_succ_bind, OracleComp.interpret_bind, StateT.run_bind,
      countStep_finiteStep machine g cfg m, Function.iterate_succ_apply]
    refine (ih _ _).trans ?_
    simp only [queryAnswersFrom]
    split_ifs
    · simp only [List.length_cons]; congr 1; omega
    · congr 1

private theorem popTraceStep_iterate_eq_queryWords (machine : MultiTapePTM k Bool Control Operation)
    (g : List Bool → Bool) (fuel : ℕ)
    (cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation)
    (s : List Bool) (acc : List (List Bool))
    (hs : ∀ i < (queryAnswersFrom machine g cfg fuel).length,
      s.getD i false = (queryAnswersFrom machine g cfg fuel).getD i false) :
    ((popTraceStep machine)^[fuel] ⟨cfg, s, acc⟩).queries =
      acc ++ queryWordsFrom machine g cfg fuel := by
  induction fuel generalizing cfg s acc with
  | zero => simp [queryWordsFrom]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply, queryWordsFrom]
    by_cases hq : (machine.pendingQuery cfg).isSome
    · have hstep : popTraceStep machine ⟨cfg, s, acc⟩ =
          ⟨machine.receiveBit (cfg, s.headD false), s.tail,
            acc ++ [machine.pendingRequest cfg]⟩ := by
        simp only [popTraceStep, hq, ↓reduceIte]
      have h0 : s.headD false = g (machine.pendingRequest cfg) := by
        have hlen : 0 < (queryAnswersFrom machine g cfg (fuel + 1)).length := by
          simp [queryAnswersFrom, hq]
        have hget := hs 0 hlen
        simp only [queryAnswersFrom, hq, ↓reduceIte, List.getD_cons_zero] at hget
        cases s with
        | nil => simpa using hget
        | cons b tl => simpa using hget
      have hcfg : machine.receiveBit (cfg, s.headD false) =
          machine.answerStep (fun q => [g q.2]) cfg := by
        rw [h0, machine.answerStep_bit g cfg, ite_eq_left hq]
      rw [hstep, hcfg, ite_eq_left hq, ih _ s.tail (acc ++ [machine.pendingRequest cfg])]
      · simp [List.append_assoc]
      · intro i hi
        have hi' : i + 1 < (queryAnswersFrom machine g cfg (fuel + 1)).length := by
          simp only [queryAnswersFrom, hq, ↓reduceIte, List.length_cons]; omega
        have hget := hs (i + 1) hi'
        simp only [queryAnswersFrom, hq, ↓reduceIte, List.getD_cons_succ] at hget
        cases s with
        | nil => simpa using hget
        | cons b tl => simpa using hget
    · have hqf : (machine.pendingQuery cfg).isSome = false := Bool.eq_false_iff.2 hq
      have hstep : popTraceStep machine ⟨cfg, s, acc⟩ = ⟨machine.localStep cfg, s, acc⟩ := by
        simp only [popTraceStep, hqf, Bool.false_eq_true, ↓reduceIte]
      have hcfg : machine.localStep cfg = machine.answerStep (fun q => [g q.2]) cfg := by
        rw [machine.answerStep_bit g cfg, ite_eq_right hq]
      rw [hstep, hcfg, ite_eq_right hq]
      refine ih _ s acc fun i hi => ?_
      have hi' : i < (queryAnswersFrom machine g cfg (fuel + 1)).length := by
        simpa only [queryAnswersFrom, hqf, Bool.false_eq_true, ↓reduceIte] using hi
      simpa only [queryAnswersFrom, hqf, Bool.false_eq_true, ↓reduceIte] using hs i hi'

private theorem oracleRepliesFrom_congr_of_queryWords
    (machine : MultiTapePTM k Bool Control Operation)
    {g g' : List Bool → Bool} {fuel : ℕ}
    {cfg : MultiTapeMachine.FiniteConfig k Bool Control Operation}
    (h : ∀ w ∈ queryWordsFrom machine g cfg fuel, g' w = g w) :
    machine.oracleRepliesFrom g' cfg fuel = machine.oracleRepliesFrom g cfg fuel := by
  induction fuel generalizing cfg with
  | zero => rfl
  | succ fuel ih =>
    simp only [MultiTapePTM.oracleRepliesFrom]
    by_cases hq : (machine.pendingQuery cfg).isSome
    · have hw : g' (machine.pendingRequest cfg) = g (machine.pendingRequest cfg) :=
        h _ (by simp [queryWordsFrom, hq])
      have hstep : machine.answerStep (fun q => [g' q.2]) cfg =
          machine.answerStep (fun q => [g q.2]) cfg := by
        rw [machine.answerStep_bit g' cfg, machine.answerStep_bit g cfg, ite_eq_left hq,
          ite_eq_left hq, hw]
      rw [ite_eq_left hq, ite_eq_left hq, hw, hstep]
      congr 1
      exact ih fun w hw' => h w (by simp [queryWordsFrom, hq, hw'])
    · have hstep : machine.answerStep (fun q => [g' q.2]) cfg =
          machine.answerStep (fun q => [g q.2]) cfg := by
        rw [machine.answerStep_bit g' cfg, machine.answerStep_bit g cfg, ite_eq_right hq,
          ite_eq_right hq]
      rw [ite_eq_right hq, ite_eq_right hq, hstep]
      congr 1
      exact ih fun w hw' => h w (by simp [queryWordsFrom, hq, hw'])

private theorem computableInPolyTime_popTraceStep [Finite Control] [Fintype Operation]
    (machine : MultiTapePTM k Bool Control Operation) :
    ComputableInPolyTime (popTraceStep machine)
      encPopTraceState encPopTraceState := by
  have _ := machine.pendingQuery_pt
  have _ := machine.receiveBit_pt
  have _ := machine.pendingRequest_pt
  have _ := machine.localStep_pt
  have _ : ComputableInPolyTime (Option.isSome (α := Operation × Control))
      (encFinite _) encBool := .of_finite _
  realize_ppt [popTraceStep]

private theorem computableInPolyTime_traceQueries [Finite Control] [Finite Operation]
    {α : Type} {enc : α ↪ List Bool}
    (machine : MultiTapePTM k Bool Control Operation) (cm dm : ℕ) :
    ComputableInPolyTime
      (fun x : α × ℕ =>
        ((popTraceStep machine)^[cm * ((enc x.1).length + 1) ^ dm]
          ⟨MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2, []⟩).queries)
      (encProd enc encUnary) (encList encBits) := by
  let _ := Fintype.ofFinite Operation
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  let EIn := encProd enc encUnary
  let ESt := encPopTraceState (k := k) (Control := Control) (Operation := Operation)
  have hcount : ComputableInPolyTime (fun x : α × ℕ => cm * ((enc x.1).length + 1) ^ dm)
      EIn encUnary := by
    realize_ppt [EIn]
  have hbits : ComputableInPolyTime (fun x : α × ℕ => Nat.bits x.2) EIn encBits :=
    (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits)
      fun _ => rfl).comp (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
  have hcfgInit : ComputableInPolyTime
      (fun x : α × ℕ =>
        MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Operation)
          machine.initial (enc x.1)) EIn encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init (by realize_ppt [EIn]) machine.initial
  have hinit : ComputableInPolyTime
      (fun x : α × ℕ =>
        PopTraceState.mk (MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Operation)
          machine.initial (enc x.1)) (Nat.bits x.2) ([] : List (List Bool))) EIn ESt := by
    realize_ppt [EIn, ESt]
  have hinv (x : α × ℕ) (i : ℕ) :
      let st := (popTraceStep machine)^[i]
        ⟨MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2, []⟩
      MultiTapeMachine.FiniteConfig.SpaceBound (enc x.1).length i 1 st.cfg ∧
      st.answers.length ≤ (Nat.bits x.2).length ∧
      st.queries.length ≤ i ∧
      ∀ w ∈ st.queries, w.length ≤ i := by
    induction i with
    | zero =>
      exact ⟨MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _, le_rfl, le_rfl, by simp⟩
    | succ i ih =>
      obtain ⟨hsb, hslen, hqlen, hqw⟩ := ih
      rw [Function.iterate_succ_apply']
      set st := (popTraceStep machine)^[i]
        ⟨MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2, []⟩
      unfold popTraceStep
      split_ifs with hq
      · have hsb' : MultiTapeMachine.FiniteConfig.SpaceBound (enc x.1).length (i + 1) 1
            (machine.receiveBit (st.cfg, st.answers.headD false)) := by
          have := machine.spaceBound_answerStep (fun _ => st.answers.headD false) hsb
          rwa [machine.answerStep_bit (fun _ => st.answers.headD false) st.cfg,
            ite_eq_left hq] at this
        have hreq := machine.length_pendingRequest_le hsb
        refine ⟨hsb', List.length_tail.trans_le ((Nat.sub_le _ 1).trans hslen),
          by simp only [List.length_append, List.length_singleton]; omega, fun w hw => ?_⟩
        rcases List.mem_append.1 hw with hw' | hw'
        · exact (hqw w hw').trans (Nat.le_succ i)
        · simp only [List.mem_singleton] at hw'
          exact hw' ▸ hreq.trans (Nat.le_succ i)
      · have hsb' : MultiTapeMachine.FiniteConfig.SpaceBound (enc x.1).length (i + 1) 1
            (machine.localStep st.cfg) := by
          have := machine.spaceBound_answerStep (fun _ => false) hsb
          rwa [machine.answerStep_bit (fun _ => false) st.cfg, ite_eq_right hq] at this
        exact ⟨hsb', hslen, hqlen.trans (Nat.le_succ i),
          fun w hw => (hqw w hw).trans (Nat.le_succ i)⟩
  have hbound : PolyBounded (fun x : α × ℕ => (EIn x).length)
      (fun x =>
        2 * (cf * ((EIn x).length + cm * ((EIn x).length + 1) ^ dm + 1 + 1)) + 1 +
          (2 * (EIn x).length + 1 +
            (cm * ((EIn x).length + 1) ^ dm) * (2 * (cm * ((EIn x).length + 1) ^ dm) + 1))) := by
    growth_poly
  have hit := ComputableInPolyTime.iterate hcount hinit (computableInPolyTime_popTraceStep machine)
    hbound fun x i hi => by
    obtain ⟨hsb, hslen, hqlen, hqw⟩ := hinv x i
    set L := (EIn x).length
    set T := cm * (L + 1) ^ dm
    have hlen_x : (enc x.1).length ≤ L := by enc_len [L, EIn]
    have hbits_le : (Nat.bits x.2).length ≤ L := by
      have h1 : (Nat.bits x.2).length ≤ x.2 := by
        rw [Nat.size_eq_bits_len]
        exact Nat.size_le.2 Nat.lt_two_pow_self
      have h2 : x.2 ≤ L := by enc_len [L, EIn]
      omega
    have hiT : i ≤ T := hi.trans (Nat.mul_le_mul_left cm (Nat.pow_le_pow_left (by omega) dm))
    set initSt : PopTraceState k Control Operation :=
      ⟨MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2, []⟩
    have hcfg_le : (encFiniteConfig ((popTraceStep machine)^[i] initSt).cfg).length ≤
        cf * (L + T + 1 + 1) :=
      (hcf _ _ _ _ hsb).trans (Nat.mul_le_mul_left cf (by omega))
    have hlist_le : (encList encBits ((popTraceStep machine)^[i] initSt).queries).length ≤
        T * (2 * T + 1) := by
      refine (length_encList_le encBits _ (b := T) (fun w hw => ?_)).trans ?_
      · exact (hqw w hw).trans hiT
      · exact Nat.mul_le_mul_right _ (hqlen.trans hiT)
    enc_len [ESt, encPopTraceState_apply, encPopTraceStateFields]
  exact encPopTraceState_queries_polyTime hit

private theorem computableInPolyTime_listReplayDecider {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Unit)
    {gen : α → List (List Bool)} (hgen : ComputableInPolyTime gen enc (encList encBits))
    (cm dm : ℕ) :
    ComputableInPolyTime
      (fun x : α × List Bool =>
        let yesList := (((gen x.1).zip x.2).filter Prod.snd).map Prod.fst
        decide (machine.replayOutput (enc x.1)
          ((machine.listReplyStep (enc x.1, yesList))^[cm * ((enc x.1).length + 1) ^ dm] []) =
            [true]))
      (encProd enc encBits) encBool := by
  have _ : ComputableInPolyTime
      (fun x : α × List Bool =>
        (machine.listReplyStep
          (enc x.1, (((gen x.1).zip x.2).filter Prod.snd).map Prod.fst))^[
            cm * ((enc x.1).length + 1) ^ dm] [])
      (encProd enc encBits) encBits :=
    ComputableInPolyTime.iterateWith_of_bounded_growth (by realize_ppt) (by realize_ppt)
      (.const []) machine.computableInPolyTime_listReplyStep (.const 1) fun _ _ => by
        simp [MultiTapePTM.listReplyStep]
  have _ := machine.computableInPolyTime_replayOutput
  realize_ppt

private theorem mem_yesList_iff {qs : List (List Bool)} {p : List Bool → Bool} {w : List Bool}
    (hw : w ∈ qs) :
    w ∈ ((qs.zip (qs.map p)).filter Prod.snd).map Prod.fst ↔ p w = true := by
  simp only [List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨w', b, ⟨hzip, hb⟩, rfl⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hzip
    rw [List.length_zip, List.length_map, min_self] at hi
    rw [List.getElem_zip] at heq
    have hw' : w' = qs[i] := (Prod.mk.inj heq).1.symm
    have hb' : b = p qs[i] := by simpa only [List.getElem_map] using (Prod.mk.inj heq).2.symm
    exact hw' ▸ hb' ▸ hb
  · intro hpw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    refine ⟨qs[i], true, ⟨List.mem_iff_getElem.2 ⟨i, by simp [hi], ?_⟩, rfl⟩, rfl⟩
    simp [List.getElem_zip, hpw]

private theorem PNPLog_subset_PNPParallel {α : Type} (enc : α ↪ List Bool) :
    PNPLog enc ⊆ PNPParallel enc := by
  classical
  intro L hL
  obtain ⟨A, hA, c, f, ⟨program, hcert, hprog⟩, hfL⟩ := mem_PNPLog.mp hL
  obtain ⟨k, Control, hfin, machine, cm, dm, hrun⟩ :=
    IsOraclePPTOn.exists_run_pure_false_stateM hcert
  let P : Polynomial ℕ := Polynomial.C (2 ^ (c + 1)) * (Polynomial.X + 1) ^ c
  let T : α → ℕ := fun a => cm * ((enc a).length + 1) ^ dm
  let traceQ : α × ℕ → List (List Bool) := fun x =>
    ((popTraceStep machine)^[T x.1]
      ⟨MultiTapeMachine.FiniteConfig.init machine.initial (enc x.1), Nat.bits x.2, []⟩).queries
  let gen : α → List (List Bool) := fun a =>
    (List.range (P.eval (enc a).length)).flatMap (fun j => traceQ (a, j))
  have hgen : ComputableInPolyTime gen enc (encList encBits) := by
    have _ := computableInPolyTime_traceQueries (enc := enc) machine cm dm
    realize_ppt [gen, traceQ]
  let yesList : α × List Bool → List (List Bool) := fun x =>
    (((gen x.1).zip (x.2 : List Bool)).filter Prod.snd).map Prod.fst
  let dec : α × List Bool → Bool := fun x =>
    decide (machine.replayOutput (enc x.1)
      ((machine.listReplyStep (enc x.1, yesList x))^[T x.1] []) = [true])
  have hdec : ComputableInPolyTime dec (encProd enc encBits) encBool :=
    computableInPolyTime_listReplayDecider machine hgen cm dm
  refine mem_PNPParallel.mpr ⟨A, hA, gen, dec, hgen, hdec, fun a => ?_⟩
  rw [hfL a]
  set ansBits : List Bool := (gen a).map (fun q => decide (q ∈ A))
  set ℓ : List (List Bool) := yesList (a, ansBits)
  have hmem_yes (w : List Bool) (hw : w ∈ gen a) : decide (w ∈ ℓ) = decide (w ∈ A) := by
    rw [decide_eq_decide]
    simpa [ℓ, yesList, ansBits] using mem_yesList_iff (p := fun q => decide (q ∈ A)) hw
  set initCfg := MultiTapeMachine.FiniteConfig.init machine.initial (enc a)
  set trueAns : List Bool := queryAnswersFrom machine (fun q => decide (q ∈ A)) initCfg (T a)
  have hlen_ans : trueAns.length ≤ c * Nat.log 2 (enc a).length + c := by
    have hcnt_eq := congrArg Prod.snd
      (hrun a ℕ (fun q cnt => (languageOracle A q, cnt + 1)) 0)
    have h1 := countStep_run machine (fun q => decide (q ∈ A)) (T a) (enc a) 0
    have h2 := countStep_freeM (languageOracle A) (program a) 0
    simp only [Prod.map_snd, id_eq, Nat.zero_add] at hcnt_eq h1 h2
    exact (h1.symm.trans (hcnt_eq.trans h2)).le.trans (hprog a).2
  have hP_ge : 2 ^ (c * Nat.log 2 (enc a).length + c + 1) ≤ P.eval (enc a).length := by
    have hlog : 2 ^ Nat.log 2 (enc a).length ≤ (enc a).length + 1 :=
      if hn : (enc a).length = 0 then by simp [hn]
      else (Nat.pow_log_le_self 2 hn).trans (Nat.le_succ _)
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [show c * Nat.log 2 (enc a).length + c + 1 = (c + 1) + c * Nat.log 2 (enc a).length by omega,
      pow_add, mul_comm c, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog c)
  set j₀ : ℕ := trueAns.foldr Nat.bit 1
  have hj₀_lt : j₀ < P.eval (enc a).length :=
    (Nat.foldr_bit_one_lt trueAns).trans_le
      ((Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hlen_ans 1)).trans hP_ge)
  have htrace_eq : traceQ (a, j₀) =
      queryWordsFrom machine (fun q => decide (q ∈ A)) initCfg (T a) := by
    have h := popTraceStep_iterate_eq_queryWords machine (fun q => decide (q ∈ A)) (T a)
      initCfg (Nat.bits j₀) [] (fun i hi => by
        rw [Nat.bits_foldr_bit_one, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hi])
    simpa only [traceQ, List.nil_append] using h
  have hrep_eq : machine.oracleReplies (fun w => decide (w ∈ ℓ)) (T a) (enc a) =
      machine.oracleReplies (fun w => decide (w ∈ A)) (T a) (enc a) :=
    oracleRepliesFrom_congr_of_queryWords machine fun w hw =>
      hmem_yes w (List.mem_flatMap.2 ⟨j₀, List.mem_range.2 hj₀_lt, htrace_eq ▸ hw⟩)
  have hout_true : machine.replayOutput (enc a)
      (machine.oracleReplies (fun w => decide (w ∈ A)) (T a) (enc a)) = encBool (f a) := by
    rw [machine.replayOutput_oracleReplies]
    change OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word)) (T a) (enc a)) =
      encBool (f a)
    have hstateless := congrArg Prod.fst
      (hrun a Unit (fun q _ => (languageOracle A q, ())) ())
    have hst1 := fst_run_interpret_unit (languageOracle A)
      (machine.run (pure false) (fun op word => OracleComp.query (op, word)) (T a) (enc a))
    have hst2 := fst_run_interpret_unit (languageOracle A) (program a)
    rw [← hst1, hstateless, Prod.map_fst, hst2, (hprog a).1]
  have hdec_eq : dec (a, ansBits) = f a := by
    change decide (machine.replayOutput (enc a)
      ((machine.listReplyStep (enc a, ℓ))^[T a] []) = [true]) = f a
    rw [machine.iterate_listReplyStep, hrep_eq, hout_true]
    cases f a <;> simp [encBool_apply]
  rw [hdec_eq]

end LogToParallel

/-! ### Part 2: `PNPParallel ⊆ PNPLog` via Buss–Hay census binary search -/

section ParallelToLog

/-- Checking a list of optional `NP`-certificates against a list of query words. -/
private def checkOptWitnesses (pA : Polynomial ℕ) (VA : List Bool × List Bool → Bool)
    (qs : List (List Bool)) (ws : List (Option (List Bool))) : Bool :=
  decide (ws.length = qs.length) &&
    (qs.zip ws).all fun p =>
      p.2.elim true fun cert => decide (cert.length = pA.eval p.1.length) && VA (p.1, cert)

/-- If every `some` entry of `ws` passes `checkOptWitnesses` against `VA`, then every index where
`ws` is `some` corresponds to a member of `A`. -/
private theorem mem_of_checkOptWitnesses {A : Set (List Bool)} {pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVerA : ∀ a, a ∈ A ↔
      ∃ w : List Bool, w.length = pA.eval (encBits a).length ∧ VA (a, w) = true)
    {qs : List (List Bool)} {ws : List (Option (List Bool))}
    (hchk : checkOptWitnesses pA VA qs ws = true) :
    ws.length = qs.length ∧
      ∀ (i : ℕ) (hi : i < qs.length), (ws.getD i none).isSome = true → qs[i] ∈ A := by
  simp only [checkOptWitnesses, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hlen, hall⟩ := hchk
  refine ⟨hlen, fun i hi hsome => ?_⟩
  have hiw : i < ws.length := hlen ▸ hi
  have hmem : (qs[i], ws[i]'hiw) ∈ qs.zip ws := by
    refine List.mem_iff_getElem.2 ⟨i, by simp [hi, hlen], ?_⟩
    simp [List.getElem_zip]
  have hpair := hall _ hmem
  have hget : ws.getD i none = ws[i]'hiw := by simp [List.getD_eq_getElem?_getD, hiw]
  rw [hget] at hsome
  cases hw : ws[i]'hiw with
  | none => simp [hw] at hsome
  | some cert =>
    simp only [hw, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at hpair
    exact (hVerA qs[i]).2 ⟨cert, hpair.1, hpair.2⟩

/-- Pointwise dominance of a Boolean list `mask` over a predicate `P` on `qs`: if `mask` has the
same length as `qs` and `mask.getD i false = true → P qs[i] = true`, then
`mask.countP id ≤ qs.countP P`, with equality forcing `mask = qs.map P`. -/
private theorem countP_le_and_eq_map_of_imp {β : Type*} (P : β → Bool) :
    ∀ (qs : List β) (mask : List Bool), mask.length = qs.length →
      (∀ (i : ℕ) (hi : i < qs.length), mask.getD i false = true → P qs[i] = true) →
      mask.countP id ≤ qs.countP P ∧ (mask.countP id = qs.countP P → mask = qs.map P)
  | [], [], _, _ => ⟨le_rfl, fun _ => rfl⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | q :: qs, b :: mask, hlen, himp => by
    have hlen' : mask.length = qs.length := by simpa using hlen
    have himp' : ∀ (i : ℕ) (hi : i < qs.length), mask.getD i false = true → P qs[i] = true :=
      fun i hi hb => himp (i + 1) (Nat.succ_lt_succ hi) (by simpa using hb)
    obtain ⟨hle, heq⟩ := countP_le_and_eq_map_of_imp P qs mask hlen' himp'
    have h0 : b = true → P q = true := fun hb => himp 0 (Nat.zero_lt_succ _) (by simpa using hb)
    cases b with
    | true =>
      have hPq : P q = true := h0 rfl
      simp only [List.countP_cons, id_eq, hPq, ↓reduceIte, List.map_cons]
      exact ⟨by omega, fun h => by rw [heq (by omega)]⟩
    | false =>
      cases hPq : P q with
      | true =>
        simp only [List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, hPq]
        exact ⟨by omega, fun h => by omega⟩
      | false =>
        simp only [List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte, hPq, List.map_cons]
        exact ⟨hle, fun h => by rw [heq h]⟩

/-- Construct an option-witness list restricted to a valid subset `mask` of `qs`. -/
private theorem exists_optWitnesses_of_mask {A : Set (List Bool)} {pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVerA : ∀ a, a ∈ A ↔
      ∃ w : List Bool, w.length = pA.eval (encBits a).length ∧ VA (a, w) = true)
    (qs : List (List Bool)) (mask : List Bool) (hmlen : mask.length = qs.length)
    (hmimp : ∀ (i : ℕ) (hi : i < qs.length), mask.getD i false = true → qs[i] ∈ A)
    {B : ℕ} (hB : ∀ q ∈ qs, q.length ≤ B) :
    ∃ ws : List (Option (List Bool)),
      checkOptWitnesses pA VA qs ws = true ∧
      ws.map Option.isSome = mask ∧
      (encList (encOption encBits) ws).length ≤ qs.length * (2 * (pA.eval B + 1) + 1) := by
  have hex (i : Fin qs.length) :
      ∃ o : Option (List Bool),
        o.isSome = mask.getD i.val false ∧
        o.elim true (fun cert =>
          decide (cert.length = pA.eval qs[i.val].length) && VA (qs[i.val], cert)) = true ∧
        (encOption encBits o).length ≤ pA.eval B + 1 := by
    cases hmi : mask.getD i.val false with
    | true =>
      obtain ⟨cert, hclen, hcval⟩ := (hVerA qs[i.val]).1 (hmimp i.val i.isLt hmi)
      simp only [encBits_apply] at hclen
      refine ⟨some cert, by simp, by simp [hclen, hcval], ?_⟩
      simp only [encOption_some, List.length_cons, encBits_apply]
      have hpe := Polynomial.eval_mono pA (hB qs[i.val] (List.getElem_mem i.isLt))
      omega
    | false =>
      exact ⟨none, rfl, rfl, by simp⟩
  choose f hf_some hf_chk hf_len using hex
  let ws : List (Option (List Bool)) := (List.finRange qs.length).map f
  have hws_len : ws.length = qs.length := by simp [ws]
  have hws_map : ws.map Option.isSome = mask := by
    refine List.ext_getElem (by simp [ws, hmlen]) fun i hi₁ hi₂ => ?_
    have hiq : i < qs.length := by simpa [ws] using hi₁
    have hfi := hf_some ⟨i, hiq⟩
    simp only [ws, List.map_map, Function.comp_def, List.getElem_map, List.getElem_finRange]
    simpa [List.getD_eq_getElem?_getD, hi₂] using hfi
  refine ⟨ws, ?_, hws_map, ?_⟩
  · simp only [checkOptWitnesses, hws_len, decide_true, Bool.true_and, List.all_eq_true]
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip, hws_len, min_self] at hi
    simp only [ws, List.getElem_zip, List.getElem_map, List.getElem_finRange]
    exact hf_chk ⟨i, hi⟩
  · refine (length_encList_le (encOption encBits) ws (b := pA.eval B + 1) ?_).trans ?_
    · intro o ho
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ho
      exact hf_len i
    · rw [hws_len]

open Classical in
/-- Construct a witness list `ws : List (Option (List Bool))` certifying every `A`-member in `qs`,
with encoded length bounded polynomially in `qs.length` and the max word length `B`. -/
private theorem exists_optWitnesses_of_queries {A : Set (List Bool)} {pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVerA : ∀ a, a ∈ A ↔
      ∃ w : List Bool, w.length = pA.eval (encBits a).length ∧ VA (a, w) = true)
    (qs : List (List Bool)) {B : ℕ} (hB : ∀ q ∈ qs, q.length ≤ B) :
    ∃ ws : List (Option (List Bool)),
      checkOptWitnesses pA VA qs ws = true ∧
      ws.map Option.isSome = qs.map (fun q => decide (q ∈ A)) ∧
      (encList (encOption encBits) ws).length ≤ qs.length * (2 * (pA.eval B + 1) + 1) := by
  classical
  exact exists_optWitnesses_of_mask hVerA qs (qs.map (fun q => decide (q ∈ A))) (by simp)
    (fun i hi h => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      exact h) hB

open Classical in
/-- Soundness summary for `checkOptWitnesses`: `ws.map Option.isSome` has the length of `qs`,
every `true` entry certifies membership in `A`, its `id`-count equals `ws.countP Option.isSome`,
and this count never exceeds the true number of `A`-members in `qs`. -/
private theorem mask_of_checkOptWitnesses {A : Set (List Bool)} {pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVerA : ∀ a, a ∈ A ↔
      ∃ w : List Bool, w.length = pA.eval (encBits a).length ∧ VA (a, w) = true)
    {qs : List (List Bool)} {ws : List (Option (List Bool))}
    (hchk : checkOptWitnesses pA VA qs ws = true) :
    (ws.map Option.isSome).length = qs.length ∧
      (∀ (i : ℕ) (hi : i < qs.length), (ws.map Option.isSome).getD i false = true → qs[i] ∈ A) ∧
      ws.countP Option.isSome ≤ qs.countP (fun q => decide (q ∈ A)) ∧
      (ws.map Option.isSome).countP id = ws.countP Option.isSome := by
  obtain ⟨hlen, himp⟩ := mem_of_checkOptWitnesses hVerA hchk
  have hmem : ∀ (i : ℕ) (hi : i < qs.length),
      (ws.map Option.isSome).getD i false = true → qs[i] ∈ A := by
    intro i hi hsome
    have hiw : i < ws.length := hlen ▸ hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiw,
      Option.map_some, Option.getD_some] at hsome
    exact himp i hi (by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
      exact hsome)
  have hcnt_eq : (ws.map Option.isSome).countP id = ws.countP Option.isSome := by
    simp [List.countP_map]
  have hdom := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) qs (ws.map Option.isSome)
    (by simp [hlen]) (fun i hi hb => decide_eq_true (hmem i hi hb))).1
  exact ⟨by simp [hlen], hmem, hcnt_eq ▸ hdom, hcnt_eq⟩

private theorem countP_isSome_eq_of_map_eq {qs : List (List Bool)} {p : List Bool → Bool}
    {ws : List (Option (List Bool))} (hmap : ws.map Option.isSome = qs.map p) :
    ws.countP Option.isSome = qs.countP p := by
  have h1 : (ws.map Option.isSome).countP id = ws.countP Option.isSome := by simp [List.countP_map]
  have h2 : (qs.map p).countP id = qs.countP p := by simp [List.countP_map]
  rw [← h1, hmap, h2]

private theorem computableInPolyTime_optWitness_count_nat {α : Type} {enc : α ↪ List Bool} :
    ComputableInPolyTime (fun x : α × List (Option (List Bool)) => x.2.countP Option.isSome)
      (encProd enc (encList (encOption encBits))) encNat := by
  simp only [List.countP_eq_length_filter]
  realize_ppt

private theorem optWitnesses_bound_of_poly {α : Type} {enc : α ↪ List Bool}
    {gen : α → List (List Bool)} {pg pA : Polynomial ℕ}
    (hpg : ∀ a, (encList encBits (gen a)).length ≤ pg.eval (enc a).length)
    (a : α) (c : ℕ) :
    (∀ q ∈ gen a, q.length ≤ pg.eval (encProd enc encNat (a, c)).length) ∧
      ∀ ws : List (Option (List Bool)),
        (encList (encOption encBits) ws).length ≤
          (gen a).length * (2 * (pA.eval (pg.eval (encProd enc encNat (a, c)).length) + 1) + 1) →
        (encList (encOption encBits) ws).length ≤
          (pg * (2 * (pA.comp pg + 1) + 1)).eval (encProd enc encNat (a, c)).length := by
  have hqlen_gen : (encList encBits (gen a)).length ≤ pg.eval (encProd enc encNat (a, c)).length :=
    (hpg a).trans (Polynomial.eval_mono pg (length_le_encProd_left enc encNat (a, c)))
  refine ⟨fun q hq =>
    (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) _ q hq).trans
      hqlen_gen, fun ws hlen_ws => ?_⟩
  have hgen_le : (gen a).length ≤ pg.eval (encProd enc encNat (a, c)).length :=
    (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
      hqlen_gen
  refine hlen_ws.trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one,
    Polynomial.eval_comp]
  exact Nat.mul_le_mul_right _ hgen_le

/-- Bisecting a downward-closed threshold predicate `p m = true ↔ m ≤ target` over `[1, bound + 1)`
recovers `target + 1` whenever `target ≤ bound`. -/
private theorem iterate_bisectStep_le_eq (p : ℕ → Bool) {bound target : ℕ}
    (htarget : target ≤ bound) (hp : ∀ m, p m = true ↔ m ≤ target) :
    ((bisectStep p)^[(bound + 1 - 1).size] ⟨1, bound + 1⟩).lo = target + 1 := by
  have hmono : ∀ m m', 1 ≤ m → m ≤ m' → m' < bound + 1 → p m' = true → p m = true :=
    fun _ _ _ hmm' _ h => (hp _).2 (hmm'.trans ((hp _).1 h))
  obtain ⟨_, _, htrue, hfalse⟩ := iterate_bisectStep_spec (lo := 1) (hi := bound + 1) hmono
  set k := ((bisectStep p)^[(bound + 1 - 1).size] ⟨1, bound + 1⟩).lo
  have hk_le : k ≤ target + 1 := by
    by_contra hgt
    have := (hp (target + 1)).1 (htrue (target + 1) (by omega) (by omega))
    omega
  have hk_ge : target + 1 ≤ k := by
    by_contra hlt
    have hf := hfalse k le_rfl (by omega)
    have ht := (hp k).2 (by omega)
    rw [ht] at hf
    exact Bool.noConfusion hf
  omega

open Classical in
/-- Census language for `A`: pairs `(qs, t)` such that at least `t` words of `qs` belong to `A`. -/
private def censusLang (A : Set (List Bool)) : Set (List (List Bool) × ℕ) :=
  {x | x.2 ≤ x.1.countP (fun q => decide (q ∈ A))}

private theorem censusLang_mem_NP {A : Set (List Bool)} (hA : A ∈ NP encBits) :
    censusLang A ∈ NP (encProd (encList encBits) encNat) := by
  classical
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  let EIn := encProd (encList encBits) encNat
  let check : (List (List Bool) × ℕ) × List (Option (List Bool)) → Bool := fun x =>
    checkOptWitnesses pA VA x.1.1 x.2 &&
      decide (x.1.2 ≤ x.2.countP Option.isSome)
  have hcheck : ComputableInPolyTime check (encProd EIn (encList (encOption encBits))) encBool := by
    have _ := computableInPolyTime_optWitness_count_nat (enc := EIn)
    realize_ppt [check, EIn, checkOptWitnesses]
  let D : Decoder (encList (encOption encBits)) := .list (.option .bits)
  let boundP : Polynomial ℕ := Polynomial.X * (2 * (pA + 1) + 1)
  refine mem_NP_of_check (p := boundP) D hcheck (fun ⟨qs, t⟩ ws h => ?_) (fun ⟨qs, t⟩ hx => ?_)
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.trans (mask_of_checkOptWitnesses hVerA h.1).2.2.1
  · have hqB : ∀ q ∈ qs, q.length ≤ (EIn (qs, t)).length := fun q hq =>
      (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits) qs q hq).trans
        (length_le_encProd_left (encList encBits) encNat (qs, t))
    obtain ⟨ws, hchk, hmap, hlen⟩ := exists_optWitnesses_of_queries hVerA qs hqB
    refine ⟨ws, ?_, ?_⟩
    · simp only [check, hchk, Bool.true_and, decide_eq_true_eq]
      exact (countP_isSome_eq_of_map_eq hmap).symm ▸ (hx : t ≤ qs.countP (fun q => decide (q ∈ A)))
    · have hqlen : qs.length ≤ (EIn (qs, t)).length :=
        (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) qs).trans
          (length_le_encProd_left (encList encBits) encNat (qs, t))
      refine hlen.trans ?_
      simp only [boundP, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact Nat.mul_le_mul_right _ hqlen

/-- Final parallel-decision language: pairs `(a, c)` admitting `c` valid `A`-witnesses among
`gen a` whose indicator mask makes `dec` accept. -/
private def finalParallelLang {α : Type} (A : Set (List Bool)) (gen : α → List (List Bool))
    (dec : α × List Bool → Bool) : Set (α × ℕ) :=
  {x | ∃ mask : List Bool,
    mask.length = (gen x.1).length ∧
    (∀ (i : ℕ) (hi : i < (gen x.1).length), mask.getD i false = true → (gen x.1)[i] ∈ A) ∧
    mask.countP id = x.2 ∧
    dec (x.1, mask) = true}

private theorem finalParallelLang_mem_NP {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} (hA : A ∈ NP encBits)
    {gen : α → List (List Bool)} {dec : α × List Bool → Bool}
    (hgen : ComputableInPolyTime gen enc (encList encBits))
    (hdec : ComputableInPolyTime dec (encProd enc encBits) encBool) :
    finalParallelLang A gen dec ∈ NP (encProd enc encNat) := by
  classical
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  let EIn := encProd enc encNat
  let check : (α × ℕ) × List (Option (List Bool)) → Bool := fun x =>
    checkOptWitnesses pA VA (gen x.1.1) x.2 &&
      decide (x.2.countP Option.isSome = x.1.2) &&
      dec (x.1.1, x.2.map Option.isSome)
  have hcheck : ComputableInPolyTime check (encProd EIn (encList (encOption encBits))) encBool := by
    have _ := computableInPolyTime_optWitness_count_nat (enc := EIn)
    realize_ppt [check, EIn, checkOptWitnesses]
  obtain ⟨pg, hpg⟩ := hgen.polyBounded_length.exists_polynomial
  let D : Decoder (encList (encOption encBits)) := .list (.option .bits)
  let boundP : Polynomial ℕ := pg * (2 * (pA.comp pg + 1) + 1)
  refine mem_NP_of_check (p := boundP) D hcheck (fun ⟨a, c⟩ ws h => ?_) (fun ⟨a, c⟩ hx => ?_)
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, himp, _, hcnt_eq⟩ := mask_of_checkOptWitnesses hVerA h.1.1
    exact ⟨ws.map Option.isSome, hlen, himp, hcnt_eq.trans h.1.2, h.2⟩
  · obtain ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩ := hx
    obtain ⟨hqB, hbound_finish⟩ := optWitnesses_bound_of_poly (pA := pA) hpg a c
    obtain ⟨ws, hchk, hws_map, hlen_ws⟩ :=
      exists_optWitnesses_of_mask hVerA (gen a) mask hmlen hmimp hqB
    refine ⟨ws, ?_, hbound_finish ws hlen_ws⟩
    simp only [check, hchk, hws_map, hmdec, Bool.true_and, Bool.and_true, decide_eq_true_eq]
    have hcnt : ws.countP Option.isSome = mask.countP id := by
      rw [← hws_map, List.countP_map]; rfl
    rw [hcnt, hmcnt]

private theorem PNPParallel_subset_PNPLog {α : Type} (enc : α ↪ List Bool) :
    PNPParallel enc ⊆ PNPLog enc := by
  classical
  intro L hL
  obtain ⟨A, hA, gen, dec, hgen, hdec, hLspec⟩ := mem_PNPParallel.mp hL
  obtain ⟨r₁, hr₁, hr₁_iff⟩ := CookLevin.SAT_npHard _ (censusLang A) (censusLang_mem_NP hA)
  obtain ⟨r₂, hr₂, hr₂_iff⟩ :=
    CookLevin.SAT_npHard _ (finalParallelLang A gen dec) (finalParallelLang_mem_NP hA hgen hdec)
  set SATImg : Set (List Bool) := encCNF '' SAT
  have hSAT_iff (φ : CNF ℕ) : encCNF φ ∈ SATImg ↔ φ ∈ SAT :=
    ⟨fun ⟨_, h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨φ, h, rfl⟩⟩
  obtain ⟨cg, dg, hpg⟩ := hgen.polyBounded_length.exists_le
  have hlog_gen (a : α) :
      ((gen a).length + 1 - 1).size ≤ (dg + cg + 2) * Nat.log 2 (enc a).length + (dg + cg + 2) := by
    rw [Nat.add_sub_cancel]
    have hlen : (gen a).length ≤ cg * ((enc a).length + 1) ^ dg :=
      (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
        (hpg a)
    have hpow_le : cg * ((enc a).length + 1) ^ dg <
        2 ^ ((dg + cg + 1) * Nat.log 2 (enc a).length + (dg + cg + 1)) := by
      have hbase : (enc a).length + 1 ≤ 2 ^ (Nat.log 2 (enc a).length + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (enc a).length
      have h1 : cg * ((enc a).length + 1) ^ dg <
          2 ^ cg * (2 ^ (Nat.log 2 (enc a).length + 1)) ^ dg :=
        Nat.mul_lt_mul_of_lt_of_le' Nat.lt_two_pow_self (Nat.pow_le_pow_left hbase dg)
          (by positivity)
      rw [← pow_mul, ← pow_add] at h1
      refine h1.trans_le (Nat.pow_le_pow_right (by omega) ?_)
      have hm1 : (Nat.log 2 (enc a).length + 1) * dg = dg * Nat.log 2 (enc a).length + dg := by ring
      have hm2 : (dg + cg + 1) * Nat.log 2 (enc a).length =
          dg * Nat.log 2 (enc a).length + (cg + 1) * Nat.log 2 (enc a).length := by ring
      omega
    exact (Nat.size_le.2 (hlen.trans_lt hpow_le)).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  let req₁ : α → ℕ → List Bool := fun a m => encCNF (r₁ (gen a, m))
  have hreq₁ : ComputableInPolyTime (fun q : OracleThresholdQuery α => req₁ q.inst q.target)
      (encOracleThresholdQuery enc) encBits := by
    realize_ppt [req₁]
  let rBis : ℕ → ℕ := fun n => (dg + cg + 2) * Nat.log 2 n + (dg + cg + 2)
  have hhi : ComputableInPolyTime (fun a : α => (gen a).length + 1) enc encNat := by
    realize_ppt
  have hbis := computableInPolyTimeWithOracleQueries_bisect (r := rBis) SATImg hreq₁
    (ComputableInPolyTime.const 1) hhi hlog_gen
  have hbis_eq (a : α) :
      ((bisectStep (fun m => decide (req₁ a m ∈ SATImg)))^[((gen a).length + 1 - 1).size]
        ⟨1, (gen a).length + 1⟩).lo =
        (gen a).countP (fun q => decide (q ∈ A)) + 1 :=
    iterate_bisectStep_le_eq _ List.countP_le_length fun m => by
      simp only [decide_eq_true_eq, req₁, hSAT_iff, ← hr₁_iff, censusLang, Set.mem_ofPred_eq]
  let req₂ : α × ℕ → List Bool := fun p => encCNF (r₂ (p.1, p.2 - 1))
  have hreq₂ : ComputableInPolyTime req₂ (encProd enc encNat) encBits := by
    realize_ppt [req₂]
  let midLen : ℕ → ℕ := fun n => 2 * n + 1 + (cg * (n + 1) ^ dg + 1)
  have hmid (a : α) :
      (encProd enc encNat
        (a, ((bisectStep (fun m => decide (req₁ a m ∈ SATImg)))^[((gen a).length + 1 - 1).size]
          ⟨1, (gen a).length + 1⟩).lo)).length ≤ midLen (enc a).length := by
    rw [hbis_eq a, length_encProd]
    have hcnt : (gen a).countP (fun q => decide (q ∈ A)) ≤ (gen a).length := List.countP_le_length
    have hlen : (gen a).length ≤ cg * ((enc a).length + 1) ^ dg :=
      (SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) (gen a)).trans
        (hpg a)
    have hnat : (encNat ((gen a).countP (fun q => decide (q ∈ A)) + 1)).length ≤
        (gen a).countP (fun q => decide (q ∈ A)) + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.2 Nat.lt_two_pow_self
    dsimp only [midLen]; omega
  have hcomb := ComputableInPolyTimeWithOracleQueries.bind_with
    (g := fun a k => decide (req₂ (a, k) ∈ SATImg)) (r₁ := rBis) (r₂ := fun _ => 1)
    (midLen := midLen) hbis (computableInPolyTimeWithOracleQueries_query hreq₂ SATImg)
    (fun _ _ _ => le_rfl) hmid
  refine mem_PNPLog_of_mem_PWithOracleQueries image_SAT_mem_NP (c := dg + cg + 3) ?_
  refine ⟨_, hcomb.mono (fun n => by dsimp only [rBis]; nlinarith), fun a => ?_⟩
  rw [hbis_eq a]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq, req₂, hSAT_iff, ← hr₂_iff,
    finalParallelLang, Set.mem_ofPred_eq, hLspec a]
  constructor
  · intro hdecT
    refine ⟨(gen a).map (fun q => decide (q ∈ A)), by simp, fun i hi h => ?_, ?_, hdecT⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, decide_eq_true_eq] at h
      exact h
    · simp [List.countP_map]
  · rintro ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩
    have hmask_eq := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) (gen a) mask hmlen
      (fun i hi hb => decide_eq_true (hmimp i hi hb))).2 hmcnt
    rwa [hmask_eq] at hmdec

end ParallelToLog

/-- **Buss–Hay collapse (`P^{NP[O(log n)]} = P^{NP||}`):** polynomial time with `O(log n)`
adaptive `NP` queries coincides with polynomial time with one round of parallel `NP` queries
[BussHay1991] [HemaspaandraOgihara2002, Section 1.2]. -/
theorem PNPLog_eq_PNPParallel {α : Type} (enc : α ↪ List Bool) :
    PNPLog enc = PNPParallel enc :=
  Set.Subset.antisymm (PNPLog_subset_PNPParallel enc) (PNPParallel_subset_PNPLog enc)

/-! ### Part 3: Wagner `PNPLog`-completeness of `OddMaxSAT` -/

/-- **`OddMaxSAT ∈ PNPLog encCNF`**: bisecting `MaxSATThreshold` on `[1, φ.length + 1)` computes
`MaxSAT.maxClauseScore φ` in at most `φ.length.size ≤ Nat.log 2 |encCNF φ| + 1` queries to `SAT`,
followed by reading bit `0`. -/
theorem OddMaxSAT_mem_PNPLog : OddMaxSAT ∈ PNPLog encCNF := by
  classical
  obtain ⟨r, hr, hr_iff⟩ := CookLevin.SAT_npHard encMaxSATQuery MaxSATThreshold
    MaxSAT.mem_NP_threshold
  set SATImg : Set (List Bool) := encCNF '' SAT
  have hSAT_iff (φ : CNF ℕ) : encCNF φ ∈ SATImg ↔ φ ∈ SAT :=
    ⟨fun ⟨_, h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨φ, h, rfl⟩⟩
  let req : CNF ℕ → ℕ → List Bool := fun φ m => encCNF (r ⟨φ, m⟩)
  have hreq : ComputableInPolyTime (fun q : OracleThresholdQuery (CNF ℕ) => req q.inst q.target)
      (encOracleThresholdQuery encCNF) encBits := by
    realize_ppt [req]
  have hr_bound (φ : CNF ℕ) :
      (φ.length + 1 - 1).size ≤ 1 * Nat.log 2 (encCNF φ).length + 1 := by
    rw [Nat.add_sub_cancel, one_mul]
    have hlen : φ.length ≤ (encCNF φ).length :=
      SizedListEncoding.length_le (encA := encList (encProd encNat encBool))
        (encL := encList (encList (encProd encNat encBool))) φ
    exact (Nat.size_le_size hlen).trans
      (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by omega) (encCNF φ).length))
  have hhi : ComputableInPolyTime (fun φ : CNF ℕ => φ.length + 1) encCNF encNat := by
    realize_ppt
  have hbis := computableInPolyTimeWithOracleQueries_bisect
    (r := fun n => 1 * Nat.log 2 n + 1) SATImg hreq (ComputableInPolyTime.const 1) hhi hr_bound
  have hodd_pt : ComputableInPolyTime (fun k : ℕ => (k - 1).testBit 0) encNat encBool := by
    realize_ppt
  refine mem_PNPLog_of_mem_PWithOracleQueries image_SAT_mem_NP (c := 1)
    ⟨_, hbis.map hodd_pt, fun φ => ?_⟩
  obtain ⟨hmax_le, ⟨σ₀, hσ₀⟩, hupper⟩ := MaxSAT.maxClauseScore_spec φ
  have hval :
      ((bisectStep (fun m => decide (req φ m ∈ SATImg)))^[(φ.length + 1 - 1).size]
        ⟨1, φ.length + 1⟩).lo = MaxSAT.maxClauseScore φ + 1 :=
    iterate_bisectStep_le_eq _ hmax_le fun m => by
      simp only [decide_eq_true_eq, req, hSAT_iff, ← hr_iff, mem_MaxSATThreshold_iff]
      exact ⟨fun ⟨σ, hσ⟩ => hσ.trans (hupper σ), fun hm => ⟨σ₀, hm.trans hσ₀.symm.le⟩⟩
  rw [mem_OddMaxSAT, hval, Nat.add_sub_cancel, Nat.testBit_zero, decide_eq_true_eq, Nat.odd_iff]

section WagnerHardness

/-- Variable-disjointness additivity of `MaxSAT.maxClauseScore`. -/
private theorem maxClauseScore_append_of_disjoint {φ₁ φ₂ : CNF ℕ}
    (hdisj : ∀ v ∈ φ₁.vars, v ∉ φ₂.vars) :
    MaxSAT.maxClauseScore (φ₁ ++ φ₂) =
      MaxSAT.maxClauseScore φ₁ + MaxSAT.maxClauseScore φ₂ := by
  obtain ⟨-, ⟨σ₁, hσ₁⟩, hle₁⟩ := MaxSAT.maxClauseScore_spec φ₁
  obtain ⟨-, ⟨σ₂, hσ₂⟩, hle₂⟩ := MaxSAT.maxClauseScore_spec φ₂
  obtain ⟨-, ⟨σ, hσ⟩, hle⟩ := MaxSAT.maxClauseScore_spec (φ₁ ++ φ₂)
  refine le_antisymm ?_ ?_
  · rw [← hσ, List.countP_append]
    exact Nat.add_le_add (hle₁ σ) (hle₂ σ)
  · classical
    let τ : ℕ → Bool := fun v => if v ∈ φ₁.vars then σ₁ v else σ₂ v
    have h1 : φ₁.countP (Clause.eval τ) = MaxSAT.maxClauseScore φ₁ := by
      rw [← hσ₁]
      exact CNF.countP_eval_congr fun v hv => by simp [τ, hv]
    have h2 : φ₂.countP (Clause.eval τ) = MaxSAT.maxClauseScore φ₂ := by
      rw [← hσ₂]
      exact CNF.countP_eval_congr fun v hv => by
        have hnot : v ∉ φ₁.vars := fun h => hdisj v h hv
        simp [τ, hnot]
    have := hle τ
    rw [List.countP_append, h1, h2] at this
    exact this

private theorem maxClauseScore_flatten_of_pairwise_disjoint :
    ∀ (fs : List (CNF ℕ)),
      fs.Pairwise (fun φ₁ φ₂ => ∀ v ∈ φ₁.vars, v ∉ φ₂.vars) →
      MaxSAT.maxClauseScore fs.flatten = (fs.map MaxSAT.maxClauseScore).sum
  | [], _ => by
    obtain ⟨h0, -, -⟩ := MaxSAT.maxClauseScore_spec []
    simp only [List.flatten_nil, List.map_nil, List.sum_nil]
    simp only [List.length_nil] at h0
    omega
  | φ :: fs, hpw => by
    rw [List.pairwise_cons] at hpw
    rw [List.flatten_cons, List.map_cons, List.sum_cons,
      maxClauseScore_append_of_disjoint, maxClauseScore_flatten_of_pairwise_disjoint fs hpw.2]
    intro v hv hmem
    obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hmem
    obtain ⟨ψ, hψ, hcψ⟩ := List.mem_flatten.1 hc
    exact hpw.1 ψ hψ v hv (CNF.mem_vars.2 ⟨c, hcψ, b, hlb⟩)

/-- Parity-preserving gap booster: adds `(y, true)` to every clause of `ψ` and appends the unit
clause `[(y, false)]`. When `y ∉ ψ.vars`, its `maxClauseScore` is `ψ.length + 1` if `ψ` is
satisfiable and `ψ.length` otherwise. -/
private def gapBoost (ψ : CNF ℕ) (y : ℕ) : CNF ℕ :=
  ψ.map (fun C => (y, true) :: C) ++ [[(y, false)]]

open Classical in
private theorem maxClauseScore_gapBoost {ψ : CNF ℕ} {y : ℕ} (hy : y ∉ ψ.vars) :
    MaxSAT.maxClauseScore (gapBoost ψ y) =
      ψ.length + if ψ.Satisfiable then 1 else 0 := by
  obtain ⟨hbound, ⟨σopt, hσopt⟩, hle⟩ := MaxSAT.maxClauseScore_spec (gapBoost ψ y)
  have hlen : (gapBoost ψ y).length = ψ.length + 1 := by simp [gapBoost]
  by_cases hsat : ψ.Satisfiable
  · rw [ite_eq_left hsat]
    refine le_antisymm (hbound.trans_eq hlen) ?_
    obtain ⟨σ, hσ⟩ := hsat
    let τ : ℕ → Bool := fun v => if v = y then false else σ v
    have hcount : (gapBoost ψ y).countP (Clause.eval τ) = ψ.length + 1 := by
      rw [gapBoost, List.countP_append, List.countP_singleton]
      have hunit : Clause.eval τ [(y, false)] = true := by simp [τ]
      have hall : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval τ) = ψ.length := by
        rw [List.countP_map]
        refine List.countP_eq_length.2 fun C hC => ?_
        have hCtrue : Clause.eval σ C = true := (CNF.eval_eq_true_iff σ ψ).1 hσ C hC
        obtain ⟨l, hlC, hlσ⟩ := (Clause.eval_eq_true_iff σ C).1 hCtrue
        have hly : l.1 ≠ y := fun heq => hy (heq ▸ CNF.mem_vars.2 ⟨C, hC, l.2, hlC⟩)
        have hCτ : Clause.eval τ C = true :=
          (Clause.eval_eq_true_iff τ C).2 ⟨l, hlC, by simp [τ, hly, hlσ]⟩
        simp [hCτ]
      simp [hunit, hall]
    exact hcount ▸ hle τ
  · rw [ite_eq_right hsat, add_zero]
    refine le_antisymm ?_ ?_
    · rw [← hσopt, gapBoost, List.countP_append, List.countP_singleton]
      cases hyval : σopt y with
      | true =>
        have hunitF : Clause.eval σopt [(y, false)] = false := by simp [hyval]
        rw [hunitF, ite_eq_right (by decide : ¬ false = true), add_zero]
        exact (List.countP_le_length).trans_eq (List.length_map ..)
      | false =>
        have hnotall : ¬ ∀ C ∈ ψ, Clause.eval σopt C = true := fun hall =>
          hsat ⟨σopt, (CNF.eval_eq_true_iff σopt ψ).2 hall⟩
        push Not at hnotall
        obtain ⟨C₀, hC₀, hC₀f⟩ := hnotall
        have hC₀false : Clause.eval σopt ((y, true) :: C₀) = false := by
          simp [hyval, Bool.eq_false_iff.2 hC₀f]
        have hle_len : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval σopt) ≤ ψ.length :=
          List.countP_le_length.trans_eq (List.length_map ..)
        have hne_len : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval σopt) ≠ ψ.length := by
          intro heq
          have hall := List.countP_eq_length.1 (heq.trans (List.length_map ..).symm)
          have hT := hall ((y, true) :: C₀) (List.mem_map_of_mem hC₀)
          rw [hC₀false] at hT
          exact Bool.noConfusion hT
        have hlt : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval σopt) < ψ.length := by
          omega
        simp only [Clause.eval_cons, Literal.eval, hyval, beq_self_eq_true, Bool.true_or,
          ↓reduceIte]
        omega
    · let τ : ℕ → Bool := fun _ => true
      have hcount : ψ.length ≤ (gapBoost ψ y).countP (Clause.eval τ) := by
        rw [gapBoost, List.countP_append]
        have hall : (ψ.map (fun C => (y, true) :: C)).countP (Clause.eval τ) = ψ.length := by
          rw [List.countP_map]
          have : ∀ C ∈ ψ, (Clause.eval τ ∘ fun C => (y, true) :: C) C = true := fun C _ => by
            simp [τ]
          exact (List.countP_eq_length.2 this)
        omega
      exact hcount.trans (hle τ)

/-- Shift every variable `v` in `ψ` to `stride * (v + 1) + t`. -/
private def shiftCNF (stride t : ℕ) (ψ : CNF ℕ) : CNF ℕ :=
  ψ.relabel (fun v => stride * (v + 1) + t)

private theorem shiftCNF_satisfiable_iff {stride t : ℕ} (hs : 1 ≤ stride) (ψ : CNF ℕ) :
    (shiftCNF stride t ψ).Satisfiable ↔ ψ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [shiftCNF, CNF.eval_relabel] at hσ
    exact ⟨fun v => σ (stride * (v + 1) + t), hσ⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun u => σ ((u - t) / stride - 1), ?_⟩
    rw [shiftCNF, CNF.eval_relabel]
    have hcomp : (fun u => σ ((u - t) / stride - 1)) ∘ (fun v => stride * (v + 1) + t) = σ := by
      funext v
      simp only [Function.comp_apply, Nat.add_sub_cancel,
        Nat.mul_div_cancel_left _ (by omega : 0 < stride)]
    rwa [hcomp]

private theorem mem_vars_shiftCNF {stride t : ℕ} {ψ : CNF ℕ} {u : ℕ}
    (hu : u ∈ (shiftCNF stride t ψ).vars) : ∃ v, u = stride * (v + 1) + t := by
  obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hu
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨⟨v, b'⟩, -, hlit⟩ := List.mem_map.1 hlb
  exact ⟨v, (Prod.mk.inj hlit).1.symm⟩

private theorem mem_vars_boostBlock {stride t : ℕ} {ψ : CNF ℕ} {u : ℕ}
    (hu : u ∈ (gapBoost (shiftCNF stride t ψ) t).vars) :
    u = t ∨ ∃ v, u = stride * (v + 1) + t := by
  obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hu
  rcases List.mem_append.1 hc with hmap | hunit
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hmap
    rcases List.mem_cons.1 hlb with heq | hmem
    · exact Or.inl (Prod.mk.inj heq).1
    · exact Or.inr (mem_vars_shiftCNF (CNF.mem_vars.2 ⟨c₀, hc₀, b, hmem⟩))
  · simp only [List.mem_singleton] at hunit
    subst hunit
    simp only [List.mem_singleton, Prod.mk.injEq] at hlb
    exact Or.inl hlb.1

private theorem mod_eq_of_mem_vars_boostBlock {stride t : ℕ} (ht : t < stride)
    {ψ : CNF ℕ} {u : ℕ} (hu : u ∈ (gapBoost (shiftCNF stride t ψ) t).vars) :
    u % stride = t := by
  rcases mem_vars_boostBlock hu with rfl | ⟨v, rfl⟩
  · exact Nat.mod_eq_of_lt ht
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

open Classical in
/-- Unified Wagner `NP` predicate family indexed by `(a, t)` (`t = 2 * c` checks `c ≤ c*`;
`t = 2 * c + 1` checks `c + 1 ≤ c*` or `c` valid witnesses with `dec = false`). -/
private def wagnerLang {α : Type} (A : Set (List Bool)) (gen : α → List (List Bool))
    (dec : α × List Bool → Bool) : Set (α × ℕ) :=
  {x |
    if x.2.testBit 0 = false then
      x.2 >>> 1 ≤ (gen x.1).countP (fun q => decide (q ∈ A))
    else
      x.2 >>> 1 + 1 ≤ (gen x.1).countP (fun q => decide (q ∈ A)) ∨
        ∃ mask : List Bool,
          mask.length = (gen x.1).length ∧
          (∀ (i : ℕ) (hi : i < (gen x.1).length), mask.getD i false = true → (gen x.1)[i] ∈ A) ∧
          mask.countP id = x.2 >>> 1 ∧
          dec (x.1, mask) = false}

private theorem wagnerLang_mem_NP {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} (hA : A ∈ NP encBits)
    {gen : α → List (List Bool)} {dec : α × List Bool → Bool}
    (hgen : ComputableInPolyTime gen enc (encList encBits))
    (hdec : ComputableInPolyTime dec (encProd enc encBits) encBool) :
    wagnerLang A gen dec ∈ NP (encProd enc encNat) := by
  classical
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  let EIn := encProd enc encNat
  let check : (α × ℕ) × List (Option (List Bool)) → Bool := fun x =>
    let cnt := x.2.countP Option.isSome
    let c := x.1.2 >>> 1
    checkOptWitnesses pA VA (gen x.1.1) x.2 &&
      if !(x.1.2.testBit 0) then
        decide (c ≤ cnt)
      else
        decide (c + 1 ≤ cnt) || (decide (cnt = c) && !dec (x.1.1, x.2.map Option.isSome))
  have hcheck : ComputableInPolyTime check (encProd EIn (encList (encOption encBits))) encBool := by
    have _ := computableInPolyTime_optWitness_count_nat (enc := EIn)
    realize_ppt [check, EIn, checkOptWitnesses]
  obtain ⟨pg, hpg⟩ := hgen.polyBounded_length.exists_polynomial
  let D : Decoder (encList (encOption encBits)) := .list (.option .bits)
  let boundP : Polynomial ℕ := pg * (2 * (pA.comp pg + 1) + 1)
  refine mem_NP_of_check (p := boundP) D hcheck (fun ⟨a, t⟩ ws h => ?_) (fun ⟨a, t⟩ hx => ?_)
  · simp only [check, Bool.and_eq_true] at h
    obtain ⟨hlen, himp, hdom, hcnt_eq⟩ := mask_of_checkOptWitnesses hVerA h.1
    simp only [wagnerLang, Set.mem_ofPred_eq]
    cases hb : t.testBit 0 with
    | false =>
      simp only [hb, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at h ⊢
      exact h.2.trans hdom
    | true =>
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h ⊢
      rcases h.2 with hge | ⟨heq, hdecF⟩
      · exact Or.inl (hge.trans hdom)
      · exact Or.inr ⟨ws.map Option.isSome, hlen, himp, hcnt_eq.trans heq, hdecF⟩
  · obtain ⟨hqB, hbound_finish⟩ := optWitnesses_bound_of_poly (pA := pA) hpg a t
    simp only [wagnerLang, Set.mem_ofPred_eq] at hx
    cases hb : t.testBit 0 with
    | false =>
      simp only [hb, ↓reduceIte] at hx
      obtain ⟨ws, hchk, hws_map, hlen_ws⟩ := exists_optWitnesses_of_queries hVerA (gen a) hqB
      refine ⟨ws, ?_, hbound_finish ws hlen_ws⟩
      simp only [check, hchk, hb, Bool.not_false, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
      exact (countP_isSome_eq_of_map_eq hws_map).symm ▸ hx
    | true =>
      simp only [hb, Bool.true_eq_false, ↓reduceIte] at hx
      rcases hx with hge | ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩
      · obtain ⟨ws, hchk, hws_map, hlen_ws⟩ := exists_optWitnesses_of_queries hVerA (gen a) hqB
        refine ⟨ws, ?_, hbound_finish ws hlen_ws⟩
        simp only [check, hchk, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
          Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl ((countP_isSome_eq_of_map_eq hws_map).symm ▸ hge)
      · obtain ⟨ws, hchk, hws_map, hlen_ws⟩ :=
          exists_optWitnesses_of_mask hVerA (gen a) mask hmlen hmimp hqB
        refine ⟨ws, ?_, hbound_finish ws hlen_ws⟩
        have hcnt : ws.countP Option.isSome = mask.countP id := by
          rw [← hws_map, List.countP_map]; rfl
        simp only [check, hchk, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hws_map,
          hmdec, hcnt, hmcnt, decide_true, Bool.not_false, Bool.and_true, Bool.or_true]

private theorem sum_range_indicator (N k : ℕ) (hk : k < N) (p : ℕ → Bool)
    (hlt : ∀ t < k, p t = true) (hgt : ∀ t, k < t → t < N → p t = false) :
    ((List.range N).map (fun t => if p t = true then 1 else 0)).sum =
      k + if p k = true then 1 else 0 := by
  have hgen : ∀ n ≤ N,
      ((List.range n).map (fun t => if p t = true then 1 else 0)).sum =
        if n ≤ k then n else k + if p k = true then 1 else 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        ih (by omega)]
      by_cases h1 : n < k
      · simp only [show n ≤ k by omega, show n + 1 ≤ k by omega, hlt n h1, ↓reduceIte]
      · by_cases h2 : n = k
        · subst h2
          simp only [le_rfl, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
        · simp only [show ¬ n ≤ k by omega, show ¬ n + 1 ≤ k by omega,
            hgt n (by omega) (by omega), Bool.false_eq_true, ↓reduceIte, add_zero]
  have := hgen N le_rfl
  rwa [ite_eq_right (by omega : ¬ N ≤ k)] at this

/-- Shifting and adding a guard literal to a clause is polynomial-time in `((stride, t), C)`. -/
private theorem computableInPolyTime_boostClause :
    ComputableInPolyTime
      (fun y : (ℕ × ℕ) × Clause ℕ =>
        (y.1.2, true) :: y.2.map (fun l => (y.1.1 * (l.1 + 1) + y.1.2, l.2)))
      (encProd (encProd encNat encNat) (encList (encProd encNat encBool)))
      (encList (encProd encNat encBool)) := by
  realize_ppt

/-- Polynomial-time computability of the Wagner parity-boosted disjoint-block CNF compiler. -/
private theorem computableInPolyTime_wagnerBlock {α : Type} {enc : α ↪ List Bool}
    {stride : α → ℕ} {redW : α × ℕ → CNF ℕ}
    (hstride : ComputableInPolyTime stride enc encNat)
    (hredW_u : ComputableInPolyTime redW (encProd enc encUnary) encCNF) :
    ComputableInPolyTime
      (fun x : α × ℕ => gapBoost (shiftCNF (stride x.1) x.2 (redW x)) x.2)
      (encProd enc encUnary) encCNF := by
  have _ := computableInPolyTime_boostClause
  refine (by realize_ppt : ComputableInPolyTime
    (fun x : α × ℕ =>
      ((redW x).map fun C => (x.2, true) :: C.map fun l => (stride x.1 * (l.1 + 1) + x.2, l.2)) ++
        [[(x.2, false)]])
    (encProd enc encUnary) (encList (encList (encProd encNat encBool)))).of_enc_eq fun x => by
    congr 1
    simp [gapBoost, shiftCNF, CNF.relabel, Clause.relabel, List.map_map, Function.comp_def]

private theorem mod_two_of_testBit_zero {n : ℕ} {b : Bool} (hb : n.testBit 0 = b) :
    n % 2 = if b then 1 else 0 := by
  have h : decide (n % 2 = 1) = b := (Nat.testBit_zero n).symm.trans hb
  cases b
  · simp only [decide_eq_false_iff_not] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [decide_eq_true_eq] at h
    simp only [↓reduceIte]
    omega

open Classical in
/-- Exact count of `t < 2 * (gen a).length + 2` satisfying `wagnerLang A gen dec`: it equals
`2 * c* + 1` when `a ∈ L` and `2 * c* + 2` when `a ∉ L`. -/
private theorem wagnerLang_count_range {α : Type} {A : Set (List Bool)} {gen : α → List (List Bool)}
    {dec : α × List Bool → Bool} {L : Set α}
    (hLspec : ∀ a, a ∈ L ↔ dec (a, (gen a).map (fun q => decide (q ∈ A))) = true) (a : α) :
    ((List.range (2 * (gen a).length + 2)).map (fun t =>
      if decide ((a, t) ∈ wagnerLang A gen dec) = true then 1 else 0)).sum =
      2 * (gen a).countP (fun q => decide (q ∈ A)) + 1 + if a ∈ L then 0 else 1 := by
  set cstar := (gen a).countP (fun q => decide (q ∈ A))
  have hcstar_le : cstar ≤ (gen a).length := List.countP_le_length
  have hwag_lt : ∀ t < 2 * cstar + 1, decide ((a, t) ∈ wagnerLang A gen dec) = true := by
    intro t ht
    rw [decide_eq_true_eq]
    simp only [wagnerLang, Set.mem_ofPred_eq, Nat.shiftRight_eq_div_pow, pow_one]
    cases hb : t.testBit 0 with
    | false => simp only [↓reduceIte]; omega
    | true =>
      have hodd := mod_two_of_testBit_zero hb
      simp only [Bool.true_eq_false, ↓reduceIte] at hodd ⊢
      exact Or.inl (by omega)
  have hwag_gt : ∀ t, 2 * cstar + 1 < t → t < 2 * (gen a).length + 2 →
      decide ((a, t) ∈ wagnerLang A gen dec) = false := by
    intro t ht _
    rw [decide_eq_false_iff_not]
    simp only [wagnerLang, Set.mem_ofPred_eq, Nat.shiftRight_eq_div_pow, pow_one]
    cases hb : t.testBit 0 with
    | false =>
      have heven := mod_two_of_testBit_zero hb
      simp only [Bool.false_eq_true, ↓reduceIte] at heven ⊢
      omega
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      rintro (hge | ⟨mask, hmlen, hmimp, hmcnt, -⟩)
      · omega
      · have hdom := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) (gen a) mask hmlen
          (fun i hi hb' => decide_eq_true (hmimp i hi hb'))).1
        omega
  have hwag_at : decide ((a, 2 * cstar + 1) ∈ wagnerLang A gen dec) = true ↔ a ∉ L := by
    rw [decide_eq_true_eq, hLspec a]
    have htb : (2 * cstar + 1).testBit 0 = true := by rw [Nat.testBit_zero]; simp
    have hsh : (2 * cstar + 1) >>> 1 = cstar := by rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
    simp only [wagnerLang, Set.mem_ofPred_eq, htb, Bool.true_eq_false, ↓reduceIte, hsh]
    constructor
    · rintro (hge | ⟨mask, hmlen, hmimp, hmcnt, hmdec⟩)
      · omega
      · have hmask_eq := (countP_le_and_eq_map_of_imp (fun q => decide (q ∈ A)) (gen a) mask hmlen
          (fun i hi hb' => decide_eq_true (hmimp i hi hb'))).2 hmcnt
        rw [hmask_eq] at hmdec; simp [hmdec]
    · intro hnot
      refine Or.inr ⟨(gen a).map (fun q => decide (q ∈ A)), by simp, ?_, ?_,
        Bool.eq_false_iff.2 hnot⟩
      · intro i hi h
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
          Option.map_some, Option.getD_some, decide_eq_true_eq] at h
        exact h
      · simp [List.countP_map, cstar]
  rw [sum_range_indicator (2 * (gen a).length + 2) (2 * cstar + 1) (by omega) _ hwag_lt hwag_gt]
  by_cases ha : a ∈ L
  · have hfalse : ¬ decide ((a, 2 * cstar + 1) ∈ wagnerLang A gen dec) = true :=
      fun h => hwag_at.1 h ha
    simp only [ha, hfalse, Bool.false_eq_true, ↓reduceIte]
  · have htrue : decide ((a, 2 * cstar + 1) ∈ wagnerLang A gen dec) = true := hwag_at.2 ha
    simp only [ha, htrue, ↓reduceIte]

open Classical in
/-- Exact `MaxSAT.maxClauseScore` of the variable-disjoint parity-padded Wagner CNF compilation. -/
private theorem maxClauseScore_wagnerBlocks {N : ℕ} (red : ℕ → CNF ℕ) (P : ℕ → Prop)
    (hred : ∀ t, (red t).Satisfiable ↔ P t) :
    let str := N + 1
    let tot := ((List.range N).flatMap red).length
    let pad : CNF ℕ := if tot.testBit 0 then [[(N, true)]] else []
    MaxSAT.maxClauseScore
        ((List.range N).flatMap (fun t => gapBoost (shiftCNF str t (red t)) t) ++ pad) =
      (tot + if tot.testBit 0 then 1 else 0) +
        ((List.range N).map (fun t => if decide (P t) = true then 1 else 0)).sum := by
  intro str tot pad
  let blocks : List (CNF ℕ) := (List.range N).map (fun t => gapBoost (shiftCNF str t (red t)) t)
  rw [List.flatMap_def]
  have hstr_pos : 1 ≤ str := by omega
  have hpw : blocks.Pairwise (fun φ₁ φ₂ => ∀ v ∈ φ₁.vars, v ∉ φ₂.vars) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := (· < ·)) (fun {t₁ t₂} ht₁ ht₂ hlt v hv₁ hv₂ => ?_)
      List.pairwise_lt_range
    have hm₁ := mod_eq_of_mem_vars_boostBlock (by have := List.mem_range.1 ht₁; omega) hv₁
    have hm₂ := mod_eq_of_mem_vars_boostBlock (by have := List.mem_range.1 ht₂; omega) hv₂
    omega
  have hdisj_pad : ∀ v ∈ CNF.vars (blocks.flatten : CNF ℕ), v ∉ CNF.vars pad := by
    intro v hv hvp
    obtain ⟨c, hc, b, hlb⟩ := CNF.mem_vars.1 hv
    obtain ⟨φ, hφ, hcφ⟩ := List.mem_flatten.1 hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hφ
    have ht_lt : t < N := List.mem_range.1 ht
    have hm := mod_eq_of_mem_vars_boostBlock (by omega : t < str) (CNF.mem_vars.2 ⟨c, hcφ, b, hlb⟩)
    have hvN : v = N := by
      dsimp only [pad] at hvp
      split_ifs at hvp
      · simpa [CNF.vars] using hvp
      · simp [CNF.vars] at hvp
    rw [hvN, Nat.mod_eq_of_lt (by omega : N < str)] at hm
    omega
  have hscore_block (t : ℕ) (ht : t < N) :
      MaxSAT.maxClauseScore (gapBoost (shiftCNF str t (red t)) t) =
        (red t).length + if decide (P t) = true then 1 else 0 := by
    have hnot : t ∉ (shiftCNF str t (red t)).vars := fun hm => by
      obtain ⟨v, hv⟩ := mem_vars_shiftCNF hm
      have : str ≤ str * (v + 1) := Nat.le_mul_of_pos_right str (Nat.succ_pos v)
      omega
    rw [maxClauseScore_gapBoost hnot, show (shiftCNF str t (red t)).length = (red t).length by
      simp [shiftCNF, CNF.relabel], shiftCNF_satisfiable_iff hstr_pos]
    simp only [decide_eq_true_eq, hred t]
  have hscore_pad : MaxSAT.maxClauseScore pad = if tot.testBit 0 then 1 else 0 := by
    dsimp only [pad]
    split_ifs
    · obtain ⟨h1, -, hle⟩ := MaxSAT.maxClauseScore_spec [[(N, true)]]
      have hge : 1 ≤ MaxSAT.maxClauseScore [[(N, true)]] := by
        simpa using hle (fun _ => true)
      simp only [List.length_singleton] at h1; omega
    · obtain ⟨h0, -, -⟩ := MaxSAT.maxClauseScore_spec []
      simp only [List.length_nil] at h0; omega
  have hsplit : ∀ (l : List ℕ) (f₁ f₂ : ℕ → ℕ),
      (l.map fun t => f₁ t + f₂ t).sum = (l.map f₁).sum + (l.map f₂).sum := by
    intro l f₁ f₂; induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  have hblocks_sum :
      (blocks.map MaxSAT.maxClauseScore).sum =
        tot + ((List.range N).map (fun t => if decide (P t) = true then 1 else 0)).sum := by
    have hmap : blocks.map MaxSAT.maxClauseScore =
        (List.range N).map (fun t => (red t).length + if decide (P t) = true then 1 else 0) := by
      simp only [blocks, List.map_map, Function.comp_def]
      exact List.map_congr_left fun t ht => hscore_block t (List.mem_range.1 ht)
    rw [hmap, hsplit]
    congr 1
    simp only [tot, List.length_flatMap]
  rw [maxClauseScore_append_of_disjoint hdisj_pad,
    maxClauseScore_flatten_of_pairwise_disjoint blocks hpw, hblocks_sum, hscore_pad]
  omega

/-- **Wagner completeness (`OddMaxSAT` is complete for `PNPLog = PNPParallel`):**
every problem in `PNPLog` reduces in polynomial time to clause-count parity `OddMaxSAT`
[Wagner1987] [Wagner1990] [HemaspaandraOgihara2002, Section 1.2]. -/
theorem OddMaxSAT_PNPLogComplete : PolyTimeComplete @PNPLog encCNF OddMaxSAT := by
  classical
  refine ⟨OddMaxSAT_mem_PNPLog, fun α enc L hL => ?_⟩
  dsimp only at hL ⊢
  rw [PNPLog_eq_PNPParallel] at hL
  obtain ⟨A, hA, gen, dec, hgen, hdec, hLspec⟩ := mem_PNPParallel.mp hL
  obtain ⟨redW, hredW, hredW_iff⟩ :=
    CookLevin.SAT_npHard _ (wagnerLang A gen dec) (wagnerLang_mem_NP hA hgen hdec)
  let numBlocks : α → ℕ := fun a => 2 * (gen a).length + 2
  let stride : α → ℕ := fun a => 2 * (gen a).length + 3
  let blockCNF : α × ℕ → CNF ℕ := fun x =>
    gapBoost (shiftCNF (stride x.1) x.2 (redW x)) x.2
  let totalClauses : α → ℕ := fun a =>
    ((List.range (numBlocks a)).flatMap (fun t => redW (a, t))).length
  let F : α → CNF ℕ := fun a =>
    ((List.range (numBlocks a)).flatMap (fun t => blockCNF (a, t))) ++
      if (totalClauses a).testBit 0 then [[(numBlocks a, true)]] else []
  have hnumBlocks : ComputableInPolyTime numBlocks enc encUnary := by
    realize_ppt [numBlocks]
  have hstride : ComputableInPolyTime stride enc encNat := by realize_ppt [stride]
  have hredW_u : ComputableInPolyTime (fun x : α × ℕ => redW x)
      (encProd enc encUnary) encCNF := by realize_ppt
  have hblockCNF : ComputableInPolyTime blockCNF (encProd enc encUnary) encCNF :=
    computableInPolyTime_wagnerBlock hstride hredW_u
  have hF : ComputableInPolyTime F enc encCNF := by
    realize_ppt [F, totalClauses]
  refine ⟨F, hF, fun a => ?_⟩
  have hscore_F : MaxSAT.maxClauseScore (F a) =
      (totalClauses a + if (totalClauses a).testBit 0 then 1 else 0) +
        ((List.range (numBlocks a)).map (fun t =>
          if decide ((a, t) ∈ wagnerLang A gen dec) = true then 1 else 0)).sum :=
    maxClauseScore_wagnerBlocks (N := numBlocks a) (fun t => redW (a, t))
      (fun t => (a, t) ∈ wagnerLang A gen dec) (fun t => (hredW_iff (a, t)).symm)
  have hm := mod_two_of_testBit_zero (b := (totalClauses a).testBit 0) rfl
  rw [mem_OddMaxSAT, hscore_F, wagnerLang_count_range hLspec a, Nat.odd_iff]
  cases hb : (totalClauses a).testBit 0
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    by_cases ha : a ∈ L
    · simp only [ha, true_iff, ↓reduceIte]; omega
    · simp only [ha, false_iff, ↓reduceIte]; omega
  · simp only [hb, ↓reduceIte] at hm ⊢
    by_cases ha : a ∈ L
    · simp only [ha, true_iff, ↓reduceIte]; omega
    · simp only [ha, false_iff, ↓reduceIte]; omega

end WagnerHardness

/-! ### Part 4: Counting-class containments (`PNPLog ⊆ PP` and `PNPLog ⊆ BPPpath`) -/

/-- **`P^{NP[O(log n)]} ⊆ PP`**: every problem in `PNPLog = PNPParallel` truth-table reduces in
polynomial time to an `NP` (hence `PP`) oracle, and `PP` is closed under polynomial-time
truth-table reductions (`Cslib.Complexity.PolyTimeTruthTableReducible.mem_PP`)
[FortnowReingold1996]. -/
theorem PNPLog_subset_PP {α : Type} (enc : α ↪ List Bool) :
    PNPLog enc ⊆ PP enc := by
  classical
  intro L hL
  rw [PNPLog_eq_PNPParallel] at hL
  obtain ⟨A, hA, gen, dec, hgen, hdec, hLspec⟩ := mem_PNPParallel.mp hL
  have hr : ComputableInPolyTime (fun a => (gen a).length) enc encUnary := by
    realize_ppt
  have hq : ComputableInPolyTime (fun x : α × ℕ => (gen x.1).getD x.2 [])
      (encProd enc encUnary) encBits := by
    realize_ppt
  refine PolyTimeTruthTableReducible.mem_PP
    ⟨fun a => (gen a).length, fun x => (gen x.1).getD x.2 [], dec, ⟨hr, hq, hdec⟩, fun a => ?_⟩
    (NP_subset_PP hA)
  rw [hLspec a]
  have hans : truthTableAnswers ((fun x : α × ℕ => (gen x.1).getD x.2 []) ⁻¹' A)
      (fun a => (gen a).length) a = (gen a).map (fun q => decide (q ∈ A)) := by
    refine List.ext_getElem (by simp [truthTableAnswers]) fun i hi₁ hi₂ => ?_
    simp only [truthTableAnswers, List.getElem_ofFn, Set.mem_preimage, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi₂)]
  rw [hans]

/-- **`OddMaxSAT ∈ BPPpath`** [HanHemaspaandraThierauf1997]: weighting the `#P` witness counts
of `MaxSATThreshold` at score `k` by `2 ^ ((W₀ + 2) * k)` makes the unique highest satisfiable
threshold `MaxSAT.maxClauseScore φ` dominate all lower scores by more than a factor of three,
separating odd and even optimal clause counts. -/
theorem OddMaxSAT_mem_BPPpath : OddMaxSAT ∈ BPPpath encCNF := by
  obtain ⟨w, hw, hw_iff⟩ := mem_NP_iff_exists_SharpP.mp MaxSAT.mem_NP_threshold
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hw
  let W₀ : CNF ℕ → ℕ := fun φ => p.eval (2 * (encCNF φ).length + 1 + φ.length)
  let S (c : ℕ → Bool) (φ : CNF ℕ) : ℕ :=
    ∑ k ∈ Finset.range (φ.length + 1), if c k then 2 ^ ((W₀ φ + 2) * k) * w ⟨φ, k⟩ else 0
  have hterm : (fun x : CNF ℕ × ℕ => 2 ^ ((W₀ x.1 + 2) * x.2) * w ⟨x.1, x.2⟩) ∈
      SharpP (encProd encCNF encUnary) :=
    SharpP.mul_mem (SharpP.pow_mem_polyTime (SharpP.natCast_mem 2) (by realize_ppt [W₀]))
      (SharpP.comp_mem hw (by realize_ppt))
  have hS_mem (c : ℕ → Bool) (hc : ComputableInPolyTime (fun x : CNF ℕ × ℕ => c x.2)
      (encProd encCNF encUnary) encBool) : S c ∈ SharpP encCNF :=
    SharpP.sum_range_mem (SharpP.ite_mem hc hterm SharpP.zero_mem) (by realize_ppt)
  refine ⟨S (·.testBit 0), hS_mem _ (by realize_ppt), S (!·.testBit 0), hS_mem _ (by realize_ppt),
    fun φ => ?_⟩
  obtain ⟨hkstar_le, ⟨σ₀, hσ₀⟩, hupper⟩ := MaxSAT.maxClauseScore_spec φ
  set kstar := MaxSAT.maxClauseScore φ
  set B := 2 ^ (W₀ φ + 2)
  have hB_eq : B = 4 * 2 ^ W₀ φ := (pow_add 2 (W₀ φ) 2).trans (mul_comm _ 4)
  have h2pow_pos : 0 < 2 ^ W₀ φ := Nat.two_pow_pos _
  have hw_le (k : ℕ) (hk : k ≤ φ.length) : w ⟨φ, k⟩ ≤ 2 ^ W₀ φ := by
    refine (hp ⟨φ, k⟩).trans (Nat.pow_le_pow_right (by omega) (Polynomial.eval_mono p ?_))
    have hnat : (encNat k).length ≤ k := congrArg List.length (encNat_apply k) ▸
      Nat.size_eq_bits_len k ▸ Nat.size_le.2 Nat.lt_two_pow_self
    enc_len [encMaxSATQuery_apply, encMaxSATQueryFields]
  have hw_pos : 1 ≤ w ⟨φ, kstar⟩ := (hw_iff _).1 (mem_MaxSATThreshold_iff.2 ⟨σ₀, hσ₀.symm.le⟩)
  have hw_zero (k : ℕ) (hk : kstar < k) : w ⟨φ, k⟩ = 0 :=
    Nat.eq_zero_of_not_pos fun h => let ⟨σ, hσ⟩ := mem_MaxSATThreshold_iff.1 ((hw_iff _).2 h)
      Nat.not_lt.2 (hupper σ) (lt_of_lt_of_le hk hσ)
  have hS_pow (c : ℕ → Bool) :
      S c φ = ∑ k ∈ Finset.range (φ.length + 1), if c k then B ^ k * w ⟨φ, k⟩ else 0 :=
    Finset.sum_congr rfl fun _ _ => by simp only [B, pow_mul]
  have hupper_sum (c : ℕ → Bool) (hc : c kstar = false) : 3 * S c φ ≤ B ^ kstar := by
    have hsub : S c φ ≤ (∑ k ∈ Finset.range kstar, B ^ k) * 2 ^ W₀ φ := by
      rw [hS_pow, ← Finset.sum_subset (Finset.range_mono (Nat.le_succ_of_le hkstar_le))
        (fun k _ hnk => (eq_or_lt_of_le (Nat.le_of_not_lt (Finset.mem_range.not.1 hnk))).elim
          (fun h => by simp only [← h, hc, Bool.false_eq_true, ↓reduceIte])
          (fun h => by simp only [hw_zero k h, mul_zero, ite_self])), Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      split_ifs
      · exact Nat.mul_le_mul_left _ (hw_le k ((Finset.mem_range.1 hk).le.trans hkstar_le))
      · exact Nat.zero_le _
    have hgeom : (∑ k ∈ Finset.range kstar, B ^ k) * (B - 1) + 1 = B ^ kstar := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ B)] using geom_sum_mul_add (B - 1) kstar
    refine Nat.le_of_mul_le_mul_right ?_ h2pow_pos
    linarith [Nat.mul_le_mul (by omega : 3 * 2 ^ W₀ φ ≤ B - 1) hsub,
      Nat.mul_le_mul_right (2 ^ W₀ φ) (Nat.le_of_succ_le hgeom.le)]
  have hlower (c : ℕ → Bool) (hc : c kstar = true) : B ^ kstar ≤ S c φ := by
    have hle : _ ≤ S c φ := hS_pow c ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hkstar_le))
    exact (Nat.le_mul_of_pos_right _ hw_pos).trans (by simpa only [hc, ↓reduceIte] using hle)
  have hodd : Odd kstar ↔ kstar.testBit 0 = true :=
    Nat.odd_iff.trans (by rw [Nat.testBit_zero, decide_eq_true_eq])
  have hpos : 0 < B ^ kstar := Nat.pow_pos (Nat.two_pow_pos _)
  cases htb : kstar.testBit 0
  · exact ⟨lt_of_lt_of_le hpos ((hlower _ (congrArg (!·) htb)).trans (Nat.le_add_left _ _)),
      fun h => (Bool.false_ne_true (htb.symm.trans (hodd.1 h))).elim,
      fun _ => (hupper_sum _ htb).trans (hlower _ (congrArg (!·) htb))⟩
  · exact ⟨lt_of_lt_of_le hpos ((hlower _ htb).trans (Nat.le_add_right _ _)),
      fun _ => (hupper_sum _ (congrArg (!·) htb)).trans (hlower _ htb),
      fun h => (h (hodd.2 htb)).elim⟩

/-- **`P^{NP[O(log n)]} ⊆ BPPpath`** [HanHemaspaandraThierauf1997]: `OddMaxSAT` lies in
`BPPpath` (`Cslib.Complexity.OddMaxSAT_mem_BPPpath`), and `BPPpath` is closed under
polynomial-time many-one reductions (`Cslib.Complexity.PolyTimeReducible.mem_BPPpath`,
`Cslib.Complexity.OddMaxSAT_PNPLogComplete`). -/
theorem PNPLog_subset_BPPpath {α : Type} (enc : α ↪ List Bool) :
    PNPLog enc ⊆ BPPpath enc := fun _ hL =>
  (OddMaxSAT_PNPLogComplete.2 enc _ hL).mem_BPPpath OddMaxSAT_mem_BPPpath

end Cslib.Complexity

