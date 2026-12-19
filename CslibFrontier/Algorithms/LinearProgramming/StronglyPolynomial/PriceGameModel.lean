/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.RAM
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extremal-Price Game Model, Real-to-Integer Cost Rounding, and Restart Recovery

This module formalizes the single-coordinate extremal-price query game (component of Theorem 2,
Extremal prices, p. 6; Section 2.3 of [OpenAI2026StronglyPolynomialLP], using a single uniformly
signed active set with a designated anchor and individual Boolean queries rather than the source's
label-vector to price-vector interface), real-to-integer cost rounding with additive tolerance,
rational bit-length bounds on scaled price queries, and the restartable learner–service simulator.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Query`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Hidden`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Tree`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Tree.Reaches`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Tree.Correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Tree.height`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Tree.run`:
  adaptive single-coordinate extremal-price decision trees and adversarial oracle semantics.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Instance`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.scaleQuery`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.scaleTree`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.unitInstance`:
  real-cost instances and tolerance rounding onto bounded integer `Hidden` instances.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.Move`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.Reply`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.ServicePath`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.LearnerRun`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.Bounded`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.runEpoch`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.run`:
  fuel-bounded restartable execution of an adaptive learner against a stateful oracle service.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Tree.run_eq_of_correct`:
  a correct decision tree recovers `h.positive` against any history-dependent valid oracle.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.forced_tolerated`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.forced_geometric`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.scaled_run_correct`:
  rounding real costs transfers exact integer-game soundness to near-minimizer geometric oracles.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.run_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Restart.restart_recovery`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.recover_sign_with_clock`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.recover_sign`:
  soundness and `(restarts + 1) * (maxQueries + 1)` query bound when each restart-free epoch
  admits its own consistent real-cost extension.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Theorem 2 (Extremal prices, p. 6) and Section 2.3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{Model,StatesRounding,StatesRestart}`,
  `OAI.Optimization.LinearProgramming.Recovery.Restart`, and
  `OAI.Optimization.LinearProgramming.Compression.PowerBits`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open scoped BigOperators

section RatBitArithmetic

private theorem log2_le_of_le_mul {z x y : ℕ} (h : z ≤ x * y) :
    z.log2 ≤ x.log2 + y.log2 + 1 := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt hz.ne').2
  calc
    z ≤ x * y := h
    _ < 2 ^ (x.log2 + 1) * 2 ^ (y.log2 + 1) :=
      (Nat.mul_le_mul_right y (Nat.lt_log2_self (n := x)).le).trans_lt
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := y)) (by positivity))
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The bit-length of a rational product is at most the sum of its factors' bit-lengths. -/
theorem ratBits_mul_le_add (q r : ℚ) : RAM.ratBits (q * r) ≤ RAM.ratBits q + RAM.ratBits r := by
  have hn : (q * r).num.natAbs ≤ q.num.natAbs * r.num.natAbs := by
    rw [Rat.mul_num, ← Int.natAbs_mul]
    exact Int.natAbs_ediv_le_natAbs _ _
  have hd : (q * r).den ≤ q.den * r.den :=
    Nat.le_of_dvd (Nat.mul_pos q.pos r.pos) (Rat.mul_den_dvd q r)
  have hn' := log2_le_of_le_mul hn
  have hd' := log2_le_of_le_mul hd
  unfold RAM.ratBits
  omega

/-- Taking a rational reciprocal preserves `RAM.ratBits`. -/
@[simp, scoped grind =]
theorem ratBits_inv_eq (q : ℚ) : RAM.ratBits q⁻¹ = RAM.ratBits q := by
  by_cases h : q.num = 0
  · rw [Rat.zero_of_num_zero h, inv_zero]
  · simp [RAM.ratBits, Rat.den_inv, h, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero h,
      Nat.add_comm, Nat.add_left_comm]

@[simp, scoped grind =]
theorem ratBits_one : RAM.ratBits 1 = 3 := rfl

end RatBitArithmetic

namespace Restart

variable {P Q S O W : Type*}

/-- One step of a generic adaptive sign-recovery procedure. -/
inductive Move (P Q O : Type*) where
  /-- Computation terminated with value `value`. -/
  | done (value : O)
  /-- Internal step transitioning to state `next` without querying the oracle. -/
  | work (next : P)
  /-- Query `q`, branching to `negative` on `false` and `positive` on `true`. -/
  | query (q : Q) (negative positive : P)

/-- Response of a stateful restartable oracle service to one query. -/
inductive Reply (S : Type*) where
  /-- Normal Boolean reply advancing the service state to `state`. -/
  | answer (value : Bool) (state : S)
  /-- Epoch restart advancing the persistent service state to `state`. -/
  | restart (state : S)

/-- Logged service interaction: `(q, some b)` for an answer, `(q, none)` for a restart. -/
abbrev Event (Q : Type*) := Q × Option Bool

/-- Reachable transition trace of a persistent restartable service. -/
inductive ServicePath (serve : S → Q → Reply S) : S → List (Event Q) → S → Prop where
  /-- Empty trace staying at `s`. -/
  | nil (s) : ServicePath serve s [] s
  /-- Answered query transition. -/
  | answer {s s' t q b log} : serve s q = .answer b s' → ServicePath serve s' log t →
      ServicePath serve s ((q, some b) :: log) t
  /-- Restart transition. -/
  | restart {s s' t q log} : serve s q = .restart s' → ServicePath serve s' log t →
      ServicePath serve s ((q, none) :: log) t

/-- Concatenate two composable `ServicePath` traces. -/
theorem ServicePath.append {serve : S → Q → Reply S} {s t u : S} {log more : List (Event Q)}
    (a : ServicePath serve s log t) (b : ServicePath serve t more u) :
    ServicePath serve s (log ++ more) u := by
  induction a with
  | nil => exact b
  | answer h _ ih => exact .answer h (ih b)
  | restart h _ ih => exact .restart h (ih b)

/-- Completed restart-free execution of the learner on a sequence of answered queries. -/
inductive LearnerRun (step : P → Move P Q O) : P → List (Event Q) → O → Prop where
  /-- Immediate halt. -/
  | done {p x} : step p = .done x → LearnerRun step p [] x
  /-- Internal work step. -/
  | work {p p' log x} : step p = .work p' → LearnerRun step p' log x → LearnerRun step p log x
  /-- Query step receiving reply `b`. -/
  | query {p q no yes log x} (b : Bool) : step p = .query q no yes →
      LearnerRun step (if b then yes else no) log x → LearnerRun step p ((q, some b) :: log) x

/-- Every possible reply stream halts within strictly fewer than `h` steps. -/
@[expose] def Bounded (step : P → Move P Q O) : ℕ → P → Prop
  | 0, _ => False
  | h + 1, p => match step p with
    | .done _ => True
    | .work p' => Bounded step h p'
    | .query _ no yes => Bounded step h no ∧ Bounded step h yes

/-- Outcome of a single learner epoch. -/
inductive End (O : Type*) where
  /-- Learner finished with output `x`. -/
  | done (x : O)
  /-- Service triggered a restart. -/
  | restart
  /-- Step fuel ran out before termination or restart. -/
  | expired

/-- Record returned by running one epoch of a learner against a restartable service. -/
structure Epoch (S Q O : Type*) where
  /-- Epoch termination status. -/
  outcome : End O
  /-- Final persistent service state. -/
  state : S
  /-- Chronological log of service events in this epoch. -/
  log : List (Event Q)
  /-- Number of learner transitions taken in this epoch. -/
  learnerSteps : ℕ

/-- Run one epoch up to fuel `h`, stopping at halt, the first service restart, or expiry. -/
@[expose] def runEpoch (step : P → Move P Q O) (serve : S → Q → Reply S) :
    ℕ → P → S → Epoch S Q O
  | 0, _, s => ⟨.expired, s, [], 0⟩
  | h + 1, p, s => match step p with
    | .done x => ⟨.done x, s, [], 1⟩
    | .work p' =>
      let r := runEpoch step serve h p' s
      { r with learnerSteps := r.learnerSteps + 1 }
    | .query q no yes => match serve s q with
      | .restart s' => ⟨.restart, s', [(q, none)], 1⟩
      | .answer b s' =>
        let r := runEpoch step serve h (if b then yes else no) s'
        { r with log := (q, some b) :: r.log, learnerSteps := r.learnerSteps + 1 }

/-- Number of restart events (`none`) in a service log. -/
@[expose] def restartCount (log : List (Event Q)) : ℕ :=
  (log.filter (fun e => e.2.isNone)).length

@[simp, scoped grind =]
theorem restartCount_nil : restartCount ([] : List (Event Q)) = 0 := rfl

@[simp, scoped grind =]
theorem restartCount_answer (q : Q) (b : Bool) (log : List (Event Q)) :
    restartCount ((q, some b) :: log) = restartCount log := by
  simp [restartCount]

@[simp, scoped grind =]
theorem restartCount_restart (q : Q) (log : List (Event Q)) :
    restartCount ((q, none) :: log) = restartCount log + 1 := by
  simp [restartCount]

@[simp, scoped grind =]
theorem restartCount_append (a b : List (Event Q)) :
    restartCount (a ++ b) = restartCount a + restartCount b := by
  simp [restartCount]

/-- Specification of a single fuel-bounded epoch: valid service path, log length `≤ h`,
never expires, and classifies `.done` vs `.restart` cleanly. -/
theorem runEpoch_spec (step : P → Move P Q O) (serve : S → Q → Reply S) (h : ℕ) (p : P) (s : S)
    (hb : Bounded step h p) :
    let r := runEpoch step serve h p s
    ServicePath serve s r.log r.state ∧ r.log.length ≤ h ∧
      match r.outcome with
      | .done x => LearnerRun step p r.log x ∧ restartCount r.log = 0
      | .restart => restartCount r.log = 1
      | .expired => False := by
  induction h generalizing p s with
  | zero => exact False.elim hb
  | succ h ih =>
    cases hx : step p with
    | done x => simp [runEpoch, hx, ServicePath.nil, LearnerRun.done hx]
    | work p' =>
      obtain ⟨path, len, finish⟩ := ih p' s (by simpa [Bounded, hx] using hb)
      simp only [runEpoch, hx]
      refine ⟨path, len.trans (Nat.le_succ _), ?_⟩
      cases hz : (runEpoch step serve h p' s).outcome <;> simp only [hz] at finish ⊢
      · exact ⟨.work hx finish.1, finish.2⟩
      · exact finish
    | query q no yes =>
      cases hr : serve s q with
      | restart s' =>
        simp only [runEpoch, hx, hr, List.length_cons, List.length_nil, restartCount_restart,
          restartCount_nil, zero_add, and_true]
        exact ⟨.restart hr (.nil _), by omega⟩
      | answer b s' =>
        have hby : Bounded step h no ∧ Bounded step h yes := by simpa [Bounded, hx] using hb
        have hbc : Bounded step h (if b then yes else no) := by cases b <;> simp_all
        obtain ⟨path, len, finish⟩ := ih _ s' hbc
        simp only [runEpoch, hx, hr, List.length_cons, restartCount_answer]
        refine ⟨.answer hr path, Nat.succ_le_succ len, ?_⟩
        cases hz : (runEpoch step serve h (if b then yes else no) s').outcome <;>
          simp only [hz] at finish ⊢
        · exact ⟨.query b hx finish.1, finish.2⟩
        · exact finish

/-- Aggregate result of running up to `attempts` epochs with persistent service state. -/
structure RunResult (S Q O : Type*) where
  /-- Returned value (`some x` on success, `none` if attempts or fuel exhausted). -/
  value : Option O
  /-- Final persistent service state. -/
  state : S
  /-- Concatenated log of all service events across epochs. -/
  log : List (Event Q)
  /-- Total learner steps across epochs. -/
  learnerSteps : ℕ

/-- Run up to `attempts` epochs, resetting only the learner state `p` on each restart. -/
@[expose] def run (step : P → Move P Q O) (serve : S → Q → Reply S) (h : ℕ) (p : P) :
    ℕ → S → RunResult S Q O
  | 0, s => ⟨none, s, [], 0⟩
  | n + 1, s =>
    let r := runEpoch step serve h p s
    match r.outcome with
    | .done x => ⟨some x, r.state, r.log, r.learnerSteps⟩
    | .expired => ⟨none, r.state, r.log, r.learnerSteps⟩
    | .restart =>
      let rest := run step serve h p n r.state
      ⟨rest.value, rest.state, r.log ++ rest.log, r.learnerSteps + rest.learnerSteps⟩

/-- Multi-epoch invariant: either the learner completes with a restart-free suffix witnessed by
a `LearnerRun`, or all `attempts` epochs restarted. -/
theorem run_spec (step : P → Move P Q O) (serve : S → Q → Reply S) (h : ℕ) (p : P)
    (hb : Bounded step h p) (attempts : ℕ) (s : S) :
    let res := run step serve h p attempts s
    ServicePath serve s res.log res.state ∧ res.log.length ≤ attempts * h ∧
      match res.value with
      | none => restartCount res.log = attempts
      | some x => ∃ (mid : S) (pre suf : List (Event Q)),
          res.log = pre ++ suf ∧ ServicePath serve s pre mid ∧
          ServicePath serve mid suf res.state ∧ LearnerRun step p suf x ∧
          restartCount suf = 0 := by
  induction attempts generalizing s with
  | zero =>
    simp [run, ServicePath.nil]
  | succ n ih =>
    have he := runEpoch_spec step serve h p s hb
    generalize hr : runEpoch step serve h p s = r at he ⊢
    cases ho : r.outcome with
    | expired =>
      simp only [ho] at he
      exact he.2.2.elim
    | done x =>
      simp only [ho] at he
      obtain ⟨path, len, lrun, noR⟩ := he
      simp only [run, hr, ho]
      refine ⟨path, len.trans (Nat.le_mul_of_pos_left h (Nat.succ_pos n)),
        s, [], r.log, rfl, .nil s, path, lrun, noR⟩
    | restart =>
      simp only [ho] at he
      obtain ⟨path, len, oneR⟩ := he
      obtain ⟨path', len', rest⟩ := ih r.state
      simp only [run, hr, ho]
      refine ⟨path.append path', ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul, Nat.add_comm (n * h) h]
        exact Nat.add_le_add len len'
      · cases hv : (run step serve h p n r.state).value with
        | none =>
          simp only [hv] at rest
          simp [oneR, rest, Nat.add_comm]
        | some x =>
          simp only [hv] at rest
          obtain ⟨mid, pre, suf, hlog, hpre, hsuf, lrun, noR⟩ := rest
          refine ⟨mid, r.log ++ pre, suf, by simp [hlog, List.append_assoc],
            path.append hpre, hsuf, lrun, noR⟩

/-- If every restart-free epoch admits a witness explaining its replies and forcing output
`target`, and the service can restart at most `restarts` times, then `run` with `restarts + 1`
attempts returns `some target` within `(restarts + 1) * h` queries. -/
theorem restart_recovery (step : P → Move P Q O) (serve : S → Q → Reply S) (h restarts : ℕ)
    (p : P) (initial : S) (target : O) (admissible : W → Q → Bool → Prop)
    (hb : Bounded step h p)
    (epochWitness : ∀ {s t} (past log : List (Event Q)), ServicePath serve initial past s →
      ServicePath serve s log t → restartCount log = 0 →
      ∃ w : W, ∀ q b, (q, some b) ∈ log → admissible w q b)
    (learnerSound : ∀ {log : List (Event Q)} {x : O}, LearnerRun step p log x →
      (∃ w : W, ∀ q b, (q, some b) ∈ log → admissible w q b) → x = target)
    (restartCap : ∀ {t} (log : List (Event Q)), ServicePath serve initial log t →
      restartCount log ≤ restarts) :
    let res := run step serve h p (restarts + 1) initial
    res.value = some target ∧ res.log.length ≤ (restarts + 1) * h := by
  obtain ⟨path, len, hres⟩ := run_spec step serve h p hb (restarts + 1) initial
  cases hv : (run step serve h p (restarts + 1) initial).value with
  | none =>
    simp only [hv] at hres
    have hle := restartCap _ path
    omega
  | some x =>
    simp only [hv] at hres
    obtain ⟨mid, pre, suf, _, hpre, hsuf, lrun, noR⟩ := hres
    have hx := learnerSound lrun (epochWitness pre suf hpre hsuf noR)
    exact ⟨by simp [hv, hx], len⟩

end Restart

namespace PriceGame

/-- Single-coordinate rational price query `(prices, index)`. -/
structure Query (N : ℕ) where
  /-- Rational price vector across all `N` coordinates. -/
  prices : Fin N → ℚ
  /-- Designated coordinate whose extremal sign is queried. -/
  index : Fin N

/-- Hidden discrete-cost instance for the extremal-price learning game (component of Theorem 2,
p. 6). -/
structure Hidden (N R : ℕ) (anchor : Fin N) where
  /-- True hidden sign (`true` for primal, `false` for dual). -/
  positive : Bool
  /-- Active coordinate support containing `anchor`. -/
  active : Finset (Fin N)
  /-- The designated anchor coordinate lies in `active`. -/
  anchor_mem : anchor ∈ active
  /-- Bounded natural cost `0 ≤ cost i ≤ R` on each coordinate. -/
  cost : Fin N → Fin (R + 1)

namespace Hidden

variable {N R : ℕ} {anchor : Fin N}

/-- Signed price `+t` when `h.positive = true`, and `-t` when `h.positive = false`. -/
@[expose] def signedPrice (h : Hidden N R anchor) (t : ℚ) : ℚ :=
  if h.positive then t else -t

/-- A query is forced when `q.index ∈ h.active` achieves the active minimum of `cost + ±price`. -/
@[expose] def Forced (h : Hidden N R anchor) (q : Query N) : Prop :=
  q.index ∈ h.active ∧ ∀ j ∈ h.active,
    (h.cost q.index : ℕ) + h.signedPrice (q.prices q.index) ≤
      (h.cost j : ℕ) + h.signedPrice (q.prices j)

end Hidden

/-- Finite adaptive decision tree issuing single-coordinate `Query N` requests. -/
inductive Tree (N : ℕ) where
  /-- Terminal sign output. -/
  | result (answer : Bool)
  /-- Issue `query` and branch on the returned Boolean label. -/
  | ask (query : Query N) (next : Bool → Tree N)

namespace Tree

variable {N R : ℕ} {anchor : Fin N}

/-- Reachability of leaf `answer` under adversarial replies agreeing with `h.positive` on all
`h.Forced` queries. -/
inductive Reaches (h : Hidden N R anchor) : Tree N → Bool → Prop where
  /-- Leaf reachability. -/
  | result (answer : Bool) : Reaches h (.result answer) answer
  /-- Query reachability along any permitted reply `reply`. -/
  | ask {q : Query N} {next : Bool → Tree N} {reply answer : Bool}
      (allowed : h.Forced q → reply = h.positive) (rest : Reaches h (next reply) answer) :
      Reaches h (.ask q next) answer

/-- A strategy `t` is correct for `h` if every reachable leaf equals `h.positive`. -/
@[expose] def Correct (h : Hidden N R anchor) (t : Tree N) : Prop :=
  ∀ answer, Reaches h t answer → answer = h.positive

/-- Worst-case query depth of `t`. -/
@[expose] def height : Tree N → ℕ
  | .result _ => 0
  | .ask _ next => max (height (next false)) (height (next true)) + 1

/-- Execute `t` against a history-dependent reply function. -/
@[expose] def run (reply : List (Query N × Bool) → Query N → Bool) (t : Tree N)
    (history : List (Query N × Bool) := []) : Bool :=
  match t with
  | .result answer => answer
  | .ask q next =>
    let b := reply history q
    run reply (next b) ((q, b) :: history)

/-- Running against any history-dependent oracle obeying `h.Forced` reaches the output leaf. -/
theorem reaches_run (h : Hidden N R anchor)
    (reply : List (Query N × Bool) → Query N → Bool)
    (valid : ∀ history q, h.Forced q → reply history q = h.positive)
    (t : Tree N) (history : List (Query N × Bool)) :
    Reaches h t (run reply t history) := by
  induction t generalizing history with
  | result answer => exact .result answer
  | ask q next ih => exact .ask (valid history q) (ih (reply history q) _)

/-- Every correct tree outputs `h.positive` against every valid history-dependent oracle. -/
theorem run_eq_of_correct (h : Hidden N R anchor) (t : Tree N) (correct : Correct h t)
    (reply : List (Query N × Bool) → Query N → Bool)
    (valid : ∀ history q, h.Forced q → reply history q = h.positive) :
    run reply t [] = h.positive :=
  correct _ (reaches_run h reply valid t [])

end Tree

/-- Real-valued hidden cost instance with additive tolerance `ε > 0`. -/
structure Instance (N : ℕ) (anchor : Fin N) where
  /-- True hidden sign. -/
  positive : Bool
  /-- Active coordinate support. -/
  active : Finset (Fin N)
  /-- Designated anchor lies in `active`. -/
  anchored : anchor ∈ active
  /-- Real hidden costs on each coordinate. -/
  cost : Fin N → ℝ
  /-- Lower endpoint of the cost interval on `active`. -/
  origin : ℝ
  /-- Width of the cost interval on `active`. -/
  width : ℝ
  /-- Rational tolerance unit `ε > 0`. -/
  ε : ℚ
  /-- Positivity of `ε`. -/
  scale_pos : 0 < ε
  /-- Lower cost bound on `active`. -/
  lower : ∀ i ∈ active, origin ≤ cost i
  /-- Upper cost bound on `active`. -/
  upper : ∀ i ∈ active, cost i ≤ origin + width

namespace Instance

variable {N : ℕ} {anchor : Fin N} (d : Instance N anchor)

/-- Shifted and rescaled real cost `(cost i - origin) / ε`. -/
@[expose] noncomputable def translated (i : Fin N) : ℝ := (d.cost i - d.origin) / (d.ε : ℝ)

/-- Integer range parameter `max 1 ⌈width / ε⌉₊` for the rounded discrete game. -/
@[expose] noncomputable def range : ℕ := max 1 ⌈d.width / (d.ε : ℝ)⌉₊

/-- Translated active costs are nonnegative. -/
theorem translated_nonneg {i : Fin N} (hi : i ∈ d.active) : 0 ≤ d.translated i :=
  div_nonneg (sub_nonneg.mpr (d.lower i hi)) (by exact_mod_cast d.scale_pos.le)

/-- Translated active costs are bounded by `d.range`. -/
theorem translated_le_range {i : Fin N} (hi : i ∈ d.active) : d.translated i ≤ d.range := by
  have hs : (0 : ℝ) < d.ε := by exact_mod_cast d.scale_pos
  calc
    (d.cost i - d.origin) / (d.ε : ℝ) ≤ d.width / (d.ε : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [d.upper i hi]) hs.le
    _ ≤ (⌈d.width / (d.ε : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast (le_max_right 1 ⌈d.width / (d.ε : ℝ)⌉₊)

private theorem round_nonnegative {z : ℝ} (h : 0 ≤ z) : 0 ≤ round z := by
  have : (-1 : ℝ) < (round z : ℝ) := by linarith [sub_half_lt_round z]
  have : (-1 : ℤ) < round z := by exact_mod_cast this
  omega

/-- Rounded discrete `Hidden` instance associated with `d`. -/
@[expose] noncomputable def rounded : Hidden N d.range anchor where
  positive := d.positive
  active := d.active
  anchor_mem := d.anchored
  cost i := open Classical in if hi : i ∈ d.active then
    ⟨(round (d.translated i)).toNat, Nat.lt_succ_of_le (by
      have h1 : (round (d.translated i) : ℝ) < (d.range : ℝ) + 1 := by
        linarith [round_le_add_half (d.translated i), d.translated_le_range hi]
      have h2 : round (d.translated i) < (d.range : ℤ) + 1 := by exact_mod_cast h1
      omega)⟩
    else 0

@[simp]
theorem rounded_positive : d.rounded.positive = d.positive := rfl

/-- Rounding error on active coordinates is at most `1 / 2`. -/
theorem error_le_half {i : Fin N} (hi : i ∈ d.active) :
    |d.translated i - ((d.rounded.cost i).val : ℝ)| ≤ 1 / 2 := by
  have h : 0 ≤ round (d.translated i) := round_nonnegative (d.translated_nonneg hi)
  have cast : ((round (d.translated i)).toNat : ℝ) = (round (d.translated i) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h
  simpa [rounded, hi, cast] using abs_sub_round (d.translated i)

/-- Signed real price `+z` when `d.positive = true`, and `-z` otherwise. -/
@[expose] def signedPrice (z : ℝ) : ℝ := if d.positive then z else -z

/-- `q.index` is an `ε`-approximate active minimizer of `d.cost + ±q.prices`. -/
@[expose] def Tolerated (q : Query N) : Prop :=
  q.index ∈ d.active ∧ ∀ j ∈ d.active,
    d.cost q.index + d.signedPrice (q.prices q.index : ℝ) ≤
      d.cost j + d.signedPrice (q.prices j : ℝ) + (d.ε : ℝ)

end Instance

/-- Multiply every coordinate price in `q` by rational scale `ε`. -/
@[expose] def scaleQuery {N : ℕ} (ε : ℚ) (q : Query N) : Query N where
  index := q.index
  prices i := ε * q.prices i

/-- Every exact minimizer in `d.rounded` is an `ε`-approximate minimizer at `scaleQuery d.ε q`. -/
theorem forced_tolerated {N : ℕ} {anchor : Fin N} (d : Instance N anchor) (q : Query N)
    (h : d.rounded.Forced q) : d.Tolerated (scaleQuery d.ε q) := by
  obtain ⟨hi, hm⟩ := h
  refine ⟨hi, fun j hj => ?_⟩
  have hs : (0 : ℝ) < d.ε := by exact_mod_cast d.scale_pos
  have comp : ((d.rounded.cost q.index).val : ℝ) + (d.rounded.signedPrice (q.prices q.index) : ℝ) ≤
      ((d.rounded.cost j).val : ℝ) + (d.rounded.signedPrice (q.prices j) : ℝ) := by
    exact_mod_cast hm j hj
  have ea := (abs_le.mp (d.error_le_half hi)).2
  have eb := (abs_le.mp (d.error_le_half hj)).1
  have shifted : d.translated q.index + (d.rounded.signedPrice (q.prices q.index) : ℝ) ≤
      d.translated j + (d.rounded.signedPrice (q.prices j) : ℝ) + 1 := by linarith
  have scaled := mul_le_mul_of_nonneg_left shifted hs.le
  change d.cost q.index + d.signedPrice ((d.ε * q.prices q.index : ℚ) : ℝ) ≤
    d.cost j + d.signedPrice ((d.ε * q.prices j : ℚ) : ℝ) + (d.ε : ℝ)
  have cancel (i) : (d.ε : ℝ) * d.translated i = d.cost i - d.origin := mul_div_cancel₀ _ hs.ne'
  rw [mul_add, cancel, mul_add, mul_add, cancel, mul_one] at scaled
  cases hp : d.positive <;>
    simp [Instance.signedPrice, Hidden.signedPrice, Instance.rounded, hp] at scaled ⊢ <;> linarith

/-- Scale every query price in a decision tree by `ε`. -/
@[expose] def scaleTree {N : ℕ} (ε : ℚ) : Tree N → Tree N
  | .result a => .result a
  | .ask q children => .ask (scaleQuery ε q) (fun b => scaleTree ε (children b))

@[simp, scoped grind =]
theorem scaleTree_height {N : ℕ} (ε : ℚ) (t : Tree N) : (scaleTree ε t).height = t.height := by
  induction t with
  | result a => rfl
  | ask q children ih => simp [Tree.height, scaleTree, ih]

/-- Scaling transfers discrete-game reachability to real-cost `Tolerated` oracles. -/
theorem reaches_scaled_run {N : ℕ} {anchor : Fin N} (d : Instance N anchor) (t : Tree N)
    (reply : List (Query N × Bool) → Query N → Bool)
    (valid : ∀ history q, d.Tolerated q → reply history q = d.positive)
    (history : List (Query N × Bool)) :
    Tree.Reaches d.rounded t ((scaleTree d.ε t).run reply history) := by
  induction t generalizing history with
  | result a => exact .result a
  | ask q kids ih =>
    exact .ask (fun forced => valid history _ (forced_tolerated d q forced))
      (ih (reply history (scaleQuery d.ε q)) _)

/-- Scaling transfers discrete-game correctness to real-cost `Tolerated` oracles. -/
theorem scaled_run_correct {N : ℕ} {anchor : Fin N} (d : Instance N anchor) (t : Tree N)
    (correct : Tree.Correct d.rounded t)
    (reply : List (Query N × Bool) → Query N → Bool)
    (valid : ∀ history q, d.Tolerated q → reply history q = d.positive) :
    (scaleTree d.ε t).run reply [] = d.positive :=
  correct _ (reaches_scaled_run d t reply valid [])

/-- Bit-length increase of scaling a price vector by `ε`. -/
theorem scaleQuery_priceBits {N : ℕ} (ε : ℚ) (q : Query N) :
    (∑ i, RAM.ratBits ((scaleQuery ε q).prices i)) ≤
      N * RAM.ratBits ε + ∑ i, RAM.ratBits (q.prices i) := by
  calc
    _ ≤ ∑ i, (RAM.ratBits ε + RAM.ratBits (q.prices i)) :=
      Finset.sum_le_sum fun i _ => ratBits_mul_le_add _ _
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Unit-tolerance (`ε = 1`) real-cost instance on `[0, B]` for compressed circuit costs. -/
@[expose] def unitInstance {N : ℕ} {anchor : Fin N} (side : Bool) (active : Finset (Fin N))
    (ha : anchor ∈ active) (cost : Fin N → ℝ) (B : ℕ) (hl : ∀ i ∈ active, 0 ≤ cost i)
    (hu : ∀ i ∈ active, cost i ≤ B) : Instance N anchor where
  positive := side
  active := active
  anchored := ha
  cost := cost
  origin := 0
  width := B
  ε := 1
  scale_pos := by decide
  lower := hl
  upper := by simpa using hu

@[simp]
theorem unitInstance_range {N : ℕ} {anchor : Fin N} (side : Bool) (active : Finset (Fin N))
    (ha : anchor ∈ active) (cost : Fin N → ℝ) (B : ℕ) (hB : 1 ≤ B)
    (hl : ∀ i ∈ active, 0 ≤ cost i) (hu : ∀ i ∈ active, cost i ≤ B) :
    (unitInstance side active ha cost B hl hu).range = B := by
  simp [Instance.range, unitInstance, max_eq_right hB]

/-- Near-two geometric predicate: `q.index` is within `2` of the active minimum. -/
@[expose] def nearTwo {N : ℕ} {anchor : Fin N} (d : Instance N anchor) (q : Query N) : Prop :=
  q.index ∈ d.active ∧ ∀ j ∈ d.active,
    d.cost q.index + d.signedPrice (q.prices q.index : ℝ) ≤
      d.cost j + d.signedPrice (q.prices j : ℝ) + 2

/-- For a unit-scale instance (`d.ε = 1`), any rounded-game forced query satisfies `nearTwo d q`. -/
theorem forced_geometric {N : ℕ} {anchor : Fin N} (d : Instance N anchor) (he : d.ε = 1)
    (q : Query N) (h : d.rounded.Forced q) : nearTwo d q := by
  obtain ⟨hi, hm⟩ := forced_tolerated d q h
  refine ⟨hi, fun j hj => ?_⟩
  have hh := hm j hj
  simp [scaleQuery, he] at hh
  linarith

/-- One-step adapter embedding `Tree N` into `Restart.Move`. -/
@[expose] def restartStep {N : ℕ} : Tree N → Restart.Move (Tree N) (Query N) Bool
  | .result a => .done a
  | .ask q children => .query q (children false) (children true)

/-- A tree of height strictly less than `fuel` is `Restart.Bounded restartStep fuel`. -/
theorem bounded_of_height {N : ℕ} (t : Tree N) {fuel : ℕ} (hf : t.height < fuel) :
    Restart.Bounded restartStep fuel t := by
  induction t generalizing fuel with
  | result a =>
    cases fuel with
    | zero => omega
    | succ k => exact True.intro
  | ask q children ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [Tree.height] at hf
      exact ⟨ih false (by omega), ih true (by omega)⟩

/-- Valid answers along one `Restart.LearnerRun` induce a `Tree.Reaches` witness. -/
theorem reaches_of_learnerRun {N R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor) (t : Tree N)
    {log : List (Restart.Event (Query N))} {answer : Bool}
    (hr : Restart.LearnerRun restartStep t log answer)
    (valid : ∀ q b, (q, some b) ∈ log → hidden.Forced q → b = hidden.positive) :
    Tree.Reaches hidden t answer := by
  induction t generalizing log answer with
  | result a =>
    cases hr with
    | done he => cases he; exact .result a
    | work he _ => cases he
    | query _ he _ => cases he
  | ask q kids ih =>
    cases hr with
    | done he => cases he
    | work he _ => cases he
    | query b he tail =>
      cases he
      apply Tree.Reaches.ask (valid q b (by simp))
      cases b <;>
        exact ih _ tail (fun q' b' mem => valid q' b' (List.mem_cons_of_mem _ mem))

/-- Clock-bounded restartable sign recovery: if each restart-free epoch admits a consistent
real-cost `Instance` of range `B` and unit tolerance, and restarts are capped at `restarts`, then
`Restart.run` recovers `winning` in at most `(restarts + 1) * (maxQueries + 1)` queries. -/
theorem recover_sign_with_clock {N : ℕ} {anchor : Fin N} {State : Type*}
    (serve : State → Query N → Restart.Reply State) (initial : State) (winning : Bool)
    (B restarts : ℕ) (learner : Tree N) (maxQueries : ℕ) (hClock : learner.height ≤ maxQueries)
    (sound : ∀ h : Hidden N B anchor, Tree.Correct h learner)
    (common : ∀ {s t} (past log : List (Restart.Event (Query N))),
      Restart.ServicePath serve initial past s → Restart.ServicePath serve s log t →
      Restart.restartCount log = 0 →
      ∃ d : Instance N anchor, d.range = B ∧ d.ε = 1 ∧ d.positive = winning ∧
        ∀ q b, (q, some b) ∈ log → nearTwo d q → b = winning)
    (cap : ∀ {t} (log : List (Restart.Event (Query N))),
      Restart.ServicePath serve initial log t → Restart.restartCount log ≤ restarts) :
    let result := Restart.run restartStep serve (maxQueries + 1) learner (restarts + 1) initial
    result.value = some winning ∧ result.log.length ≤ (restarts + 1) * (maxQueries + 1) := by
  let Witness := {d : Instance N anchor // d.range = B ∧ d.ε = 1 ∧ d.positive = winning}
  let admissible (w : Witness) (q : Query N) (b : Bool) := nearTwo w.val q → b = winning
  apply Restart.restart_recovery restartStep serve (maxQueries + 1) restarts learner initial
    winning admissible (bounded_of_height learner (Nat.lt_succ_of_le hClock)) _ _ cap
  · intro s t past log reachable epoch noRestart
    obtain ⟨d, hr, hu, hs, hw⟩ := common past log reachable epoch noRestart
    exact ⟨⟨d, hr, hu, hs⟩, hw⟩
  · intro log answer run witness
    obtain ⟨⟨d, hr, hu, hs⟩, responses⟩ := witness
    have ok : Tree.Correct d.rounded learner := by
      subst B
      exact sound d.rounded
    have trace := reaches_of_learnerRun d.rounded learner run (by
      intro q b mem forced
      simpa only [Instance.rounded_positive] using
        (responses q b mem (forced_geometric d hu q forced)).trans hs.symm)
    simpa only [Instance.rounded_positive] using (ok answer trace).trans hs

/-- Intrinsic tree-height specialization of `recover_sign_with_clock`. -/
theorem recover_sign {N : ℕ} {anchor : Fin N} {State : Type*}
    (serve : State → Query N → Restart.Reply State) (initial : State) (winning : Bool)
    (B restarts : ℕ) (learner : Tree N)
    (sound : ∀ h : Hidden N B anchor, Tree.Correct h learner)
    (common : ∀ {s t} (past log : List (Restart.Event (Query N))),
      Restart.ServicePath serve initial past s → Restart.ServicePath serve s log t →
      Restart.restartCount log = 0 →
      ∃ d : Instance N anchor, d.range = B ∧ d.ε = 1 ∧ d.positive = winning ∧
        ∀ q b, (q, some b) ∈ log → nearTwo d q → b = winning)
    (cap : ∀ {t} (log : List (Restart.Event (Query N))),
      Restart.ServicePath serve initial log t → Restart.restartCount log ≤ restarts) :
    let result := Restart.run restartStep serve (learner.height + 1) learner (restarts + 1) initial
    result.value = some winning ∧ result.log.length ≤ (restarts + 1) * (learner.height + 1) :=
  recover_sign_with_clock serve initial winning B restarts learner learner.height le_rfl sound
    common cap

end PriceGame

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
