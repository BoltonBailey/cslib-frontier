/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time–space tradeoffs for general deterministic branching programs

This module formalizes unconditional time–space tradeoffs for general (unrestricted,
non-oblivious, multi-read) deterministic branching programs (`BranchingProgram`) in the
epoch-trace / balanced-rectangle framework of [Beame, Saks, Sun and Vee][BeameSaksSunVee2003] and
[Ajtai][Ajtai1999], extending `Cslib.BranchingPrograms.BranchingProgram` and
`Turing.MultiTapeTM.toBranchingProgram` and composing directly with the balanced-rectangle bounds
in `CslibFrontier.Computability.BranchingProgram.ReadK` and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey`.

## Execution time, traces, and `MultiTapeTM` bridge

Every `P : BranchingProgram ι α` has an exact per-input query count `P.evalTime x : ℕ` (number of
branch steps before reaching a sink) and uniform time bound `P.RunsInTime T`
(`∀ x, P.evalTime x ≤ T`), with no read-once, read-`k`, layering, or obliviousness assumption.
Using `P.stepOf`, `P.iterStep`, and `P.queriesAt`, any `T`-step computation factors cleanly across
`L` epochs of length `stepLen = ⌈T / L⌉`: fixing the checkpoint nodes `c : Fin (L + 1) → Fin P.size`
yields Markov independence across epochs, and any epoch whose queried coordinates stay disjoint from
a coordinate set `B` is independent of `B`.

For any ranked graph `G : BranchingProgram.Graph ι α Node`,
`Graph.exists_branchingProgram_runsInTime` yields a deterministic branching program of size
`Fintype.card Node` computing `G.evalNode · G.start` in time at most `G.rank G.start`.
Specializing to `Turing.MultiTapeTM.spaceConfigGraph` gives
`Turing.MultiTapeTM.exists_branchingProgram_runsInTime`: every `T`-step visited-space-`s`
multi-tape Turing machine compiles into a `BranchingProgram (Fin n) Bool` with `P.RunsInTime T`
and `P.size = (T + 1) * (n + 2) * Fintype.card (BoundedStorage Bool State (fun _ => s)) * 3`.

## Epoch `2`-coloring and random-foot extraction (`BalancedRectangle`)

For any general non-oblivious `P : BranchingProgram (Fin m) α` with `P.RunsInTime T` and
`T ≤ k * m` (`1 ≤ k`, `32 * k ≤ m`), setting `L = 32 * k ^ 2` and `stepLen = (T + L - 1) / L`:

1. **Markov & epoch-disjoint pair `2`-coloring:** On every input `x`, either at least `m / 4`
   coordinates are never queried (splitting directly into two disjoint untouched sets), or at least
   `m / 2` coordinates are queried between `1` and `4 * k` times, yielding at least `m ^ 2 / 8`
   epoch-disjoint pairs; averaging over all `2 ^ L` subsets `U ⊆ Fin L` produces disjoint sets
   `A_x, B_x` of size at least `m / (8 * 256 ^ k)` untouched by `Uᶜ`-epochs and `U`-epochs
   respectively.
2. **Random-foot extraction (`exists_balancedRectangle_of_runsInTime`):** Fixing a heaviest pair
   `(c, U)` (at most `P.size ^ (L + 1) * 2 ^ L` choices) and double-counting over all injective maps
   `Fin (2 * s') ↪ Fin m` (`s' = m / (16 * 256 ^ k)`) produces a single canonical
   `R : BalancedRectangle m α s'` (`CslibFrontier.Computability.BranchingProgram.ReadK`) inside
   `{x | P.eval x = true}` with
   `s' ^ (2 * s') * W.card ≤ R.toSet.ncard * m ^ (2 * s') * (P.size ^ (L + 1) * 2 ^ L)`.

## Unconditional time–space tradeoffs

1. **General (non-oblivious, multi-read) `p`-way bounds for `k`-indexed Reed–Solomon code families
   (`reedSolomonCode_timeSpace_lower_bound`, `reedSolomonCode_timeSpace_exp_lower_bound`,
   `reedSolomonCode_timeSpace_space_lower_bound`,
   `reedSolomonCodeFamily_timeSpace_log_lower_bound`):**
   In the style of [Beame, Saks, Sun and Vee][BeameSaksSunVee2003], composing
   `exists_balancedRectangle_of_runsInTime` with
   `BalancedRectangle.card_le_of_subset_reedSolomonCode` gives
   `2 ^ (m / (16 * 256 ^ k)) ≤ P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)` whenever `p` is prime
   with `m ≤ p` and `2 * (32 * 256 ^ k) ^ 2 ≤ p`, for the `k`-dependent code
   `reedSolomonCode p m (m - m / (16 * 256 ^ k))`. For each fixed `k ≥ 1`, this gives
   `S = Ω(m / (k ^ 2 * 256 ^ k))` and `Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11` for that `k`-indexed
   code. Because both the code dimension and alphabet constraint depend on `k`, a fixed
   Reed–Solomon code satisfies the hypotheses for at most one `k`, so these statements prove
   `∀ k, ∃ code C_k` rather than a fixed-problem `T = Ω(m * log (m / S))` tradeoff curve (for a
   genuine `k`-independent fixed-problem logarithmic tradeoff, see item 2 below).
2. **General (non-oblivious, multi-read) `p`-way explicit Cauchy quadratic forms over `𝔽_p`
   (`Matrix.sq_norm_sum_bilinear_zmod_mul_pow_rank_le`,
   `BalancedRectangle.card_mul_pow_blockRank_le_of_subset_quadFormZMod`, `cauchyMatrix`,
   `cauchyMatrix_blockRank_eq`, `cauchyQuadForm_timeSpace_lower_bound`,
   `cauchyQuadForm_timeSpace_exp_lower_bound`, `cauchyQuadForm_timeSpace_space_lower_bound`,
   `cauchyQuadForm_timeSpace_log_lower_bound`):**
   Proves Lindsey's lemma over `ZMod p` via additive characters `e(z) = exp(2πi z / p)`, shows
   every `s × s` submatrix of the symmetric Cauchy matrix `C_{i,j} = (i + j + 1)⁻¹` over an odd
   prime `p ≥ 2 * m` has full rank `s` via `Matrix.isTotallyRegular_cauchy`, and establishes
   `2 ^ (m / (16 * 256 ^ k)) ≤ 8 * P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)` for the
   **fixed (`k`-independent)** explicit decision problem `x ⬝ᵥ C *ᵥ x = 0` over `𝔽_p`. For any
   fixed `(p, m)` with `4 * m ^ 4 ≤ p`, `cauchyQuadForm_timeSpace_log_lower_bound` yields the
   genuine fixed-problem logarithmic time–space tradeoff
   `m * Nat.log 2 (m / (S + 1)) ≤ 11 * T + 22 * m`, i.e., `T = Ω(m * log (m / (S + 1)))`.
3. **Explicit Boolean (`Bool`) quadratic forms (`BranchingProgram.IsOblivious`,
   `quadForm_oblivious_timeSpace_lower_bound`,
   `expanderWalkQuadForm_oblivious_timeSpace_lower_bound`,
   `quadForm_sublinear_time_impossible`):**
   For oblivious multi-read Boolean branching programs (arbitrary DAG, arbitrary multi-read query
   schedule `sched : Fin T → Fin m`), epoch query sets are input-independent, eliminating the foot
   sampling factor and yielding `2 ^ r ≤ 4 * P.size ^ (32 * k ^ 2 + 1)` for any fixed matrix `Q`
   meeting the `blockRank ≥ r` hypothesis (`quadForm_oblivious_timeSpace_lower_bound`, after
   [Babai, Nisan and Szegedy][BabaiNisanSzegedy1992]). Instantiating on the computable
   **`k`-indexed** family `expanderWalkQuadForm m (expanderWalkPower (4 * k))` gives
   `expanderWalkQuadForm_oblivious_timeSpace_lower_bound`, where the walk length depends on `k` and
   the hidden constant `D_k = 2 * (2 * 257 ^ 12) ^ expanderWalkPower (4 * k)` grows
   doubly-exponentially in `k` (requiring `m ≥ 2 ^ (2.3 * 10 ^ 47)` already at `k = 1`).
   For unrestricted non-oblivious Boolean branching programs, any program computing a
   high-`blockRank` quadratic form requires time `> m - 2 * s` regardless of size. (The general
   non-oblivious Boolean `2`-way `T = Ω(n * √(log (n / S) / log log (n / S)))` theorem of
   [Ajtai][Ajtai1999] and [Beame, Saks, Sun and Vee][BeameSaksSunVee2003] is not
   proved here and remains open for a follow-up.)

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.Nodes.evalTime`,
  `Cslib.BranchingPrograms.BranchingProgram.evalTime`,
  `Cslib.BranchingPrograms.BranchingProgram.RunsInTime`: exact execution time of a deterministic
  branching program.
* `Cslib.BranchingPrograms.BranchingProgram.stepOf`,
  `Cslib.BranchingPrograms.BranchingProgram.oneStep`,
  `Cslib.BranchingPrograms.BranchingProgram.iterStep`,
  `Cslib.BranchingPrograms.BranchingProgram.queriesAt`: single-step transitions, iterated steps,
  and queried coordinate sets.
* `Cslib.BranchingPrograms.BranchingProgram.IsOblivious`: oblivious query-schedule predicate.
* `Cslib.BranchingPrograms.quadFormZMod`: zero-set Boolean decision problem of a quadratic form
  over `ZMod p`.
* `Cslib.BranchingPrograms.cauchyMatrix`: explicit symmetric Cauchy matrix
  `((i + j + 1) : ZMod p)⁻¹`.

## Main results

* `Cslib.BranchingPrograms.BranchingProgram.Graph.exists_branchingProgram_runsInTime`,
  `Turing.MultiTapeTM.exists_branchingProgram_runsInTime`: time-bounded compilation from ranked
  graphs and multi-tape Turing machines.
* `Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime`: general
  non-oblivious BSSV epoch-trace decomposition into a canonical `BalancedRectangle`.
* `Cslib.BranchingPrograms.reedSolomonCode_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCode_timeSpace_exp_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCode_timeSpace_space_lower_bound`,
  `Cslib.BranchingPrograms.reedSolomonCodeFamily_timeSpace_log_lower_bound`: unconditional general
  non-oblivious `p`-way time–space bounds for the `k`-indexed Reed–Solomon code family
  `reedSolomonCode p m (m - m / (16 * 256 ^ k))` (per-`k`, not a fixed-problem tradeoff curve).
* `Matrix.sq_norm_sum_bilinear_zmod_mul_pow_rank_le`,
  `Cslib.BranchingPrograms.BalancedRectangle.card_mul_pow_blockRank_le_of_subset_quadFormZMod`,
  `Cslib.BranchingPrograms.cauchyMatrix_blockRank_eq`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_exp_lower_bound`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_space_lower_bound`,
  `Cslib.BranchingPrograms.cauchyQuadForm_timeSpace_log_lower_bound`: `ZMod p` Lindsey's lemma,
  Cauchy full submatrix rank, and fixed-problem (`k`-independent) general non-oblivious `p`-way
  time–space tradeoffs (`T = Ω(m * log (m / (S + 1)))`) for explicit quadratic forms over `𝔽_p`.
* `Cslib.BranchingPrograms.quadForm_oblivious_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_oblivious_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.quadForm_sublinear_time_impossible`: explicit Boolean quadratic-form
  time–space lower bounds (with `expanderWalkQuadForm_oblivious_timeSpace_lower_bound` instantiated
  on a `k`-indexed expander-walk family).

## References

* [M. Ajtai, *A Non-linear Time Lower Bound for Boolean Branching Programs*][Ajtai1999]
* [L. Babai, N. Nisan, M. Szegedy, *Multiparty Protocols, Pseudorandom Generators for Logspace,
  and Time-Space Trade-offs*][BabaiNisanSzegedy1992]
* [P. Beame, M. E. Saks, X. Sun, E. Vee, *Time-Space Trade-Off Lower Bounds for Randomized
  Computation of Decision Problems*][BeameSaksSunVee2003]
* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Ch. 15][Jukna2012]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix Cslib.BitString Cslib.RotationMap
open scoped BigOperators

/-! ### Section 1: Execution time, stepping, and locality for general branching programs -/

namespace BranchingProgram

variable {ι α : Type*}

namespace Nodes

/-- The number of input queries made along the computation path of `P` starting from node `v` on
input `x` before reaching a sink. -/
@[expose]
def evalTime (x : ι → α) : {n : ℕ} → Nodes ι α n → Fin n → ℕ
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => 0
        | .branch i next => P.evalTime x (next (x i)) + 1)
      (P.evalTime x) v

@[simp]
theorem evalTime_node_castSucc {n : ℕ} (P : Nodes ι α n) (step : Step ι α (Fin n))
    (x : ι → α) (v : Fin n) : (P.node step).evalTime x v.castSucc = P.evalTime x v := by
  simp [evalTime]

@[simp]
theorem evalTime_node_last_sink {n : ℕ} (P : Nodes ι α n) (b : Bool) (x : ι → α) :
    (P.node (.sink b)).evalTime x (Fin.last n) = 0 := by
  simp [evalTime]

@[simp]
theorem evalTime_node_last_branch {n : ℕ} (P : Nodes ι α n) (i : ι) (next : α → Fin n)
    (x : ι → α) :
    (P.node (.branch i next)).evalTime x (Fin.last n) = P.evalTime x (next (x i)) + 1 := by
  simp [evalTime]

/-- The action at node `v` of `P`, with branch successors viewed as nodes in `Fin n`. -/
@[expose]
def stepOf : {n : ℕ} → Nodes ι α n → Fin n → Step ι α (Fin n)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink b => .sink b
        | .branch i next => .branch i fun a => (next a).castSucc)
      (fun u => match P.stepOf u with
        | .sink b => .sink b
        | .branch i next => .branch i fun a => (next a).castSucc)
      v

private theorem eval_and_evalTime_of_stepOf {n : ℕ} (P : Nodes ι α n) (x : ι → α) (v : Fin n) :
    match P.stepOf v with
    | .sink b => P.eval x v = b ∧ P.evalTime x v = 0
    | .branch i next =>
      P.eval x v = P.eval x (next (x i)) ∧ P.evalTime x v = P.evalTime x (next (x i)) + 1 := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last => cases step <;> simp [stepOf]
    | cast u =>
      have hu := ih u
      simp only [stepOf, Fin.lastCases_castSucc]
      cases hsu : P.stepOf u <;> simp only [hsu] at hu <;> simpa using hu

theorem eval_eq_of_stepOf_sink {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n} {b : Bool}
    (h : P.stepOf v = .sink b) : P.eval x v = b := by
  have := eval_and_evalTime_of_stepOf P x v
  rw [h] at this
  exact this.1

theorem eval_eq_of_stepOf_branch {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n}
    {i : ι} {next : α → Fin n} (h : P.stepOf v = .branch i next) :
    P.eval x v = P.eval x (next (x i)) := by
  have := eval_and_evalTime_of_stepOf P x v
  rw [h] at this
  exact this.1

theorem evalTime_eq_of_stepOf_sink {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n}
    {b : Bool} (h : P.stepOf v = .sink b) : P.evalTime x v = 0 := by
  have := eval_and_evalTime_of_stepOf P x v
  rw [h] at this
  exact this.2

theorem evalTime_eq_of_stepOf_branch {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n}
    {i : ι} {next : α → Fin n} (h : P.stepOf v = .branch i next) :
    P.evalTime x v = P.evalTime x (next (x i)) + 1 := by
  have := eval_and_evalTime_of_stepOf P x v
  rw [h] at this
  exact this.2

end Nodes

/-- The number of input queries made by `P` on input `x` from its start node. -/
@[expose]
def evalTime (P : BranchingProgram ι α) (x : ι → α) : ℕ :=
  P.nodes.evalTime x P.start

/-- A deterministic branching program runs in time `T` when it makes at most `T` input queries on
every input. -/
@[expose]
def RunsInTime (P : BranchingProgram ι α) (T : ℕ) : Prop :=
  ∀ x, P.evalTime x ≤ T

/-- The action at node `v` of `P`. -/
@[expose]
def stepOf (P : BranchingProgram ι α) (v : Fin P.size) : Step ι α (Fin P.size) :=
  P.nodes.stepOf v

/-- Advance by one step from node `v` on input `x`, staying fixed at a sink. -/
@[expose]
def oneStep (P : BranchingProgram ι α) (x : ι → α) (v : Fin P.size) : Fin P.size :=
  match P.stepOf v with
  | .sink _ => v
  | .branch i next => next (x i)

/-- The node reached from `v` after `t` steps on input `x`. -/
@[expose]
def iterStep (P : BranchingProgram ι α) (x : ι → α) (t : ℕ) (v : Fin P.size) : Fin P.size :=
  (P.oneStep x)^[t] v

@[simp]
theorem iterStep_zero (P : BranchingProgram ι α) (x : ι → α) (v : Fin P.size) :
    P.iterStep x 0 v = v :=
  rfl

theorem iterStep_succ (P : BranchingProgram ι α) (x : ι → α) (t : ℕ) (v : Fin P.size) :
    P.iterStep x (t + 1) v = P.iterStep x t (P.oneStep x v) :=
  Function.iterate_succ_apply _ t v

theorem iterStep_add (P : BranchingProgram ι α) (x : ι → α) (t₁ t₂ : ℕ) (v : Fin P.size) :
    P.iterStep x (t₁ + t₂) v = P.iterStep x t₂ (P.iterStep x t₁ v) := by
  rw [iterStep, iterStep, iterStep, add_comm, Function.iterate_add_apply]

/-- Stepping from a sink node fixes the node after any number of steps. -/
theorem iterStep_eq_self_of_sink (P : BranchingProgram ι α) (x : ι → α)
    {v : Fin P.size} {b : Bool} (hv : P.stepOf v = .sink b) :
    ∀ t : ℕ, P.iterStep x t v = v
  | 0 => rfl
  | t + 1 => by
    rw [iterStep_succ]
    simp only [oneStep, hv]
    exact iterStep_eq_self_of_sink P x hv t

/-- Evaluating `P` from `iterStep x t v` gives the same Boolean output as evaluating from `v`. -/
theorem nodes_eval_iterStep (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.eval x (P.iterStep x t v) = P.nodes.eval x v
  | 0, _ => rfl
  | t + 1, v => by
    rw [iterStep_succ, nodes_eval_iterStep P x t]
    unfold oneStep
    cases h : P.stepOf v with
    | sink b => rfl
    | branch i next => exact (Nodes.eval_eq_of_stepOf_branch P.nodes x h).symm

/-- If `iterStep x t v` is a sink returning `b`, then `P.nodes.eval x v = b`. -/
theorem eval_eq_of_stepOf_iterStep_sink (P : BranchingProgram ι α) (x : ι → α) (t : ℕ)
    (v : Fin P.size) {b : Bool} (h : P.stepOf (P.iterStep x t v) = .sink b) :
    P.nodes.eval x v = b := by
  rw [← nodes_eval_iterStep P x t v]
  exact Nodes.eval_eq_of_stepOf_sink P.nodes x h

/-- Once `t ≥ P.nodes.evalTime x v`, `iterStep x t v` reaches a sink with `P.nodes.eval x v`. -/
theorem stepOf_iterStep_eq_sink_of_evalTime_le (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.evalTime x v ≤ t →
      P.stepOf (P.iterStep x t v) = .sink (P.nodes.eval x v)
  | 0, v, ht => by
    cases h : P.stepOf v with
    | sink b =>
      rw [iterStep_zero, h, Nodes.eval_eq_of_stepOf_sink P.nodes x h]
    | branch i next =>
      have := Nodes.evalTime_eq_of_stepOf_branch P.nodes x h
      omega
  | t + 1, v, ht => by
    rw [iterStep_succ]
    cases h : P.stepOf v with
    | sink b =>
      have h1 : P.oneStep x v = v := by simp [oneStep, h]
      rw [h1]
      exact stepOf_iterStep_eq_sink_of_evalTime_le P x t v
        ((Nodes.evalTime_eq_of_stepOf_sink P.nodes x h).le.trans (Nat.zero_le t))
    | branch i next =>
      have h1 : P.oneStep x v = next (x i) := by simp [oneStep, h]
      have htime := Nodes.evalTime_eq_of_stepOf_branch P.nodes x h
      have heval := Nodes.eval_eq_of_stepOf_branch P.nodes x h
      rw [h1, heval]
      exact stepOf_iterStep_eq_sink_of_evalTime_le P x t (next (x i)) (by omega)

/-- The list of coordinates queried during `len` steps starting from node `v` on input `x`. -/
private def queriesListAt (P : BranchingProgram ι α) :
    Fin P.size → ℕ → (ι → α) → List ι
  | _, 0, _ => []
  | v, len + 1, x =>
    match P.stepOf v with
    | .sink _ => []
    | .branch i next => i :: P.queriesListAt (next (x i)) len x

private theorem queriesListAt_length_le (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (len : ℕ) (v : Fin P.size), (P.queriesListAt v len x).length ≤ len
  | 0, _ => le_rfl
  | len + 1, v => by
    unfold queriesListAt
    cases P.stepOf v with
    | sink _ => exact Nat.zero_le _
    | branch i next =>
      exact Nat.succ_le_succ (queriesListAt_length_le P x len (next (x i)))

private theorem queriesListAt_length_le_evalTime (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (len : ℕ) (v : Fin P.size), (P.queriesListAt v len x).length ≤ P.nodes.evalTime x v
  | 0, _ => Nat.zero_le _
  | len + 1, v => by
    unfold queriesListAt
    cases h : P.stepOf v with
    | sink _ => exact Nat.zero_le _
    | branch i next =>
      rw [Nodes.evalTime_eq_of_stepOf_branch P.nodes x h]
      exact Nat.succ_le_succ (queriesListAt_length_le_evalTime P x len (next (x i)))

private theorem queriesListAt_succ (P : BranchingProgram ι α) (v : Fin P.size) (len : ℕ)
    (x : ι → α) :
    P.queriesListAt v (len + 1) x =
      match P.stepOf v with
      | .sink _ => []
      | .branch i next => i :: P.queriesListAt (next (x i)) len x :=
  rfl

private theorem queriesListAt_add (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (t₁ t₂ : ℕ) (v : Fin P.size),
      P.queriesListAt v (t₁ + t₂) x =
        P.queriesListAt v t₁ x ++ P.queriesListAt (P.iterStep x t₁ v) t₂ x
  | 0, t₂, v => by simp [queriesListAt]
  | t₁ + 1, t₂, v => by
    rw [Nat.succ_add, queriesListAt_succ, queriesListAt_succ]
    cases h : P.stepOf v with
    | sink b =>
      rw [iterStep_eq_self_of_sink P x h (t₁ + 1)]
      cases t₂ with
      | zero => rfl
      | succ t₂ => simp [queriesListAt_succ, h]
    | branch i next =>
      have h1 : P.oneStep x v = next (x i) := by simp [oneStep, h]
      rw [iterStep_succ, h1, List.cons_append]
      exact congrArg (i :: ·) (queriesListAt_add P x t₁ t₂ (next (x i)))

/-- The finite set of coordinates queried during `len` steps starting from node `v` on input `x`. -/
@[expose]
def queriesAt [DecidableEq ι] (P : BranchingProgram ι α) :
    Fin P.size → ℕ → (ι → α) → Finset ι
  | _, 0, _ => ∅
  | v, len + 1, x =>
    match P.stepOf v with
    | .sink _ => ∅
    | .branch i next => insert i (P.queriesAt (next (x i)) len x)

private theorem queriesAt_eq_toFinset [DecidableEq ι] (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (len : ℕ) (v : Fin P.size), P.queriesAt v len x = (P.queriesListAt v len x).toFinset
  | 0, _ => rfl
  | len + 1, v => by
    unfold queriesAt queriesListAt
    cases P.stepOf v with
    | sink _ => rfl
    | branch i next =>
      dsimp only
      rw [List.toFinset_cons, queriesAt_eq_toFinset P x len (next (x i))]

private theorem mem_queriesAt_iff [DecidableEq ι] (P : BranchingProgram ι α) (v : Fin P.size)
    (len : ℕ) (x : ι → α) (i : ι) :
    i ∈ P.queriesAt v len x ↔ i ∈ P.queriesListAt v len x := by
  rw [queriesAt_eq_toFinset, List.mem_toFinset]

/-- At most `len` distinct coordinates are queried during `len` steps. -/
theorem card_queriesAt_le [DecidableEq ι] (P : BranchingProgram ι α) (v : Fin P.size) (len : ℕ)
    (x : ι → α) : (P.queriesAt v len x).card ≤ len := by
  rw [queriesAt_eq_toFinset]
  exact (List.toFinset_card_le _).trans (queriesListAt_length_le P x len v)

/-- Locality of a `len`-step segment: if `y` agrees with `x` on every coordinate queried from `v`
during `len` steps on `x`, then `y` reaches the same node and queries the same coordinate list. -/
private theorem iterStep_and_queriesListAt_eq_of_eq_on (P : BranchingProgram ι α)
    {x y : ι → α} :
    ∀ (len : ℕ) (v : Fin P.size),
      (∀ i ∈ P.queriesListAt v len x, y i = x i) →
        P.iterStep y len v = P.iterStep x len v ∧ P.queriesListAt v len y = P.queriesListAt v len x
  | 0, _, _ => ⟨rfl, rfl⟩
  | len + 1, v, hxy => by
    unfold queriesListAt at hxy ⊢
    cases h : P.stepOf v with
    | sink b =>
      exact ⟨by rw [iterStep_eq_self_of_sink P y h, iterStep_eq_self_of_sink P x h], rfl⟩
    | branch i next =>
      rw [h] at hxy
      have hi : y i = x i := hxy i (List.mem_cons_self ..)
      have hrest : ∀ j ∈ P.queriesListAt (next (x i)) len x, y j = x j :=
        fun j hj => hxy j (List.mem_cons_of_mem i hj)
      obtain ⟨hstep, hlist⟩ := iterStep_and_queriesListAt_eq_of_eq_on P len (next (x i)) hrest
      refine ⟨?_, ?_⟩
      · rw [iterStep_succ, iterStep_succ]
        simp only [oneStep, h, hi]
        exact hstep
      · dsimp only
        rw [hi, hlist]

/-- If `y` agrees with `x` outside `S` and `P.queriesAt v len x` is disjoint from `S`, then `y`
reaches the same node after `len` steps and queries the same set of coordinates. -/
theorem iterStep_eq_of_disjoint_queriesAt [DecidableEq ι] (P : BranchingProgram ι α)
    {v : Fin P.size} {len : ℕ} {x y : ι → α} {S : Finset ι}
    (hdisj : Disjoint (P.queriesAt v len x) S) (heq : ∀ i, i ∉ S → y i = x i) :
    P.iterStep y len v = P.iterStep x len v ∧ P.queriesAt v len y = P.queriesAt v len x := by
  have hxy : ∀ i ∈ P.queriesListAt v len x, y i = x i := fun i hi =>
    heq i (Finset.disjoint_left.mp hdisj ((mem_queriesAt_iff P v len x i).mpr hi))
  obtain ⟨hs, hl⟩ := iterStep_and_queriesListAt_eq_of_eq_on P len v hxy
  exact ⟨hs, by rw [queriesAt_eq_toFinset, queriesAt_eq_toFinset, hl]⟩

/-! ### Native ranked-graph and `MultiTapeTM` time-bounded compilation bridge -/

private theorem Nodes.stepOf_ofFn {n : ℕ} (f : ∀ k < n, Step ι α (Fin k))
    (k : ℕ) (hk : k < n) :
    (Nodes.ofFn f).stepOf ⟨k, hk⟩ = match f k hk with
      | .sink b => .sink b
      | .branch i next => .branch i fun a => ⟨(next a).val, (next a).isLt.trans hk⟩ := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · have hcast : (⟨k, hk⟩ : Fin (n + 1)) = (⟨k, hlt⟩ : Fin n).castSucc := rfl
      rw [hcast, Nodes.ofFn]
      dsimp only [Nodes.stepOf]
      rw [Fin.lastCases_castSucc, ih (fun j hj => f j (Nat.lt_succ_of_lt hj)) hlt]
      cases f k hk <;> rfl
    · have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast, Nodes.ofFn]
      dsimp only [Nodes.stepOf]
      rw [Fin.lastCases_last]
      cases f k hk <;> rfl

/-- Any ranked graph `G : BranchingProgram.Graph ι α Node` on a finite node type compiles into a
deterministic `BranchingProgram` equipped with a node bijection `idx : Node ≃ Fin P.size`
preserving the start node and every sink/branch transition. -/
theorem Graph.exists_branchingProgram_stepOf {Node : Type*} [Finite Node]
    (G : Graph ι α Node) :
    ∃ (P : BranchingProgram ι α) (idx : Node ≃ Fin P.size),
      P.start = idx G.start ∧
      (∀ {v : Node} {b : Bool}, G.node v = .sink b → P.stepOf (idx v) = .sink b) ∧
      (∀ {v : Node} {i : ι} {next : α → Node}, G.node v = .branch i next →
        P.stepOf (idx v) = .branch i fun a => idx (next a)) := by
  let : Fintype Node := Fintype.ofFinite Node
  let rankOrder : LinearOrder Node :=
    LinearOrder.lift' (fun v => toLex (G.rank v, Fintype.equivFin Node v)) fun _ _ h =>
      (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).2) h)
  let idx : Node ≃ Fin (Fintype.card Node) := (monoEquivOfFin Node rfl).symm.toEquiv
  have hidx_lt : ∀ {u v : Node}, G.rank u < G.rank v → idx u < idx v := fun h =>
    (monoEquivOfFin Node rfl).symm.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))
  let stepAt : (k : ℕ) → k < Fintype.card Node → Step ι α (Fin k) := fun k hk =>
    match h : G.node (idx.symm ⟨k, hk⟩) with
    | .sink b => .sink b
    | .branch i next => .branch i fun a =>
      ⟨idx (next a), by
        have hlt := hidx_lt (G.rank_lt _ i next a h)
        rw [Equiv.apply_symm_apply] at hlt
        exact hlt⟩
  let P : BranchingProgram ι α := ⟨Nodes.ofFn stepAt, idx G.start⟩
  refine ⟨P, idx, rfl, fun {v b} hnv => ?_, fun {v i next} hnv => ?_⟩
  · have hk : G.node (idx.symm ⟨(idx v).val, (idx v).isLt⟩) = .sink b := by
      rw [Fin.eta, Equiv.symm_apply_apply, hnv]
    have hst : stepAt (idx v).val (idx v).isLt = .sink b := by
      dsimp only [stepAt]
      split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
      rfl
    simpa [P, BranchingProgram.stepOf, hst] using Nodes.stepOf_ofFn stepAt (idx v).val (idx v).isLt
  · have hk : G.node (idx.symm ⟨(idx v).val, (idx v).isLt⟩) = .branch i next := by
      rw [Fin.eta, Equiv.symm_apply_apply, hnv]
    have hlt : ∀ a, (idx (next a)).val < (idx v).val :=
      fun a => hidx_lt (G.rank_lt v i next a hnv)
    have hst : stepAt (idx v).val (idx v).isLt =
        .branch i (fun a => ⟨(idx (next a)).val, hlt a⟩) := by
      dsimp only [stepAt]
      split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
      rfl
    simpa [P, BranchingProgram.stepOf, hst] using Nodes.stepOf_ofFn stepAt (idx v).val (idx v).isLt

/-- Any ranked graph `G : BranchingProgram.Graph ι α Node` on a finite node type compiles into a
deterministic `BranchingProgram` of size `Fintype.card Node` computing `G.evalNode · G.start` in
time at most `G.rank G.start`. -/
theorem Graph.exists_branchingProgram_runsInTime {Node : Type*} [Fintype Node]
    (G : Graph ι α Node) :
    ∃ P : BranchingProgram ι α,
      P.size = Fintype.card Node ∧
      (∀ x, P.eval x = G.evalNode x G.start) ∧
      P.RunsInTime (G.rank G.start) := by
  obtain ⟨P, idx, hstart, hsink, hbranch⟩ := G.exists_branchingProgram_stepOf
  have hspec : ∀ (r : ℕ) (v : Node), G.rank v = r →
      ∀ x, P.nodes.eval x (idx v) = G.evalNode x v ∧ P.nodes.evalTime x (idx v) ≤ r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hrv x
      cases hnv : G.node v with
      | sink b =>
        refine ⟨?_, ?_⟩
        · rw [Graph.evalNode_sink x hnv]
          exact Nodes.eval_eq_of_stepOf_sink P.nodes x (hsink hnv)
        · rw [Nodes.evalTime_eq_of_stepOf_sink P.nodes x (hsink hnv)]
          exact Nat.zero_le _
      | branch i next =>
        have hrank_lt : G.rank (next (x i)) < r := hrv ▸ G.rank_lt v i next (x i) hnv
        obtain ⟨heval_next, htime_next⟩ := ih (G.rank (next (x i))) hrank_lt (next (x i)) rfl x
        refine ⟨?_, ?_⟩
        · rw [Graph.evalNode_branch x hnv, ← heval_next]
          exact Nodes.eval_eq_of_stepOf_branch P.nodes x (hbranch hnv)
        · rw [Nodes.evalTime_eq_of_stepOf_branch P.nodes x (hbranch hnv)]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt htime_next hrank_lt)
  refine ⟨P, by simpa using (Fintype.card_congr idx).symm, fun x => ?_, fun x => ?_⟩
  · simpa only [BranchingProgram.eval, hstart] using (hspec (G.rank G.start) G.start rfl x).1
  · simpa only [BranchingProgram.evalTime, hstart] using (hspec (G.rank G.start) G.start rfl x).2

end BranchingProgram

end Cslib.BranchingPrograms

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

/-- **Time- and space-bounded branching-program compilation of a `MultiTapeTM`**: every `k`-tape
binary Turing machine running for `T` steps within visited work-tape space `s` on inputs of length
`n` compiles into a deterministic `BranchingProgram (Fin n) Bool` running in time at most `T` with
size `(T + 1) * (n + 2) * Fintype.card (BoundedStorage Bool State (fun _ => s)) * 3`. -/
theorem exists_branchingProgram_runsInTime {k : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) (n s T : ℕ) :
    ∃ P : BranchingProgram (Fin n) Bool,
      P.size = (T + 1) * (n + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3 ∧
      P.RunsInTime T ∧
      ∀ x : Fin n → Bool, tm.RunsInSpace (List.ofFn x) s →
        P.eval x = ((tm.runFrom (tm.initCfg (List.ofFn x)) T).output.head?).getD false := by
  obtain ⟨P, hsize, heval, htime⟩ :=
    (tm.spaceConfigGraph n s T).exists_branchingProgram_runsInTime
  have hrank : (tm.spaceConfigGraph n s T).rank (tm.spaceConfigGraph n s T).start = T := by
    simp [spaceConfigGraph, SpaceConfigNode.init]
  rw [hrank] at htime
  refine ⟨P, ?_, htime, fun x hs => ?_⟩
  · rw [hsize, SpaceConfigNode.card_eq]
  · rw [heval x, ← BranchingProgram.Graph.eval_toBranchingProgram, ← toBranchingProgram]
    exact tm.eval_toBranchingProgram hs

end Turing.MultiTapeTM

/-! ### Section 2: BSSV epoch trace decomposition & `2`-coloring into `BalancedRectangle` -/

namespace Cslib.BranchingPrograms

open Finset Matrix Cslib.BitString Cslib.RotationMap
open scoped BigOperators

namespace BranchingProgram

variable {m : ℕ} {α : Type*}

/-- The balanced `s`-rectangle determined by a fixed checkpoint trace `c`, epoch subset `U`, and
disjoint coordinate feet `A, B`: `predLeft` enforces all `U`-epochs and keeps their queries
disjoint from `B`; `predRight` enforces all `Uᶜ`-epochs, keeps their queries disjoint from `A`,
and verifies that the terminal checkpoint is an accepting sink. -/
@[expose] def epochRect (P : BranchingProgram (Fin m) α) (L stepLen : ℕ)
    (c : Fin (L + 1) → Fin P.size) (U : Finset (Fin L))
    (A B : Finset (Fin m)) (hAB : Disjoint A B) {s : ℕ} (hA : s ≤ A.card) (hB : s ≤ B.card) :
    BalancedRectangle m α s where
  left := A
  right := B
  disjoint := hAB
  card_left := hA
  card_right := hB
  predLeft x :=
    c 0 = P.start ∧
    ∀ j ∈ U,
      P.iterStep x stepLen (c j.castSucc) = c j.succ ∧
      Disjoint (P.queriesAt (c j.castSucc) stepLen x) B
  predRight x :=
    (∀ j : Fin L, j ∉ U →
      P.iterStep x stepLen (c j.castSucc) = c j.succ ∧
      Disjoint (P.queriesAt (c j.castSucc) stepLen x) A) ∧
    P.stepOf (c (Fin.last L)) = .sink true
  indepLeft x y hxy := by
    have himp : ∀ a b : Fin m → α, (∀ i ∉ B, a i = b i) →
        (c 0 = P.start ∧ ∀ j ∈ U, P.iterStep a stepLen (c j.castSucc) = c j.succ ∧
          Disjoint (P.queriesAt (c j.castSucc) stepLen a) B) →
        (c 0 = P.start ∧ ∀ j ∈ U, P.iterStep b stepLen (c j.castSucc) = c j.succ ∧
          Disjoint (P.queriesAt (c j.castSucc) stepLen b) B) := by
      intro a b hab ha
      refine ⟨ha.1, fun j hj => ?_⟩
      obtain ⟨hstep, hdisj⟩ := ha.2 j hj
      obtain ⟨hsy, hqy⟩ := P.iterStep_eq_of_disjoint_queriesAt hdisj (fun i hi => (hab i hi).symm)
      exact ⟨hsy.trans hstep, hqy.symm ▸ hdisj⟩
    exact ⟨himp x y hxy, himp y x fun i hi => (hxy i hi).symm⟩
  indepRight x y hxy := by
    have himp : ∀ a b : Fin m → α, (∀ i ∉ A, a i = b i) →
        ((∀ j : Fin L, j ∉ U → P.iterStep a stepLen (c j.castSucc) = c j.succ ∧
          Disjoint (P.queriesAt (c j.castSucc) stepLen a) A) ∧
          P.stepOf (c (Fin.last L)) = .sink true) →
        ((∀ j : Fin L, j ∉ U → P.iterStep b stepLen (c j.castSucc) = c j.succ ∧
          Disjoint (P.queriesAt (c j.castSucc) stepLen b) A) ∧
          P.stepOf (c (Fin.last L)) = .sink true) := by
      intro a b hab ha
      refine ⟨fun j hj => ?_, ha.2⟩
      obtain ⟨hstep, hdisj⟩ := ha.1 j hj
      obtain ⟨hsy, hqy⟩ := P.iterStep_eq_of_disjoint_queriesAt hdisj (fun i hi => (hab i hi).symm)
      exact ⟨hsy.trans hstep, hqy.symm ▸ hdisj⟩
    exact ⟨himp x y hxy, himp y x fun i hi => (hxy i hi).symm⟩

/-- Every input in `epochRect` is accepted by `P`. -/
theorem epochRect_subset_eval_true (P : BranchingProgram (Fin m) α) (L stepLen : ℕ)
    (c : Fin (L + 1) → Fin P.size) (U : Finset (Fin L))
    (A B : Finset (Fin m)) (hAB : Disjoint A B) {s : ℕ} (hA : s ≤ A.card) (hB : s ≤ B.card) :
    (P.epochRect L stepLen c U A B hAB hA hB).toSet ⊆ {x | P.eval x = true} := by
  intro x ⟨⟨hc0, hU⟩, ⟨hV, hsink⟩⟩
  have hreach : ∀ j : ℕ, (hj : j ≤ L) → P.iterStep x (j * stepLen) P.start = c ⟨j, by omega⟩ := by
    intro j
    induction j with
    | zero => intro _; simp [hc0]
    | succ j ih =>
      intro hj
      have hjL : j < L := by omega
      have hprev := ih (by omega)
      have hstep : P.iterStep x stepLen (c ⟨j, by omega⟩) = c ⟨j + 1, by omega⟩ := by
        let jf : Fin L := ⟨j, hjL⟩
        by_cases hmem : jf ∈ U
        · exact (hU jf hmem).1
        · exact (hV jf hmem).1
      rw [Nat.succ_mul, iterStep_add, hprev]
      exact hstep
  have hlast := hreach L le_rfl
  exact P.eval_eq_of_stepOf_iterStep_sink x (L * stepLen) P.start (hlast ▸ hsink)

/-- If `m ^ 2 ≤ c * (a * b)` with `b ≤ m`, then `m / c ≤ a`. -/
private theorem div_le_of_sq_le_mul_prod {m c a b : ℕ}
    (h : m ^ 2 ≤ c * (a * b)) (hb : b ≤ m) : m / c ≤ a := by
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hprod : m * m ≤ m * (c * a) := by
      calc m * m = m ^ 2 := (sq m).symm
        _ ≤ c * (a * b) := h
        _ ≤ c * (a * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
        _ = m * (c * a) := by ring
    exact Nat.div_le_of_le_mul (Nat.le_of_mul_le_mul_left hprod (Nat.pos_of_ne_zero hm0))

/-- Counting subsets `U : Finset (Fin L)` that contain `E₁` and are disjoint from `E₂` for
disjoint sets `E₁, E₂` each of size at most `4 * k`. -/
private theorem card_separating_subsets_ge {L k : ℕ} {E₁ E₂ : Finset (Fin L)}
    (hdisj : Disjoint E₁ E₂) (h1 : E₁.card ≤ 4 * k) (h2 : E₂.card ≤ 4 * k) :
    2 ^ L ≤ 256 ^ k * (univ.filter fun U : Finset (Fin L) => E₁ ⊆ U ∧ Disjoint E₂ U).card := by
  classical
  let free : Finset (Fin L) := (E₁ ∪ E₂)ᶜ
  have hbij :
      (univ.filter fun U : Finset (Fin L) => E₁ ⊆ U ∧ Disjoint E₂ U).card =
        free.powerset.card := by
    refine Finset.card_bij (fun U _ => U \ E₁) ?_ ?_ ?_
    · intro U hU
      obtain ⟨hsub1, hdisj2⟩ := (mem_filter.mp hU).2
      rw [mem_powerset]
      intro j hj
      rw [mem_sdiff] at hj
      rw [mem_compl, mem_union]
      push Not
      exact ⟨hj.2, fun hj2 => Finset.disjoint_left.mp hdisj2 hj2 hj.1⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1' : E₁ ⊆ U₁ := (mem_filter.mp hU₁).2.1
      have h2' : E₁ ⊆ U₂ := (mem_filter.mp hU₂).2.1
      rw [← Finset.sdiff_union_of_subset h1', ← Finset.sdiff_union_of_subset h2', heq]
    · intro W hW
      rw [mem_powerset] at hW
      refine ⟨W ∪ E₁, mem_filter.mpr ⟨mem_univ _, subset_union_right,
        Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun j hj2 hjW =>
          (mem_compl.mp (hW hjW)) (mem_union_right E₁ hj2), hdisj.symm⟩⟩, ?_⟩
      ext j
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hW' | hj1, hnj1⟩
        · exact hW'
        · exact absurd hj1 hnj1
      · intro hjW
        exact ⟨Or.inl hjW, fun hj1 => (mem_compl.mp (hW hjW)) (mem_union_left E₂ hj1)⟩
  have hfree_sum : free.card + (E₁ ∪ E₂).card = L := by
    simpa [free, Fintype.card_fin] using card_compl_add_card (E₁ ∪ E₂)
  have hunion_le : (E₁ ∪ E₂).card ≤ 8 * k := by
    rw [card_union_of_disjoint hdisj]
    omega
  rw [hbij, card_powerset]
  calc 2 ^ L = 2 ^ ((E₁ ∪ E₂).card + free.card) := by rw [add_comm, hfree_sum]
    _ = 2 ^ (E₁ ∪ E₂).card * 2 ^ free.card := pow_add 2 _ _
    _ ≤ 2 ^ (8 * k) * 2 ^ free.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hunion_le)
    _ = 256 ^ k * 2 ^ free.card := by
        rw [pow_mul]
        norm_num

/-- Markov + collision counting on epoch query sets: when fewer than `m / 4` coordinates are
unqueried, at least `m ^ 2 / 8` ordered pairs of light coordinates (queried between `1` and `4 * k`
times) have disjoint epoch sets. -/
private theorem card_light_disjoint_pairs_ge {L stepLen k : ℕ} (Q : Fin L → Finset (Fin m))
    (hsum : ∑ j : Fin L, (Q j).card ≤ k * m)
    (hstep : ∀ j : Fin L, (Q j).card ≤ stepLen)
    (hpair : 8 * (L * stepLen ^ 2) ≤ m ^ 2)
    (hZ : ¬ m ≤ 4 * (univ.filter fun i : Fin m => (univ.filter fun j => i ∈ Q j) = ∅).card) :
    let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
    let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ 4 * k
    m ^ 2 ≤ 8 * ((Light ×ˢ Light).filter fun p => Disjoint (E p.1) (E p.2)).card := by
  classical
  intro E Light
  let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  let H : Finset (Fin m) := univ.filter fun i => 4 * k < (E i).card
  have hsumE : ∑ i : Fin m, (E i).card = ∑ j : Fin L, (Q j).card := by
    calc ∑ i : Fin m, (E i).card
        = ∑ i : Fin m, ∑ j : Fin L, if i ∈ Q j then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
      _ = ∑ j : Fin L, ∑ i : Fin m, if i ∈ Q j then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin L, (Q j).card :=
          Finset.sum_congr rfl fun j _ => by
            rw [← Finset.card_filter]
            congr 1
            ext i
            simp
  have hHcard : 4 * H.card ≤ m := by
    by_cases hk0 : k = 0
    · subst hk0
      have hzero : ∀ i : Fin m, (E i).card = 0 := fun i => by
        have hle : (E i).card ≤ ∑ i' : Fin m, (E i').card :=
          Finset.single_le_sum (f := fun i' => (E i').card) (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      have hHempty : H = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ => by simp [hzero i]
      simp [hHempty]
    · have hmarkov : (4 * k) * H.card ≤ ∑ i : Fin m, (E i).card := by
        calc (4 * k) * H.card = ∑ _i ∈ H, (4 * k) := by simp [mul_comm]
          _ ≤ ∑ i ∈ H, (E i).card := Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2.le
          _ ≤ ∑ i : Fin m, (E i).card := Finset.sum_le_sum_of_subset (subset_univ H)
      have hkm : k * (4 * H.card) ≤ k * m := by linarith [hmarkov.trans (hsumE.le.trans hsum)]
      exact Nat.le_of_mul_le_mul_left hkm (Nat.pos_of_ne_zero hk0)
  have hLight_card : m ≤ 2 * Light.card := by
    have hcov : (univ : Finset (Fin m)) ⊆ Light ∪ (Z ∪ H) := fun i _ => by
      simp only [Light, Z, H, mem_union, mem_filter, mem_univ, true_and]
      by_cases h0 : E i = ∅
      · exact Or.inr (Or.inl h0)
      · have hpos : 1 ≤ (E i).card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)
        by_cases hle : (E i).card ≤ 4 * k
        · exact Or.inl ⟨hpos, hle⟩
        · exact Or.inr (Or.inr (by omega))
    have hcard_le : m ≤ Light.card + Z.card + H.card := by
      calc m = (univ : Finset (Fin m)).card := by simp
        _ ≤ (Light ∪ (Z ∪ H)).card := card_le_card hcov
        _ ≤ Light.card + (Z ∪ H).card := card_union_le _ _
        _ ≤ Light.card + (Z.card + H.card) := Nat.add_le_add_left (card_union_le _ _) _
        _ = Light.card + Z.card + H.card := by omega
    have hZ' : ¬ m ≤ 4 * Z.card := hZ
    omega
  let DisjPairs := (Light ×ˢ Light).filter fun p => Disjoint (E p.1) (E p.2)
  let CollPairs := (Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.1) (E p.2)
  have hColl_le : CollPairs.card ≤ L * stepLen ^ 2 := by
    have hsub : CollPairs ⊆ univ.biUnion fun j : Fin L => Q j ×ˢ Q j := fun p hp => by
      obtain ⟨j, hj1, hj2⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨j, mem_univ j,
        mem_product.mpr ⟨(mem_filter.mp hj1).2, (mem_filter.mp hj2).2⟩⟩
    calc CollPairs.card
        ≤ (univ.biUnion fun j : Fin L => Q j ×ˢ Q j).card := card_le_card hsub
      _ ≤ ∑ j : Fin L, (Q j ×ˢ Q j).card := card_biUnion_le
      _ = ∑ j : Fin L, (Q j).card * (Q j).card := by simp [card_product]
      _ ≤ ∑ _j : Fin L, stepLen ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [sq]
            exact Nat.mul_le_mul (hstep j) (hstep j)
      _ = L * stepLen ^ 2 := by simp
  have hpart : DisjPairs.card + CollPairs.card = Light.card * Light.card := by
    rw [← card_product]
    exact Finset.card_filter_add_card_filter_not _
  have hL2 : m ^ 2 ≤ 4 * (Light.card * Light.card) := by nlinarith [hLight_card]
  nlinarith [hpart, hColl_le, hpair]

/-- On any `Fin L` family of subsets `Q : Fin L → Finset (Fin m)` whose total multiplicity sum is at
most `k * m` and whose per-epoch sizes are at most `stepLen` with `L * stepLen ^ 2 ≤ m ^ 2 / 8`,
there exist a `2`-coloring `U : Finset (Fin L)` and disjoint sets `A, B : Finset (Fin m)` of size
at least `m / (8 * 256 ^ k)` such that `A` is disjoint from every `Q j` with `j ∉ U` and `B` is
disjoint from every `Q j` with `j ∈ U`. -/
private theorem exists_coloring_disjoint_feet_of_epochSets {L stepLen k : ℕ}
    (Q : Fin L → Finset (Fin m))
    (hsum : ∑ j : Fin L, (Q j).card ≤ k * m)
    (hstep : ∀ j : Fin L, (Q j).card ≤ stepLen)
    (hpair : 8 * (L * stepLen ^ 2) ≤ m ^ 2) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
      Disjoint A B ∧
      m / (8 * 256 ^ k) ≤ A.card ∧
      m / (8 * 256 ^ k) ≤ B.card ∧
      (∀ j ∈ U, Disjoint (Q j) B) ∧
      (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
  let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  by_cases hZ : m ≤ 4 * Z.card
  · have hhalf : m / (8 * 256 ^ k) + m / (8 * 256 ^ k) ≤ Z.card := by
      have h1 : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by omega)
      have h2 : m / (8 * 256 ^ k) ≤ m / 8 := Nat.div_le_div_left (by omega) (by omega)
      omega
    obtain ⟨A, hAZ, hAcard⟩ := exists_subset_card_eq (le_trans (Nat.le_add_right _ _) hhalf)
    have hZdiff : m / (8 * 256 ^ k) ≤ (Z \ A).card := by
      rw [card_sdiff_of_subset hAZ, hAcard]
      omega
    obtain ⟨B, hBZ, hBcard⟩ := exists_subset_card_eq hZdiff
    have hdisjZ : ∀ {S : Finset (Fin m)}, S ⊆ Z → ∀ j : Fin L, Disjoint (Q j) S :=
      fun hSZ j => disjoint_right.mpr fun i hiS hij => by
        have hiZ : E i = ∅ := (mem_filter.mp (hSZ hiS)).2
        have hmem : j ∈ E i := mem_filter.mpr ⟨mem_univ j, hij⟩
        simp [hiZ] at hmem
    exact ⟨∅, A, B, disjoint_sdiff_self_right.mono_right hBZ, hAcard.ge, hBcard.ge,
      fun j _ => hdisjZ (hBZ.trans sdiff_subset) j, fun j _ => hdisjZ hAZ j⟩
  · let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ 4 * k
    let DisjPairs := (Light ×ˢ Light).filter fun p => Disjoint (E p.1) (E p.2)
    have hDisj_ge : m ^ 2 ≤ 8 * DisjPairs.card :=
      card_light_disjoint_pairs_ge Q hsum hstep hpair hZ
    let AU (U : Finset (Fin L)) : Finset (Fin m) := Light.filter fun i => E i ⊆ U
    let BU (U : Finset (Fin L)) : Finset (Fin m) := Light.filter fun i => Disjoint (E i) U
    have hsep_pair : ∀ p ∈ DisjPairs,
        2 ^ L ≤ 256 ^ k *
          (univ.filter fun U : Finset (Fin L) => p.1 ∈ AU U ∧ p.2 ∈ BU U).card := fun p hp => by
      have hp1 : p.1 ∈ Light := (mem_product.mp (mem_filter.mp hp).1).1
      have hp2 : p.2 ∈ Light := (mem_product.mp (mem_filter.mp hp).1).2
      have hcard := card_separating_subsets_ge (mem_filter.mp hp).2
        (mem_filter.mp hp1).2.2 (mem_filter.mp hp2).2.2
      convert hcard using 2
      congr 1
      ext U
      simp only [AU, BU, mem_filter, mem_univ, true_and, hp1, hp2]
    have hsum_avg :
        DisjPairs.card * 2 ^ L ≤ 256 ^ k * ∑ U : Finset (Fin L), (AU U).card * (BU U).card := by
      have h1 : DisjPairs.card * 2 ^ L ≤ 256 ^ k * ∑ p ∈ DisjPairs,
          (univ.filter fun U : Finset (Fin L) => p.1 ∈ AU U ∧ p.2 ∈ BU U).card := by
        calc DisjPairs.card * 2 ^ L = ∑ _p ∈ DisjPairs, 2 ^ L := by simp
          _ ≤ ∑ p ∈ DisjPairs, 256 ^ k *
                (univ.filter fun U : Finset (Fin L) => p.1 ∈ AU U ∧ p.2 ∈ BU U).card :=
              Finset.sum_le_sum hsep_pair
          _ = 256 ^ k * _ := (Finset.mul_sum ..).symm
      have hswap :
          ∑ p ∈ DisjPairs, (univ.filter fun U : Finset (Fin L) => p.1 ∈ AU U ∧ p.2 ∈ BU U).card ≤
          ∑ U : Finset (Fin L), (AU U).card * (BU U).card := by
        calc ∑ p ∈ DisjPairs,
              (univ.filter fun U : Finset (Fin L) => p.1 ∈ AU U ∧ p.2 ∈ BU U).card
            = ∑ p ∈ DisjPairs, ∑ U : Finset (Fin L),
                if p.1 ∈ AU U ∧ p.2 ∈ BU U then 1 else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
          _ = ∑ U : Finset (Fin L), ∑ p ∈ DisjPairs,
                if p.1 ∈ AU U ∧ p.2 ∈ BU U then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ U : Finset (Fin L), (AU U).card * (BU U).card :=
              Finset.sum_le_sum fun U _ => by
                rw [← Finset.card_filter, ← card_product]
                exact card_le_card fun p hp => mem_product.mpr (mem_filter.mp hp).2
      exact h1.trans (Nat.mul_le_mul_left _ hswap)
    have hexU : ∃ U : Finset (Fin L),
        m ^ 2 ≤ (8 * 256 ^ k) * ((AU U).card * (BU U).card) := by
      by_contra hall
      push Not at hall
      have hlt_sum : (8 * 256 ^ k) * ∑ U : Finset (Fin L), (AU U).card * (BU U).card <
          2 ^ L * m ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ U : Finset (Fin L), (8 * 256 ^ k) * ((AU U).card * (BU U).card)
            < ∑ _U : Finset (Fin L), m ^ 2 :=
              Finset.sum_lt_sum_of_nonempty univ_nonempty fun U _ => hall U
          _ = 2 ^ L * m ^ 2 := by simp [Fintype.card_fin]
      have hge_sum : 2 ^ L * m ^ 2 ≤
          (8 * 256 ^ k) * ∑ U : Finset (Fin L), (AU U).card * (BU U).card := by
        calc 2 ^ L * m ^ 2 ≤ 2 ^ L * (8 * DisjPairs.card) := Nat.mul_le_mul_left _ hDisj_ge
          _ = 8 * (DisjPairs.card * 2 ^ L) := by ring
          _ ≤ 8 * (256 ^ k * ∑ U : Finset (Fin L), (AU U).card * (BU U).card) :=
              Nat.mul_le_mul_left _ hsum_avg
          _ = (8 * 256 ^ k) * ∑ U : Finset (Fin L), (AU U).card * (BU U).card := by ring
      omega
    obtain ⟨U, hU⟩ := hexU
    have hAB : Disjoint (AU U) (BU U) := Finset.disjoint_left.mpr fun i hiA hiB => by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (mem_filter.mp (mem_filter.mp hiA).1).2.1
      exact Finset.disjoint_left.mp (mem_filter.mp hiB).2 hj ((mem_filter.mp hiA).2 hj)
    have hA_le : (AU U).card ≤ m := by simpa using card_le_univ (AU U)
    have hB_le : (BU U).card ≤ m := by simpa using card_le_univ (BU U)
    refine ⟨U, AU U, BU U, hAB, div_le_of_sq_le_mul_prod hU hB_le,
      div_le_of_sq_le_mul_prod (by simpa only [mul_comm (AU U).card] using hU) hA_le,
      fun j hj => Finset.disjoint_right.mpr fun i hiB hij =>
        Finset.disjoint_left.mp (mem_filter.mp hiB).2 (mem_filter.mpr ⟨mem_univ j, hij⟩) hj,
      fun j hj => Finset.disjoint_right.mpr fun i hiA hij =>
        hj ((mem_filter.mp hiA).2 (mem_filter.mpr ⟨mem_univ j, hij⟩))⟩

/-- Lower bound on descending factorials: `(n - r) ^ r ≤ n.descFactorial r`. -/
private theorem sub_pow_le_descFactorial :
    ∀ (r n : ℕ), (n - r) ^ r ≤ n.descFactorial r
  | 0, _ => by simp
  | r + 1, n => by
    rw [Nat.descFactorial_succ, pow_succ']
    have h1 : (n - (r + 1)) ^ r ≤ (n - r) ^ r := Nat.pow_le_pow_left (by omega) r
    exact Nat.mul_le_mul (by omega) (h1.trans (sub_pow_le_descFactorial r n))

/-- Upper bound on descending factorials: `n.descFactorial r ≤ n ^ r`. -/
private theorem descFactorial_le_pow :
    ∀ (r n : ℕ), n.descFactorial r ≤ n ^ r
  | 0, _ => by simp
  | r + 1, n => by
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n r) (descFactorial_le_pow r n)

/-- Arithmetic bounds for partitioning a `T`-step computation (`T ≤ k * m`, `1 ≤ k`, `32 * k ≤ m`)
into `L = 32 * k ^ 2` epochs of length `stepLen = (T + L - 1) / L`. -/
private theorem epoch_stepLen_bounds {m T k : ℕ} (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 32 * k ≤ m) :
    let L := 32 * k ^ 2
    let stepLen := (T + L - 1) / L
    T ≤ L * stepLen ∧ 8 * (L * stepLen ^ 2) ≤ m ^ 2 := by
  dsimp only
  set L : ℕ := 32 * k ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  have hLpos : 0 < L := by positivity
  have hLstep : T ≤ L * stepLen := by
    have hdiv := Nat.div_add_mod (T + L - 1) L
    have hmod : (T + L - 1) % L < L := Nat.mod_lt _ hLpos
    change L * stepLen + (T + L - 1) % L = T + L - 1 at hdiv
    omega
  have hstep_le : 16 * k * stepLen ≤ m := by
    have h1 : stepLen ≤ T / L + 1 := by
      have hdivT := Nat.div_add_mod T L
      have hmodT : T % L < L := Nat.mod_lt T hLpos
      have hdivS := Nat.div_add_mod (T + L - 1) L
      change L * stepLen + (T + L - 1) % L = T + L - 1 at hdivS
      have hmul : L * stepLen < L * (T / L + 2) := by
        have h2 : L * (T / L + 2) = L * (T / L) + 2 * L := by ring
        omega
      have hlt : stepLen < T / L + 2 := Nat.lt_of_mul_lt_mul_left hmul
      omega
    have h2 : L * (T / L) ≤ k * m := (Nat.mul_div_le T L).trans hT
    have h3 : 32 * k * (T / L) ≤ m := by
      have : k * (32 * k * (T / L)) ≤ k * m := by
        calc k * (32 * k * (T / L)) = L * (T / L) := by simp [L]; ring
          _ ≤ k * m := h2
      exact Nat.le_of_mul_le_mul_left this (by omega)
    nlinarith
  have hpair : 8 * (L * stepLen ^ 2) ≤ m ^ 2 := by
    have hsq : (16 * k * stepLen) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hstep_le 2
    have heq : (16 * k * stepLen) ^ 2 = 8 * (L * stepLen ^ 2) := by simp only [L]; ring
    linarith
  exact ⟨hLstep, hpair⟩

private theorem two_mul_div_sixteen_pow_le (m k : ℕ) : 2 * (m / (16 * 256 ^ k)) ≤ m := by
  have h1 : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by omega)
  have h2 : m / (16 * 256 ^ k) ≤ m / 16 := Nat.div_le_div_left (by omega) (by omega)
  omega

private theorem le_two_mul_div_mul {m d : ℕ} (hd : 0 < d) (hdm : d ≤ m) :
    m ≤ 2 * d * (m / d) := by
  have hdiv := Nat.div_add_mod m d
  have hmod : m % d < d := Nat.mod_lt m hd
  have hpos : 1 ≤ m / d := Nat.div_pos hdm hd
  have h1 : d ≤ d * (m / d) := Nat.le_mul_of_pos_right d hpos
  have h2 : 2 * d * (m / d) = d * (m / d) + d * (m / d) := by ring
  omega

/-- Fiberwise pigeonhole: some fiber of `f : α → β` on `W` has size at least `#W / |β|`. -/
private theorem exists_max_fiber_mul_card {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Finset α) (f : α → β) (hne : Nonempty β) :
    ∃ b : β, W.card ≤ (W.filter fun x => f x = b).card * Fintype.card β := by
  have hsum : ∑ b : β, (W.filter fun x => f x = b).card = W.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_fiberwise_of_maps_to (s := W) (t := univ) (g := f) (f := fun _ => (1 : ℕ))
        (fun _ _ => mem_univ _)
  by_contra hall
  push Not at hall
  have hlt : ∑ b : β, (W.filter fun x => f x = b).card * Fintype.card β <
      Fintype.card β * W.card := by
    calc ∑ b : β, (W.filter fun x => f x = b).card * Fintype.card β
        < ∑ _b : β, W.card :=
          Finset.sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr hne) fun b _ => hall b
      _ = Fintype.card β * W.card := by simp
  rw [← Finset.sum_mul, hsum, mul_comm] at hlt
  exact lt_irrefl _ hlt

/-- Counting embeddings `σ : Fin (2 * s') ↪ Fin m` sending the first `s'` indices into `A` and
the remaining `s'` indices into `B`, for disjoint `A, B` of size at least `2 * s'`. -/
private theorem card_split_embeddings_ge {m s' : ℕ} {A B : Finset (Fin m)}
    (hAB : Disjoint A B) (hA : 2 * s' ≤ A.card) (hB : 2 * s' ≤ B.card) :
    s' ^ (2 * s') ≤
      (univ.filter fun σ : Fin (2 * s') ↪ Fin m =>
        (univ.image fun i : Fin s' => σ ⟨i.val, by omega⟩) ⊆ A ∧
        (univ.image fun i : Fin s' => σ ⟨s' + i.val, by omega⟩) ⊆ B).card := by
  classical
  let pairEmb : (Fin s' ↪ A) × (Fin s' ↪ B) → (Fin (2 * s') ↪ Fin m) := fun ⟨f, g⟩ =>
    ⟨fun i => if h : i.val < s' then (f ⟨i.val, h⟩).val else (g ⟨i.val - s', by omega⟩).val, by
      intro i j hij
      dsimp only at hij
      split_ifs at hij with hi hj hj
      · have hv := congrArg Fin.val (f.injective (Subtype.ext hij))
        exact Fin.ext hv
      · exact absurd (g ⟨j.val - s', by omega⟩).property
          (Finset.disjoint_left.mp hAB (hij ▸ (f ⟨i.val, hi⟩).property))
      · exact absurd (f ⟨j.val, hj⟩).property
          (Finset.disjoint_right.mp hAB (hij ▸ (g ⟨i.val - s', by omega⟩).property))
      · have hv := congrArg Fin.val (g.injective (Subtype.ext hij))
        dsimp only at hv
        exact Fin.ext (by omega)⟩
  have hinj : Function.Injective pairEmb := by
    rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ heq
    refine Prod.ext (DFunLike.ext _ _ fun i => Subtype.ext ?_)
      (DFunLike.ext _ _ fun i => Subtype.ext ?_)
    · simpa [pairEmb, i.isLt] using congrFun (congrArg DFunLike.coe heq) ⟨i.val, by omega⟩
    · have hnot : ¬ (s' + i.val < s') := by omega
      have hsub : s' + i.val - s' = i.val := by omega
      simpa [pairEmb, hnot, hsub] using congrFun (congrArg DFunLike.coe heq) ⟨s' + i.val, by omega⟩
  have hmem : ∀ fg, pairEmb fg ∈ univ.filter fun σ : Fin (2 * s') ↪ Fin m =>
      (univ.image fun i : Fin s' => σ ⟨i.val, by omega⟩) ⊆ A ∧
      (univ.image fun i : Fin s' => σ ⟨s' + i.val, by omega⟩) ⊆ B := by
    rintro ⟨f, g⟩
    refine mem_filter.mpr ⟨mem_univ _, fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      simp [pairEmb, i.isLt]
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      have hnot : ¬ (s' + i.val < s') := by omega
      simp [pairEmb, hnot]
  have hcard_prod : s' ^ (2 * s') ≤ Fintype.card ((Fin s' ↪ A) × (Fin s' ↪ B)) := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, two_mul, pow_add]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega : s' ≤ A.card - s') s').trans
        (sub_pow_le_descFactorial s' A.card))
      ((Nat.pow_le_pow_left (by omega : s' ≤ B.card - s') s').trans
        (sub_pow_le_descFactorial s' B.card))
  calc s' ^ (2 * s') ≤ Fintype.card ((Fin s' ↪ A) × (Fin s' ↪ B)) := hcard_prod
    _ = (univ.image pairEmb).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ _ := card_le_card (Finset.image_subset_iff.mpr fun fg _ => hmem fg)

/-- Averaging over embeddings `Fin (2 * s') ↪ Fin m` extracts a fixed pair of disjoint `s'`-sets
`A, B` contained in `(Aof x, Bof x)` for a large fraction of `x ∈ W'`. -/
private theorem exists_common_disjoint_subsets {β : Type*} {m s' : ℕ}
    (W' : Finset β) (Aof Bof : β → Finset (Fin m)) (h2m : 2 * s' ≤ m)
    (hAB : ∀ x, Disjoint (Aof x) (Bof x))
    (hA : ∀ x, 2 * s' ≤ (Aof x).card) (hB : ∀ x, 2 * s' ≤ (Bof x).card) :
    ∃ A B : Finset (Fin m),
      Disjoint A B ∧ A.card = s' ∧ B.card = s' ∧
      s' ^ (2 * s') * W'.card ≤
        (W'.filter fun x => A ⊆ Aof x ∧ B ⊆ Bof x).card * m ^ (2 * s') := by
  classical
  let shiftImg (σ : Fin (2 * s') ↪ Fin m) (off : ℕ) (hoff : off + s' ≤ 2 * s') : Finset (Fin m) :=
    univ.image fun i : Fin s' => σ ⟨off + i.val, by omega⟩
  have hcardImg (σ : Fin (2 * s') ↪ Fin m) (off : ℕ) (hoff : off + s' ≤ 2 * s') :
      (shiftImg σ off hoff).card = s' := by
    refine (Finset.card_image_of_injective _ fun _ _ h => ?_).trans (by simp)
    have hv := congrArg Fin.val (σ.injective h)
    dsimp only at hv
    exact Fin.ext (by omega)
  let leftImg (σ : Fin (2 * s') ↪ Fin m) : Finset (Fin m) := shiftImg σ 0 (by omega)
  let rightImg (σ : Fin (2 * s') ↪ Fin m) : Finset (Fin m) := shiftImg σ s' (by omega)
  have hdisjImg (σ : Fin (2 * s') ↪ Fin m) : Disjoint (leftImg σ) (rightImg σ) :=
    Finset.disjoint_left.mpr fun _ haL haR => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp haL
      obtain ⟨j, _, hj⟩ := mem_image.mp haR
      have hv := congrArg Fin.val (σ.injective hj)
      dsimp only at hv
      omega
  have hdouble :
      s' ^ (2 * s') * W'.card ≤
        ∑ σ : Fin (2 * s') ↪ Fin m,
          (W'.filter fun x => leftImg σ ⊆ Aof x ∧ rightImg σ ⊆ Bof x).card := by
    calc s' ^ (2 * s') * W'.card = ∑ _x ∈ W', s' ^ (2 * s') := by simp [mul_comm]
      _ ≤ ∑ x ∈ W', (univ.filter fun σ : Fin (2 * s') ↪ Fin m =>
            leftImg σ ⊆ Aof x ∧ rightImg σ ⊆ Bof x).card :=
          Finset.sum_le_sum fun x _ => by
            simpa [leftImg, rightImg, shiftImg] using
              card_split_embeddings_ge (hAB x) (hA x) (hB x)
      _ = ∑ x ∈ W', ∑ σ : Fin (2 * s') ↪ Fin m,
            if leftImg σ ⊆ Aof x ∧ rightImg σ ⊆ Bof x then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ σ : Fin (2 * s') ↪ Fin m, ∑ x ∈ W',
            if leftImg σ ⊆ Aof x ∧ rightImg σ ⊆ Bof x then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
  have hex_emb_ne : Nonempty (Fin (2 * s') ↪ Fin m) :=
    ⟨⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h2m⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩⟩
  have hex_σ : ∃ σ : Fin (2 * s') ↪ Fin m,
      s' ^ (2 * s') * W'.card ≤
        (W'.filter fun x => leftImg σ ⊆ Aof x ∧ rightImg σ ⊆ Bof x).card * m ^ (2 * s') := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr hex_emb_ne) fun σ _ => hall σ
    rw [← Finset.sum_mul, sum_const, card_univ, smul_eq_mul] at hlt
    have hcard_emb : Fintype.card (Fin (2 * s') ↪ Fin m) ≤ m ^ (2 * s') := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact descFactorial_le_pow (2 * s') m
    have hge : Fintype.card (Fin (2 * s') ↪ Fin m) * (s' ^ (2 * s') * W'.card) ≤
        (∑ σ : Fin (2 * s') ↪ Fin m,
          (W'.filter fun x => leftImg σ ⊆ Aof x ∧ rightImg σ ⊆ Bof x).card) * m ^ (2 * s') := by
      calc Fintype.card (Fin (2 * s') ↪ Fin m) * (s' ^ (2 * s') * W'.card)
          ≤ m ^ (2 * s') * (s' ^ (2 * s') * W'.card) := Nat.mul_le_mul_right _ hcard_emb
        _ = (s' ^ (2 * s') * W'.card) * m ^ (2 * s') := mul_comm _ _
        _ ≤ _ := Nat.mul_le_mul_right _ hdouble
    omega
  obtain ⟨σ, hσ⟩ := hex_σ
  exact ⟨leftImg σ, rightImg σ, hdisjImg σ, hcardImg σ 0 (by omega), hcardImg σ s' (by omega), hσ⟩

/-- **BSSV epoch-trace decomposition into a canonical `BalancedRectangle`**
[Beame, Saks, Sun and Vee][BeameSaksSunVee2003]: for any general (unrestricted, non-oblivious,
multi-read) deterministic branching program `P : BranchingProgram (Fin m) α` running in time
`T ≤ k * m` (`1 ≤ k`, `32 * k ≤ m`) and any finite set `W` of accepting inputs, setting
`s' = m / (16 * 256 ^ k)` yields a canonical `R : BalancedRectangle m α s'` contained in
`{x | P.eval x = true}` satisfying
`s' ^ (2 * s') * W.card ≤`
`R.toSet.ncard * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem exists_balancedRectangle_of_runsInTime [Finite α] {T k : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T)
    (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 32 * k ≤ m)
    (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true) :
    let s' := m / (16 * 256 ^ k)
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      s' ^ (2 * s') * W.card ≤
        R.toSet.ncard * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  dsimp only
  set L : ℕ := 32 * k ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  set s : ℕ := m / (8 * 256 ^ k)
  set s' : ℕ := m / (16 * 256 ^ k)
  obtain ⟨hLstep, hpair⟩ := epoch_stepLen_bounds hT hk hm
  let traceOf (x : Fin m → α) (j : Fin (L + 1)) : Fin P.size :=
    P.iterStep x (j.val * stepLen) P.start
  let epochQ (x : Fin m → α) (j : Fin L) : Finset (Fin m) :=
    P.queriesAt (traceOf x j.castSucc) stepLen x
  have hsumQ (x : Fin m → α) : ∑ j : Fin L, (epochQ x j).card ≤ k * m := by
    have hlen_prefix : ∀ r : ℕ, r ≤ L →
        ∑ j : Fin r, (P.queriesListAt (P.iterStep x (j.val * stepLen) P.start) stepLen x).length =
          (P.queriesListAt P.start (r * stepLen) x).length := by
      intro r
      induction r with
      | zero => intro _; simp [queriesListAt]
      | succ r ih =>
        intro hr
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), Nat.succ_mul, queriesListAt_add, List.length_append]
    calc ∑ j : Fin L, (epochQ x j).card
        ≤ ∑ j : Fin L, (P.queriesListAt (traceOf x j.castSucc) stepLen x).length :=
            Finset.sum_le_sum fun j _ => by
              simp only [epochQ, queriesAt_eq_toFinset]
              exact List.toFinset_card_le _
      _ = (P.queriesListAt P.start (L * stepLen) x).length := hlen_prefix L le_rfl
      _ ≤ P.evalTime x := queriesListAt_length_le_evalTime P x (L * stepLen) P.start
      _ ≤ T := hrun x
      _ ≤ k * m := hT
  choose Uof Aof Bof hABof hAof hBof hUBof hVAof using fun x =>
    exists_coloring_disjoint_feet_of_epochSets (epochQ x) (hsumQ x)
      (fun j => P.card_queriesAt_le _ stepLen x) hpair
  let pairOf (x : Fin m → α) : (Fin (L + 1) → Fin P.size) × Finset (Fin L) := (traceOf x, Uof x)
  obtain ⟨⟨c, U⟩, hW_cU⟩ := exists_max_fiber_mul_card W pairOf ⟨(fun _ => P.start, ∅)⟩
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_finset,
    Finset.prod_const, Finset.card_univ] at hW_cU
  set W' : Finset (Fin m → α) := W.filter fun x => pairOf x = (c, U)
  have h2s'_le_s : 2 * s' ≤ s := by
    have h2 : s' = s / 2 := by
      simp only [s', s, show 16 * 256 ^ k = 2 * (8 * 256 ^ k) by ring, Nat.div_div_eq_div_mul,
        mul_comm]
    omega
  obtain ⟨A, B, hdisjAB, hcardA, hcardB, hAB_count⟩ := exists_common_disjoint_subsets W' Aof Bof
    (two_mul_div_sixteen_pow_le m k) hABof (fun x => h2s'_le_s.trans (hAof x))
    (fun x => h2s'_le_s.trans (hBof x))
  let R : BalancedRectangle m α s' :=
    P.epochRect L stepLen c U A B hdisjAB hcardA.ge hcardB.ge
  have hsubR : (W'.filter fun x => A ⊆ Aof x ∧ B ⊆ Bof x).card ≤ R.toSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine card_le_card fun x hx => Set.mem_toFinset.mpr ?_
    have hx' := mem_filter.mp hx
    have hxW' := mem_filter.mp hx'.1
    obtain ⟨htrace, hUeq⟩ := Prod.mk.inj hxW'.2
    have hstep_epoch (j : Fin L) : P.iterStep x stepLen (c j.castSucc) = c j.succ := by
      rw [← htrace]
      simp only [traceOf, Fin.val_castSucc, Fin.val_succ, Nat.succ_mul, iterStep_add]
    have hsink : P.stepOf (c (Fin.last L)) = .sink true := by
      rw [← htrace]
      simp only [traceOf, Fin.val_last]
      rw [P.stepOf_iterStep_eq_sink_of_evalTime_le x (L * stepLen) P.start ((hrun x).trans hLstep)]
      exact congrArg Step.sink (hW x hxW'.1)
    refine ⟨⟨by rw [← htrace]; simp [traceOf], fun j hj => ⟨hstep_epoch j, ?_⟩⟩,
      ⟨fun j hj => ⟨hstep_epoch j, ?_⟩, hsink⟩⟩
    · have hq : P.queriesAt (c j.castSucc) stepLen x = epochQ x j := by rw [← htrace]
      exact hq ▸ (hUBof x j (hUeq.symm ▸ hj)).mono_right hx'.2.2
    · have hq : P.queriesAt (c j.castSucc) stepLen x = epochQ x j := by rw [← htrace]
      exact hq ▸ (hVAof x j (hUeq.symm ▸ hj)).mono_right hx'.2.1
  refine ⟨R, P.epochRect_subset_eval_true L stepLen c U _ _ _ _ _, ?_⟩
  calc s' ^ (2 * s') * W.card
      ≤ s' ^ (2 * s') * (W'.card * (P.size ^ (L + 1) * 2 ^ L)) := Nat.mul_le_mul_left _ hW_cU
    _ = (s' ^ (2 * s') * W'.card) * (P.size ^ (L + 1) * 2 ^ L) := by ring
    _ ≤ ((W'.filter fun x => A ⊆ Aof x ∧ B ⊆ Bof x).card * m ^ (2 * s')) *
          (P.size ^ (L + 1) * 2 ^ L) := Nat.mul_le_mul_right _ hAB_count
    _ ≤ (R.toSet.ncard * m ^ (2 * s')) * (P.size ^ (L + 1) * 2 ^ L) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsubR)

end BranchingProgram

/-! ### Section 3: Non-oblivious `p`-way bounds for `k`-indexed Reed–Solomon code families -/

/-- Shared arithmetic reduction from a per-`k` space bound
`m / (16 * 256 ^ k) ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c` (`c ≤ 3`) to
`Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11`. -/
private theorem nat_log_div_le_of_space_bound {m k S c : ℕ} (hc : c ≤ 3)
    (hsp : m / (16 * 256 ^ k) ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c) :
    Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11 := by
  have hdiv_le : m ≤ 16 * 256 ^ k * ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c + 1) := by
    have hdiv := Nat.div_add_mod m (16 * 256 ^ k)
    have hmod : m % (16 * 256 ^ k) < 16 * 256 ^ k := Nat.mod_lt _ (by positivity)
    have : 16 * 256 ^ k * (m / (16 * 256 ^ k)) + 16 * 256 ^ k ≤
        16 * 256 ^ k * ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c + 1) := by
      have hmul := Nat.mul_le_mul_left (16 * 256 ^ k) hsp
      linarith
    omega
  have hbound : m ≤ (S + 1) * (2 ^ (11 * k + 11)) := by
    have hk2 : k ^ 2 ≤ 2 ^ (2 * k) := by
      have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hlin : (32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c + 1 ≤ (32 * k ^ 2 + 4) * (S + 1) := by
      nlinarith
    have h32 : 32 * k ^ 2 + 4 ≤ 64 * 2 ^ (2 * k) := by
      have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by omega)
      nlinarith
    have h256 : 16 * 256 ^ k * (64 * 2 ^ (2 * k)) ≤ 2 ^ (11 * k + 11) := by
      have h256eq : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
      rw [h256eq]
      calc 16 * 2 ^ (8 * k) * (64 * 2 ^ (2 * k))
          = 2 ^ 4 * 2 ^ (8 * k) * (2 ^ 6 * 2 ^ (2 * k)) := by norm_num
        _ = 2 ^ (10 * k + 10) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (11 * k + 11) := Nat.pow_le_pow_right (by omega) (by omega)
    calc m ≤ 16 * 256 ^ k * ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + c + 1) := hdiv_le
      _ ≤ 16 * 256 ^ k * ((32 * k ^ 2 + 4) * (S + 1)) := Nat.mul_le_mul_left _ hlin
      _ ≤ 16 * 256 ^ k * (64 * 2 ^ (2 * k) * (S + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h32)
      _ = (S + 1) * (16 * 256 ^ k * (64 * 2 ^ (2 * k))) := by ring
      _ ≤ (S + 1) * 2 ^ (11 * k + 11) := Nat.mul_le_mul_left _ h256
  have hq : m / (S + 1) ≤ 2 ^ (11 * k + 11) := Nat.div_le_of_le_mul hbound
  exact (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])

/-- **General (non-oblivious, multi-read) `p`-way branching program time–space lower bound for a
`k`-indexed family of Reed–Solomon codes** (in the style of
[Beame, Saks, Sun and Vee][BeameSaksSunVee2003]): for a given time factor `k ≥ 1`, every
unrestricted deterministic `p`-way branching program `P : BranchingProgram (Fin m) (ZMod p)`
recognizing the `k`-dependent code `reedSolomonCode p m (m - s')` in time `T ≤ k * m`
(`32 * k ≤ m`, `s' = m / (16 * 256 ^ k)`, `p` prime with `m ≤ p`) satisfies
`p ^ s' * s' ^ (2 * s') ≤ m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`.

Because the code dimension `m - s'` depends on `k`, this proves a per-`k` lower bound
(`∀ k, ∃ code C_k`) rather than a tradeoff curve for a single fixed code; for a `k`-independent
fixed-problem tradeoff in this module, see `cauchyQuadForm_timeSpace_lower_bound` and
`cauchyQuadForm_timeSpace_log_lower_bound`. -/
theorem reedSolomonCode_timeSpace_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hk : 1 ≤ k) (hm : 32 * k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    let s' := m / (16 * 256 ^ k)
    p ^ s' * s' ^ (2 * s') ≤
      m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  set s' : ℕ := m / (16 * 256 ^ k)
  have h2s' : 2 * s' ≤ m := BranchingProgram.two_mul_div_sixteen_pow_le m k
  let W : Finset (Fin m → ZMod p) := (reedSolomonCode p m (m - s')).toFinset
  have hW_card : W.card = p ^ (m - s') := by
    rw [← Set.ncard_eq_toFinset_card']
    exact card_reedSolomonCode (Nat.sub_le m s') hmp
  have hW_acc : ∀ x ∈ W, P.eval x = true := fun x hx =>
    (hP x).mpr ((Set.mem_toFinset).mp hx)
  obtain ⟨R, hRsub, hRcard⟩ := P.exists_balancedRectangle_of_runsInTime hrun hT hk hm W hW_acc
  have hRsub_rs : R.toSet ⊆ reedSolomonCode p m (m - s') := fun x hx => (hP x).mp (hRsub hx)
  have hR_le : R.toSet.ncard ≤ p ^ (m - 2 * s') :=
    R.card_le_of_subset_reedSolomonCode h2s' hmp hRsub_rs
  have hpow_split : p ^ (m - s') = p ^ (m - 2 * s') * p ^ s' := by
    rw [← pow_add]
    congr 1
    omega
  have hp_pos : 0 < p ^ (m - 2 * s') := pow_pos (Fact.out : p.Prime).pos _
  have hineq : p ^ (m - 2 * s') * (p ^ s' * s' ^ (2 * s')) ≤
      p ^ (m - 2 * s') * (m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))) := by
    calc p ^ (m - 2 * s') * (p ^ s' * s' ^ (2 * s'))
        = s' ^ (2 * s') * p ^ (m - s') := by rw [hpow_split]; ring
      _ = s' ^ (2 * s') * W.card := by rw [hW_card]
      _ ≤ R.toSet.ncard * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := hRcard
      _ ≤ p ^ (m - 2 * s') * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR_le)
      _ = p ^ (m - 2 * s') * (m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))) := by
          ring
  exact Nat.le_of_mul_le_mul_left hineq hp_pos

private theorem le_of_pow_mul_bounds {a b c d e f : ℕ}
    (hb : 0 < b) (hc : 0 < c) (h1 : a * b ≤ d) (h2 : d * c ≤ e * f) (h3 : e ≤ b * c) :
    a ≤ f := by
  have hprod : (b * c) * a ≤ (b * c) * f := calc
    (b * c) * a = (a * b) * c := by ring
    _ ≤ d * c := Nat.mul_le_mul_right c h1
    _ ≤ e * f := h2
    _ ≤ (b * c) * f := Nat.mul_le_mul_right f h3
  exact Nat.le_of_mul_le_mul_left hprod (Nat.mul_pos hb hc)

/-- **Per-`k` exponential size lower bound for the `k`-indexed Reed–Solomon code family**: whenever
`p` is prime with `max m (2 * (32 * 256 ^ k) ^ 2) ≤ p` and `max (32 * k) (16 * 256 ^ k) ≤ m`, every
unrestricted `p`-way branching program recognizing `reedSolomonCode p m (m - m / (16 * 256 ^ k))`
in time `T ≤ k * m` satisfies
`2 ^ (m / (16 * 256 ^ k)) ≤ P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)`. Both the code dimension
and the prime lower bound depend on `k` (for a fixed-problem bound, see
`cauchyQuadForm_timeSpace_exp_lower_bound`). -/
theorem reedSolomonCode_timeSpace_exp_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hp_k : 2 * (32 * 256 ^ k) ^ 2 ≤ p) (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    2 ^ (m / (16 * 256 ^ k)) ≤ P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) := by
  set s' : ℕ := m / (16 * 256 ^ k)
  have hs'_pos : 1 ≤ s' := Nat.div_pos hm_s (by positivity)
  have hm_le_s' : m ≤ 32 * 256 ^ k * s' := by
    simpa [show 2 * (16 * 256 ^ k) = 32 * 256 ^ k by ring] using
      BranchingProgram.le_two_mul_div_mul (by positivity) hm_s
  have hmain := reedSolomonCode_timeSpace_lower_bound hmp hk hm_k P hrun hT hP
  have hm_pow : m ^ (2 * s') ≤ (32 * 256 ^ k) ^ (2 * s') * s' ^ (2 * s') := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hm_le_s' (2 * s')
  have h2_le_p : 2 ^ s' * (32 * 256 ^ k) ^ (2 * s') ≤ p ^ s' := by
    have hsq : (32 * 256 ^ k) ^ (2 * s') = ((32 * 256 ^ k) ^ 2) ^ s' := by
      rw [← pow_mul]
    rw [hsq, ← mul_pow]
    exact Nat.pow_le_pow_left hp_k s'
  exact le_of_pow_mul_bounds (pow_pos (by positivity) _) (pow_pos hs'_pos _) h2_le_p hmain hm_pow

/-- **Per-`k` space lower bound `S = Ω(m / (k ^ 2 * 256 ^ k))`** for general non-oblivious `p`-way
branching programs recognizing the `k`-indexed code `reedSolomonCode p m (m - m / (16 * 256 ^ k))`
in time `T ≤ k * m` and size `P.size ≤ 2 ^ S`. Because the code dimension depends on `k`, this is
a per-`k` family bound rather than a tradeoff curve for a fixed code (see
`cauchyQuadForm_timeSpace_space_lower_bound` for a fixed-problem statement). -/
theorem reedSolomonCode_timeSpace_space_lower_bound {p m T k S : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hp_k : 2 * (32 * 256 ^ k) ^ 2 ≤ p) (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    m / (16 * 256 ^ k) ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 := by
  have hexp := reedSolomonCode_timeSpace_exp_lower_bound hmp hp_k hk hm_k hm_s P hrun hT hP
  have h2pow : 2 ^ (m / (16 * 256 ^ k)) ≤ 2 ^ ((32 * k ^ 2 + 1) * S + 32 * k ^ 2) := by
    calc 2 ^ (m / (16 * 256 ^ k))
        ≤ P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) := hexp
      _ ≤ (2 ^ S) ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hS _)
      _ = 2 ^ (S * (32 * k ^ 2 + 1) + 32 * k ^ 2) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ ((32 * k ^ 2 + 1) * S + 32 * k ^ 2) := by ring_nf
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow

/-- **Per-`k` logarithmic form of the `k`-indexed Reed–Solomon code family bound**: for a given
`k ≥ 1`, if `P : BranchingProgram (Fin m) (ZMod p)` recognizes the `k`-dependent code
`reedSolomonCode p m (m - m / (16 * 256 ^ k))` in time `T ≤ k * m` and size `P.size ≤ 2 ^ S`, then
`Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11`.

Because the code dimension depends on `k`, a fixed Reed–Solomon code satisfies the hypotheses (in
particular `hm_s` and `hP`) for at most one `k`, so this does **not** give a fixed-problem
`T = Ω(m * log (m / (S + 1)))` tradeoff curve. For a genuine `k`-independent fixed-problem
logarithmic tradeoff in this module, see `cauchyQuadForm_timeSpace_log_lower_bound`. -/
theorem reedSolomonCodeFamily_timeSpace_log_lower_bound {p m T k S : ℕ} [Fact p.Prime]
    (hmp : m ≤ p) (hp_k : 2 * (32 * 256 ^ k) ^ 2 ≤ p) (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = true ↔ x ∈ reedSolomonCode p m (m - m / (16 * 256 ^ k))) :
    Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11 :=
  nat_log_div_le_of_space_bound (by omega : (0 : ℕ) ≤ 3)
    (reedSolomonCode_timeSpace_space_lower_bound hmp hp_k hk hm_k hm_s P hrun hT hS hP)

/-! ### Section 4: Lindsey's lemma over `ZMod p`, Cauchy matrices, and `𝔽_p` quadratic forms -/

end Cslib.BranchingPrograms

namespace Matrix

open Finset

section ZModLindsey

variable {p : ℕ} {α β : Type*}

/-- Additive character `z ↦ exp (2πi · z.val / p)` on `ZMod p` for `p ≠ 0`, defined via Mathlib's
`AddChar.zmodChar` at `Complex.exp (2 * π * I / p)`. -/
noncomputable def zmodChar (p : ℕ) [NeZero p] (z : ZMod p) : ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one z

theorem zmodChar_eq_exp (p : ℕ) [NeZero p] (z : ZMod p) :
    zmodChar p z = Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (p : ℂ)) := by
  rw [zmodChar, AddChar.zmodChar_apply, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem zmodChar_zero (p : ℕ) [NeZero p] : zmodChar p 0 = 1 :=
  AddChar.map_zero_eq_one _

theorem zmodChar_add [NeZero p] (a b : ZMod p) :
    zmodChar p (a + b) = zmodChar p a * zmodChar p b :=
  AddChar.map_add_eq_mul _ a b

theorem norm_zmodChar (p : ℕ) [NeZero p] (a : ZMod p) : ‖zmodChar p a‖ = 1 := by
  rw [zmodChar, AddChar.zmodChar_apply, norm_pow,
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).norm'_eq_one (NeZero.ne p), one_pow]

theorem zmodChar_neg [NeZero p] (a : ZMod p) :
    zmodChar p (-a) = starRingEnd ℂ (zmodChar p a) := by
  rw [zmodChar, AddChar.map_neg_eq_inv, ← zmodChar, Complex.inv_eq_conj (norm_zmodChar p a)]

theorem zmodChar_ne_one [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    zmodChar p a ≠ 1 :=
  ((AddChar.zmodChar_primitive_of_primitive_root p
    (Complex.isPrimitiveRoot_exp p (NeZero.ne p))).zmod_char_eq_one_iff p a).not.mpr ha

/-- Single-coordinate character orthogonality on `ZMod p`. -/
theorem sum_zmodChar [NeZero p] (c : ZMod p) :
    ∑ a : ZMod p, zmodChar p (a * c) = if c = 0 then (p : ℂ) else 0 := by
  simpa only [zmodChar, mul_comm _ c, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift c
      (AddChar.zmodChar_primitive_of_primitive_root p
        (Complex.isPrimitiveRoot_exp p (NeZero.ne p)))

/-- Vector character orthogonality over `ZMod p`. -/
private theorem sum_zmodChar_dotProduct [Fact p.Prime] [Fintype α] [DecidableEq α]
    (v : α → ZMod p) :
    ∑ u : α → ZMod p, zmodChar p (u ⬝ᵥ v) =
      if v = 0 then ((p : ℂ) ^ Fintype.card α) else 0 := by
  split_ifs with hv
  · subst hv
    simp [zmodChar_zero, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    set S := ∑ u : α → ZMod p, zmodChar p (u ⬝ᵥ v)
    let δ : α → ZMod p := Pi.single i (1 : ZMod p)
    have hshift : zmodChar p (v i) * S = S := by
      have h1 : zmodChar p (v i) * S = ∑ u : α → ZMod p, zmodChar p ((u + δ) ⬝ᵥ v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← zmodChar_add, add_dotProduct]
        have hδ : δ ⬝ᵥ v = v i := by simp [δ, single_dotProduct]
        rw [hδ, add_comm]
      have h2 : ∑ u : α → ZMod p, zmodChar p ((u + δ) ⬝ᵥ v) = S := by
        dsimp only [S]
        refine Finset.sum_bij (fun u _ => u + δ) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun w _ => ⟨w - δ, mem_univ _, sub_add_cancel w δ⟩)
          (fun _ _ => rfl)
      exact h1.trans h2
    have hne : zmodChar p (v i) - 1 ≠ 0 := sub_ne_zero.mpr (zmodChar_ne_one hi)
    have h0 : (zmodChar p (v i) - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left hne

/-- Fiber size of `B *ᵥ ·` over `ZMod p`. -/
private theorem card_ker_mul_pow_rank_zmod [Fact p.Prime] [Fintype α] [Fintype β] [DecidableEq β]
    (B : Matrix α β (ZMod p)) :
    #{z : β → ZMod p | B *ᵥ z = 0} * p ^ B.rank = p ^ Fintype.card β := by
  classical
  have hker : #{z : β → ZMod p | B *ᵥ z = 0} = Fintype.card (LinearMap.ker B.mulVecLin) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
  have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  rw [hker, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, ← Matrix.finrank_range_mulVecLin,
    ← pow_add, ← hrn, add_comm]

private theorem card_filter_mulVec_eq_zmod [Fact p.Prime] [Fintype α] [Fintype β] [DecidableEq β]
    (B : Matrix α β (ZMod p)) (q : β → ZMod p) :
    #{z : β → ZMod p | B *ᵥ z = B *ᵥ q} = #{z : β → ZMod p | B *ᵥ z = 0} :=
  Finset.card_bij' (fun z _ => z - q) (fun z _ => z + q)
    (fun _ hz => by simp_all [mulVec_sub])
    (fun _ hz => by simp_all [mulVec_add])
    (fun _ _ => by simp) fun _ _ => by simp

/-- Character-orthogonality expansion of `∑ u, ‖∑ v ∈ V, h v * e(u ⬝ᵥ B *ᵥ v)‖ ^ 2`. -/
private theorem sum_sq_norm_bilinear_zmod_eq [Fact p.Prime] [Fintype α] [DecidableEq α]
    [Fintype β] (B : Matrix α β (ZMod p)) (V : Finset (β → ZMod p)) (h : (β → ZMod p) → ℂ) :
    ((∑ u : α → ZMod p, ‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') *
        (if B *ᵥ (v - v') = 0 then ((p : ℂ) ^ Fintype.card α) else 0) := by
  classical
  have hterm (u : α → ZMod p) :
      ((‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
        ∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') * zmodChar p (u ⬝ᵥ B *ᵥ (v - v')) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sum, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [← zmodChar_neg, mulVec_sub, dotProduct_sub, sub_eq_add_neg, zmodChar_add]
    ring
  calc ((∑ u : α → ZMod p, ‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : α → ZMod p, ((‖∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          rfl
    _ = ∑ u : α → ZMod p, ∑ v ∈ V, ∑ v' ∈ V,
          h v * starRingEnd ℂ (h v') * zmodChar p (u ⬝ᵥ B *ᵥ (v - v')) :=
        Fintype.sum_congr _ _ hterm
    _ = ∑ v ∈ V, ∑ v' ∈ V, ∑ u : α → ZMod p,
          h v * starRingEnd ℂ (h v') * zmodChar p (u ⬝ᵥ B *ᵥ (v - v')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') *
          ∑ u : α → ZMod p, zmodChar p (u ⬝ᵥ B *ᵥ (v - v')) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [sum_zmodChar_dotProduct]

/-- **Lindsey's lemma over `ZMod p`** (`p` prime): for any matrix `B : Matrix α β (ZMod p)`, subsets
`U ⊆ (α → ZMod p)` and `V ⊆ (β → ZMod p)`, and unit-bounded complex weights `g, h`,
`‖∑ u ∈ U, ∑ v ∈ V, g u * h v * e(u ⬝ᵥ B *ᵥ v)‖ ^ 2 * p ^ B.rank ≤`
`|U| * |V| * p ^ |α| * p ^ |β|`. -/
theorem sq_norm_sum_bilinear_zmod_mul_pow_rank_le [Fact p.Prime] [Fintype α] [Fintype β]
    (B : Matrix α β (ZMod p)) (U : Finset (α → ZMod p)) (V : Finset (β → ZMod p))
    (g : (α → ZMod p) → ℂ) (h : (β → ZMod p) → ℂ)
    (hg : ∀ u, ‖g u‖ ≤ 1) (hh : ∀ v, ‖h v‖ ≤ 1) :
    ‖∑ u ∈ U, ∑ v ∈ V, g u * h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 * (p : ℝ) ^ B.rank ≤
      (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ Fintype.card α * (p : ℝ) ^ Fintype.card β := by
  classical
  let H : (α → ZMod p) → ℂ := fun u => ∑ v ∈ V, h v * zmodChar p (u ⬝ᵥ B *ᵥ v)
  have hstep1 :
      ‖∑ u ∈ U, ∑ v ∈ V, g u * h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 ≤
        (#U : ℝ) * ∑ u : α → ZMod p, ‖H u‖ ^ 2 := by
    have hrew : (∑ u ∈ U, ∑ v ∈ V, g u * h v * zmodChar p (u ⬝ᵥ B *ᵥ v)) =
        ∑ u ∈ U, g u * H u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hrew]
    have htri : ‖∑ u ∈ U, g u * H u‖ ≤ ∑ u ∈ U, ‖H u‖ := by
      calc ‖∑ u ∈ U, g u * H u‖ ≤ ∑ u ∈ U, ‖g u * H u‖ := norm_sum_le U _
        _ = ∑ u ∈ U, ‖g u‖ * ‖H u‖ := by simp
        _ ≤ ∑ u ∈ U, 1 * ‖H u‖ := Finset.sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_right (hg u) (norm_nonneg _)
        _ = ∑ u ∈ U, ‖H u‖ := by simp
    have hcs : (∑ u ∈ U, ‖H u‖) ^ 2 ≤ (#U : ℝ) * ∑ u ∈ U, ‖H u‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun u => ‖H u‖)
    calc ‖∑ u ∈ U, g u * H u‖ ^ 2 ≤ (∑ u ∈ U, ‖H u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (#U : ℝ) * ∑ u ∈ U, ‖H u‖ ^ 2 := hcs
      _ ≤ (#U : ℝ) * ∑ u : α → ZMod p, ‖H u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => sq_nonneg _)
            (Nat.cast_nonneg _)
  have hsumH_le :
      (∑ u : α → ZMod p, ‖H u‖ ^ 2) ≤
        (#V : ℝ) * (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ Fintype.card α := by
    have hre : ∑ u : α → ZMod p, ‖H u‖ ^ 2 = ‖((∑ u : α → ZMod p, ‖H u‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hre, sum_sq_norm_bilinear_zmod_eq B V h]
    calc ‖∑ v ∈ V, ∑ v' ∈ V, h v * starRingEnd ℂ (h v') *
            (if B *ᵥ (v - v') = 0 then ((p : ℂ) ^ Fintype.card α) else 0)‖
        ≤ ∑ v ∈ V, ‖∑ v' ∈ V, h v * starRingEnd ℂ (h v') *
            (if B *ᵥ (v - v') = 0 then ((p : ℂ) ^ Fintype.card α) else 0)‖ := norm_sum_le V _
      _ ≤ ∑ v ∈ V, ∑ v' ∈ V, ‖h v * starRingEnd ℂ (h v') *
            (if B *ᵥ (v - v') = 0 then ((p : ℂ) ^ Fintype.card α) else 0)‖ :=
          Finset.sum_le_sum fun v _ => norm_sum_le V _
      _ ≤ ∑ v ∈ V, ∑ v' ∈ V, (if B *ᵥ v' = B *ᵥ v then (p : ℝ) ^ Fintype.card α else 0) := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun v' _ => ?_
          have heq : B *ᵥ (v - v') = 0 ↔ B *ᵥ v' = B *ᵥ v := by
            rw [mulVec_sub, sub_eq_zero, eq_comm]
          by_cases h0 : B *ᵥ v' = B *ᵥ v
          · rw [ite_eq_left (heq.mpr h0), ite_eq_left h0, norm_mul, norm_mul, Complex.norm_conj,
              norm_pow, Complex.norm_natCast]
            have h1 : ‖h v‖ * ‖h v'‖ ≤ 1 :=
              (mul_le_mul (hh v) (hh v') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) (Fintype.card α)]
          · rw [ite_eq_right (mt heq.mp h0), ite_eq_right h0, mul_zero, norm_zero]
      _ ≤ ∑ v ∈ V, (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ Fintype.card α := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show (V.filter fun v' => B *ᵥ v' = B *ᵥ v).card ≤
              #{z : β → ZMod p | B *ᵥ z = 0} by
            rw [← card_filter_mulVec_eq_zmod B v]
            exact card_le_card fun v' hv' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv').2⟩)
      _ = (#V : ℝ) * (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ Fintype.card α := by
          simp [mul_assoc]
  have hker_r :
      (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ B.rank = (p : ℝ) ^ Fintype.card β := by
    exact_mod_cast card_ker_mul_pow_rank_zmod B
  calc ‖∑ u ∈ U, ∑ v ∈ V, g u * h v * zmodChar p (u ⬝ᵥ B *ᵥ v)‖ ^ 2 * (p : ℝ) ^ B.rank
      ≤ ((#U : ℝ) * ∑ u : α → ZMod p, ‖H u‖ ^ 2) * (p : ℝ) ^ B.rank :=
        mul_le_mul_of_nonneg_right hstep1 (by positivity)
    _ ≤ ((#U : ℝ) * ((#V : ℝ) * (#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) *
          (p : ℝ) ^ Fintype.card α)) * (p : ℝ) ^ B.rank :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumH_le (Nat.cast_nonneg _))
          (by positivity)
    _ = (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ Fintype.card α *
          ((#{z : β → ZMod p | B *ᵥ z = 0} : ℝ) * (p : ℝ) ^ B.rank) := by ring
    _ = (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ Fintype.card α * (p : ℝ) ^ Fintype.card β := by
        rw [hker_r]

end ZModLindsey

end Matrix

namespace Cslib.BranchingPrograms

open Finset Matrix
open scoped BigOperators

/-- Zero-set Boolean decision problem of a quadratic form `x ⬝ᵥ Q *ᵥ x = 0` over `ZMod p`. -/
@[expose]
def quadFormZMod {p m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod p)) (x : Fin m → ZMod p) : Bool :=
  decide (x ⬝ᵥ Q *ᵥ x = 0)

/-- Scaling a matrix over a field by a nonzero scalar preserves its rank. -/
private theorem rank_smul_of_ne_zero {K : Type*} [Field K] {α β : Type*} [Finite β]
    {a : K} (ha : a ≠ 0) (M : Matrix α β K) : (a • M).rank = M.rank := by
  cases nonempty_fintype β
  have hrange : LinearMap.range (a • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, smul_mulVec]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨a • x, by rw [mulVec_smul]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨a⁻¹ • x, ?_⟩
      rw [mulVec_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, hrange]

/-- Bilinear symmetrization identity splitting `∑ i, ∑ k, u i * (Q i k + Q k i) * z k`. -/
private theorem sum_symm_bilinear_split {R : Type*} [CommRing R] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {m : ℕ} (Q : Matrix (Fin m) (Fin m) R)
    (f₁ : ι₁ → Fin m) (f₂ : ι₂ → Fin m) (u : ι₁ → R) (z : ι₂ → R) :
    ∑ i : ι₁, ∑ k : ι₂, u i * (Q (f₁ i) (f₂ k) + Q (f₂ k) (f₁ i)) * z k =
      (∑ i : ι₁, ∑ k : ι₂, u i * Q (f₁ i) (f₂ k) * z k) +
      (∑ k : ι₂, ∑ i : ι₁, z k * Q (f₂ k) (f₁ i) * u i) := by
  calc ∑ i : ι₁, ∑ k : ι₂, u i * (Q (f₁ i) (f₂ k) + Q (f₂ k) (f₁ i)) * z k
      = ∑ i : ι₁, ∑ k : ι₂, (u i * Q (f₁ i) (f₂ k) * z k + z k * Q (f₂ k) (f₁ i) * u i) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ i : ι₁, ∑ k : ι₂, u i * Q (f₁ i) (f₂ k) * z k) +
        (∑ i : ι₁, ∑ k : ι₂, z k * Q (f₂ k) (f₁ i) * u i) := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i : ι₁, ∑ k : ι₂, u i * Q (f₁ i) (f₂ k) * z k) +
        (∑ k : ι₂, ∑ i : ι₁, z k * Q (f₂ k) (f₁ i) * u i) := by
        congr 1
        exact Finset.sum_comm

/-- Three-block decomposition of a quadratic form `v ⬝ᵥ Q *ᵥ v` over `ZMod p` on a partition
`A ⊔ B ⊔ C` of `Fin m`. -/
private theorem quadFormZMod_three_block {p m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod p))
    (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (v : Fin m → ZMod p) (u : A → ZMod p) (w : B → ZMod p) (z : ↥(A ∪ B)ᶜ → ZMod p)
    (hvA : ∀ i : A, v i.val = u i) (hvB : ∀ j : B, v j.val = w j)
    (hvC : ∀ k : ↥(A ∪ B)ᶜ, v k.val = z k) :
    v ⬝ᵥ Q *ᵥ v =
      (∑ i : A, ∑ i' : A, u i * Q i.val i'.val * u i') +
      (∑ i : A, ∑ k : ↥(A ∪ B)ᶜ, u i * (Q i.val k.val + Q k.val i.val) * z k) +
      ((∑ j : B, ∑ j' : B, w j * Q j.val j'.val * w j') +
       (∑ j : B, ∑ k : ↥(A ∪ B)ᶜ, w j * (Q j.val k.val + Q k.val j.val) * z k) +
       (∑ k : ↥(A ∪ B)ᶜ, ∑ k' : ↥(A ∪ B)ᶜ, z k * Q k.val k'.val * z k')) +
      u ⬝ᵥ ((Q + Qᵀ).submatrix Subtype.val Subtype.val) *ᵥ w := by
  classical
  have hsplit (f : Fin m → ZMod p) :
      ∑ i : Fin m, f i = (∑ i : A, f i.val) + (∑ j : B, f j.val) + (∑ k : ↥(A ∪ B)ᶜ, f k.val) := by
    have hunion : (A ∪ B) ∪ (A ∪ B)ᶜ = univ := by
      ext i
      simp only [mem_union, mem_compl, mem_univ, iff_true]
      exact em _
    rw [← hunion, Finset.sum_union disjoint_compl_right, Finset.sum_union hAB,
      ← Finset.sum_coe_sort A, ← Finset.sum_coe_sort B, ← Finset.sum_coe_sort (A ∪ B)ᶜ]
  have hbilin :
      u ⬝ᵥ ((Q + Qᵀ).submatrix Subtype.val Subtype.val) *ᵥ w =
        (∑ i : A, ∑ j : B, u i * Q i.val j.val * w j) +
        (∑ j : B, ∑ i : A, w j * Q j.val i.val * u i) := by
    have hdot : u ⬝ᵥ ((Q + Qᵀ).submatrix Subtype.val Subtype.val) *ᵥ w =
        ∑ i : A, ∑ j : B, u i * (Q i.val j.val + Q j.val i.val) * w j := by
      simp only [dotProduct, mulVec, submatrix_apply, Matrix.add_apply, transpose_apply,
        Finset.mul_sum, mul_assoc]
    rw [hdot, sum_symm_bilinear_split Q Subtype.val Subtype.val u w]
  have h9 :
      v ⬝ᵥ Q *ᵥ v =
        ((∑ i : A, ∑ i' : A, u i * Q i.val i'.val * u i') +
         (∑ i : A, ∑ j : B, u i * Q i.val j.val * w j) +
         (∑ i : A, ∑ k : ↥(A ∪ B)ᶜ, u i * Q i.val k.val * z k)) +
        ((∑ j : B, ∑ i : A, w j * Q j.val i.val * u i) +
         (∑ j : B, ∑ j' : B, w j * Q j.val j'.val * w j') +
         (∑ j : B, ∑ k : ↥(A ∪ B)ᶜ, w j * Q j.val k.val * z k)) +
        ((∑ k : ↥(A ∪ B)ᶜ, ∑ i : A, z k * Q k.val i.val * u i) +
         (∑ k : ↥(A ∪ B)ᶜ, ∑ j : B, z k * Q k.val j.val * w j) +
         (∑ k : ↥(A ∪ B)ᶜ, ∑ k' : ↥(A ∪ B)ᶜ, z k * Q k.val k'.val * z k')) := by
    calc v ⬝ᵥ Q *ᵥ v = ∑ i : Fin m, ∑ j : Fin m, v i * Q i j * v j := by
          simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      _ = _ := by simp only [hsplit, Finset.sum_add_distrib, hvA, hvB, hvC]
  rw [h9, hbilin, sum_symm_bilinear_split Q Subtype.val Subtype.val u z,
    sum_symm_bilinear_split Q Subtype.val Subtype.val w z]
  ring

/-- Glue three coordinate assignments on disjoint `A, B : Finset (Fin m)` and `C = (A ∪ B)ᶜ`. -/
private def threeBlockGlue {α : Type*} {m : ℕ} (A B : Finset (Fin m)) [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ B)] (u : A → α) (w : B → α) (z : ↥(A ∪ B)ᶜ → α) : Fin m → α :=
  fun i =>
    if hA : i ∈ A then u ⟨i, hA⟩
    else if hB : i ∈ B then w ⟨i, hB⟩
    else z ⟨i, mem_compl.mpr (by simp [hA, hB])⟩

/-- Partition equivalence `(Fin m → α) ≃ ((A ∪ B)ᶜ → α) × (A → α) × (B → α)` for disjoint `A, B`. -/
private def threeBlockSplitEquiv {α : Type*} {m : ℕ} (A B : Finset (Fin m))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (hAB : Disjoint A B) :
    (Fin m → α) ≃ (↥(A ∪ B)ᶜ → α) × (A → α) × (B → α) where
  toFun x := (fun k => x k.val, fun i => x i.val, fun j => x j.val)
  invFun t := threeBlockGlue A B t.2.1 t.2.2 t.1
  left_inv x := funext fun i => by
    dsimp only [threeBlockGlue]
    split_ifs <;> rfl
  right_inv := fun ⟨z, u, w⟩ => by
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · have hk := mem_compl.mp k.property
      simp only [mem_union, not_or] at hk
      simp [threeBlockGlue, hk.1, hk.2]
    · simp [threeBlockGlue, i.property]
    · have hjA : j.val ∉ A := disjoint_right.mp hAB j.property
      simp [threeBlockGlue, hjA, j.property]

/-- Submatrix rank is bounded by both the row and column finset sizes. -/
private theorem rank_submatrix_le_cards {K : Type*} [Field K] {m : ℕ}
    {A B : Finset (Fin m)} (M : Matrix A B K) : M.rank ≤ #A ∧ M.rank ≤ #B := by
  refine ⟨?_, ?_⟩
  · have h := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rwa [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  · have h := LinearMap.finrank_range_le M.mulVecLin
    rwa [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

/-- Cauchy–Schwarz cancellation over the `p - 1` nonzero characters of `ZMod p`. -/
private theorem card_prod_mul_pow_le_of_erase_zero_char_bound {p : ℕ} [Fact p.Prime]
    {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (f : ZMod p → ℂ)
    (htotal : (p : ℂ) * (a : ℂ) * (b : ℂ) = (a : ℂ) * (b : ℂ) + ∑ x ∈ univ.erase 0, f x)
    (hbound : ∀ x ∈ univ.erase (0 : ZMod p), ‖f x‖ ^ 2 * r ≤ a * b * c) :
    a * b * r ≤ 4 * c := by
  classical
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have := (Fact.out : p.Prime).two_le
    cast_linarith
  have hcard_er_r : (((univ : Finset (ZMod p)).erase 0).card : ℝ) = (p : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_le]
    simp
  have hdiff : ((p : ℝ) - 1) * a * b ≤ ∑ x ∈ (univ : Finset (ZMod p)).erase 0, ‖f x‖ := by
    have h1 : ((((p : ℝ) - 1) * a * b : ℝ) : ℂ) = ∑ x ∈ univ.erase 0, f x := by
      push_cast
      linear_combination htotal
    calc ((p : ℝ) - 1) * a * b = ‖((((p : ℝ) - 1) * a * b : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖∑ x ∈ univ.erase 0, f x‖ := by rw [h1]
      _ ≤ _ := norm_sum_le _ _
  have hcs : (∑ x ∈ (univ : Finset (ZMod p)).erase 0, ‖f x‖) ^ 2 ≤
      ((p : ℝ) - 1) * ∑ x ∈ (univ : Finset (ZMod p)).erase 0, ‖f x‖ ^ 2 := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq ((univ : Finset (ZMod p)).erase 0)
      (fun _ => (1 : ℝ)) (fun x => ‖f x‖)
    have h1sum : (∑ _x ∈ (univ : Finset (ZMod p)).erase 0, (1 : ℝ) ^ 2) = (p : ℝ) - 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, hcard_er_r]
    simp only [one_mul] at hraw
    rwa [h1sum] at hraw
  have hsq : (((p : ℝ) - 1) * a * b) ^ 2 * r ≤ ((p : ℝ) - 1) ^ 2 * (a * b * c) := by
    calc (((p : ℝ) - 1) * a * b) ^ 2 * r
        ≤ (∑ x ∈ univ.erase 0, ‖f x‖) ^ 2 * r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiff 2) hr
      _ ≤ (((p : ℝ) - 1) * ∑ x ∈ univ.erase 0, ‖f x‖ ^ 2) * r :=
          mul_le_mul_of_nonneg_right hcs hr
      _ = ((p : ℝ) - 1) * ∑ x ∈ univ.erase 0, ‖f x‖ ^ 2 * r := by rw [mul_assoc, Finset.sum_mul]
      _ ≤ ((p : ℝ) - 1) * ∑ _x ∈ univ.erase 0, (a * b * c) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) hp_sub_pos.le
      _ = ((p : ℝ) - 1) ^ 2 * (a * b * c) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er_r]
          ring
  have hcancel : (a * b) ^ 2 * r ≤ a * b * c :=
    le_of_mul_le_mul_left (by linarith [hsq]) (pow_pos hp_sub_pos 2)
  by_cases hab : a * b = 0
  · rw [hab, zero_mul]
    linarith
  · have h1 : a * b * r ≤ c :=
      le_of_mul_le_mul_left (by linarith [hcancel]) (lt_of_le_of_ne (by positivity) (Ne.symm hab))
    linarith

/-- Slice-level Lindsey bound for a product set `U × V` contained in the zero set of a quadratic
form over `ZMod p` (`p` prime): `(#U * #V) * p ^ M.rank ≤ 4 * p ^ (|A| + |B|)`. -/
private theorem card_prod_mul_pow_rank_le_quadFormZMod {p m : ℕ} [Fact p.Prime]
    (Q : Matrix (Fin m) (Fin m) (ZMod p)) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (z : ↥(A ∪ B)ᶜ → ZMod p)
    (U : Finset (A → ZMod p)) (V : Finset (B → ZMod p))
    (hzero : ∀ u ∈ U, ∀ w ∈ V,
      (fun i : Fin m =>
        if hA : i ∈ A then u ⟨i, hA⟩
        else if hB : i ∈ B then w ⟨i, hB⟩
        else z ⟨i, mem_compl.mpr (by simp [hA, hB])⟩) ⬝ᵥ
      Q *ᵥ
      (fun i : Fin m =>
        if hA : i ∈ A then u ⟨i, hA⟩
        else if hB : i ∈ B then w ⟨i, hB⟩
        else z ⟨i, mem_compl.mpr (by simp [hA, hB])⟩) = 0) :
    (#U * #V) * p ^ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m)
      (Subtype.val : B → Fin m)).rank ≤ 4 * p ^ (#A + #B) := by
  classical
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  let qA : (A → ZMod p) → ZMod p := fun u =>
    (∑ i : A, ∑ i' : A, u i * Q i.val i'.val * u i') +
    (∑ i : A, ∑ k : ↥(A ∪ B)ᶜ, u i * (Q i.val k.val + Q k.val i.val) * z k)
  let qB : (B → ZMod p) → ZMod p := fun w =>
    (∑ j : B, ∑ j' : B, w j * Q j.val j'.val * w j') +
    (∑ j : B, ∑ k : ↥(A ∪ B)ᶜ, w j * (Q j.val k.val + Q k.val j.val) * z k) +
    (∑ k : ↥(A ∪ B)ᶜ, ∑ k' : ↥(A ∪ B)ᶜ, z k * Q k.val k'.val * z k')
  have hdecomp (u : A → ZMod p) (hu : u ∈ U) (w : B → ZMod p) (hw : w ∈ V) :
      qA u + qB w + u ⬝ᵥ M *ᵥ w = 0 := by
    have h0 := hzero u hu w hw
    rw [quadFormZMod_three_block Q A B hAB _ u w z
      (fun i => by simp [i.property])
      (fun j => by simp [disjoint_right.mp hAB j.property, j.property])
      (fun k => by
        have hk := mem_compl.mp k.property
        simp only [mem_union, not_or] at hk
        simp [hk.1, hk.2])] at h0
    exact h0
  let f (a : ZMod p) : ℂ := ∑ u ∈ U, ∑ w ∈ V,
    Matrix.zmodChar p (a * qA u) * Matrix.zmodChar p (a * qB w) *
      Matrix.zmodChar p (u ⬝ᵥ (a • M) *ᵥ w)
  have hchar_total : ((p : ℂ) * ((#U : ℝ) : ℂ) * ((#V : ℝ) : ℂ)) =
      (((#U : ℝ) : ℂ) * ((#V : ℝ) : ℂ)) + ∑ a ∈ (univ : Finset (ZMod p)).erase 0, f a := by
    have hsum_all :
        ∑ a : ZMod p, ∑ u ∈ U, ∑ w ∈ V,
          Matrix.zmodChar p (a * (qA u + qB w + u ⬝ᵥ M *ᵥ w)) =
        (p : ℂ) * (#U : ℂ) * (#V : ℂ) := by
      calc ∑ a : ZMod p, ∑ u ∈ U, ∑ w ∈ V,
            Matrix.zmodChar p (a * (qA u + qB w + u ⬝ᵥ M *ᵥ w))
          = ∑ _a : ZMod p, ∑ _u ∈ U, ∑ _w ∈ V, (1 : ℂ) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun u hu =>
              Finset.sum_congr rfl fun w hw => by rw [hdecomp u hu w hw, mul_zero,
                Matrix.zmodChar_zero]
        _ = (p : ℂ) * (#U : ℂ) * (#V : ℂ) := by
            simp [ZMod.card]
            ring
    simp only [Complex.ofReal_natCast]
    rw [← hsum_all, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    congr 1
    · simp [Matrix.zmodChar_zero]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun w _ => ?_
      rw [mul_add, mul_add, Matrix.zmodChar_add, Matrix.zmodChar_add, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
  have hbound : ∀ a ∈ (univ : Finset (ZMod p)).erase 0,
      ‖f a‖ ^ 2 * (p : ℝ) ^ M.rank ≤ (#U : ℝ) * (#V : ℝ) * (p : ℝ) ^ (#A + #B) := fun a ha => by
    have hL := Matrix.sq_norm_sum_bilinear_zmod_mul_pow_rank_le (a • M) U V
      (fun u => Matrix.zmodChar p (a * qA u)) (fun w => Matrix.zmodChar p (a * qB w))
      (fun _ => (Matrix.norm_zmodChar p _).le) (fun _ => (Matrix.norm_zmodChar p _).le)
    rw [rank_smul_of_ne_zero (mem_erase.mp ha).1 M, Fintype.card_coe, Fintype.card_coe] at hL
    rw [pow_add]
    linarith
  have hreal := card_prod_mul_pow_le_of_erase_zero_char_bound
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity) f hchar_total hbound
  exact_mod_cast hreal

/-- **Balanced rectangle bound for quadratic forms over `ZMod p`**: if a balanced `s`-rectangle
`R : BalancedRectangle m (ZMod p) s` (`p` prime) is contained in `{x | quadFormZMod Q x = true}`,
then `R.toSet.ncard * p ^ ((Q + Qᵀ).blockRank R.left R.right) ≤ 4 * p ^ m`. -/
theorem BalancedRectangle.card_mul_pow_blockRank_le_of_subset_quadFormZMod
    {p m s : ℕ} [Fact p.Prime] (Q : Matrix (Fin m) (Fin m) (ZMod p))
    (R : BalancedRectangle m (ZMod p) s)
    (hsub : R.toSet ⊆ {x | quadFormZMod Q x = true}) :
    R.toSet.ncard *
      p ^ ((Q + Qᵀ).blockRank (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m))) ≤ 4 * p ^ m := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  set A := R.left
  set B := R.right
  set C : Finset (Fin m) := (A ∪ B)ᶜ
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  have hrank : M.rank = (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)) :=
    ((Q + Qᵀ).blockRank_eq_rank (↑A : Set (Fin m)) (↑B : Set (Fin m))).symm
  let glue := threeBlockGlue (α := ZMod p) A B
  let splitEquiv := threeBlockSplitEquiv (α := ZMod p) A B R.disjoint
  let Uz (z : C → ZMod p) : Finset (A → ZMod p) :=
    univ.filter fun u => R.predLeft (glue u 0 z)
  let Vz (z : C → ZMod p) : Finset (B → ZMod p) :=
    univ.filter fun w => R.predRight (glue 0 w z)
  have hmem_iff (z : C → ZMod p) (u : A → ZMod p) (w : B → ZMod p) :
      glue u w z ∈ R.toSet ↔ u ∈ Uz z ∧ w ∈ Vz z := by
    simp only [BalancedRectangle.toSet, Set.mem_ofPred_eq, Uz, Vz, mem_filter, mem_univ, true_and]
    have hL_eq : ∀ i ∉ R.right, glue u w z i = glue u 0 z i := fun i hi => by
      have hiB : i ∉ B := hi
      by_cases hA : i ∈ A <;> simp [glue, threeBlockGlue, hA, hiB]
    have hR_eq : ∀ i ∉ R.left, glue u w z i = glue 0 w z i := fun i hi => by
      have hiA : i ∉ A := hi
      simp [glue, threeBlockGlue, hiA]
    constructor
    · rintro ⟨hL, hR⟩
      exact ⟨(R.indepLeft _ _ hL_eq).mp hL, (R.indepRight _ _ hR_eq).mp hR⟩
    · rintro ⟨hL, hR⟩
      exact ⟨(R.indepLeft _ _ hL_eq).mpr hL, (R.indepRight _ _ hR_eq).mpr hR⟩
  have hcard_R : R.toSet.toFinset.card = ∑ z : C → ZMod p, (Uz z).card * (Vz z).card := by
    calc R.toSet.toFinset.card
        = (univ.filter fun t : (C → ZMod p) × (A → ZMod p) × (B → ZMod p) =>
            splitEquiv.symm t ∈ R.toSet).card := by
          refine Finset.card_bij (fun x _ => splitEquiv x) ?_ ?_ ?_
          · intro x hx
            rw [mem_filter]
            exact ⟨mem_univ _, by simpa using (Set.mem_toFinset).mp hx⟩
          · intro _ _ _ _ h
            exact splitEquiv.injective h
          · intro t ht
            exact ⟨splitEquiv.symm t, (Set.mem_toFinset).mpr (mem_filter.mp ht).2,
              splitEquiv.apply_symm_apply t⟩
      _ = ∑ z : C → ZMod p, (Uz z).card * (Vz z).card := by
          simp only [Finset.card_filter, Fintype.sum_prod_type]
          refine Fintype.sum_congr _ _ fun z => ?_
          calc ∑ u : A → ZMod p, ∑ w : B → ZMod p, (if glue u w z ∈ R.toSet then 1 else 0)
              = ∑ u : A → ZMod p, ∑ w : B → ZMod p,
                  (if u ∈ Uz z then 1 else 0) * (if w ∈ Vz z then 1 else 0) :=
                Fintype.sum_congr _ _ fun u => Fintype.sum_congr _ _ fun w => by
                  rw [hmem_iff]
                  split_ifs <;> simp_all
            _ = (∑ u : A → ZMod p, if u ∈ Uz z then 1 else 0) *
                  (∑ w : B → ZMod p, if w ∈ Vz z then 1 else 0) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
            _ = (Uz z).card * (Vz z).card := by
                rw [← Finset.card_filter, ← Finset.card_filter]
                congr 1 <;> (congr 1; ext _; simp)
  have hslice (z : C → ZMod p) : (Uz z).card * (Vz z).card * p ^ M.rank ≤ 4 * p ^ (#A + #B) :=
    card_prod_mul_pow_rank_le_quadFormZMod Q A B R.disjoint z (Uz z) (Vz z) fun u hu w hw => by
      have hq := hsub ((hmem_iff z u w).mpr ⟨hu, hw⟩)
      simp only [Set.mem_ofPred_eq, quadFormZMod, decide_eq_true_eq] at hq
      exact hq
  have hcardC : #C + (#A + #B) = m := by
    have h1 := card_compl_add_card (A ∪ B)
    change #C + #(A ∪ B) = Fintype.card (Fin m) at h1
    rw [card_union_of_disjoint R.disjoint, Fintype.card_fin] at h1
    exact h1
  rw [← hrank, hcard_R, Finset.sum_mul]
  calc ∑ z : C → ZMod p, (Uz z).card * (Vz z).card * p ^ M.rank
      ≤ ∑ _z : C → ZMod p, 4 * p ^ (#A + #B) := Finset.sum_le_sum fun z _ => hslice z
    _ = p ^ #C * (4 * p ^ (#A + #B)) := by simp [Fintype.card_pi, ZMod.card]
    _ = 4 * p ^ (#C + (#A + #B)) := by
        rw [pow_add]
        ring
    _ = 4 * p ^ m := by rw [hcardC]

/-- Gauss-sum decay for any quadratic form `Q` over `ZMod p` whose symmetrization `Q + Qᵀ` has a
disjoint block `(A, B)` of rank at least `4`: `‖∑ x, e(a * xᵀ Q x)‖ ≤ p ^ (m - 2)` for `a ≠ 0`. -/
private theorem norm_gaussSum_quadFormZMod_le {p m : ℕ} [Fact p.Prime]
    (Q : Matrix (Fin m) (Fin m) (ZMod p)) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (hM_rank : 4 ≤ ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m)).rank)
    {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x : Fin m → ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))‖ ≤ (p : ℝ) ^ (m - 2) := by
  classical
  set C : Finset (Fin m) := (A ∪ B)ᶜ
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  let glue := threeBlockGlue (α := ZMod p) A B
  let splitEquiv := (threeBlockSplitEquiv (α := ZMod p) A B hAB).symm
  have hcardC : #C + (#A + #B) = m := by
    have h1 := card_compl_add_card (A ∪ B)
    change #C + #(A ∪ B) = Fintype.card (Fin m) at h1
    rw [card_union_of_disjoint hAB, Fintype.card_fin] at h1
    exact h1
  have hrew :
      ∑ x : Fin m → ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x)) =
        ∑ z : C → ZMod p, ∑ u : A → ZMod p, ∑ w : B → ZMod p,
          Matrix.zmodChar p (a * (glue u w z ⬝ᵥ Q *ᵥ glue u w z)) := by
    rw [← Equiv.sum_comp splitEquiv (fun x => Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hrew]
  have hslice_norm (z : C → ZMod p) :
      ‖∑ u : A → ZMod p, ∑ w : B → ZMod p,
        Matrix.zmodChar p (a * (glue u w z ⬝ᵥ Q *ᵥ glue u w z))‖ ^ 2 * (p : ℝ) ^ 4 ≤
      ((p : ℝ) ^ (#A + #B)) ^ 2 := by
    let qA : (A → ZMod p) → ZMod p := fun u =>
      (∑ i : A, ∑ i' : A, u i * Q i.val i'.val * u i') +
      (∑ i : A, ∑ k : C, u i * (Q i.val k.val + Q k.val i.val) * z k)
    let qB : (B → ZMod p) → ZMod p := fun w =>
      (∑ j : B, ∑ j' : B, w j * Q j.val j'.val * w j') +
      (∑ j : B, ∑ k : C, w j * (Q j.val k.val + Q k.val j.val) * z k) +
      (∑ k : C, ∑ k' : C, z k * Q k.val k'.val * z k')
    have hfactor :
        (∑ u : A → ZMod p, ∑ w : B → ZMod p,
          Matrix.zmodChar p (a * (glue u w z ⬝ᵥ Q *ᵥ glue u w z))) =
        ∑ u ∈ (univ : Finset (A → ZMod p)), ∑ w ∈ (univ : Finset (B → ZMod p)),
          Matrix.zmodChar p (a * qA u) * Matrix.zmodChar p (a * qB w) *
            Matrix.zmodChar p (u ⬝ᵥ (a • M) *ᵥ w) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [quadFormZMod_three_block Q A B hAB _ u w z
        (fun i => by simp [glue, threeBlockGlue, i.property])
        (fun j => by simp [glue, threeBlockGlue, disjoint_right.mp hAB j.property, j.property])
        (fun k => by
          have hk := mem_compl.mp k.property
          simp only [mem_union, not_or] at hk
          simp [glue, threeBlockGlue, hk.1, hk.2])]
      rw [mul_add, mul_add, Matrix.zmodChar_add, Matrix.zmodChar_add, smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    rw [hfactor]
    have hL := Matrix.sq_norm_sum_bilinear_zmod_mul_pow_rank_le (a • M) univ univ
      (fun u => Matrix.zmodChar p (a * qA u)) (fun w => Matrix.zmodChar p (a * qB w))
      (fun _ => (Matrix.norm_zmodChar p _).le) (fun _ => (Matrix.norm_zmodChar p _).le)
    rw [rank_smul_of_ne_zero ha M] at hL
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hcardU : (#(univ : Finset (A → ZMod p)) : ℝ) = (p : ℝ) ^ #A := by
      simp [Fintype.card_pi, ZMod.card]
    have hcardV : (#(univ : Finset (B → ZMod p)) : ℝ) = (p : ℝ) ^ #B := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcardU, hcardV, Fintype.card_coe, Fintype.card_coe] at hL
    calc _ ^ 2 * (p : ℝ) ^ 4
        ≤ _ ^ 2 * (p : ℝ) ^ M.rank :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 hM_rank) (sq_nonneg _)
      _ ≤ (p : ℝ) ^ #A * (p : ℝ) ^ #B * (p : ℝ) ^ #A * (p : ℝ) ^ #B := hL
      _ = ((p : ℝ) ^ (#A + #B)) ^ 2 := by
          rw [pow_add]
          ring
  obtain ⟨hA_ge, hB_ge⟩ := rank_submatrix_le_cards M
  have hAB_ge4 : 4 ≤ #A + #B := by omega
  have hslice_le (z : C → ZMod p) :
      ‖∑ u : A → ZMod p, ∑ w : B → ZMod p,
        Matrix.zmodChar p (a * (glue u w z ⬝ᵥ Q *ᵥ glue u w z))‖ ≤ (p : ℝ) ^ (#A + #B - 2) := by
    have hpos4 : (0 : ℝ) < (p : ℝ) ^ 4 := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos 4
    have hpow_eq : ((p : ℝ) ^ (#A + #B - 2)) ^ 2 * (p : ℝ) ^ 4 = ((p : ℝ) ^ (#A + #B)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    have hsq := le_of_mul_le_mul_right ((hslice_norm z).trans hpow_eq.symm.le) hpos4
    nlinarith [norm_nonneg (∑ u : A → ZMod p, ∑ w : B → ZMod p,
      Matrix.zmodChar p (a * (glue u w z ⬝ᵥ Q *ᵥ glue u w z))),
      pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) (#A + #B - 2)]
  calc ‖∑ z : C → ZMod p, ∑ u : A → ZMod p, ∑ w : B → ZMod p,
          Matrix.zmodChar p (a * (glue u w z ⬝ᵥ Q *ᵥ glue u w z))‖
      ≤ ∑ z : C → ZMod p, ‖∑ u : A → ZMod p, ∑ w : B → ZMod p,
          Matrix.zmodChar p (a * (glue u w z ⬝ᵥ Q *ᵥ glue u w z))‖ := norm_sum_le univ _
    _ ≤ ∑ _z : C → ZMod p, (p : ℝ) ^ (#A + #B - 2) := Finset.sum_le_sum fun z _ => hslice_le z
    _ = (p : ℝ) ^ #C * (p : ℝ) ^ (#A + #B - 2) := by simp [Fintype.card_pi, ZMod.card]
    _ = (p : ℝ) ^ (#C + (#A + #B - 2)) := (pow_add _ _ _).symm
    _ = (p : ℝ) ^ (m - 2) := by
        congr 1
        omega

/-- Lower bound on the zero-set size of a quadratic form over `ZMod p` (`p` prime): if `Q + Qᵀ` has
a disjoint block `(A, B)` of rank at least `4`, then
`p ^ (m - 1) ≤ 2 * #{x | quadFormZMod Q x = true}`. -/
theorem card_quadFormZMod_true_ge {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (Q : Matrix (Fin m) (Fin m) (ZMod p)) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (hrank : 4 ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m))) :
    p ^ (m - 1) ≤ 2 * #{x : Fin m → ZMod p | quadFormZMod Q x = true} := by
  classical
  set C : Finset (Fin m) := (A ∪ B)ᶜ
  set M : Matrix A B (ZMod p) := (Q + Qᵀ).submatrix Subtype.val Subtype.val
  have hM_rank : 4 ≤ M.rank := by
    have heq : M.rank = (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)) :=
      ((Q + Qᵀ).blockRank_eq_rank (↑A : Set (Fin m)) (↑B : Set (Fin m))).symm
    exact heq ▸ hrank
  have hcardC : #C + (#A + #B) = m := by
    have h1 := card_compl_add_card (A ∪ B)
    change #C + #(A ∪ B) = Fintype.card (Fin m) at h1
    rw [card_union_of_disjoint hAB, Fintype.card_fin] at h1
    exact h1
  obtain ⟨hA_ge, hB_ge⟩ := rank_submatrix_le_cards M
  have hm_ge4 : 4 ≤ m := by omega
  have hchar_count :
      ((p : ℂ) * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℂ)) =
        (p : ℂ) ^ m + ∑ a ∈ (univ : Finset (ZMod p)).erase 0,
          ∑ x : Fin m → ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x)) := by
    have h1 :
        ∑ x : Fin m → ZMod p, ∑ a : ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x)) =
          (p : ℂ) * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℂ) := by
      calc ∑ x : Fin m → ZMod p, ∑ a : ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))
          = ∑ x : Fin m → ZMod p, if x ⬝ᵥ Q *ᵥ x = 0 then (p : ℂ) else 0 :=
            Fintype.sum_congr _ _ fun x => Matrix.sum_zmodChar (x ⬝ᵥ Q *ᵥ x)
        _ = (p : ℂ) * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℂ) := by
            simp only [quadFormZMod, decide_eq_true_eq, ← Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul, mul_comm]
    rw [← h1, Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    congr 1
    simp [Matrix.zmodChar_zero, Fintype.card_pi, ZMod.card]
  have herr : ‖∑ a ∈ (univ : Finset (ZMod p)).erase 0,
      ∑ x : Fin m → ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))‖ ≤
      ((p : ℝ) - 1) * (p : ℝ) ^ (m - 2) := by
    have hcard_er : (((univ : Finset (ZMod p)).erase 0).card : ℝ) = (p : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
        Nat.cast_sub (Fact.out : p.Prime).one_le]
      simp
    calc _ ≤ ∑ a ∈ (univ : Finset (ZMod p)).erase 0,
              ‖∑ x : Fin m → ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ (univ : Finset (ZMod p)).erase 0, (p : ℝ) ^ (m - 2) :=
          Finset.sum_le_sum fun a ha =>
            norm_gaussSum_quadFormZMod_le Q A B hAB hM_rank (mem_erase.mp ha).1
      _ = ((p : ℝ) - 1) * (p : ℝ) ^ (m - 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_er]
  have hre : ((p : ℝ) * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℝ)) =
      (p : ℝ) ^ m + (∑ a ∈ (univ : Finset (ZMod p)).erase 0,
        ∑ x : Fin m → ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))).re := by
    have hpow_re : (((p : ℂ) ^ m).re) = (p : ℝ) ^ m := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [hpow_re] using congrArg Complex.re hchar_count
  have hre_ge : -(((p : ℝ) - 1) * (p : ℝ) ^ (m - 2)) ≤
      (∑ a ∈ (univ : Finset (ZMod p)).erase 0,
        ∑ x : Fin m → ZMod p, Matrix.zmodChar p (a * (x ⬝ᵥ Q *ᵥ x))).re := by
    linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans herr)]
  have hpow_m : (p : ℝ) ^ m = (p : ℝ) * (p : ℝ) * (p : ℝ) ^ (m - 2) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add, pow_two]
    ring
  have hpow_m1 : (p : ℝ) ^ (m - 1) = (p : ℝ) * (p : ℝ) ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [this, pow_add, pow_one]
    ring
  have hfinal_r : (p : ℝ) ^ (m - 1) ≤
      2 * (#{x : Fin m → ZMod p | quadFormZMod Q x = true} : ℝ) := by
    have hp2 := (Fact.out : p.Prime).two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by cast_linarith
    have hquad : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) ^ 2 - (p : ℝ) + 1) := by cast_nlinarith
    have hscale : (p : ℝ) ^ 2 * (p : ℝ) ^ (m - 2) ≤
        2 * ((p : ℝ) ^ 2 - (p : ℝ) + 1) * (p : ℝ) ^ (m - 2) :=
      mul_le_mul_of_nonneg_right hquad (by positivity)
    exact le_of_mul_le_mul_left (by nlinarith [hre, hre_ge, hpow_m, hpow_m1, hscale]) hp_pos
  exact_mod_cast hfinal_r

/-- Explicit symmetric Cauchy matrix `C_{i, j} = (i + j + 1)⁻¹` over `ZMod p`. -/
@[expose]
def cauchyMatrix (p m : ℕ) : Matrix (Fin m) (Fin m) (ZMod p) :=
  Matrix.of fun i j => ((i.val + j.val + 1 : ℕ) : ZMod p)⁻¹

/-- **Full submatrix rank of the symmetric Cauchy polar matrix**: for any odd prime `p` with
`2 * m ≤ p`, every pair of subsets `A, B : Finset (Fin m)` of equal size `s` satisfies
`((cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank A B) = s` (proved via
`Matrix.isTotallyRegular_cauchy` from `CslibFrontier.Foundations.Data.Matrix.TotallyRegular`). -/
theorem cauchyMatrix_blockRank_eq {p m s : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) (hmp : 2 * m ≤ p)
    (A B : Finset (Fin m)) (hA : A.card = s) (hB : B.card = s) :
    (cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank
      (↑A : Set (Fin m)) (↑B : Set (Fin m)) = s := by
  have hsym : cauchyMatrix p m + (cauchyMatrix p m)ᵀ = (2 : ZMod p) • cauchyMatrix p m := by
    ext i j
    simp only [Matrix.add_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, cauchyMatrix,
      Matrix.of_apply]
    have hcomm : i.val + j.val + 1 = j.val + i.val + 1 := by omega
    rw [hcomm, two_mul]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  rw [(cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank_eq_rank, hsym]
  have hsub_smul :
      ((2 : ZMod p) • cauchyMatrix p m).submatrix (Subtype.val : A → Fin m)
        (Subtype.val : B → Fin m) =
      (2 : ZMod p) • (cauchyMatrix p m).submatrix (Subtype.val : A → Fin m)
        (Subtype.val : B → Fin m) := by
    ext i j; simp
  change (((2 : ZMod p) • cauchyMatrix p m).submatrix (Subtype.val : A → Fin m)
    (Subtype.val : B → Fin m)).rank = s
  rw [hsub_smul, rank_smul_of_ne_zero h2ne]
  let xNode : A → ZMod p := fun i => (i.val.val : ZMod p)
  let yNode : B → ZMod p := fun j => -((j.val.val + 1 : ℕ) : ZMod p)
  have hsub_eq :
      (cauchyMatrix p m).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m) =
      Matrix.cauchy xNode yNode := by
    ext i j
    simp only [submatrix_apply, cauchyMatrix, Matrix.of_apply, Matrix.cauchy_apply, xNode, yNode,
      sub_neg_eq_add]
    congr 1
    rw [show i.val.val + j.val.val + 1 = i.val.val + (j.val.val + 1) by omega, Nat.cast_add]
  rw [hsub_eq]
  have hx : Function.Injective xNode := by
    intro i j hij
    have hi : i.val.val < p := lt_of_lt_of_le i.val.isLt (by omega)
    have hj : j.val.val < p := lt_of_lt_of_le j.val.isLt (by omega)
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Subtype.ext (Fin.ext hval)
  have hy : Function.Injective yNode := by
    intro i j hij
    have hneg : ((i.val.val + 1 : ℕ) : ZMod p) = ((j.val.val + 1 : ℕ) : ZMod p) := neg_inj.mp hij
    have hi : i.val.val + 1 < p := by have := i.val.isLt; omega
    have hj : j.val.val + 1 < p := by have := j.val.isLt; omega
    have hval := congrArg ZMod.val hneg
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Subtype.ext (Fin.ext (by omega))
  have hxy : ∀ (i : A) (j : B), xNode i ≠ yNode j := by
    intro i j heq
    have h0 : (i.val.val : ZMod p) + ((j.val.val + 1 : ℕ) : ZMod p) = 0 := by
      dsimp only [xNode, yNode] at heq
      linear_combination heq
    have hcast : ((i.val.val + j.val.val + 1 : ℕ) : ZMod p) = 0 := by
      rw [show i.val.val + j.val.val + 1 = i.val.val + (j.val.val + 1) by omega, Nat.cast_add]
      exact h0
    have hlt : i.val.val + j.val.val + 1 < p := by have := i.val.isLt; have := j.val.isLt; omega
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  have hreg : (Matrix.cauchy xNode yNode).IsTotallyRegular :=
    Matrix.isTotallyRegular_cauchy hx hy hxy
  have hker : LinearMap.ker (Matrix.cauchy xNode yNode).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    exact hreg.eq_zero_of_mulVec_eq_zero (rows := univ) (cols := univ)
      (by simp [hA, hB]) (fun _ hj => absurd (mem_univ _) hj) (fun i _ => congrFun hv i)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.cauchy xNode yNode).mulVecLin
  rw [hker, finrank_bot, add_zero, Matrix.finrank_range_mulVecLin,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hB] at hrn
  exact hrn

/-- No deterministic branching program computing `quadFormZMod (cauchyMatrix p m)` with `1 ≤ m`
can halt in `0` queries: a `0`-query program is constant, whereas `0` evaluates to `true` and
the first standard basis vector evaluates to `false` (since `(cauchyMatrix p m) 0 0 = 1 ≠ 0`). -/
theorem cauchyQuadForm_not_runsInTime_zero {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p))
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    ¬ P.RunsInTime 0 := by
  intro hrun
  have hsink : ∀ x, P.stepOf P.start = .sink (P.eval x) := fun x => by
    simpa [BranchingProgram.iterStep_zero, BranchingProgram.eval] using
      P.stepOf_iterStep_eq_sink_of_evalTime_le x 0 P.start (hrun x)
  let e0 : Fin m → ZMod p := Pi.single ⟨0, hm⟩ (1 : ZMod p)
  have heq : P.eval (0 : Fin m → ZMod p) = P.eval e0 :=
    BranchingProgram.Step.sink.inj ((hsink 0).symm.trans (hsink e0))
  rw [hP, hP] at heq
  have h0 : quadFormZMod (cauchyMatrix p m) (0 : Fin m → ZMod p) = true := by
    simp [quadFormZMod]
  have h1 : quadFormZMod (cauchyMatrix p m) e0 = false := by
    have hdot : e0 ⬝ᵥ cauchyMatrix p m *ᵥ e0 = (1 : ZMod p) := by
      simp [e0, cauchyMatrix, Matrix.mulVec_single]
    simp [quadFormZMod, hdot]
  rw [h0, h1] at heq
  exact Bool.noConfusion heq

/-- General balanced-rectangle reduction for the explicit Cauchy quadratic form over `𝔽_p`:
whenever `p` is prime with `2 * m ≤ p`, `8 ≤ m`, and `1 ≤ s'`, any balanced rectangle
`R : BalancedRectangle m (ZMod p) s'` inside `{x | quadFormZMod (cauchyMatrix p m) x = true}`
satisfying `a * W.card ≤ R.toSet.ncard * b` (where `W` is the accepting set of
`quadFormZMod (cauchyMatrix p m)`) yields `p ^ (s' - 1) * a ≤ 8 * b`. -/
theorem cauchyQuadForm_pow_le_of_balancedRectangle {p m s' a b : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hm8 : 8 ≤ m) (hs' : 1 ≤ s')
    (R : BalancedRectangle m (ZMod p) s')
    (hRsub : R.toSet ⊆ {x | quadFormZMod (cauchyMatrix p m) x = true})
    (hRcard : a * (univ.filter fun x : Fin m → ZMod p =>
        quadFormZMod (cauchyMatrix p m) x = true).card ≤ R.toSet.ncard * b) :
    p ^ (s' - 1) * a ≤ 8 * b := by
  classical
  have hp_odd : p ≠ 2 := by omega
  let A4 : Finset (Fin m) :=
    (univ : Finset (Fin 4)).map
      ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let B4 : Finset (Fin m) :=
    (univ : Finset (Fin 4)).map
      ⟨fun i => ⟨i.val + 4, by omega⟩, fun _ _ h => Fin.ext (by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega)⟩
  have hA4 : A4.card = 4 := by simp [A4]
  have hB4 : B4.card = 4 := by simp [B4]
  have hAB4 : Disjoint A4 B4 := disjoint_left.mpr fun _ hxA hxB => by
    rcases mem_map.mp hxA with ⟨a, _, rfl⟩
    rcases mem_map.mp hxB with ⟨b, _, hEq⟩
    have hv : b.val + 4 = a.val := congrArg Fin.val hEq
    omega
  have hrank4 : 4 ≤ (cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank
      (↑A4 : Set (Fin m)) (↑B4 : Set (Fin m)) := by
    rw [cauchyMatrix_blockRank_eq hp_odd hmp A4 B4 hA4 hB4]
  set W : Finset (Fin m → ZMod p) :=
    univ.filter fun x => quadFormZMod (cauchyMatrix p m) x = true
  have hW_ge : p ^ (m - 1) ≤ 2 * W.card :=
    card_quadFormZMod_true_ge (by omega) (cauchyMatrix p m) A4 B4 hAB4 hrank4
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq R.card_left
  obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq R.card_right
  have hR_rank : s' ≤ (cauchyMatrix p m + (cauchyMatrix p m)ᵀ).blockRank
      (↑R.left : Set (Fin m)) (↑R.right : Set (Fin m)) := by
    have hmono := Matrix.blockRank_mono (cauchyMatrix p m + (cauchyMatrix p m)ᵀ)
      (Finset.coe_subset.mpr hA'sub) (Finset.coe_subset.mpr hB'sub)
    rwa [cauchyMatrix_blockRank_eq hp_odd hmp A' B' hA'card hB'card] at hmono
  have hR_le : R.toSet.ncard * p ^ s' ≤ 4 * p ^ m :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).one_le hR_rank)).trans
      (R.card_mul_pow_blockRank_le_of_subset_quadFormZMod (cauchyMatrix p m) hRsub)
  have hpm : p ^ (m - 1) * p ^ s' = p ^ m * p ^ (s' - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hineq : p ^ m * (p ^ (s' - 1) * a) ≤ p ^ m * (8 * b) := by
    calc p ^ m * (p ^ (s' - 1) * a)
        = (p ^ m * p ^ (s' - 1)) * a := by ring
      _ = p ^ (m - 1) * p ^ s' * a := by rw [← hpm]
      _ ≤ (2 * W.card) * p ^ s' * a :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW_ge)
      _ = 2 * (a * W.card) * p ^ s' := by ring
      _ ≤ 2 * (R.toSet.ncard * b) * p ^ s' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hRcard)
      _ = 2 * (R.toSet.ncard * p ^ s') * b := by ring
      _ ≤ 2 * (4 * p ^ m) * b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR_le)
      _ = p ^ m * (8 * b) := by ring
  exact Nat.le_of_mul_le_mul_left hineq (pow_pos (Fact.out : p.Prime).pos m)

/-- **Unconditional general (non-oblivious, multi-read) `p`-way time–space lower bound for explicit
Cauchy quadratic forms over `𝔽_p`**: for any prime `p` with `2 * m ≤ p`, `16 * 256 ^ k ≤ m`, and
`s' = m / (16 * 256 ^ k) ≥ 1`, every unrestricted deterministic `p`-way branching program computing
`quadFormZMod (cauchyMatrix p m)` in time `T ≤ k * m` satisfies
`p ^ (s' - 1) * s' ^ (2 * s') ≤`
`8 * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem cauchyQuadForm_timeSpace_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hm_s : 16 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    let s' := m / (16 * 256 ^ k)
    p ^ (s' - 1) * s' ^ (2 * s') ≤
      8 * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  dsimp only
  have hm16 : 16 ≤ m := by
    have : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by decide)
    omega
  by_cases hk0 : k = 0
  · subst hk0
    exact absurd (fun x => (hrun x).trans (by omega : T ≤ 0))
      (cauchyQuadForm_not_runsInTime_zero (by omega) P hP)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hm_k : 32 * k ≤ m := by
    have hk_le : ∀ n : ℕ, 32 * n ≤ 16 * 256 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hpos : 1 ≤ 256 ^ n := Nat.one_le_pow n 256 (by decide)
        rw [pow_succ]
        omega
    exact (hk_le k).trans hm_s
  set s' : ℕ := m / (16 * 256 ^ k)
  have hs'_pos : 1 ≤ s' := Nat.div_pos hm_s (by positivity)
  obtain ⟨R, hRsub, hRcard⟩ := P.exists_balancedRectangle_of_runsInTime hrun hT hk hm_k
    (univ.filter fun x => quadFormZMod (cauchyMatrix p m) x = true)
    (fun x hx => (hP x).trans (mem_filter.mp hx).2)
  have hbd := cauchyQuadForm_pow_le_of_balancedRectangle hmp (by omega) hs'_pos R
    (fun x hx => (hP x).symm.trans (hRsub hx))
    (by simpa only [mul_assoc] using hRcard)
  simpa only [mul_assoc] using hbd

-- Non-vacuity and nontrivial-regime check for `cauchyQuadForm_timeSpace_lower_bound`: the
-- underflow witness `(k = 1, m = 32)` fails `hm_s`, while `(k = 1, m = 8192)` with a prime
-- `p ≥ 10 ^ 27` satisfies every hypothesis with `s' = 2` and forces `2 ≤ P.size`.
private example :
    ¬ (16 * 256 ^ 1 ≤ 32) ∧
    ∃ (p : ℕ) (_ : Fact p.Prime),
      2 * 8192 ≤ p ∧
      ∀ (P : BranchingProgram (Fin 8192) (ZMod p)) (T : ℕ),
        P.RunsInTime T → T ≤ 1 * 8192 →
        (∀ x, P.eval x = quadFormZMod (cauchyMatrix p 8192) x) →
        2 ≤ P.size := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (10 ^ 27)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨by decide, p, ⟨hp⟩, by omega, fun P T hrun hT hP => ?_⟩
  have hbd := cauchyQuadForm_timeSpace_lower_bound (p := p) (m := 8192) (T := T) (k := 1)
    (by omega) (by decide) P hrun hT hP
  dsimp only at hbd
  rw [show 8192 / (16 * 256 ^ 1) = 2 by decide] at hbd
  by_contra hsize
  have hle1 : P.size ^ (32 * 1 ^ 2 + 1) ≤ 1 :=
    (Nat.pow_le_pow_left (by omega : P.size ≤ 1) _).trans (by norm_num)
  have hrhs : 8 * 8192 ^ (2 * 2) * (P.size ^ (32 * 1 ^ 2 + 1) * 2 ^ (32 * 1 ^ 2)) ≤
      8 * 8192 ^ 4 * (1 * 2 ^ 32) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle1)
  have hlhs : 10 ^ 27 * 16 ≤ p ^ (2 - 1) * 2 ^ (2 * 2) := by
    simpa only [show 2 - 1 = 1 by decide, pow_one, show 2 ^ (2 * 2) = 16 by decide] using
      Nat.mul_le_mul_right 16 hp_ge
  have hcmp : 8 * 8192 ^ 4 * (1 * 2 ^ 32) < 10 ^ 27 * 16 := by norm_num
  omega

/-- **Exponential size lower bound for general non-oblivious `p`-way branching programs computing
explicit Cauchy quadratic forms over `𝔽_p`**: whenever `p` is prime with `2 * m ≤ p`,
`4 * (32 * 256 ^ k) ^ 4 ≤ p`, and `32 * 256 ^ k ≤ m`, every unrestricted `p`-way branching program
running in time `T ≤ k * m` satisfies
`2 ^ (m / (16 * 256 ^ k)) ≤ 8 * P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)`. -/
theorem cauchyQuadForm_timeSpace_exp_lower_bound {p m T k : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hp_k : 4 * (32 * 256 ^ k) ^ 4 ≤ p) (hm_s : 32 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    2 ^ (m / (16 * 256 ^ k)) ≤ 8 * P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) := by
  set s' : ℕ := m / (16 * 256 ^ k)
  have hs'_ge2 : 2 ≤ s' :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hm_s' : 16 * 256 ^ k ≤ m := by omega
  have hm_le_s' : m ≤ 32 * 256 ^ k * s' := by
    simpa [show 2 * (16 * 256 ^ k) = 32 * 256 ^ k by ring] using
      BranchingProgram.le_two_mul_div_mul (by positivity) hm_s'
  have hmain := cauchyQuadForm_timeSpace_lower_bound hmp hm_s' P hrun hT hP
  have hm_pow : m ^ (2 * s') ≤ (32 * 256 ^ k) ^ (2 * s') * s' ^ (2 * s') := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hm_le_s' (2 * s')
  -- Since `s' ≥ 2`, `2 * (s' - 1) ≥ s'` and `4 * (s' - 1) ≥ 2 * s'`.
  have h2_le_p : 2 ^ s' * (32 * 256 ^ k) ^ (2 * s') ≤ p ^ (s' - 1) := by
    have h2exp : s' ≤ 2 * (s' - 1) := by omega
    have h4exp : 2 * s' ≤ 4 * (s' - 1) := by omega
    calc 2 ^ s' * (32 * 256 ^ k) ^ (2 * s')
        ≤ 2 ^ (2 * (s' - 1)) * (32 * 256 ^ k) ^ (4 * (s' - 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h2exp)
            (Nat.pow_le_pow_right (by positivity) h4exp)
      _ = (2 ^ 2) ^ (s' - 1) * ((32 * 256 ^ k) ^ 4) ^ (s' - 1) := by
          rw [← pow_mul, ← pow_mul]
      _ = (4 * (32 * 256 ^ k) ^ 4) ^ (s' - 1) := by rw [← mul_pow]; norm_num
      _ ≤ p ^ (s' - 1) := Nat.pow_le_pow_left hp_k (s' - 1)
  have hmain' : p ^ (s' - 1) * s' ^ (2 * s') ≤
      m ^ (2 * s') * (8 * P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
    dsimp only at hmain
    exact hmain.trans_eq (by ring)
  exact le_of_pow_mul_bounds (pow_pos (by positivity) _) (pow_pos (by omega) _) h2_le_p hmain'
    hm_pow

/-- **Space lower bound `S = Ω(m / (k ^ 2 * 256 ^ k))`** for general non-oblivious `p`-way
branching programs computing the fixed (`k`-independent) explicit Cauchy quadratic form
`quadFormZMod (cauchyMatrix p m)` over `𝔽_p`. -/
theorem cauchyQuadForm_timeSpace_space_lower_bound {p m T k S : ℕ} [Fact p.Prime]
    (hmp : 2 * m ≤ p) (hp_k : 4 * (32 * 256 ^ k) ^ 4 ≤ p) (hm_s : 32 * 256 ^ k ≤ m)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T) (hT : T ≤ k * m)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    m / (16 * 256 ^ k) ≤ (32 * k ^ 2 + 1) * S + 32 * k ^ 2 + 3 := by
  have hexp := cauchyQuadForm_timeSpace_exp_lower_bound hmp hp_k hm_s P hrun hT hP
  have h2pow : 2 ^ (m / (16 * 256 ^ k)) ≤ 2 ^ ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + 3) := by
    calc 2 ^ (m / (16 * 256 ^ k))
        ≤ 8 * P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) := hexp
      _ ≤ 2 ^ 3 * (2 ^ S) ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2) := by
          have h1 := Nat.pow_le_pow_left hS (32 * k ^ 2 + 1)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h1)
      _ = 2 ^ ((32 * k ^ 2 + 1) * S + 32 * k ^ 2 + 3) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2pow

/-- **Fixed-problem logarithmic time–space tradeoff `T = Ω(m * log (m / (S + 1)))`** for general
non-oblivious `p`-way branching programs computing the `k`-independent explicit Cauchy quadratic
form `quadFormZMod (cauchyMatrix p m)` over `𝔽_p`: for any fixed `(p, m)` with `p` prime satisfying
`4 * m ^ 4 ≤ p`, every unrestricted `p`-way branching program `P` computing
`quadFormZMod (cauchyMatrix p m)` in time `T` and size `P.size ≤ 2 ^ S` satisfies
`m * Nat.log 2 (m / (S + 1)) ≤ 11 * T + 22 * m`.

Unlike the `k`-indexed Reed–Solomon family bounds in Section 3, both the target problem and the
alphabet bound `4 * m ^ 4 ≤ p` are completely independent of `T` and `S`. -/
theorem cauchyQuadForm_timeSpace_log_lower_bound {p m T S : ℕ} [Fact p.Prime]
    (hmp : 4 * m ^ 4 ≤ p)
    (P : BranchingProgram (Fin m) (ZMod p)) (hrun : P.RunsInTime T)
    (hS : P.size ≤ 2 ^ S)
    (hP : ∀ x, P.eval x = quadFormZMod (cauchyMatrix p m) x) :
    m * Nat.log 2 (m / (S + 1)) ≤ 11 * T + 22 * m := by
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set k : ℕ := T / m + 1
  have hT : T ≤ k * m := by
    have hdiv := Nat.div_add_mod T m
    have hmod : T % m < m := Nat.mod_lt T hm_pos
    have hmul : k * m = m * (T / m) + m := by dsimp only [k]; ring
    omega
  have hlog : Nat.log 2 (m / (S + 1)) ≤ 11 * k + 11 := by
    by_cases hm_s : 32 * 256 ^ k ≤ m
    · have hmp2 : 2 * m ≤ p := by
        have hm4 : m ≤ m ^ 4 := le_self_pow₀ hm_pos (by omega : 4 ≠ 0)
        omega
      have hp_k : 4 * (32 * 256 ^ k) ^ 4 ≤ p :=
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm_s 4)).trans hmp
      exact nat_log_div_le_of_space_bound le_rfl
        (cauchyQuadForm_timeSpace_space_lower_bound hmp2 hp_k hm_s P hrun hT hS hP)
    · have hq : m / (S + 1) ≤ 2 ^ (11 * k + 11) := by
        have h256 : 32 * 256 ^ k = 2 ^ (8 * k + 5) := by
          have h1 : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
          rw [h1]
          calc 32 * 2 ^ (8 * k) = 2 ^ 5 * 2 ^ (8 * k) := by norm_num
            _ = 2 ^ (8 * k + 5) := by rw [← pow_add]; congr 1; omega
        have hpow : 2 ^ (8 * k + 5) ≤ 2 ^ (11 * k + 11) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact (Nat.div_le_self m (S + 1)).trans ((Nat.le_of_not_ge hm_s).trans (h256.le.trans hpow))
      exact (Nat.log_mono_right hq).trans (by rw [Nat.log_pow (by omega : 1 < 2)])
  have hmul_div : m * (T / m) ≤ T := Nat.mul_div_le T m
  calc m * Nat.log 2 (m / (S + 1))
      ≤ m * (11 * k + 11) := Nat.mul_le_mul_left m hlog
    _ = 11 * (m * (T / m)) + 22 * m := by dsimp only [k]; ring
    _ ≤ 11 * T + 22 * m := by omega

/-! ### Section 5: Explicit Boolean (`Bool`) quadratic-form time–space tradeoffs -/

namespace BranchingProgram

variable {ι α : Type*}

/-- A deterministic branching program `P` is *oblivious* over horizon `T` when there is an
input-independent query schedule `sched : Fin T → ι` such that on every input `x` and every step
`t < T`, if `iterStep x t P.start` is a query node then it queries `sched t`. No read-once,
read-`k`, or layered-DAG restriction is imposed. -/
@[expose]
def IsOblivious (P : BranchingProgram ι α) (T : ℕ) : Prop :=
  ∃ sched : Fin T → ι, ∀ (x : ι → α) (t : ℕ) (ht : t < T) (i : ι) (next : α → Fin P.size),
    P.stepOf (P.iterStep x t P.start) = .branch i next → i = sched ⟨t, ht⟩

/-- Any coordinate queried during an epoch starting at step `t0` of length `len` is branched on
at some step `t ∈ [t0, min T (t0 + len))`. -/
private theorem mem_queriesAt_exists_branch_step {m T : ℕ}
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T) (x : Fin m → Bool) :
    ∀ (len t0 : ℕ) (i : Fin m), i ∈ P.queriesAt (P.iterStep x t0 P.start) len x →
      ∃ t, t0 ≤ t ∧ t < min T (t0 + len) ∧
        ∃ next, P.stepOf (P.iterStep x t P.start) = .branch i next
  | 0, _, _, hi => by simp [BranchingProgram.queriesAt] at hi
  | len + 1, t0, i, hi => by
    unfold BranchingProgram.queriesAt at hi
    cases hst : P.stepOf (P.iterStep x t0 P.start) with
    | sink _ =>
      rw [hst] at hi
      simp at hi
    | branch i0 next =>
      rw [hst] at hi
      rcases mem_insert.mp hi with rfl | hrest
      · have ht0_lt : t0 < T := by
          by_contra hge
          have hs := P.stepOf_iterStep_eq_sink_of_evalTime_le x t0 P.start
            ((hrun x).trans (by omega))
          rw [hst] at hs
          cases hs
        exact ⟨t0, le_rfl, lt_min ht0_lt (by omega), next, hst⟩
      · have hnext_eq : next (x i0) = P.iterStep x (t0 + 1) P.start := by
          rw [BranchingProgram.iterStep_add, BranchingProgram.iterStep_succ,
            BranchingProgram.iterStep_zero]
          simp [BranchingProgram.oneStep, hst]
        rw [hnext_eq] at hrest
        obtain ⟨t, ht1, ht2, next', hst'⟩ :=
          mem_queriesAt_exists_branch_step P hrun x len (t0 + 1) i hrest
        exact ⟨t, by omega, lt_of_lt_of_le ht2 (min_le_min_left T (by omega)), next', hst'⟩

/-- Input-independent epoch-rectangle cover for an oblivious Boolean branching program: given a
two-coloring of its fixed `L`-epoch query schedule into disjoint untouched coordinate feet
`A, B` of size `≥ s'`, every accepting set `W` is covered by the `P.size ^ (L + 1)` balanced
rectangles `P.epochRect L stepLen c U A B`. -/
theorem exists_oblivious_epoch_cover {m T L stepLen s' : ℕ}
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hLstep : T ≤ L * stepLen)
    (hcolor : ∀ Q : Fin L → Finset (Fin m),
      (∑ j : Fin L, (Q j).card ≤ T) → (∀ j : Fin L, (Q j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A)) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m))
      (hAB : Disjoint A B) (hA : s' ≤ A.card) (hB : s' ≤ B.card),
      (∀ c : Fin (L + 1) → Fin P.size,
        (P.epochRect L stepLen c U A B hAB hA hB).toSet ⊆ {x | P.eval x = true}) ∧
      ∀ W : Finset (Fin m → Bool), (∀ x ∈ W, P.eval x = true) →
        W.card ≤ ∑ c : Fin (L + 1) → Fin P.size,
          (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard := by
  classical
  obtain ⟨sched, hsched⟩ := hobl
  let epochSched : Fin L → Finset (Fin m) := fun j =>
    (Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))).attach.image fun t =>
      sched ⟨t.val, (Finset.mem_Ico.mp t.property).right.trans_le (min_le_left _ _)⟩
  have hsched_card (j : Fin L) : (epochSched j).card ≤ stepLen := by
    calc (epochSched j).card
        ≤ (Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))).attach.card :=
          card_image_le
      _ = (Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))).card := card_attach
      _ = min T ((j.val + 1) * stepLen) - j.val * stepLen := Nat.card_Ico _ _
      _ ≤ (j.val + 1) * stepLen - j.val * stepLen := Nat.sub_le_sub_right (min_le_right _ _) _
      _ = stepLen := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hsched_sum : ∑ j : Fin L, (epochSched j).card ≤ T := by
    have hdisj :
        Set.PairwiseDisjoint (↑(univ : Finset (Fin L)) : Set (Fin L)) fun j =>
          Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen)) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := Finset.mem_Ico.mp ht1
      have h2 := Finset.mem_Ico.mp ht2
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : (j₁.val + 1) * stepLen ≤ j₂.val * stepLen := Nat.mul_le_mul_right stepLen hlt
        omega
      · have : (j₂.val + 1) * stepLen ≤ j₁.val * stepLen := Nat.mul_le_mul_right stepLen hlt
        omega
    have hsub_T :
        (univ.biUnion fun j : Fin L =>
          Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))) ⊆ Finset.range T := by
      intro t ht
      rcases mem_biUnion.mp ht with ⟨j, _, htj⟩
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp htj).right.trans_le (min_le_left _ _))
    calc ∑ j : Fin L, (epochSched j).card
        ≤ ∑ j : Fin L, (Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))).card :=
          Finset.sum_le_sum fun j _ => card_image_le.trans (by rw [card_attach])
      _ = (univ.biUnion fun j : Fin L =>
            Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))).card :=
          (card_biUnion hdisj).symm
      _ ≤ (Finset.range T).card := card_le_card hsub_T
      _ = T := card_range T
  obtain ⟨U, A, B, hAB, hA, hB, hUB, hVA⟩ := hcolor epochSched hsched_sum hsched_card
  have hsub_epoch (x : Fin m → Bool) (j : Fin L) :
      P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x ⊆ epochSched j := by
    intro i hi
    obtain ⟨t, ht1, ht2, next, hst⟩ :=
      mem_queriesAt_exists_branch_step P hrun x stepLen (j.val * stepLen) i hi
    have ht_mem : t ∈ Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen)) :=
      Finset.mem_Ico.mpr ⟨ht1, by simpa [Nat.succ_mul] using ht2⟩
    have ht_lt : t < T := (Finset.mem_Ico.mp ht_mem).right.trans_le (min_le_left _ _)
    exact mem_image.mpr ⟨⟨t, ht_mem⟩, mem_attach _ _, (hsched x t ht_lt i next hst).symm⟩
  refine ⟨U, A, B, hAB, hA, hB,
    fun c => P.epochRect_subset_eval_true L stepLen c U A B hAB hA hB, fun W hW => ?_⟩
  let traceOf (x : Fin m → Bool) (j : Fin (L + 1)) : Fin P.size :=
    P.iterStep x (j.val * stepLen) P.start
  calc W.card
      = ∑ c : Fin (L + 1) → Fin P.size, (W.filter fun x => traceOf x = c).card := by
          have h := Finset.sum_fiberwise_of_maps_to (s := W) (t := univ) (g := traceOf)
            (f := fun _ => (1 : ℕ)) (fun _ _ => mem_univ _)
          simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h.symm
    _ ≤ ∑ c : Fin (L + 1) → Fin P.size,
          (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Set.ncard_eq_toFinset_card']
          refine card_le_card fun x hx => Set.mem_toFinset.mpr ?_
          have hx' := mem_filter.mp hx
          have htr : traceOf x = c := hx'.right
          have hstep (j : Fin L) : P.iterStep x stepLen (c j.castSucc) = c j.succ := by
            rw [← htr]
            simp only [traceOf, Fin.val_castSucc, Fin.val_succ, Nat.succ_mul,
              BranchingProgram.iterStep_add]
          refine ⟨⟨by rw [← htr]; simp [traceOf],
            fun j hj => ⟨hstep j, by rw [← htr]; exact (hUB j hj).mono_left (hsub_epoch x j)⟩⟩,
            ⟨fun j hj => ⟨hstep j, by rw [← htr]; exact (hVA j hj).mono_left (hsub_epoch x j)⟩,
            by rw [← htr]
               simp only [traceOf, Fin.val_last]
               rw [P.stepOf_iterStep_eq_sink_of_evalTime_le x (L * stepLen) P.start
                 ((hrun x).trans hLstep)]
               exact congrArg BranchingProgram.Step.sink (hW x hx'.left)⟩⟩

end BranchingProgram

/-- If `Q + Qᵀ` has positive block rank on some `(A, B)`, then `Q + Qᵀ ≠ 0`. -/
private theorem add_transpose_ne_zero_of_blockRank_pos {K : Type*} [Field K] {m : ℕ}
    (Q : Matrix (Fin m) (Fin m) K) {A B : Finset (Fin m)}
    (hr : 1 ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m))) : Q + Qᵀ ≠ 0 := by
  intro h0
  rw [h0, Matrix.blockRank_eq_rank] at hr
  have hsub0 : (0 : Matrix (Fin m) (Fin m) K).submatrix
      (Subtype.val : ↥(↑A : Set (Fin m)) → Fin m)
      (Subtype.val : ↥(↑B : Set (Fin m)) → Fin m) = 0 := rfl
  rw [hsub0, Matrix.rank_zero] at hr
  omega

/-- Shared quadratic-form lower bound derived from an oblivious epoch-schedule coloring. -/
theorem quadForm_oblivious_of_epoch_cover {m T L stepLen s' r : ℕ}
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B → s' ≤ A.card → s' ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hLstep : T ≤ L * stepLen)
    (hP : ∀ x, P.eval x = BitString.quadForm Q x)
    (hcolor : ∀ S : Fin L → Finset (Fin m),
      (∑ j : Fin L, (S j).card ≤ T) → (∀ j : Fin L, (S j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (S j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (S j) A)) :
    2 ^ r ≤ 4 * P.size ^ (L + 1) := by
  classical
  obtain ⟨U, A, B, hAB, hA, hB, hsub_all, hcov⟩ :=
    P.exists_oblivious_epoch_cover hrun hobl hLstep hcolor
  have hQ_ne : Q + Qᵀ ≠ 0 :=
    add_transpose_ne_zero_of_blockRank_pos Q (hr_pos.trans (hrank A B hAB hA hB))
  have htrue_ge : 2 ^ m ≤ 4 * #{x : Fin m → Bool | BitString.quadForm Q x = true} :=
    card_quadForm_true_ge Q hQ_ne
  let W : Finset (Fin m → Bool) := univ.filter fun x => BitString.quadForm Q x = true
  have hcovW := hcov W fun x hx => by rw [hP x]; exact (mem_filter.mp hx).right
  have hrect_le (c : Fin (L + 1) → Fin P.size) :
      (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard * 2 ^ r ≤ 2 ^ m := by
    have hsub : (P.epochRect L stepLen c U A B hAB hA hB).toSet ⊆
        {x | BitString.quadForm Q x = true} := fun x hx => by
      change BitString.quadForm Q x = true
      rw [← hP x]; exact hsub_all c hx
    calc (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard * 2 ^ r
        ≤ (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard *
            2 ^ ((Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m))) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hrank A B hAB hA hB))
      _ ≤ 2 ^ m :=
          (P.epochRect L stepLen c U A B hAB hA hB).card_mul_two_pow_blockRank_le_of_subset_quadForm
            Q hsub
  have hmul : 2 ^ m * 2 ^ r ≤ 2 ^ m * (4 * P.size ^ (L + 1)) := by
    calc 2 ^ m * 2 ^ r
        ≤ (4 * W.card) * 2 ^ r := Nat.mul_le_mul_right _ htrue_ge
      _ ≤ 4 * (∑ c : Fin (L + 1) → Fin P.size,
            (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard) * 2 ^ r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcovW)
      _ = 4 * ∑ c : Fin (L + 1) → Fin P.size,
            (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard * 2 ^ r := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ 4 * ∑ _c : Fin (L + 1) → Fin P.size, 2 ^ m :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun c _ => hrect_le c)
      _ = 2 ^ m * (4 * P.size ^ (L + 1)) := by
          simp [Fintype.card_pi, Fintype.card_fin]; ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega : 0 < 2) m)

/-- **Oblivious multi-read Boolean branching program time–space lower bound for quadratic forms**
[Babai, Nisan and Szegedy][BabaiNisanSzegedy1992]: if `P : BranchingProgram (Fin m) Bool` is
oblivious over time `T ≤ k * m` (`1 ≤ k`, `32 * k ≤ m`) and computes `BitString.quadForm Q` where
`Q + Qᵀ` has `blockRank ≥ r ≥ 1` on every disjoint pair of size `≥ m / (8 * 256 ^ k)`, then
`2 ^ r ≤ 4 * P.size ^ (32 * k ^ 2 + 1)`. -/
theorem quadForm_oblivious_timeSpace_lower_bound {m T k r : ℕ}
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (hk : 1 ≤ k) (hm : 32 * k ≤ m)
    (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B →
      m / (8 * 256 ^ k) ≤ A.card → m / (8 * 256 ^ k) ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = BitString.quadForm Q x) :
    2 ^ r ≤ 4 * P.size ^ (32 * k ^ 2 + 1) := by
  obtain ⟨hLstep, hpair⟩ := BranchingProgram.epoch_stepLen_bounds hT hk hm
  exact quadForm_oblivious_of_epoch_cover Q hr_pos hrank P hrun hobl hLstep hP fun S hsum hstep =>
    BranchingProgram.exists_coloring_disjoint_feet_of_epochSets S (hsum.trans hT) hstep hpair

/-- **Per-`k` explicit computable Boolean quadratic-form time–space lower bound for oblivious
multi-read branching programs**: instantiates `quadForm_oblivious_timeSpace_lower_bound` on the
**`k`-indexed** family `expanderWalkQuadForm m (expanderWalkPower (4 * k))` (`ReadK.lean`),
yielding `2 ^ (m / (8 * 256 ^ k) / D_k) ≤ 4 * P.size ^ (32 * k ^ 2 + 1)` where
`D_k = 2 * (2 * 257 ^ 12) ^ expanderWalkPower (4 * k)`.

Because the target function `expanderWalkQuadForm m (expanderWalkPower (4 * k))` itself depends on
`k` through the walk length `expanderWalkPower (4 * k) = 64 * 256 ^ k * 400 * 257 ^ 16`, this is a
per-`k` bound rather than a tradeoff curve for one fixed function. Moreover,
`D_k` grows doubly-exponentially in `k`, so the threshold hypothesis `hm_D` applies only in the
astronomical regime `m ≥ 2 ^ (2.3 * 10 ^ 47)` even at `k = 1`. -/
theorem expanderWalkQuadForm_oblivious_timeSpace_lower_bound {m T k : ℕ}
    (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m)
    (hm_D : 16 * 256 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower (4 * k)) ≤ m)
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = expanderWalkQuadForm m (expanderWalkPower (4 * k)) x) :
    2 ^ (m / (8 * 256 ^ k) / (2 * (2 * 257 ^ 12) ^ expanderWalkPower (4 * k))) ≤
      4 * P.size ^ (32 * k ^ 2 + 1) := by
  set t := expanderWalkPower (4 * k)
  set D_k := 2 * (2 * 257 ^ 12) ^ t
  set s := m / (8 * 256 ^ k)
  have hD_pos : 1 ≤ D_k := Nat.mul_pos (by omega) (pow_pos (by omega) t)
  have hs_ge_D : D_k ≤ s := by
    have : 8 * 256 ^ k * D_k ≤ m := by nlinarith
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have hr_pos : 1 ≤ s / D_k := Nat.div_pos hs_ge_D hD_pos
  have hs_ge_m : (m : ℝ) ≤ 16 * (256 : ℝ) ^ k * (s : ℝ) := by
    have hnat : m ≤ 16 * 256 ^ k * s := by
      simpa [show 2 * (8 * 256 ^ k) = 16 * 256 ^ k by ring] using
        BranchingProgram.le_two_mul_div_mul (by positivity)
          (by nlinarith [hD_pos] : 8 * 256 ^ k ≤ m)
    exact_mod_cast hnat
  have hspec_decay :
      (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
        (64 * (256 : ℝ) ^ k) ^ 2 ≤ 1 := by
    set ε : ℝ := 9 / (400 * (257 : ℝ) ^ 16)
    have h4pow : (4 : ℝ) ^ (4 * k) = (256 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    have hbase : (RotationMap.arithmeticExpander m).spectralExpansion * (1 + ε) ≤ 1 := by
      have h1 : (RotationMap.arithmeticExpander m).spectralExpansion ≤ 1 - ε :=
        (RotationMap.spectralExpansion_arithmeticExpander_le m).trans (by norm_num [ε])
      nlinarith [show (0 : ℝ) < ε by positivity, show ε < 1 by norm_num [ε]]
    have h64 : 64 * (256 : ℝ) ^ k ≤ (1 + ε) ^ t := by
      have hcalc : (t : ℝ) * ε = 9 * (64 * (256 : ℝ) ^ k) := by
        simp only [t, expanderWalkPower, ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h4pow]
        field_simp
      exact (by linarith [show (0 : ℝ) ≤ 64 * (256 : ℝ) ^ k by positivity] :
        64 * (256 : ℝ) ^ k ≤ 1 + (t : ℝ) * ε).trans
          (one_add_mul_le_pow (by linarith [show (0 : ℝ) < ε by positivity]) t)
    have hlin : (RotationMap.arithmeticExpander m).spectralExpansion ^ t *
        (64 * (256 : ℝ) ^ k) ≤ 1 := by
      calc (RotationMap.arithmeticExpander m).spectralExpansion ^ t * (64 * (256 : ℝ) ^ k)
          ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ t * (1 + ε) ^ t :=
            mul_le_mul_of_nonneg_left h64
              (pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg _)
        _ = ((RotationMap.arithmeticExpander m).spectralExpansion * (1 + ε)) ^ t :=
            (mul_pow ..).symm
        _ ≤ 1 ^ t := pow_le_pow_left₀
            (mul_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg
              (by positivity)) hbase t
        _ = 1 := one_pow t
    calc (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
            (64 * (256 : ℝ) ^ k) ^ 2
        = ((RotationMap.arithmeticExpander m).spectralExpansion ^ t *
            (64 * (256 : ℝ) ^ k)) ^ 2 := by rw [mul_comm 2 t, pow_mul, ← mul_pow]
      _ ≤ 1 ^ 2 := pow_le_pow_left₀
          (mul_nonneg (pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg _)
            (by positivity)) hlin 2
      _ = 1 := one_pow 2
  have hspec :
      (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 ≤
        (s : ℝ) ^ 2 / 2 := by
    have hm_sq : (m : ℝ) ^ 2 ≤ (16 * (256 : ℝ) ^ k) ^ 2 * (s : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hs_ge_m 2
    have h16 : (16 * (256 : ℝ) ^ k) ^ 2 * 16 = (64 * (256 : ℝ) ^ k) ^ 2 := by ring
    have hnn : 0 ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) :=
      pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg _
    calc (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2
        ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
            ((16 * (256 : ℝ) ^ k) ^ 2 * (s : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hm_sq hnn
      _ = ((RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
            (64 * (256 : ℝ) ^ k) ^ 2) * ((s : ℝ) ^ 2 / 16) := by
          rw [← h16]; ring
      _ ≤ 1 * ((s : ℝ) ^ 2 / 16) :=
          mul_le_mul_of_nonneg_right hspec_decay (by positivity)
      _ ≤ (s : ℝ) ^ 2 / 2 := by linarith [sq_nonneg (s : ℝ)]
  have hrank : ∀ A B : Finset (Fin m), Disjoint A B → s ≤ A.card → s ≤ B.card →
      s / D_k ≤ ((expanderWalkQuadMatrix m t + (expanderWalkQuadMatrix m t)ᵀ).blockRank
        (↑A : Set (Fin m)) (↑B : Set (Fin m))) := by
    intro A B hAB hA hB
    rw [expanderWalkQuadMatrix, upperHalfAdjMatrix_add_transpose]
    have hbr :=
      blockRank_toSimpleGraph_pow_ge (RotationMap.arithmeticExpander m) A B hAB hA hB hspec
    simpa [D_k, Fintype.card_prod, Fintype.card_fin] using hbr
  exact quadForm_oblivious_timeSpace_lower_bound (expanderWalkQuadMatrix m t) hk hm_k hr_pos
    hrank P hrun hobl hT hP

/-- Second discrete derivative of a Boolean quadratic form over `ZMod 2`: summing the quadratic
form over the four assignments obtained by flipping two distinct coordinates `a ≠ b` equals
`(Q + Qᵀ) a b`. -/
private theorem quadForm_two_flip_sum_eq {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (x₀ : Fin m → Bool) {a b : Fin m} (hab : a ≠ b) :
    let toV (x : Fin m → Bool) : Fin m → ZMod 2 := fun i => if x i then 1 else 0
    let x10 := Function.update x₀ a (!x₀ a)
    let x01 := Function.update x₀ b (!x₀ b)
    let x11 := Function.update x10 b (!x₀ b)
    toV x₀ ⬝ᵥ Q *ᵥ toV x₀ + toV x10 ⬝ᵥ Q *ᵥ toV x10 +
      toV x01 ⬝ᵥ Q *ᵥ toV x01 + toV x11 ⬝ᵥ Q *ᵥ toV x11 = (Q + Qᵀ) a b := by
  classical
  intro toV x10 x01 x11
  have hflip (c : Bool) :
      (if (!c) = true then (1 : ZMod 2) else 0) = (if c = true then 1 else 0) + 1 := by
    cases c <;> decide
  have hupd (x : Fin m → Bool) (k : Fin m) :
      toV (Function.update x k (!x k)) = toV x + Pi.single k 1 := funext fun i => by
    by_cases h : i = k
    · subst h
      simp only [toV, Function.update_self, Pi.add_apply, Pi.single_eq_same]
      exact hflip (x i)
    · simp [toV, h]
  have hv10 : toV x10 = toV x₀ + Pi.single a 1 := hupd x₀ a
  have hv01 : toV x01 = toV x₀ + Pi.single b 1 := hupd x₀ b
  have hv11 : toV x11 = toV x₀ + Pi.single a 1 + Pi.single b 1 := by
    have hxb : x10 b = x₀ b := Function.update_of_ne hab.symm _ _
    have h11 : x11 = Function.update x10 b (!x10 b) := by simp only [x11, hxb]
    rw [h11, hupd x10 b, hv10]
  rw [hv10, hv01, hv11]
  set v := toV x₀
  set ea : Fin m → ZMod 2 := Pi.single a 1
  set eb : Fin m → ZMod 2 := Pi.single b 1
  have hchar2 (z : ZMod 2) : z + z = 0 := by
    generalize z = w
    decide +revert
  have hmul_ab : ea ⬝ᵥ Q *ᵥ eb + eb ⬝ᵥ Q *ᵥ ea = (Q + Qᵀ) a b := by
    simp [ea, eb, dotProduct, mulVec, Pi.single_apply, Matrix.add_apply, transpose_apply]
  simp only [mulVec_add, add_dotProduct, dotProduct_add]
  have hlin :
      v ⬝ᵥ Q *ᵥ v + (v ⬝ᵥ Q *ᵥ v + ea ⬝ᵥ Q *ᵥ v + (v ⬝ᵥ Q *ᵥ ea + ea ⬝ᵥ Q *ᵥ ea)) +
        (v ⬝ᵥ Q *ᵥ v + eb ⬝ᵥ Q *ᵥ v + (v ⬝ᵥ Q *ᵥ eb + eb ⬝ᵥ Q *ᵥ eb)) +
        (v ⬝ᵥ Q *ᵥ v + ea ⬝ᵥ Q *ᵥ v + eb ⬝ᵥ Q *ᵥ v +
          (v ⬝ᵥ Q *ᵥ ea + ea ⬝ᵥ Q *ᵥ ea + eb ⬝ᵥ Q *ᵥ ea) +
          (v ⬝ᵥ Q *ᵥ eb + ea ⬝ᵥ Q *ᵥ eb + eb ⬝ᵥ Q *ᵥ eb)) =
        (v ⬝ᵥ Q *ᵥ v + v ⬝ᵥ Q *ᵥ v) + (v ⬝ᵥ Q *ᵥ v + v ⬝ᵥ Q *ᵥ v) +
        (v ⬝ᵥ Q *ᵥ ea + v ⬝ᵥ Q *ᵥ ea) + (ea ⬝ᵥ Q *ᵥ v + ea ⬝ᵥ Q *ᵥ v) +
        (ea ⬝ᵥ Q *ᵥ ea + ea ⬝ᵥ Q *ᵥ ea) + (v ⬝ᵥ Q *ᵥ eb + v ⬝ᵥ Q *ᵥ eb) +
        (eb ⬝ᵥ Q *ᵥ v + eb ⬝ᵥ Q *ᵥ v) + (eb ⬝ᵥ Q *ᵥ eb + eb ⬝ᵥ Q *ᵥ eb) +
        (ea ⬝ᵥ Q *ᵥ eb + eb ⬝ᵥ Q *ᵥ ea) := by ring
  rw [hlin]
  simp only [hchar2, zero_add]
  exact hmul_ab

/-- **Sublinear-time impossibility for unrestricted non-oblivious Boolean branching programs**:
any general (non-oblivious, arbitrary-size) deterministic Boolean branching program computing
`BitString.quadForm Q`, where `Q + Qᵀ` has `blockRank ≥ 1` on every disjoint pair of size `≥ s`
(`2 * s ≤ m`), cannot run in time `m - 2 * s`. -/
theorem quadForm_sublinear_time_impossible {m s : ℕ}
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (h2s : 2 * s ≤ m)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B → s ≤ A.card → s ≤ B.card →
      1 ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (P : BranchingProgram (Fin m) Bool)
    (hP : ∀ x, P.eval x = BitString.quadForm Q x) :
    ¬ P.RunsInTime (m - 2 * s) := by
  classical
  intro hrun
  have hQ_ne : Q + Qᵀ ≠ 0 := by
    obtain ⟨A, _, hA⟩ := exists_subset_card_eq (by simp; omega : s ≤ (univ : Finset (Fin m)).card)
    have hdiff : s ≤ (univ \ A).card := by
      rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA]
      omega
    obtain ⟨B, hBsub, hB⟩ := exists_subset_card_eq hdiff
    exact add_transpose_ne_zero_of_blockRank_pos Q
      (hrank A B (disjoint_sdiff_self_right.mono_right hBsub) hA.ge hB.ge)
  have hpos_acc : 0 < #{x : Fin m → Bool | BitString.quadForm Q x = true} := by
    have hge := card_quadForm_true_ge Q hQ_ne
    have : 0 < 2 ^ m := pow_pos (by omega) m
    omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos_acc
  have hx₀_true : P.eval x₀ = true := by
    rw [hP x₀]
    exact (mem_filter.mp hx₀).2
  set Q₀ : Finset (Fin m) := P.queriesAt P.start (m - 2 * s) x₀
  have hQ₀_le : Q₀.card ≤ m - 2 * s := P.card_queriesAt_le P.start (m - 2 * s) x₀
  have hcompl_ge : 2 * s ≤ Q₀ᶜ.card := by
    have := card_compl_add_card Q₀
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (le_trans (by omega : s ≤ 2 * s) hcompl_ge)
  have hdiff_ge : s ≤ (Q₀ᶜ \ A).card := by
    rw [card_sdiff_of_subset hAsub, hAcard]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hdiff_ge
  have hAB : Disjoint A B := disjoint_sdiff_self_right.mono_right hBsub
  have hQ₀A : Disjoint Q₀ A := disjoint_compl_right.mono_right hAsub
  have hQ₀B : Disjoint Q₀ B := disjoint_compl_right.mono_right (hBsub.trans sdiff_subset)
  let C : Finset (Fin m) := (A ∪ B)ᶜ
  have hQ₀_sub_C : Q₀ ⊆ C := fun i hi => by
    rw [mem_compl, mem_union]
    push Not
    exact ⟨Finset.disjoint_left.mp hQ₀A hi, Finset.disjoint_left.mp hQ₀B hi⟩
  have hall_true : ∀ x : Fin m → Bool, (∀ i ∈ C, x i = x₀ i) → BitString.quadForm Q x = true := by
    intro x hxC
    rw [← hP x]
    have hdisj_compl : Disjoint Q₀ Cᶜ :=
      Finset.disjoint_right.mpr fun _ hi hiQ => (mem_compl.mp hi) (hQ₀_sub_C hiQ)
    have hstep := (P.iterStep_eq_of_disjoint_queriesAt hdisj_compl fun i hi =>
      hxC i (by simpa using hi)).1
    have hsink : P.stepOf (P.iterStep x₀ (m - 2 * s) P.start) = .sink true := by
      rw [P.stepOf_iterStep_eq_sink_of_evalTime_le x₀ (m - 2 * s) P.start (hrun x₀)]
      exact congrArg BranchingProgram.Step.sink hx₀_true
    exact P.eval_eq_of_stepOf_iterStep_sink x (m - 2 * s) P.start (hstep.symm ▸ hsink)
  have hsub_ne : (Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m) ≠ 0 := by
    intro h0
    have hr := hrank A B hAB hAcard.ge hBcard.ge
    have heq : (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)) =
        ((Q + Qᵀ).submatrix (Subtype.val : A → Fin m) (Subtype.val : B → Fin m)).rank :=
      (Q + Qᵀ).blockRank_eq_rank (↑A : Set (Fin m)) (↑B : Set (Fin m))
    rw [heq, h0, Matrix.rank_zero] at hr
    omega
  have hex_ab : ∃ (a : A) (b : B), (Q + Qᵀ) a.val b.val ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsub_ne (Matrix.ext fun a b => hall a b)
  obtain ⟨a, b, hab_nz⟩ := hex_ab
  have hab_ne : a.val ≠ b.val := fun h => Finset.disjoint_left.mp hAB a.property (h ▸ b.property)
  have haC : a.val ∉ C := fun h => (mem_compl.mp h) (mem_union_left B a.property)
  have hbC : b.val ∉ C := fun h => (mem_compl.mp h) (mem_union_right A b.property)
  let x10 : Fin m → Bool := Function.update x₀ a.val (!x₀ a.val)
  let x01 : Fin m → Bool := Function.update x₀ b.val (!x₀ b.val)
  let x11 : Fin m → Bool := Function.update x10 b.val (!x₀ b.val)
  have hval_true (x : Fin m → Bool) (hx : ∀ i ∈ C, x i = x₀ i) :
      (fun i => if x i then (1 : ZMod 2) else 0) ⬝ᵥ
        Q *ᵥ (fun i => if x i then (1 : ZMod 2) else 0) = 1 := by
    have h := hall_true x hx
    simp only [BitString.quadForm, BitString.bitVal] at h
    exact of_decide_eq_true h
  have hsum4 := quadForm_two_flip_sum_eq Q x₀ hab_ne
  dsimp only at hsum4
  rw [hval_true x₀ (fun _ _ => rfl),
    hval_true x10 (fun i hi => by simp [x10, show i ≠ a.val from fun h => haC (h ▸ hi)]),
    hval_true x01 (fun i hi => by simp [x01, show i ≠ b.val from fun h => hbC (h ▸ hi)]),
    hval_true x11 (fun i hi => by
      simp [x11, x10, show i ≠ b.val from fun h => hbC (h ▸ hi),
        show i ≠ a.val from fun h => haC (h ▸ hi)])] at hsum4
  have h0 : (1 : ZMod 2) + 1 + 1 + 1 = 0 := by decide
  rw [h0] at hsum4
  exact hab_nz hsum4.symm

end Cslib.BranchingPrograms

