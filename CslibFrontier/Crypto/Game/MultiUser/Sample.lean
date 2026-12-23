/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Generic Multi-User Non-Interactive Sampler Lift and Hybrid Engine

This module provides a generic `n`-user lift and hybrid reduction engine for non-interactive
distinguishing games whose single-user experiments draw a single encoded word from `realSample n`
or `idealSample n` and pass it to a distinguisher `D : Distinguisher` (`ℕ → List Bool → ProbComp
Bool`), such as key encapsulation mechanisms (`KEMINDCPA`).

At security parameter `n`, the `users n`-user experiment (`muSampleGame`) draws `users n`
independent samples via `OracleComp.replicate (users n)` and passes their `encList encBits`
encoding to `D n`.

The hybrid distinguishers place real samples in slots `< slot`, the single-user challenge in
`slot`, and ideal samples in slots `> slot`:

* `muSampleHybridAtSlot`: fixed-slot hybrid distinguisher (`slot : ℕ`), certified `IsPPT encBool`
  per fixed `slot` (`isPPT_muSampleHybridAtSlot`, with machine and polynomial depending on `slot`,
  not uniform in `slot`) and yielding both the triangle-inequality sum bound
  (`advantage_muSampleGame_le_sum`) and exact `users n * ε n` statistical
  (unbounded-distinguisher) transfer of `Game.IndistinguishableWithError`
  (`indistinguishableWithError_muSampleGame_unbounded`).
* `muSampleToSingleUserHybrid`: uniform-slot hybrid distinguisher parameterized by a slot sampler
  `sampleSlot : ℕ → ProbComp ℕ`, directly certified `IsPPT encBool`
  (`isPPT_muSampleToSingleUserHybrid`) whenever `sampleSlot` is strict PPT. Instantiated with an
  exact uniform sampler over `Fin (users n)` (such as `muUniformSlot`), it yields the exact
  factor-`users n` hybrid identity and bound (`advantage_muSampleGame_le_mul_unif`); instantiated
  with `muDyadicSlot` (`ProbComp.sampleDyadicIndex (users n - 1)`), it is strictly fair-coin PPT
  with factor at most `2 * users n` (`advantage_muSampleGame_le_two_mul_dyadic`) and proves
  asymptotic multi-user indistinguishability (`indistinguishable_muSampleGame`) for any unary
  polynomial-time user count `users : ℕ → ℕ`.

## Main definitions

* `Cslib.Crypto.singleSampleGame`, `Cslib.Crypto.muSampleGame`: single-user and `users n`-user
  sampling distinguishing experiments.
* `Cslib.Crypto.muUniformSlot`, `Cslib.Crypto.muDyadicSlot`: exact uniform and fair-coin dyadic
  slot samplers for `users n` users.
* `Cslib.Crypto.muSampleHybridAtSlot`, `Cslib.Crypto.muSampleToSingleUserHybrid`: fixed-slot and
  sampled single-user hybrid reductions.

## Main results

* `Cslib.Crypto.isPPT_muSampleHybridAtSlot`, `Cslib.Crypto.isPPT_muSampleToSingleUserHybrid`:
  explicit strict-PPT efficiency certificates for the hybrid reductions.
* `Cslib.Crypto.advantage_muSampleGame_le_sum`,
  `Cslib.Crypto.advantage_muSampleGame_eq_mul_hybrid`,
  `Cslib.Crypto.advantage_muSampleGame_le_mul_unif`,
  `Cslib.Crypto.advantage_muSampleGame_le_two_mul_dyadic`: concrete `ℝ≥0` hybrid bounds.
* `Cslib.Crypto.indistinguishableWithError_muSampleGame_unbounded`,
  `Cslib.Crypto.indistinguishable_muSampleGame`: statistical (unbounded-distinguisher) concrete
  error transfer and asymptotic computational multi-user security transfer from single-user
  indistinguishability.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped BigOperators NNReal

/-- Single-user non-interactive distinguishing experiment: draw one word from `sampler n` and
invoke `D n` on it. -/
@[expose] def singleSampleGame (sampler : ℕ → ProbComp (List Bool)) (D : Distinguisher)
    (n : ℕ) : Experiment := do
  let sample ← sampler n
  D n sample

/-- Multi-user non-interactive distinguishing experiment with `users n` independent users: draw
`users n` independent words from `sampler n` and pass their `encList encBits` encoding to `D n`. -/
@[expose] def muSampleGame (users : ℕ → ℕ) (sampler : ℕ → ProbComp (List Bool))
    (D : Distinguisher) (n : ℕ) : Experiment := do
  let samples ← OracleComp.replicate (users n) (sampler n)
  D n (encList encBits samples)

/-- Exact uniform challenge-slot sampler over `{0, …, users n - 1}` (returning `0` when
`users n = 0`). -/
@[expose] def muUniformSlot (users : ℕ → ℕ) (n : ℕ) : ProbComp ℕ :=
  if 0 < users n then Fin.val <$> ProbComp.unifFin (users n - 1) else pure 0

/-- Strict fair-coin dyadic challenge-slot sampler over `{0, …, dyadicSize (users n - 1) - 1}`
(returning `0` when `users n = 0`). -/
@[expose] noncomputable def muDyadicSlot (users : ℕ → ℕ) (n : ℕ) : ProbComp ℕ :=
  if 0 < users n then ProbComp.sampleDyadicIndex (users n - 1) else pure 0

/-- `muUniformSlot` has the uniform distribution on `Fin (users n)` whenever `users n ≠ 0`. -/
theorem eval_muUniformSlot {users : ℕ → ℕ} {n : ℕ} [NeZero (users n)] :
    ProbComp.eval (muUniformSlot users n) =
      (PMF.uniformOfFintype (Fin (users n))).map Fin.val := by
  have hpos : 0 < users n := NeZero.pos (users n)
  have heq : users n - 1 + 1 = users n := Nat.sub_add_cancel hpos
  simp only [muUniformSlot, hpos, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_unifFin]
  relabel_uniform (finCongr heq)

/-- `muDyadicSlot` has the uniform distribution on `Fin (dyadicSize (users n - 1))` whenever
`0 < users n`. -/
theorem eval_muDyadicSlot {users : ℕ → ℕ} {n : ℕ} (hpos : 0 < users n) :
    ProbComp.eval (muDyadicSlot users n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (users n - 1)))).map Fin.val := by
  simp only [muDyadicSlot, hpos, ↓reduceIte, ProbComp.eval_sampleDyadicIndex]

/-- `muDyadicSlot` is uniformly strict PPT whenever `users` is computable in unary polynomial
time. -/
@[program_certificate]
theorem isPPTOn_muDyadicSlot {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    IsPPTOn encUnary encUnary (muDyadicSlot users) := by
  realize_ppt [muDyadicSlot]

/-- Fixed-slot non-interactive multi-user hybrid distinguisher: places `slot` independent real
samples before the challenge `x` (slots `< slot`) and `users n - 1 - slot` independent ideal
samples after `x` (slots `> slot`), then runs `D n` on the encoded list. -/
@[expose] def muSampleHybridAtSlot (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher)
    (slot : ℕ) : Distinguisher :=
  fun n x => do
    let pre ← OracleComp.replicate slot (realSample n)
    let post ← OracleComp.replicate (users n - 1 - slot) (idealSample n)
    D n (encList encBits (pre ++ x :: post))

/-- Sampled non-interactive multi-user hybrid distinguisher: draws a challenge slot from
`sampleSlot n`; if `slot < users n`, runs `muSampleHybridAtSlot` with real samples in slots
`< slot`, the challenge in `slot`, and ideal samples in slots `> slot`, and otherwise outputs
`false`. -/
@[expose] def muSampleToSingleUserHybrid (users : ℕ → ℕ) (sampleSlot : ℕ → ProbComp ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher) : Distinguisher :=
  fun n x => do
    if 0 < users n then
      let slot ← sampleSlot n
      if slot < users n then
        muSampleHybridAtSlot users realSample idealSample D slot n x
      else
        pure false
    else
      pure false

/-- Per-fixed-slot strict-PPT certificate for `muSampleHybridAtSlot`: for each fixed `slot : ℕ`,
the hybrid distinguisher is `IsPPT encBool` whenever `users` is unary polynomial-time and
`realSample`, `idealSample`, and `D` are strict PPT. The realizing machine and polynomial depend on
`slot` (not uniform in `slot`); for a single uniform reduction across all slots, use
`muSampleToSingleUserHybrid` and `isPPT_muSampleToSingleUserHybrid`. -/
theorem isPPT_muSampleHybridAtSlot {users : ℕ → ℕ}
    {realSample idealSample : ℕ → ProbComp (List Bool)} {D : Distinguisher}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hreal : IsPPTOn encUnary encBits realSample)
    (hideal : IsPPTOn encUnary encBits idealSample)
    (hD : IsPPT encBool D) (slot : ℕ) :
    IsPPT encBool (muSampleHybridAtSlot users realSample idealSample D slot) := by
  have _ := hreal.preprocess (ComputableInPolyTime.fst encUnary encBits)
  have _ := hideal.preprocess (ComputableInPolyTime.fst encUnary encBits)
  exact IsPPTOn.isPPT (by realize_ppt [muSampleHybridAtSlot])

/-- `muSampleToSingleUserHybrid` preserves uniform strict PPT whenever `users` is unary
polynomial-time and `sampleSlot`, `realSample`, `idealSample`, and `D` are strict PPT. -/
theorem isPPT_muSampleToSingleUserHybrid {users : ℕ → ℕ} {sampleSlot : ℕ → ProbComp ℕ}
    {realSample idealSample : ℕ → ProbComp (List Bool)} {D : Distinguisher}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hreal : IsPPTOn encUnary encBits realSample)
    (hideal : IsPPTOn encUnary encBits idealSample)
    (hD : IsPPT encBool D) :
    IsPPT encBool (muSampleToSingleUserHybrid users sampleSlot realSample idealSample D) := by
  have _ := hsampleSlot.preprocess (ComputableInPolyTime.fst encUnary encBits)
  have _ := hreal.preprocess
    ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encProd encUnary encBits) encUnary))
  have _ := hideal.preprocess
    ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encProd encUnary encBits) encUnary))
  exact IsPPTOn.isPPT (by realize_ppt [muSampleToSingleUserHybrid, muSampleHybridAtSlot])

/-! ### Hybrid Equivalence and Concrete Advantage Bounds -/

/-- The `k`-th non-interactive multi-user hybrid: `k` independent real samples followed by
`users n - k` independent ideal samples. -/
private def muSampleHybridGame (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher)
    (n k : ℕ) : Experiment := do
  let pre ← OracleComp.replicate k (realSample n)
  let post ← OracleComp.replicate (users n - k) (idealSample n)
  D n (encList encBits (pre ++ post))

private theorem eval_muSampleHybridGame_zero (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (muSampleHybridGame users realSample idealSample D n 0) =
      ProbComp.eval (muSampleGame users idealSample D n) := by
  simp [muSampleHybridGame, muSampleGame]

private theorem eval_muSampleHybridGame_users (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (muSampleHybridGame users realSample idealSample D n (users n)) =
      ProbComp.eval (muSampleGame users realSample D n) := by
  simp [muSampleHybridGame, muSampleGame]

private theorem eval_singleSampleGame_real_atSlot (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher)
    {n slot : ℕ} (hslot : slot < users n) :
    ProbComp.eval (singleSampleGame realSample
        (muSampleHybridAtSlot users realSample idealSample D slot) n) =
      ProbComp.eval (muSampleHybridGame users realSample idealSample D n (slot + 1)) := by
  have hsub : users n - 1 - slot = users n - (slot + 1) := by omega
  simp only [singleSampleGame, muSampleHybridAtSlot, muSampleHybridGame, hsub,
    OracleComp.replicate_snoc, pmf_norm]
  pmf_swap with pre x
  simp only [List.append_assoc, List.singleton_append]

private theorem eval_singleSampleGame_ideal_atSlot (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher)
    {n slot : ℕ} (hslot : slot < users n) :
    ProbComp.eval (singleSampleGame idealSample
        (muSampleHybridAtSlot users realSample idealSample D slot) n) =
      ProbComp.eval (muSampleHybridGame users realSample idealSample D n slot) := by
  have hsucc : users n - slot = (users n - 1 - slot) + 1 := by omega
  simp only [singleSampleGame, muSampleHybridAtSlot, muSampleHybridGame, hsucc,
    OracleComp.replicate_succ, pmf_norm]
  pmf_swap

/-- Triangle-inequality hybrid sum bound for non-interactive multi-user games: the `users n`-user
advantage is at most the sum of single-user advantages over the `users n` fixed-slot hybrid
distinguishers. -/
theorem advantage_muSampleGame_le_sum (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval (muSampleGame users realSample D n))
        (ProbComp.eval (muSampleGame users idealSample D n)) ≤
      ∑ slot ∈ Finset.range (users n),
        Game.advantage
          (ProbComp.eval (singleSampleGame realSample
            (muSampleHybridAtSlot users realSample idealSample D slot) n))
          (ProbComp.eval (singleSampleGame idealSample
            (muSampleHybridAtSlot users realSample idealSample D slot) n)) := by
  rw [← eval_muSampleHybridGame_users users realSample idealSample D n,
    ← eval_muSampleHybridGame_zero users realSample idealSample D n]
  hybrid_step
  intro slot hlt
  rw [eval_singleSampleGame_real_atSlot users realSample idealSample D hlt,
    eval_singleSampleGame_ideal_atSlot users realSample idealSample D hlt, Game.advantage_comm]

/-- Exact uniform-slot hybrid identity for non-interactive multi-user games: whenever `sampleSlot n`
is uniform on `Fin capacity` with `users n ≤ capacity`, the `users n`-user distinguishing advantage
equals `capacity` times the single-user advantage of `muSampleToSingleUserHybrid` (including at
`users n = 0`, where both sides vanish). -/
theorem advantage_muSampleGame_eq_mul_hybrid (users : ℕ → ℕ) (sampleSlot : ℕ → ProbComp ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher)
    (n capacity : ℕ) [NeZero capacity] (hcap : users n ≤ capacity)
    (hlaw : 0 < users n →
      ProbComp.eval (sampleSlot n) = (PMF.uniformOfFintype (Fin capacity)).map Fin.val) :
    Game.advantage (ProbComp.eval (muSampleGame users realSample D n))
        (ProbComp.eval (muSampleGame users idealSample D n)) =
      (capacity : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (singleSampleGame realSample
            (muSampleToSingleUserHybrid users sampleSlot realSample idealSample D) n))
          (ProbComp.eval (singleSampleGame idealSample
            (muSampleToSingleUserHybrid users sampleSlot realSample idealSample D) n)) := by
  by_cases hpos : 0 < users n
  · have havg := Game.advantage_hybrid_average
      (fun k => ProbComp.eval (muSampleHybridGame users realSample idealSample D n k))
      (users n) capacity hcap
    rw [eval_muSampleHybridGame_zero, eval_muSampleHybridGame_users, Game.advantage_comm] at havg
    rw [havg]
    congr 1
    rw [Game.advantage_comm]
    congr 1
    · simp only [singleSampleGame, muSampleToSingleUserHybrid, hpos, ↓reduceIte,
        ProbComp.eval_bind, hlaw hpos, PMF.bind_map, Function.comp_def]
      pmf_swap with i
      by_cases hi : i.val < users n
      · simp only [hi, ↓reduceIte, ← ProbComp.eval_bind]
        exact (eval_singleSampleGame_real_atSlot users realSample idealSample D hi).symm
      · simp [hi]
    · simp only [singleSampleGame, muSampleToSingleUserHybrid, hpos, ↓reduceIte,
        ProbComp.eval_bind, hlaw hpos, PMF.bind_map, Function.comp_def]
      pmf_swap with i
      by_cases hi : i.val < users n
      · simp only [hi, ↓reduceIte, ← ProbComp.eval_bind]
        exact (eval_singleSampleGame_ideal_atSlot users realSample idealSample D hi).symm
      · simp [hi]
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp only [hzero, muSampleGame, singleSampleGame, muSampleToSingleUserHybrid,
      OracleComp.replicate_zero, lt_self_iff_false, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const, Game.advantage_self, mul_zero]

/-- Concrete `ℝ≥0` multi-user hybrid bound with exact factor `users n` using the uniform slot
sampler `muUniformSlot`. -/
theorem advantage_muSampleGame_le_mul_unif (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval (muSampleGame users realSample D n))
        (ProbComp.eval (muSampleGame users idealSample D n)) ≤
      (users n : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (singleSampleGame realSample
            (muSampleToSingleUserHybrid users (muUniformSlot users) realSample idealSample D)
            n))
          (ProbComp.eval (singleSampleGame idealSample
            (muSampleToSingleUserHybrid users (muUniformSlot users) realSample idealSample D)
            n)) := by
  by_cases hpos : 0 < users n
  · have : NeZero (users n) := ⟨Nat.ne_of_gt hpos⟩
    exact (advantage_muSampleGame_eq_mul_hybrid users (muUniformSlot users)
      realSample idealSample D n (users n) le_rfl (fun _ => eval_muUniformSlot)).le
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, muSampleGame]

/-- Shared dyadic-slot bound helper: if `0 < m` and `lhs ≤ dyadicSize (m - 1) * rhs` whenever
`m ≤ dyadicSize (m - 1)`, then `lhs ≤ (2 * m) * rhs`. -/
theorem le_two_mul_of_dyadic_bound {m : ℕ} {lhs rhs : ℝ≥0} (hpos : 0 < m)
    (h : ∀ [NeZero (dyadicSize (m - 1))],
      m ≤ dyadicSize (m - 1) → lhs ≤ (dyadicSize (m - 1) : ℝ≥0) * rhs) :
    lhs ≤ ((2 * m : ℕ) : ℝ≥0) * rhs := by
  have hcap : m ≤ dyadicSize (m - 1) := by
    have hlt := lt_dyadicSize (m - 1)
    omega
  have hle : dyadicSize (m - 1) ≤ 2 * m := by
    have h := dyadicSize_le (m - 1)
    omega
  have : NeZero (dyadicSize (m - 1)) := ⟨Nat.ne_of_gt (dyadicSize_pos _)⟩
  exact (h hcap).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le)

/-- Concrete `ℝ≥0` multi-user hybrid bound for the strict fair-coin PPT reduction using
`muDyadicSlot`, with factor at most `2 * users n`. -/
theorem advantage_muSampleGame_le_two_mul_dyadic (users : ℕ → ℕ)
    (realSample idealSample : ℕ → ProbComp (List Bool)) (D : Distinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval (muSampleGame users realSample D n))
        (ProbComp.eval (muSampleGame users idealSample D n)) ≤
      ((2 * users n : ℕ) : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (singleSampleGame realSample
            (muSampleToSingleUserHybrid users (muDyadicSlot users) realSample idealSample D) n))
          (ProbComp.eval (singleSampleGame idealSample
            (muSampleToSingleUserHybrid users (muDyadicSlot users) realSample idealSample D)
            n)) := by
  by_cases hpos : 0 < users n
  · refine le_two_mul_of_dyadic_bound hpos fun hcap => ?_
    exact (advantage_muSampleGame_eq_mul_hybrid users (muDyadicSlot users)
      realSample idealSample D n (dyadicSize (users n - 1)) hcap
      (fun _ => eval_muDyadicSlot hpos)).le
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, muSampleGame]

/-! ### Statistical Concrete-Error and Asymptotic Multi-User Indistinguishability -/

/-- Exact factor-`users n` statistical (unbounded-distinguisher) transfer of
`Game.IndistinguishableWithError` under the non-interactive multi-user lift.

This theorem quantifies over arbitrary distinguishers (`Admissible := fun _ => True`) and requires
no polynomial-time hypotheses on `users`, `realSample`, or `idealSample`. Do not instantiate
`Game.IndistinguishableWithError` with `IsPPT encBool` for computational security: because
`Game.IndistinguishableWithError` lets the distinguisher vary with `n` against a single error
schedule `ε n` and `IsPPT` places no uniform cap on machine states or polynomials,
`IsPPT`-admissible `Game.IndistinguishableWithError` collapses to statistical closeness. For
computational multi-user security, use `indistinguishable_muSampleGame` (asymptotic) or combine
`advantage_muSampleGame_le_two_mul_dyadic`, `isPPT_muSampleToSingleUserHybrid`, and
`isPPTOn_muDyadicSlot`. -/
theorem indistinguishableWithError_muSampleGame_unbounded {users : ℕ → ℕ}
    {realSample idealSample : ℕ → ProbComp (List Bool)} {ε : ℕ → ℝ≥0}
    (hsingle : Game.IndistinguishableWithError
      (fun D n => ProbComp.eval (singleSampleGame realSample D n))
      (fun D n => ProbComp.eval (singleSampleGame idealSample D n))
      (fun _ => True) ε) :
    Game.IndistinguishableWithError
      (fun D n => ProbComp.eval (muSampleGame users realSample D n))
      (fun D n => ProbComp.eval (muSampleGame users idealSample D n))
      (fun _ => True) (fun n => (users n : ℝ≥0) * ε n) := by
  intro D _ n
  refine (advantage_muSampleGame_le_sum users realSample idealSample D n).trans ?_
  calc
    ∑ slot ∈ Finset.range (users n),
        Game.advantage
          (ProbComp.eval (singleSampleGame realSample
            (muSampleHybridAtSlot users realSample idealSample D slot) n))
          (ProbComp.eval (singleSampleGame idealSample
            (muSampleHybridAtSlot users realSample idealSample D slot) n))
      ≤ ∑ _ ∈ Finset.range (users n), ε n :=
        Finset.sum_le_sum fun slot _ => hsingle _ trivial n
    _ = (users n : ℝ≥0) * ε n := by simp

/-- Twice any unary polynomial-time user-count schedule is polynomially bounded. -/
theorem polynomiallyBounded_two_mul_of_unary {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    PolynomiallyBounded (fun n => 2 * users n) := by
  obtain ⟨c, d, hlen⟩ := husers.polyBounded_length.exists_le
  refine polynomiallyBounded_iff_le.mpr ⟨2 * c, d, fun n => ?_⟩
  have h1 := hlen n
  simp only [encUnary_apply, List.length_replicate] at h1
  have h2 := Nat.mul_le_mul_left 2 h1
  simpa only [Nat.mul_assoc] using h2

/-- **Asymptotic non-interactive multi-user hybrid theorem**: single-user indistinguishability
implies `users n`-user indistinguishability for any unary polynomial-time user count
`users : ℕ → ℕ`, via the certified strict-PPT dyadic hybrid reduction
`muSampleToSingleUserHybrid`. -/
theorem indistinguishable_muSampleGame {users : ℕ → ℕ}
    {realSample idealSample : ℕ → ProbComp (List Bool)}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hreal : IsPPTOn encUnary encBits realSample)
    (hideal : IsPPTOn encUnary encBits idealSample)
    (hsingle : Game.Indistinguishable
      (fun D n => ProbComp.eval (singleSampleGame realSample D n))
      (fun D n => ProbComp.eval (singleSampleGame idealSample D n))
      (IsPPT encBool)) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval (muSampleGame users realSample D n))
      (fun D n => ProbComp.eval (muSampleGame users idealSample D n))
      (IsPPT encBool) := by
  refine Game.Indistinguishable.of_reduction hsingle
    (muSampleToSingleUserHybrid users (muDyadicSlot users) realSample idealSample)
    (fun D hD => isPPT_muSampleToSingleUserHybrid husers (isPPTOn_muDyadicSlot husers)
      hreal hideal hD)
    (fun D _ => ⟨fun n => 2 * users n, fun _ => 0,
      polynomiallyBounded_two_mul_of_unary husers, negligible_zero, fun n => ?_⟩)
  simpa only [add_zero] using
    advantage_muSampleGame_le_two_mul_dyadic users realSample idealSample D n

end Cslib.Crypto
