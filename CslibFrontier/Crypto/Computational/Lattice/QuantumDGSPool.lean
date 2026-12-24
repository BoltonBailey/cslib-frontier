/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.HybridQPT
public import CslibFrontier.Crypto.Computational.Lattice.PoolBDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumStepCompiled
public import CslibFrontier.Crypto.Computational.Lattice.RegevStepParams

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Input Encoding, Pool-Reuse Kernel, and Initial Pool for Iterative Quantum `DGS`

This module provides the structured input, uniform pool sizing, pool-reuse Markov kernel, additive
`CloseTo` induction, and initial `sampleDComp` pool for finite-parameter iterative quantum discrete
Gaussian sampling (`CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE`). It is an
intermediate step toward the `ROADMAP.md` worst-case to average-case LWE landmark (`#1213`, after
[Regev2009], using the smoothing parameter of [MicciancioRegev2007] and the Klein–GPV initial
sampler of [GentryPeikertVaikuntanathan2008]), not a registered cited result in
`CslibFrontierResults/`, and claims no exact theorem-level correspondence with [Regev2009].

## Overview

1. **Structured input and uniform pool size (`QuantumDGSInput`).** Given a primal integer basis `B`
   (`n = basisB.numRows`), binary target squared width `targetWidthSq`, binary modulus `q`, unary
   per-round sample count `m`, binary squared upper noise width `alphaSq` (`α = √alphaSq`), and
   unary precision/error budgets `noiseBits`, `precBits`, `invStepEps`, `QuantumDGSInput.schedule`
   forms the two-stage rational schedule `widthSq 0, ..., widthSq S = preFinalWidthSq,
   widthSq (S + 1) = targetWidthSq` (`S = schedule.stepCount`). Because
   `preFinalWidthSq ≤ widthSq k` for every `k ≤ S`, the round-`k` dual-lattice squared decoding
   radius is bounded by the single rational `maxDualDistSq = alphaSq * q² / (2 * preFinalWidthSq)`,
   keeping the lifting-round count `K = dualLiftRounds basisB maxDualDistSq` and pool size
   `N = poolSize = bddPoolSize m basisB maxDualDistSq` constant across all rounds. In the smoothing
   regime with `0 < ε ≤ 1 / 2`, `QuantumDGSInput.dualLiftRounds_maxDualDistSq_le_of_smoothing`
   bounds `maxDualDistSq ≤ alphaSq` and `K ≤ dualLiftRounds basisB alphaSq`, independently of
   `targetWidthSq` and `q`.
2. **Pool-reuse Markov kernel and additive induction (`regevDGSStepSample`, `regevDGSNextPool`,
   `closeTo_bind_regevDGSNextPool_of_bdd_prob`, `closeTo_iterativeQuantumDGS_pool`).** Given a fixed
   pool `pool`, `regevDGSNextPool` executes a compiled `GateCode` quantum step independently
   `poolSize` times, reusing `pool` with a fresh uniform coin tape of length `coinLen pool` on each
   call. Marginal closeness of `μ_pool.bind step` alone does **not** imply closeness of the
   pool-reusing `poolSize`-fold draw (a concrete counterexample is included at the end of this
   file). Applying `CloseTo.iid` to the *pointwise* per-`(pool, coins)` partial-failure bound for
   each fixed `pool` before averaging over `pool ~ μ_pool` and `coins ~ uniformList (coinLen pool)`
   via `CloseTo.bind_right_tsum`, `PMF.tsum_bind_mul`, `PMF.tsum_map_mul`, and
   `tsum_toReal_mul_sqrt_bddBallBadMass_le` yields error `poolSize * (ε_base + √2 * √δ_bdd)` without
   truncating an infinite-support ideal pool. Inducting over `rounds` steps of `Fin.foldlM` gives
   strictly additive error `poolSize * δ₀ + rounds * poolSize * ε_step` (so
   `poolSize * δ₀ + (S + 1) * poolSize * ε_step` at `rounds = S + 1`).
3. **Initial pool (`regevDGSInitPool`).** Draws `poolSize` independent centered coordinate vectors
   from `sampleDComp` via `SampleDInput.ofPrecision` at squared width `widthSq 0` and unary
   precision `precBits`, with an unconditional `IsHybridQPTOn` certificate (zero quantum queries)
   and half-`L¹` `CloseTo` distance `poolSize * (1 / 2) ^ precBits` from the ideal i.i.d.
   `intLatticeBasis B hB` coordinate pool (`closeTo_regevDGSInitPool`).

## Scope and limitations

`regevDGSStepSample`, `regevDGSNextPool`, and `regevDGSInitPool` are `noncomputable` `PMF` laws
(not executable Lean programs); `isHybridQPTOn_regevDGSInitPool` provides the uniform machine
certificate for the initial pool. Note that `closeTo_regevDGSInitPool` requires `0 < n`,
`0 < modulus`, `0 < alphaSq`, and `0 < targetWidthSq` because `preFinalWidthSq` (and hence
`widthSq 0`) vanishes whenever any of those four parameters is zero.

## Main definitions

* `Cslib.Crypto.QuantumDGSInput`, `Cslib.Crypto.QuantumDGSInput.enc`: structured input record and
  length-framed encoding for finite-parameter iterative quantum `DGS`.
* `Cslib.Crypto.QuantumDGSInput.schedule`, `Cslib.Crypto.QuantumDGSInput.maxDualDistSq`,
  `Cslib.Crypto.QuantumDGSInput.poolSize`, `Cslib.Crypto.QuantumDGSInput.stepError`: induced
  two-stage schedule, uniform dual squared-radius cap, uniform pool size, and per-step `CloseTo`
  error bound.
* `Cslib.Crypto.regevDGSStepSample`, `Cslib.Crypto.regevDGSNextPool`: single fresh-coin compiled
  `GateCode` quantum step and `poolSize`-fold pool-reuse Markov kernel.
* `Cslib.Crypto.regevDGSInitPool`: initial `sampleDComp`-backed i.i.d. basis-coordinate pool at
  `widthSq 0`.

## Main results

* `Cslib.Crypto.QuantumDGSInput.computableInPolyTime_schedule`,
  `Cslib.Crypto.QuantumDGSInput.computableInPolyTime_maxDualDistSq`,
  `Cslib.Crypto.QuantumDGSInput.computableInPolyTime_poolSize`: polynomial-time certificates for
  `schedule`, `maxDualDistSq`, and unary `poolSize`.
* `Cslib.Crypto.QuantumDGSInput.dualLiftRounds_maxDualDistSq_le_of_smoothing`: width- and
  modulus-independent upper bound `maxDualDistSq ≤ alphaSq` and
  `dualLiftRounds basisB maxDualDistSq ≤ dualLiftRounds basisB alphaSq` for `0 < ε ≤ 1 / 2`.
* `Cslib.Crypto.closeTo_bind_regevDGSNextPool_of_bdd_prob`: pool-reuse `CloseTo` bound via
  pointwise `CloseTo.iid` followed by joint `(pool, coins)` Jensen averaging.
* `Cslib.Crypto.closeTo_iterativeQuantumDGS_pool`: additive `CloseTo` induction across `rounds`
  applications of `regevDGSNextPool` (`poolSize * δ₀ + rounds * poolSize * ε_step`).
* `Cslib.Crypto.isHybridQPTOn_regevDGSInitPool`, `Cslib.Crypto.closeTo_regevDGSInitPool`:
  unconditional `IsHybridQPTOn` certificate and `poolSize * (1 / 2) ^ precBits` closeness bound for
  the initial `sampleDComp` pool.

## References

Cited as background (internal section, lemma, and page locators were not inspected here and are
omitted):

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum
open Module Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal IntTable Real _root_.Matrix
open scoped RegevScheduleInput SampleDInput

/-! ### 1. Structured input and uniform pool sizing -/

/-- Structured input record for the finite-parameter iterative quantum `DGS` reduction on
`intLattice B`. Binary fields are `targetWidthSq`, `modulus`, and `alphaSq`; unary fields are
`secParam`, `sampleCount`, `noiseBits`, `precBits`, and `invStepEps`. -/
structure QuantumDGSInput where
  /-- Security parameter forwarded to `scaledDualBDDFromPool` (unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix `B` whose columns generate `intLattice B`. -/
  basisB : IntTable
  /-- Exact rational squared target primal `DGS` width `r_target²` (binary). -/
  targetWidthSq : ℚ
  /-- LWE modulus `q` (binary). -/
  modulus : ℕ
  /-- Per-lifting-round rounded search-LWE sample count `m` (unary). -/
  sampleCount : ℕ
  /-- Exact rational squared upper LWE noise width `α²` (binary). -/
  alphaSq : ℚ
  /-- Scalar-noise precision parameter for `sampleRegevRounded` (unary). -/
  noiseBits : ℕ
  /-- Initial `sampleDComp` precision parameter (unary). -/
  precBits : ℕ
  /-- Inverse per-step controllable-error budget, clamped to `max 1 invStepEps` (unary). -/
  invStepEps : ℕ
  deriving DecidableEq, Repr

namespace QuantumDGSInput

/-- Length-framed encoding of `QuantumDGSInput`: unary `secParam`, `sampleCount`, `noiseBits`,
`precBits`, and `invStepEps`; `IntTable.enc` for `basisB`; binary `encNat` for `modulus`; and
binary `encRat` for `targetWidthSq` and `alphaSq`. -/
enc_structure enc : QuantumDGSInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  targetWidthSq : encRat,
  modulus : encNat,
  sampleCount : encUnary,
  alphaSq : encRat,
  noiseBits : encUnary,
  precBits : encUnary,
  invStepEps : encUnary

/-- Induced two-stage rational width schedule for `inp`. -/
@[expose] def schedule (inp : QuantumDGSInput) : RegevScheduleInput :=
  ⟨inp.basisB, inp.modulus, inp.alphaSq, inp.targetWidthSq, inp.precBits⟩

/-- Uniform rational upper bound `alphaSq * q² / (2 * preFinalWidthSq)` on the dual-lattice squared
`BDD` decoding radius across all rounds `k ≤ schedule.stepCount` (totalized to `0` when
`preFinalWidthSq = 0`). -/
@[expose] def maxDualDistSq (inp : QuantumDGSInput) : ℚ :=
  inp.alphaSq * (inp.modulus : ℚ) ^ 2 / (2 * inp.schedule.preFinalWidthSq)

/-- Uniform number of `intLatticeBasis` coordinate samples maintained in each round's pool. -/
@[expose] def poolSize (inp : QuantumDGSInput) : ℕ :=
  bddPoolSize inp.sampleCount inp.basisB inp.maxDualDistSq

/-- Single-sample per-round half-`L¹` `CloseTo` error bound combining gate compilation, `2n`-fold
Gaussian state preparation, `QFT` truncation and dual sampling (`1 / max 1 invStepEps +
8 * exp (-4 * n)`), and partial-failure `BDD` Jensen averaging (`√2 * √δ_bdd`). -/
@[expose] noncomputable def stepError (inp : QuantumDGSInput) (ε δ_lwe : ℝ) : ℝ :=
  1 / ((max 1 inp.invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (inp.basisB.numRows : ℝ)) +
    √2 * √((dualLiftRounds inp.basisB inp.maxDualDistSq : ℝ) *
      (δ_lwe + (inp.sampleCount : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ inp.noiseBits)))

end QuantumDGSInput

open scoped QuantumDGSInput

private theorem dualLiftRounds_mono (T : IntTable) {d₁ d₂ : ℚ} (hd₁ : 0 ≤ d₁) (hle : d₁ ≤ d₂) :
    dualLiftRounds T d₁ ≤ dualLiftRounds T d₂ := by
  unfold dualLiftRounds
  refine Nat.add_le_add_right (Nat.div_le_div_right (Nat.log_mono_right
    (Nat.add_le_add_right ?_ 1))) 1
  have h1 : (d₁.num.toNat : ℚ) = d₁.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd₁)
  have h2 : (d₂.num.toNat : ℚ) = d₂.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hd₁.trans hle))
  have hq : (4 * intTableFrobSq T * d₁.num.toNat : ℚ) / (d₁.den : ℚ) ≤
      (4 * intTableFrobSq T * d₂.num.toNat : ℚ) / (d₂.den : ℚ) := by
    rw [mul_div_assoc, mul_div_assoc, h1, h2, Rat.num_div_den, Rat.num_div_den]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hcross : 4 * intTableFrobSq T * d₁.num.toNat * d₂.den ≤
      4 * intTableFrobSq T * d₂.num.toNat * d₁.den := by
    have hmul := (div_le_div_iff₀ (Nat.cast_pos.mpr d₁.pos) (Nat.cast_pos.mpr d₂.pos)).mp hq
    exact_mod_cast hmul
  refine (Nat.le_div_iff_mul_le d₂.pos).mpr ?_
  refine Nat.le_of_mul_le_mul_right ?_ d₁.pos
  calc (4 * intTableFrobSq T * d₁.num.toNat / d₁.den) * d₂.den * d₁.den
      = (4 * intTableFrobSq T * d₁.num.toNat / d₁.den * d₁.den) * d₂.den := by ring
    _ ≤ (4 * intTableFrobSq T * d₁.num.toNat) * d₂.den :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ 4 * intTableFrobSq T * d₂.num.toNat * d₁.den := hcross

/-- In the smoothing regime (`0 < ε ≤ 1 / 2`, `2 * √n / √alphaSq * η_ε(intLattice B) ≤
√targetWidthSq`), `maxDualDistSq` is at most `alphaSq` (since `η_ε(intLattice B) > 1 / 2` cancels
`q²`), and hence `dualLiftRounds` is bounded by `dualLiftRounds basisB alphaSq` independently of
`targetWidthSq` and `modulus` (including at `n = 0`, `modulus = 0`, and `alphaSq = 0`). -/
theorem QuantumDGSInput.dualLiftRounds_maxDualDistSq_le_of_smoothing {n : ℕ}
    {inp : QuantumDGSInput} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0) (hα : 0 ≤ inp.alphaSq)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (htarget : 2 * √(n : ℝ) / √(inp.alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √(inp.targetWidthSq : ℝ)) :
    inp.maxDualDistSq ≤ inp.alphaSq ∧
      dualLiftRounds inp.basisB inp.maxDualDistSq ≤ dualLiftRounds inp.basisB inp.alphaSq := by
  have hzero (h0 : inp.maxDualDistSq = 0) :
      inp.maxDualDistSq ≤ inp.alphaSq ∧
        dualLiftRounds inp.basisB inp.maxDualDistSq ≤ dualLiftRounds inp.basisB inp.alphaSq := by
    rw [h0]
    exact ⟨hα, dualLiftRounds_mono inp.basisB le_rfl hα⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hzero (by simp [maxDualDistSq, schedule, RegevScheduleInput.preFinalWidthSq, hbasis])
  rcases Nat.eq_zero_or_pos inp.modulus with hq0 | hq
  · exact hzero (by simp [maxDualDistSq, hq0])
  rcases hα.eq_or_lt with hα0 | hαpos
  · exact hzero (by simp [maxDualDistSq, ← hα0])
  have hη_half := half_lt_smoothingParameter_intLattice hn hB hε0 hε
  have hη_pos : 0 < smoothingParameter (intLattice B) ε := by linarith
  have hsm := inp.schedule.smoothing_le_sqrt_widthSq B
    (by simp [schedule, hbasis]) hn hαpos ε htarget le_rfl
  rw [RegevScheduleInput.widthSq_stepCount] at hsm
  have hq_sched : 0 < inp.schedule.modulus := hq
  have hpre_posR : (0 : ℝ) < (inp.schedule.preFinalWidthSq : ℝ) :=
    Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity) hsm)
  have hsq := pow_le_pow_left₀ (by positivity) hsm 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hpre_posR.le] at hsq
  have hq2_R : (inp.modulus : ℝ) ^ 2 ≤ 2 * (inp.schedule.preFinalWidthSq : ℝ) := by
    have hη2 : (1 / 4 : ℝ) ≤ smoothingParameter (intLattice B) ε ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hη2 (sq_nonneg (inp.modulus : ℝ))
    dsimp only [schedule] at hsq ⊢
    linarith
  have hq2 : (inp.modulus : ℚ) ^ 2 ≤ 2 * inp.schedule.preFinalWidthSq :=
    (Rat.cast_le (K := ℝ)).mp (by simpa using hq2_R)
  have hpre_pos : 0 < inp.schedule.preFinalWidthSq := Rat.cast_pos.mp hpre_posR
  have hle : inp.maxDualDistSq ≤ inp.alphaSq :=
    (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hq2 hαpos.le)
  have hnn : 0 ≤ inp.maxDualDistSq := div_nonneg (by positivity) (by positivity)
  exact ⟨hle, dualLiftRounds_mono inp.basisB hnn hle⟩

section InputPolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc
  RegevScheduleInput.enc QuantumDGSInput.enc

/-- `QuantumDGSInput.schedule` is computable in polynomial time (converting unary `precBits` to
binary `encNat`). -/
@[fun_prop]
theorem QuantumDGSInput.computableInPolyTime_schedule :
    ComputableInPolyTime QuantumDGSInput.schedule QuantumDGSInput.enc RegevScheduleInput.enc := by
  have hid := id' (encIn := QuantumDGSInput.enc)
  exact RegevScheduleInput.enc_mk_polyTime
    (QuantumDGSInput.enc_basisB_polyTime hid)
    (QuantumDGSInput.enc_modulus_polyTime hid)
    (QuantumDGSInput.enc_alphaSq_polyTime hid)
    (QuantumDGSInput.enc_targetWidthSq_polyTime hid)
    (unary_to_binary.comp (QuantumDGSInput.enc_precBits_polyTime hid))

/-- `QuantumDGSInput.maxDualDistSq` is computable in polynomial time in binary `encRat`. -/
@[fun_prop]
theorem QuantumDGSInput.computableInPolyTime_maxDualDistSq :
    ComputableInPolyTime QuantumDGSInput.maxDualDistSq QuantumDGSInput.enc encRat := by
  have hpre : ComputableInPolyTime (fun inp : QuantumDGSInput => inp.schedule.preFinalWidthSq)
      QuantumDGSInput.enc encRat :=
    RegevScheduleInput.computableInPolyTime_preFinalWidthSq.comp
      QuantumDGSInput.computableInPolyTime_schedule
  polytime [QuantumDGSInput.maxDualDistSq]

/-- `QuantumDGSInput.poolSize` is computable in polynomial time in unary. -/
@[fun_prop]
theorem QuantumDGSInput.computableInPolyTime_poolSize :
    ComputableInPolyTime QuantumDGSInput.poolSize QuantumDGSInput.enc encUnary := by
  have hid := id' (encIn := QuantumDGSInput.enc)
  exact computableInPolyTime_bddPoolSize
    (QuantumDGSInput.enc_sampleCount_polyTime hid)
    (QuantumDGSInput.enc_basisB_polyTime hid)
    QuantumDGSInput.computableInPolyTime_maxDualDistSq

end InputPolyTime

/-! ### 2. Pool-reuse Markov kernel and additive `CloseTo` induction -/

/-- Single fresh-coin compiled `GateCode` quantum `DGS` step: draws a uniform coin tape of length
`coinLen`, runs `Circuit.ofCodes (width coins) (gates coins)` on a fresh all-zero register
`inputState (width coins) []`, measures in the computational basis, and decodes via
`qftDualDecodeCoordsBits decodeInst`. -/
@[expose] noncomputable def regevDGSStepSample
    (coinLen : ℕ) (width : List Bool → ℕ) (gates : List Bool → List GateCode)
    (decodeInst : AffineShiftInstance) : PMF (List ℤ) :=
  (BitString.uniformList coinLen).bind fun coins =>
    measureOut
      ((Circuit.ofCodes (width coins) (gates coins)).run (inputState (width coins) []))
      (Circuit.norm_run _ _)
      (fun y => qftDualDecodeCoordsBits decodeInst (List.ofFn y))

/-- Pool-reuse Markov kernel for one round of Regev's iterative quantum `DGS` reduction: given a
current pool `pool`, executes `regevDGSStepSample` independently `poolSize` times (reusing `pool`
with a fresh uniform coin tape of length `coinLen pool` on each execution) and collects the
resulting basis-coordinate lists via `List.ofFn`. -/
@[expose] noncomputable def regevDGSNextPool
    (poolSize : ℕ) (coinLen : List (List ℤ) → ℕ)
    (width : List (List ℤ) → List Bool → ℕ)
    (gates : List (List ℤ) → List Bool → List GateCode)
    (decodeInst : AffineShiftInstance)
    (pool : List (List ℤ)) : PMF (List (List ℤ)) :=
  (PMF.iid (regevDGSStepSample (coinLen pool) (width pool) (gates pool) decodeInst) poolSize).map
    List.ofFn

/-- **Pool-reuse `CloseTo` bound for `regevDGSNextPool`:** if, for every supported pool `pool` and
every coin tape `coins` of length `coinLen pool`, the single compiled `GateCode` execution is
within `ε_base + √2 * √(bddBallBadMass ... (solve pool coins))` of `ν_ideal` (with `0 ≤ ε_base`),
and for every truncation-ball point `(u, z)` the joint failure probability over `pool ~ μ_pool` and
`coins ~ BitString.uniformList (coinLen pool)` is at most `δ_bdd`, then reusing `pool` across
`poolSize` independent fresh-coin executions is within `poolSize * (ε_base + √2 * √δ_bdd)` of
`poolSize` i.i.d. draws from `ν_ideal`.

Applying `CloseTo.iid` pointwise for each fixed `pool` before averaging over `pool ~ μ_pool` is
essential: marginal closeness of a single draw alone does not bound correlated pool reuse. -/
theorem closeTo_bind_regevDGSNextPool_of_bdd_prob {n : ℕ}
    (μ_pool : PMF (List (List ℤ))) (ν_ideal : PMF (List ℤ)) (poolSize : ℕ)
    (coinLen : List (List ℤ) → ℕ)
    (width : List (List ℤ) → List Bool → ℕ)
    (gates : List (List ℤ) → List Bool → List GateCode)
    (decodeInst : AffineShiftInstance)
    {B₀ : Matrix (Fin n) (Fin n) ℤ} {M Q : ℕ} {T s Ru d ε_base δ_bdd : ℝ}
    {solve : List (List ℤ) → List Bool → List ℚ → List ℤ}
    (hε : 0 ≤ ε_base)
    (hrun : ∀ pool ∈ μ_pool.support, ∀ coins ∈ (BitString.uniformList (coinLen pool)).support,
      CloseTo
        (measureOut
          ((Circuit.ofCodes (width pool coins) (gates pool coins)).run
            (inputState (width pool coins) []))
          (Circuit.norm_run _ _)
          (fun y => qftDualDecodeCoordsBits decodeInst (List.ofFn y)))
        ν_ideal
        (ENNReal.ofReal
          (ε_base + √2 * √(bddBallBadMass B₀ M Q T s Ru d (solve pool coins)))))
    (hfail : ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      ((μ_pool.bind fun pool => (BitString.uniformList (coinLen pool)).map (pool, ·)).toOuterMeasure
        {p | ¬ BDD.IsSolution (intLattice B₀) d
          (qftGridTarget M Q (affineLatticeShift B₀ M Q u z))
          (toVecℤ fun i : Fin n =>
            (solve p.1 p.2 (qftGridTargetList M Q
              (affineLatticeShift B₀ M Q u z))).getD i.val 0)}).toReal ≤ δ_bdd) :
    CloseTo (μ_pool.bind (regevDGSNextPool poolSize coinLen width gates decodeInst))
      ((PMF.iid ν_ideal poolSize).map List.ofFn)
      (ENNReal.ofReal ((poolSize : ℝ) * (ε_base + √2 * √δ_bdd))) := by
  let joint := μ_pool.bind fun pool => (BitString.uniformList (coinLen pool)).map (pool, ·)
  let errR (p : List (List ℤ) × List Bool) : ℝ :=
    ε_base + √2 * √(bddBallBadMass B₀ M Q T s Ru d (solve p.1 p.2))
  have hpool : ∀ pool ∈ μ_pool.support,
      CloseTo (regevDGSNextPool poolSize coinLen width gates decodeInst pool)
        ((PMF.iid ν_ideal poolSize).map List.ofFn)
        ((poolSize : ℝ≥0∞) *
          ∑' coins, BitString.uniformList (coinLen pool) coins *
            ENNReal.ofReal (errR (pool, coins))) := fun pool hp => by
    have h1 := CloseTo.bind_right_tsum (BitString.uniformList (coinLen pool))
      (g := fun _ => ν_ideal) (hrun pool hp)
    rw [PMF.bind_const] at h1
    exact (h1.iid poolSize).map List.ofFn
  have hmix := CloseTo.bind_right_tsum μ_pool
    (g := fun _ => (PMF.iid ν_ideal poolSize).map List.ofFn) hpool
  rw [PMF.bind_const] at hmix
  refine hmix.mono ?_
  have hpull : (∑' pool, μ_pool pool * ((poolSize : ℝ≥0∞) *
      ∑' coins, BitString.uniformList (coinLen pool) coins *
        ENNReal.ofReal (errR (pool, coins)))) =
      (poolSize : ℝ≥0∞) * ∑' p, joint p * ENNReal.ofReal (errR p) := by
    simp_rw [mul_left_comm (μ_pool _) (poolSize : ℝ≥0∞), ENNReal.tsum_mul_left]
    rw [PMF.tsum_bind_mul]
    simp_rw [PMF.tsum_map_mul]
  rw [hpull, ENNReal.ofReal_mul (Nat.cast_nonneg poolSize), ENNReal.ofReal_natCast]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have herr_nn (p : List (List ℤ) × List Bool) : 0 ≤ errR p := add_nonneg hε (by positivity)
  have hsum_sq : Summable fun p =>
      (joint p).toReal * √(bddBallBadMass B₀ M Q T s Ru d (solve p.1 p.2)) :=
    PMF.summable_toReal_mul_of_abs_le joint _ (C := 1) fun p _ =>
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le
        (Real.sqrt_le_one.mpr (bddBallBadMass_le_one ..))
  have hsum_err : Summable fun p => (joint p).toReal * errR p := by
    simpa only [errR, mul_add, mul_left_comm _ √2] using
      ((PMF.summable_toReal joint).mul_right ε_base).add (hsum_sq.mul_left √2)
  have hterm (p : List (List ℤ) × List Bool) :
      joint p * ENNReal.ofReal (errR p) = ENNReal.ofReal ((joint p).toReal * errR p) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (joint.apply_ne_top p)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun p => mul_nonneg ENNReal.toReal_nonneg (herr_nn p)) hsum_err]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [errR]
  rw [PMF.tsum_toReal_mul_affine joint ε_base √2 hsum_sq]
  have hj := tsum_toReal_mul_sqrt_bddBallBadMass_le joint B₀ M Q T s Ru d
    (fun p => solve p.1 p.2) hfail
  linarith [mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg 2)]

/-- **Additive `CloseTo` induction for iterative pool-reuse quantum `DGS`:** starting from an
initial pool distribution `μ₀` within `poolSize * δ₀` of `poolSize` i.i.d. draws from `ideal 0`, if
each round `k < rounds` maps the ideal round-`k` pool via `regevDGSNextPool` to within
`poolSize * ε_step` of the ideal round-`(k + 1)` pool, then `rounds` rounds of `Fin.foldlM` stay
within `poolSize * δ₀ + rounds * poolSize * ε_step` of the ideal round-`rounds` pool. At
`rounds = S + 1`, this gives `poolSize * δ₀ + (S + 1) * poolSize * ε_step`. -/
theorem closeTo_iterativeQuantumDGS_pool
    (μ₀ : PMF (List (List ℤ))) (ideal : ℕ → PMF (List ℤ))
    (poolSize rounds : ℕ)
    (coinLen : ℕ → List (List ℤ) → ℕ)
    (width : ℕ → List (List ℤ) → List Bool → ℕ)
    (gates : ℕ → List (List ℤ) → List Bool → List GateCode)
    (decodeInst : ℕ → AffineShiftInstance)
    {δ₀ ε_step : ℝ} (hδ₀ : 0 ≤ δ₀) (hε : 0 ≤ ε_step)
    (hinit : CloseTo μ₀ ((PMF.iid (ideal 0) poolSize).map List.ofFn)
      (ENNReal.ofReal ((poolSize : ℝ) * δ₀)))
    (hstep : ∀ k < rounds,
      CloseTo
        (((PMF.iid (ideal k) poolSize).map List.ofFn).bind
          (regevDGSNextPool poolSize (coinLen k) (width k) (gates k) (decodeInst k)))
        ((PMF.iid (ideal (k + 1)) poolSize).map List.ofFn)
        (ENNReal.ofReal ((poolSize : ℝ) * ε_step))) :
    CloseTo
      (μ₀.bind fun p₀ => Fin.foldlM rounds
        (fun p i => regevDGSNextPool poolSize (coinLen i.val) (width i.val) (gates i.val)
          (decodeInst i.val) p) p₀)
      ((PMF.iid (ideal rounds) poolSize).map List.ofFn)
      (ENNReal.ofReal ((poolSize : ℝ) * δ₀ + (rounds : ℝ) * (poolSize : ℝ) * ε_step)) := by
  let Φ (k : ℕ) := regevDGSNextPool poolSize (coinLen k) (width k) (gates k) (decodeInst k)
  induction rounds with
  | zero =>
    simpa only [Fin.foldlM_zero, PMF.monad_pure_eq_pure, PMF.bind_pure, Nat.cast_zero, zero_mul,
      add_zero] using hinit
  | succ r ih =>
    have hprev := ih fun k hk => hstep k (Nat.lt_succ_of_lt hk)
    have hfold : (μ₀.bind fun p₀ => Fin.foldlM (r + 1) (fun p i => Φ i.val p) p₀) =
        (μ₀.bind fun p₀ => Fin.foldlM r (fun p i => Φ i.val p) p₀).bind (Φ r) := by
      simp only [Fin.foldlM_succ_last, Fin.val_castSucc, Fin.val_last, PMF.monad_bind_eq_bind,
        PMF.bind_bind]
    change CloseTo (μ₀.bind fun p₀ => Fin.foldlM (r + 1) (fun p i => Φ i.val p) p₀) _ _
    rw [hfold]
    refine ((hprev.bind_left (Φ r)).trans (hstep r (Nat.lt_succ_self r))).mono ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by cast_linarith)

/-! ### 3. Initial `sampleDComp` pool -/

/-- Initial discrete-Gaussian basis-coordinate pool for `inp`: draws `inp.poolSize` independent
samples from centered `sampleDComp` (via `SampleDInput.ofPrecision`) at squared width
`inp.schedule.widthSq 0` and unary precision `inp.precBits`. Noncomputable `PMF` law; see
`isHybridQPTOn_regevDGSInitPool` for its machine certificate. -/
noncomputable def regevDGSInitPool (inp : QuantumDGSInput) : PMF (List (List ℤ)) :=
  (PMF.iid
    (ProbComp.eval (sampleDComp (SampleDInput.ofPrecision inp.basisB
      (List.replicate inp.basisB.numRows 0) (inp.schedule.widthSq 0) inp.precBits)))
    inp.poolSize).map List.ofFn

/-- Unconditional `IsHybridQPTOn` certificate for `regevDGSInitPool` (uses zero quantum circuit
queries; embeds strict-PPT `sampleDComp` via `IsPPTOn.isHybridQPTOn` and `IsHybridQPTOn.iid_ofFn`).
-/
theorem isHybridQPTOn_regevDGSInitPool :
    IsHybridQPTOn QuantumDGSInput.enc encDGSPool regevDGSInitPool := by
  have hid := id' (encIn := QuantumDGSInput.enc)
  have hbasis := QuantumDGSInput.enc_basisB_polyTime hid
  have hcenter : ComputableInPolyTime
      (fun inp : QuantumDGSInput => List.replicate inp.basisB.numRows (0 : ℚ))
      QuantumDGSInput.enc (encList encRat) :=
    replicate (IntTable.enc_numRows_polyTime hbasis) (const (0 : ℚ))
  have hw0 : ComputableInPolyTime (fun inp : QuantumDGSInput => inp.schedule.widthSq 0)
      QuantumDGSInput.enc encRat :=
    RegevScheduleInput.computableInPolyTime_widthSq
      QuantumDGSInput.computableInPolyTime_schedule (const 0)
  have hsamp := isPPTOn_sampleDComp.isHybridQPTOn.preprocess
    (SampleDInput.computableInPolyTime_ofPrecision hbasis hcenter hw0
      (QuantumDGSInput.enc_precBits_polyTime hid))
  exact hsamp.iid_ofFn QuantumDGSInput.computableInPolyTime_poolSize

/-- Initial `sampleDComp` pool closeness at `inp.schedule.widthSq 0`: for any nonsingular square
integer basis `B` and positive schedule parameters, `regevDGSInitPool inp` is within
`inp.poolSize * (1 / 2) ^ inp.precBits` (`CloseTo`) of `inp.poolSize` i.i.d. draws from
`discreteGaussian (intLattice B) √(widthSq 0) _ 0` in `intLatticeBasis B hB` coordinates. -/
theorem closeTo_regevDGSInitPool {n : ℕ} {inp : QuantumDGSInput}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : inp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hn : 0 < n) (hq : 0 < inp.modulus) (hα : 0 < inp.alphaSq) (htarget : 0 < inp.targetWidthSq) :
    have hw0 : 0 < inp.schedule.widthSq 0 :=
      inp.schedule.widthSq_pos (by simp [QuantumDGSInput.schedule, hbasis, hn]) hq hα htarget 0
    CloseTo (regevDGSInitPool inp)
      ((PMF.iid ((discreteGaussian (intLattice B) √(inp.schedule.widthSq 0 : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hw0)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) inp.poolSize).map List.ofFn)
      (ENNReal.ofReal ((inp.poolSize : ℝ) * (1 / 2 : ℝ) ^ inp.precBits)) := by
  intro hw0
  have hbase := closeTo_eval_sampleDComp_ofPrecision_basis_coords (RowTable.ofMatrix B)
    (List.replicate n 0) (inp.schedule.widthSq 0) inp.precBits B (intLattice B)
    (intLatticeBasis B hB) (fun j => coe_intLatticeBasis_apply B hB j) rfl rfl
    (fun r c => RowTable.entry_ofMatrix_of_lt B r.isLt c.isLt) hw0
    (inp.schedule.sampleD_width_le_sqrt_widthSq_zero hbasis hB hq hα htarget)
  have hc0 : (WithLp.toLp 2 fun r : Fin n =>
      ((List.replicate n (0 : ℚ)).getD r.val 0 : ℝ)) = 0 :=
    PiLp.ext fun _ => by simp [List.getD_eq_getElem?_getD]
  rw [hc0] at hbase
  rw [regevDGSInitPool, hbasis, RowTable.numRows_ofMatrix,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact (hbase.iid inp.poolSize).map List.ofFn

end Cslib.Crypto

end

/-! ### 4. Boundary and negative witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.LinearAlgebra Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal _root_.Matrix

/-- Negative and boundary witnesses:
* Marginal closeness does **not** imply pool-reuse closeness (motivating the pointwise per-pool
  premise of `closeTo_bind_regevDGSNextPool_of_bdd_prob`): for `μ = PMF.uniformOfFintype Bool` and
  `step b = PMF.pure b`, `μ.bind step` is `0`-close to `μ`, yet reusing `b` for `2` draws has
  `CloseTo` distance at least `1 / 4` (hence strictly above `1 / 5`) from `PMF.iid μ 2`, since
  `![true, false]` gets mass `0` versus `1 / 4`.
* Sharpness of `0 ≤ δ₀` in `closeTo_iterativeQuantumDGS_pool` (because `ENNReal.ofReal` clamps
  negative values to `0`).
* Boundary check of `QuantumDGSInput.dualLiftRounds_maxDualDistSq_le_of_smoothing` at `n = 0` and
  `modulus = 0`, where `maxDualDistSq = 0`. -/
private example :
    let μ := PMF.uniformOfFintype Bool
    let inp0 : QuantumDGSInput :=
      ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 0) (Fin 0) ℤ), 1, 0, 1, 1 / 4, 4, 4, 4⟩
    CloseTo (μ.bind PMF.pure) μ 0 ∧
      ¬ CloseTo (μ.bind fun b => PMF.iid (PMF.pure b) 2) (PMF.iid μ 2) (1 / 5) ∧
      (let p0 : PMF (List (List ℤ)) := PMF.pure [[]]
       let p1 : PMF (List (List ℤ)) := PMF.pure [[1]]
       CloseTo p0 p0 (ENNReal.ofReal ((1 : ℝ) * (-1))) ∧
         CloseTo p0 p1 (ENNReal.ofReal ((1 : ℝ) * 1)) ∧
         ¬ CloseTo p0 p1 (ENNReal.ofReal ((1 : ℝ) * (-1) + 1 * 1 * 1))) ∧
      inp0.maxDualDistSq ≤ inp0.alphaSq := by
  intro μ inp0
  refine ⟨by simpa only [PMF.bind_pure] using CloseTo.refl μ, fun hcl => ?_, ?_, ?_⟩
  · have h := hcl.symm {![true, false]}
    rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
      PMF.iid_apply, Fin.prod_univ_two, PMF.bind_apply, tsum_fintype, Fintype.sum_bool] at h
    simp only [μ, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, PMF.iid_apply, Fin.prod_univ_two,
      PMF.pure_apply, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero,
      zero_mul, add_zero, zero_add] at h
    have h' := ENNReal.toReal_mono (by norm_num : (1 / 5 : ℝ≥0∞) ≠ ⊤) h
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div] at h'
  · refine ⟨(CloseTo.refl _).mono bot_le, fun E => ?_, fun hcl => ?_⟩
    · by_cases hE : ([[]] : List (List ℤ)) ∈ E <;>
        simp [PMF.toOuterMeasure_pure_apply, hE]
    · have h := hcl {[[]]}
      simp [PMF.toOuterMeasure_apply_singleton] at h
  · exact (QuantumDGSInput.dualLiftRounds_maxDualDistSq_le_of_smoothing (inp := inp0)
      (B := (1 : Matrix (Fin 0) (Fin 0) ℤ)) rfl (by decide) (by norm_num)
      (ε := 1 / 2) (by norm_num) le_rfl (by simp [inp0])).1

end Witnesses
