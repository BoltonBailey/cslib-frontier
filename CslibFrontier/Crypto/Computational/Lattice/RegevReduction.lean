/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSFromLWE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Families
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.PrimalBDDFromDual
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hybrid-QPT Worst-Case `SIVP` and `GapSVP` to Average-Case Rounded Search-LWE Reductions

Independent, unregistered intermediate step toward the worst-case to average-case LWE landmark
(`#1213`, `ROADMAP.md`, `roadmap/cryptography.md`), after [Regev2009], using the smoothing
parameter of [MicciancioRegev2007], the repository's `SIVPFromDGS` and fine-grid `GapSVPFromBDD`
reductions, `3/4`-LLL preprocessing of [LenstraLenstraLovasz1982], and the Klein–GPV initial
sampler of [GentryPeikertVaikuntanathan2008]. This module is **not** registered in
`CslibFrontierResults/` and claims no exact theorem-level correspondence with [Regev2009].

It composes the iterative quantum discrete Gaussian sampler (`quantumDGSFromLWE`,
`quantumDGSCoordsFromLWE`), the `PMF`-general unknown-`λ_n` dyadic grid reduction
(`sivpGridPMFOfDGS`), the `PMF`-general fine-grid `GapSVP` test (`gapSVPOfBDDPMF`), the pool-fed
dual-lattice `BDD` solver (`bddFromPoolAndLWE`), the shared LLL-reduced scaled-dual bridge
(`PrimalBDDFromDual`), and the secret-rerandomization and prime-modulus word-level wrappers
(`rerandomizeLWESolver`, `wordSolverToListSolver`).

## Construction and basis-independent error accounting

1. **LLL preprocessing eliminates basis-size dependence in the `DGS` error.** Running
   `quantumDGSFromLWE` or `quantumDGSCoordsFromLWE` on `M' = lllColsMatrix M` preserves
   `intLattice M' = intLattice M` while bounding `dualLiftRounds` at `maxDualDistSq` by
   `K = 2 * n - 1` (via dual transference and `two_mul_scaledDualRadius_lt_minimum`) and bounding
   the schedule halving count `stepCount` by `S = 4 * n + Nat.clog 2 (precBits + 1) + 1` (since
   `intTableMaxColSqNorm M' ≤ 4 * 2 ^ (n - 1) * n ^ 2 * η_ε(L) ^ 2` for `0 < ε ≤ 1 / 2` and
   `preFinalWidthSq ≥ 2 * q ^ 2 * η_ε(L) ^ 2`, canceling `q ^ 2` and `η_ε(L) ^ 2`). The resulting
   bound `regevLLLDGSError` is completely independent of `‖M‖`, `|det M|`, `q`, `alphaSq`, and
   `targetWidthSq`, so the worst-case guarantees hold for **all** nonsingular integer bases `B`
   with no entry-size restriction.
2. **Worst-case `SIVP_{Õ(n / α)}` (`regevSIVPFromLWE`).** Preprocesses `B` with `lllIntTableCols`,
   sets `scaleSq = ⌈4 * n / alphaSq⌉₊`, and runs `sivpGridPMFOfDGS` with `quantumDGSFromLWE` and
   grid length `sivpGridLen scaleSq invEps B'`. Because `sivpGridPMFOfDGS` verifies every candidate
   basis and incurs no union-bound loss in `gridLen`, only the single bracketed width counts. The
   inverse smoothing parameter `invEps` is a general **binary** (`encNat`) argument: constant
   values such as `invEps = 10` are admitted, while in `QuantumDGSInput.stepError` the smoothing
   parameter `ε ≥ 1 / invEps` enters under `√(2 * K * (δ_lwe + m * (3 * ε + 2 ^ (-noiseBits))))`
   (so `ε = 1 / 10` already gives `regevLLLDGSError > 1` at `n = 2, m = 1`, witnessed below).
   Choosing `invEps = 2 ^ 34 * (n * (m + 1)) ^ 8` in the asymptotic theorems drives the smoothing
   error down while keeping `√(log (2 * n * (1 + invEps)) / π) = O(√(log (n * (m + 1) + 1)))`,
   yielding the explicit factor `8 * n * √(log (n * (m + 1) + 1)) ≤ √alphaSq * γ`.
3. **Worst-case `GapSVP_{O(n / α)}` (`regevPrimalBDDFromLWE`, `regevGapSVPFromLWE`).** Maps a primal
   `BDD` query `(κ, B, t, d'²)` to `D' = LLL(scaledDualBasis B)` at radius-matched squared width
   `r² = (det B)² * alphaSq * q² / (2 * d'²)`, draws `bddPoolSize` independent coordinate samples
   from `quantumDGSCoordsFromLWE` (rather than reusing `quantumDGSPoolFromLWE`, whose internal
   `maxDualDistSq` can be smaller than `d'² / (det B)²`), feeds them to `bddFromPoolAndLWE`, and
   pulls coordinates back to `intLattice B`. Under `2 * √n ≤ √alphaSq * q`, the `BDD` smoothing
   condition `√2 * q * η_ε(intLattice D') ≤ r` automatically implies the `DGS` smoothing condition
   `2 * √n / √alphaSq * η_ε(intLattice D') ≤ r`. Taking `ε = (1 / 2) ^ n` gives
   `16 * n ≤ √alphaSq * γ` with no logarithmic factor and no exponential-modulus requirement.
4. **Asymptotic constructive reductions.** With `U = n * (m + 1)`, the four asymptotic theorems
   allow any binary-polytime modulus `q` (including polynomial-size `q`), `alphaSq ≤ 1` (strictly
   covering `α ≤ 1 / 2`), `2 * √n ≤ √alphaSq * q`, and super-logarithmic rank `n = ω(log κ)`.
   Because `WorstCaseSIVPHard` and `GapSVP.WorstCaseHard` quantify over classical `IsPPTOn` rather
   than `IsHybridQPTOn`, the asymptotic theorems are stated constructively as
   `∃ A, IsHybridQPTOn ... A ∧ ∀ᶠ κ in atTop, (hW κ → ∀ B hB ..., 2 / 3 ≤ ...)` (implying both
   `∀ᶠ → ∀ᶠ` and `∃ᶠ → ∃ᶠ` forms without introducing an unregistered hardness assumption).

## Scope and model boundaries

* **Noncomputable `PMF` laws with machine certificates:** `regevSIVPFromLWE`,
  `regevPrimalBDDFromLWE`, and `regevGapSVPFromLWE` are `noncomputable` `PMF` laws (not executable
  Lean programs); their `IsHybridQPTOn` theorems witness uniform strict oracle-PPT multi-tape
  Turing machines querying a stateless fresh-register, full computational-basis measurement oracle
  over the finite gate set `GateCode` (`{H, NOT, CNOT, Toffoli}`).
* **Classical strict-PPT solver `W`:** The assumed search-LWE solver `W` is a classical strict-PPT
  algorithm (`IsPPTOn` / `IsPPT encBits`), not a quantum solver, because `QuantumDGSFromLWE`
  compiles a saved-coin classical `BDD` evaluator reversibly into `GateCode`.
* **Search-LWE, not decision-LWE:** Only search-LWE (all-secret, uniform-secret via
  `rerandomizeLWESolver`, and word-level `PrimeLWE.searchGame` via `wordSolverToListSolver`) is
  treated here. Composing with search-to-decision across the noise interval is left out because
  the existing decision-LWE assumption fixes a single noise law.
* **Interval-noise, high-success, rounded-Gaussian premise:** `W` must succeed across every noise
  width `β ∈ [√alphaSq / √2, √alphaSq]` for `roundedGaussian q β` (rather than a single width or
  continuous torus Gaussian `Ψ_α`) with failure probability at most `1 / (2 ^ 32 * U ^ 7)` in the
  asymptotic theorems; amplifying an inverse-polynomial-success solver to `1 - 1 / poly(n, m)` is
  not formalized here.
* **Integer bases, unary `κ`, and rank growth:** Instances are nonsingular integer bases in
  `ℤ^{n × n}` with unary security parameter `κ` and (for `GapSVP`) positive rational squared
  thresholds `dSq`. The asymptotic theorems assume `∀ c, ∀ᶠ κ, c * Nat.log 2 (κ + 1) ≤ n κ` (in
  particular satisfied by `n = id`) so that `2 ^ 34 * (n κ * (m κ + 1)) ^ 8 ≤ 2 ^ (n κ)` holds
  eventually. Note also that the `SIVP` factor carries `√(log (n * (m + 1) + 1))` (which is
  `O(√(log n))` when `m = poly(n)`).
* **Finite-parameter non-vacuity:** Inline witnesses below cover `IsHybridQPTOn`, `n = 0`, the
  `ε = 1 / 10` error boundary, and polynomial-modulus prime asymptotic parameter satisfiability;
  an unconditional `n = 9` concrete-solver witness achieving `> 9 / 10` for `SIVP` and `GapSVP` NO
  and `≥ 3 / 4` for `GapSVP` YES lives in `CslibFrontierTests.Crypto.BDDFromLWE`.

## Main definitions

* `Cslib.Crypto.RegevDGSParams`, `Cslib.Crypto.RegevDGSParams.PolyTime`: security-parameter-indexed
  parameter schedule and polynomial-time certificate for `QuantumDGSInput`.
* `Cslib.Crypto.regevLLLDGSError`: basis-, modulus-, and width-independent upper bound on the
  single-sample `CloseTo` error of `quantumDGSFromLWE` / `quantumDGSCoordsFromLWE` after `3/4`-LLL.
* `Cslib.Crypto.regevSIVPFromLWE`: hybrid-QPT `SIVP` reduction from rounded search-LWE.
* `Cslib.Crypto.regevPrimalBDDFromLWE`: hybrid-QPT primal-lattice `BDD` reduction from rounded
  search-LWE via the LLL-reduced scaled dual basis.
* `Cslib.Crypto.regevGapSVPFromLWE`: hybrid-QPT `GapSVP` reduction composing `gapSVPOfBDDPMF` with
  `regevPrimalBDDFromLWE`.

## Main results

* `Cslib.Crypto.isHybridQPTOn_regevSIVPFromLWE`,
  `Cslib.Crypto.regevSIVPFromLWE_isSolution_prob_ge`,
  `Cslib.Crypto.regevSIVPFromLWE_isSolution_prob_ge_avgLWE`: `IsHybridQPTOn` certificate and
  finite-parameter all-secret / uniform-secret `SIVP` success bounds.
* `Cslib.Crypto.isHybridQPTOn_regevPrimalBDDFromLWE`,
  `Cslib.Crypto.regevPrimalBDDFromLWE_of_numRows_eq_zero`,
  `Cslib.Crypto.regevPrimalBDDFromLWE_isSolution_prob_ge`: `IsHybridQPTOn` certificate, empty-basis
  boundary, and finite-parameter primal `BDD` recovery bound.
* `Cslib.Crypto.isHybridQPTOn_regevGapSVPFromLWE`,
  `Cslib.Crypto.regevGapSVPFromLWE_yes_prob_ge`,
  `Cslib.Crypto.regevGapSVPFromLWE_no_prob_ge`,
  `Cslib.Crypto.regevGapSVPFromLWE_no_prob_ge_avgLWE`: `IsHybridQPTOn` certificate, unconditional
  YES soundness, and finite-parameter all-secret / uniform-secret NO completeness.
* `Cslib.Crypto.exists_hybridQPT_sivp_of_avgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_sivp_of_primeSearchLWE`: asymptotic worst-case `SIVP_{Õ(n / α)}`
  reductions from uniform-secret rounded search-LWE and `PrimeLWE.searchGame`.
* `Cslib.Crypto.exists_hybridQPT_gapSVP_of_avgSearchLWE`,
  `Cslib.Crypto.exists_hybridQPT_gapSVP_of_primeSearchLWE`: asymptotic worst-case
  `GapSVP_{O(n / α)}` reductions from uniform-secret rounded search-LWE and `PrimeLWE.searchGame`.

## References

Cited only as general background (internal section, theorem, and page locators were not separately
audited against the primary PDFs and are omitted):

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008]
* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982]
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LLL Cslib.Crypto.SIS.MR07
open Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp Cslib.Quantum
open Filter Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal Real _root_.Matrix RealInnerProductSpace
open scoped BDDInput DGSInput GapSVPInput GIVPInput IntTable QuantumDGSInput

/-! ### 1. Parameter Schedules and LLL-Preprocessed `DGS` Error Bounds -/

/-- Security-parameter-indexed parameter schedule feeding `QuantumDGSInput` inside the Regev
`SIVP`, primal `BDD`, and `GapSVP` reductions. -/
structure RegevDGSParams where
  /-- LWE modulus schedule `q` (binary `encNat`). -/
  q : ℕ → ℕ
  /-- Per-lifting-round rounded search-LWE sample count `m` (unary `encUnary`). -/
  m : ℕ → ℕ
  /-- Exact rational squared upper LWE noise width `α²` (binary `encRat`). -/
  alphaSq : ℕ → ℚ
  /-- Scalar-noise precision parameter for `sampleRegevRounded` (unary `encUnary`). -/
  noiseBits : ℕ → ℕ
  /-- Initial `sampleDComp` precision parameter (unary `encUnary`). -/
  precBits : ℕ → ℕ
  /-- Inverse per-step controllable quantum error budget, clamped to `max 1` (unary `encUnary`). -/
  invStepEps : ℕ → ℕ

/-- Polynomial-time computability certificate for a `RegevDGSParams` schedule from the unary
security parameter `encUnary`. -/
structure RegevDGSParams.PolyTime (P : RegevDGSParams) : Prop where
  /-- Binary polynomial-time computability of `P.q`. -/
  q : ComputableInPolyTime P.q encUnary encNat
  /-- Unary polynomial-time computability of `P.m`. -/
  m : ComputableInPolyTime P.m encUnary encUnary
  /-- Binary rational polynomial-time computability of `P.alphaSq`. -/
  alphaSq : ComputableInPolyTime P.alphaSq encUnary encRat
  /-- Unary polynomial-time computability of `P.noiseBits`. -/
  noiseBits : ComputableInPolyTime P.noiseBits encUnary encUnary
  /-- Unary polynomial-time computability of `P.precBits`. -/
  precBits : ComputableInPolyTime P.precBits encUnary encUnary
  /-- Unary polynomial-time computability of `P.invStepEps`. -/
  invStepEps : ComputableInPolyTime P.invStepEps encUnary encUnary

/-- Basis-, modulus-, and target-width-independent upper bound on the single-sample half-`L¹`
`CloseTo` error of `quantumDGSFromLWE` and `quantumDGSCoordsFromLWE` after `3/4`-LLL preprocessing,
using `K = 2 * n - 1`, `N = K * m`, and `S = 4 * n + Nat.clog 2 (precBits + 1) + 1`. -/
@[expose] noncomputable def regevLLLDGSError (n m noiseBits precBits invStepEps : ℕ)
    (ε δ_lwe : ℝ) : ℝ :=
  let K : ℕ := 2 * n - 1
  let N : ℕ := K * m
  let S : ℕ := 4 * n + Nat.clog 2 (precBits + 1) + 1
  let stepErr : ℝ := 1 / ((max 1 invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) +
    √2 * √((K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)))
  (N : ℝ) * (1 / 2 : ℝ) ^ precBits + ((S * N + 1 : ℕ) : ℝ) * stepErr

private theorem regevLLLDGSError_nonneg (n m noiseBits precBits invStepEps : ℕ) (ε δ_lwe : ℝ) :
    0 ≤ regevLLLDGSError n m noiseBits precBits invStepEps ε δ_lwe := by
  unfold regevLLLDGSError
  positivity

private def dgsCfg (P : RegevDGSParams) (d : DGSInput) : QuantumDGSInput :=
  ⟨d.secParam, d.basisB, d.widthSq, P.q d.secParam, P.m d.secParam, P.alphaSq d.secParam,
    P.noiseBits d.secParam, P.precBits d.secParam, P.invStepEps d.secParam⟩

private theorem computableInPolyTime_dgsCfg {P : RegevDGSParams} (hP : P.PolyTime) :
    ComputableInPolyTime (dgsCfg P) DGSInput.enc QuantumDGSInput.enc := by
  have hid := id' (encIn := DGSInput.enc)
  have hκ := DGSInput.enc_secParam_polyTime hid
  exact QuantumDGSInput.enc_mk_polyTime hκ (DGSInput.enc_basisB_polyTime hid)
    (DGSInput.enc_widthSq_polyTime hid) (hP.q.comp hκ) (hP.m.comp hκ) (hP.alphaSq.comp hκ)
    (hP.noiseBits.comp hκ) (hP.precBits.comp hκ) (hP.invStepEps.comp hκ)

private def dgsSolver (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)) (d : DGSInput) :
    List (List ℕ × ℕ) → ProbComp (List ℤ) :=
  W d.secParam

private theorem isPPTOn_dgsSolver {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd DGSInput.enc encLWESamples) (encList encIntBin)
      (fun p => dgsSolver W p.1 p.2) :=
  hW.preprocess (prepare := fun p : DGSInput × List (List ℕ × ℕ) => (p.1.secParam, p.2))
    ((DGSInput.enc_secParam_polyTime (fst _ _)).prod (snd _ _))

private theorem two_le_q_of_two_le_ceil {n q : ℕ} {alphaSq : ℚ} (hα0 : 0 < alphaSq)
    (hαq : 2 * √(n : ℝ) ≤ √(alphaSq : ℝ) * (q : ℝ)) (hsc : 2 ≤ ⌈4 * (n : ℚ) / alphaSq⌉₊) :
    2 ≤ q := by
  have h1 : (1 : ℚ) < 4 * (n : ℚ) / alphaSq := by
    simpa only [Nat.cast_one] using Nat.lt_ceil.mp (by omega : 1 < ⌈4 * (n : ℚ) / alphaSq⌉₊)
  have hlt : (alphaSq : ℝ) < 4 * (n : ℝ) := by
    simpa only [one_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
      (Rat.cast_lt (K := ℝ)).mpr ((lt_div_iff₀ hα0).mp h1)
  have hq_gt : (1 : ℝ) < (q : ℝ) := lt_of_not_ge fun hq1 => by
    have hle : 2 * √(n : ℝ) ≤ √(alphaSq : ℝ) := by nlinarith [Real.sqrt_nonneg (alphaSq : ℝ)]
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Rat.cast_nonneg.mpr hα0.le)] at hsq
    linarith
  exact_mod_cast hq_gt

private theorem two_le_q_of_alpha_mul_q_ge {n q : ℕ} {alphaSq : ℚ} (hn : 1 ≤ n)
    (hα1 : alphaSq ≤ 1) (hαq : 2 * √(n : ℝ) ≤ √(alphaSq : ℝ) * (q : ℝ)) : 2 ≤ q := by
  have hα0 := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  refine two_le_q_of_two_le_ceil hα0 hαq (Nat.cast_le.mp ((Nat.le_ceil _).trans' ?_))
  exact (le_div_iff₀ hα0).mpr (by
    exact_mod_cast (by nlinarith [show (1 : ℚ) ≤ n by exact_mod_cast hn] :
      (2 : ℚ) * alphaSq ≤ 4 * (n : ℚ)))

private theorem alphaSq_lt_log_of_le_one {alphaSq : ℚ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 32)
    (hα1 : alphaSq ≤ 1) : (alphaSq : ℝ) < Real.log (2 / ε) / π := by
  have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog : 6 * Real.log 2 ≤ Real.log (2 / ε) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h64
  have hαR : (alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  exact (lt_div_iff₀ Real.pi_pos).mpr
    (by nlinarith [Real.log_two_gt_d9, Real.pi_lt_four, Real.pi_pos])

private theorem dualLiftRounds_maxDualDistSq_lll_le {n : ℕ} {inp : QuantumDGSInput}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (hn : 0 < n)
    (hbasis : inp.basisB = RowTable.ofMatrix (lllColsMatrix M))
    (hα : 0 < inp.alphaSq) {ε : ℝ} (hε0 : 0 < ε)
    (hα_lt : (inp.alphaSq : ℝ) < Real.log (2 / ε) / π)
    (hη_pre : √2 * (inp.modulus : ℝ) * smoothingParameter (intLattice (lllColsMatrix M)) ε ≤
      √(inp.schedule.preFinalWidthSq : ℝ)) :
    dualLiftRounds inp.basisB inp.maxDualDistSq ≤ 2 * n - 1 := by
  obtain ⟨-, habs, hspan, -, -⟩ := lllColsMatrix_spec hM
  have hM' : (lllColsMatrix M).det ≠ 0 := abs_ne_zero.mp (habs ▸ abs_ne_zero.mpr hM)
  have hαR : (0 : ℝ) < (inp.alphaSq : ℝ) := Rat.cast_pos.mpr hα
  have hlt := two_mul_scaledDualRadius_lt_minimum hn hM' inp.modulus hε0
    (Real.sqrt_lt_sqrt hαR.le hα_lt) hη_pre
  rw [minimum_intLattice_scaledDualBasis hM', hspan] at hlt
  rw [hbasis]
  refine dualLiftRounds_lllColsMatrix_le hM (lt_of_mul_lt_mul_left ?_
    (abs_nonneg ((lllColsMatrix M).det : ℝ)))
  simp only [QuantumDGSInput.maxDualDistSq, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat, Real.sqrt_div (by positivity :
      (0 : ℝ) ≤ (inp.alphaSq : ℝ) * (inp.modulus : ℝ) ^ 2),
    Real.sqrt_mul hαR.le, Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul zero_le_two]
  exact lt_of_eq_of_lt (by ring) hlt

private theorem maxColSqNorm_lll_le_smoothing {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M.det ≠ 0) (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ((max 1 (intTableMaxColSqNorm (RowTable.ofMatrix (lllColsMatrix M))) : ℕ) : ℝ) ≤
      4 * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2 * smoothingParameter (intLattice M) ε ^ 2 := by
  let M' := lllColsMatrix M
  have h0 : (0 : ℝ) < ‖intCol M' ⟨0, hn⟩‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr ((lllColsMatrix_spec hM).2.2.2.2.ne_zero ⟨0, hn⟩))
  have hpos : 0 < intTableMaxColSqNorm (RowTable.ofMatrix M') :=
    Nat.cast_pos.mp (h0.trans_le (norm_intCol_sq_le_intTableMaxColSqNorm M' ⟨0, hn⟩))
  have hmat : (Matrix.of fun i k : Fin n => (RowTable.ofMatrix M').entry i.val k.val) = M' :=
    Matrix.ext fun i k => RowTable.entry_ofMatrix_of_lt M' i.isLt k.isLt
  have hle : intTableMaxColSqNorm (RowTable.ofMatrix M') ≤
      lllInitialWidthSq (RowTable.ofMatrix M) := intTableMaxColSqNorm_le _ fun j hj => by
    have hj' : j < n := hj
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [intTableColSqNorm_cast_eq_norm_sq _ (RowTable.numRows_ofMatrix M') ⟨j, hj'⟩, hmat]
    exact norm_intCol_lllColsMatrix_sq_le_lllInitialWidthSq M ⟨j, hj'⟩
  have hlog : (1 : ℝ) < Real.log (2 / ε) := (Real.lt_log_iff_exp_lt (div_pos two_pos hε0)).mpr
    (Real.exp_one_lt_d9.trans_le (by linarith [(le_div_iff₀ hε0).mpr (by linarith : 4 * ε ≤ 2)]))
  have hpi : π / Real.log (2 / ε) ≤ 4 :=
    (div_le_iff₀ (zero_lt_one.trans hlog)).mpr (by linarith only [Real.pi_lt_four, hlog])
  rw [max_eq_right hpos]
  refine ((Nat.cast_le.mpr hle).trans
    (lllInitialWidthSq_le_mul_smoothingParameter_sq hM hε0 (by linarith only [hε]))).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by positivity))
    (sq_nonneg _)).trans_eq (by ring)

private theorem stepCount_lll_le {n : ℕ} {inp : QuantumDGSInput}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (hn : 0 < n)
    (hbasis : inp.basisB = RowTable.ofMatrix (lllColsMatrix M))
    (hq : 0 < inp.modulus) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hη_pre : √2 * (inp.modulus : ℝ) * smoothingParameter (intLattice (lllColsMatrix M)) ε ≤
      √(inp.schedule.preFinalWidthSq : ℝ)) :
    inp.schedule.stepCount ≤ 4 * n + Nat.clog 2 (inp.precBits + 1) + 1 := by
  have : IsZLattice ℝ (intLattice M) := isZLattice_intLattice hM
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin] using hn)
  rw [(lllColsMatrix_spec hM).2.2.1] at hη_pre
  have hη_pos : 0 < smoothingParameter (intLattice M) ε := smoothingParameter_pos _ hε0
  have hpre_pos : (0 : ℝ) < (inp.schedule.preFinalWidthSq : ℝ) :=
    Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity) hη_pre)
  have hpre_ge : 2 * (inp.modulus : ℝ) ^ 2 * smoothingParameter (intLattice M) ε ^ 2 ≤
      (inp.schedule.preFinalWidthSq : ℝ) := by
    simpa only [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hpre_pos.le] using
      pow_le_pow_left₀ (by positivity) hη_pre 2
  set P : ℕ := inp.precBits + Nat.clog 2 (n + 1) + 5
  have hceil : ⌈inp.schedule.initWidthSq / inp.schedule.preFinalWidthSq⌉₊ ≤
      4 * P * n ^ 2 * 2 ^ (n - 1) := Nat.ceil_le.mpr ((Rat.cast_le (K := ℝ)).mp (by
    rw [Rat.cast_div, Rat.cast_natCast, div_le_iff₀ hpre_pos,
      show (inp.schedule.initWidthSq : ℝ) = 2 * (inp.modulus : ℝ) ^ 2 * (P : ℝ) *
          ((max 1 (intTableMaxColSqNorm (RowTable.ofMatrix (lllColsMatrix M))) : ℕ) : ℝ) by
        rw [RegevScheduleInput.initWidthSq, Rat.cast_natCast]
        simp only [QuantumDGSInput.schedule, hbasis, RowTable.numRows_ofMatrix, P, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (maxColSqNorm_lll_le_smoothing hM hn hε0 hε)
      (by positivity : (0 : ℝ) ≤ 2 * (inp.modulus : ℝ) ^ 2 * (P : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hpre_ge
      (by positivity : (0 : ℝ) ≤ 4 * (P : ℝ) * (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - 1))
    linarith only [h1, h2]))
  have hclog_n : Nat.clog 2 (n + 1) ≤ n :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr Nat.lt_two_pow_self
  have hn5 : n + 5 ≤ 2 ^ (n + 2) := by
    linarith [Nat.lt_two_pow_self (n := n), show 2 ^ (n + 2) = 2 ^ n * 4 by ring]
  have hP_le : P ≤ 2 ^ Nat.clog 2 (inp.precBits + 1) * 2 ^ (n + 2) :=
    (show inp.precBits + Nat.clog 2 (n + 1) + 5 ≤ (inp.precBits + 1) * (n + 5) by
      nlinarith only [hclog_n, Nat.zero_le inp.precBits, Nat.zero_le n]).trans
      (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _) hn5)
  have hn_le : n ≤ 2 ^ (n - 1) := Nat.le_trans (by omega) (Nat.lt_two_pow_self (n := n - 1))
  refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hceil.trans ?_)
  refine (show 2 ^ 2 * P * n ^ 2 * 2 ^ (n - 1) ≤
      2 ^ 2 * (2 ^ Nat.clog 2 (inp.precBits + 1) * 2 ^ (n + 2)) *
        (2 ^ (n - 1)) ^ 2 * 2 ^ (n - 1) by gcongr).trans_eq ?_
  simp only [← pow_mul, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

private theorem dgsError_lll_le {n : ℕ} {inp : QuantumDGSInput}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (hn : 0 < n)
    (hbasis : inp.basisB = RowTable.ofMatrix (lllColsMatrix M))
    (hq : 0 < inp.modulus) (hα : 0 < inp.alphaSq) {ε δ_lwe : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hδ0 : 0 ≤ δ_lwe)
    (hα_lt : (inp.alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √(inp.alphaSq : ℝ) *
        smoothingParameter (intLattice (lllColsMatrix M)) ε ≤ √(inp.targetWidthSq : ℝ)) :
    (inp.poolSize : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((inp.schedule.stepCount * inp.poolSize + 1 : ℕ) : ℝ) * inp.stepError ε δ_lwe ≤
      regevLLLDGSError n inp.sampleCount inp.noiseBits inp.precBits inp.invStepEps ε δ_lwe := by
  have hη_pre : √2 * (inp.modulus : ℝ) * smoothingParameter (intLattice (lllColsMatrix M)) ε ≤
      √(inp.schedule.preFinalWidthSq : ℝ) := by
    simpa only [RegevScheduleInput.widthSq_stepCount, QuantumDGSInput.schedule] using
      inp.schedule.smoothing_le_sqrt_widthSq (lllColsMatrix M)
        (by simp [QuantumDGSInput.schedule, hbasis]) hn hα ε htarget le_rfl
  have hK := dualLiftRounds_maxDualDistSq_lll_le hM hn hbasis hα hε0 hα_lt hη_pre
  have hN : inp.poolSize ≤ (2 * n - 1) * inp.sampleCount := Nat.mul_le_mul_right _ hK
  have hSN := Nat.add_le_add_right
    (Nat.mul_le_mul (stepCount_lll_le hM hn hbasis hq hε0 hε hη_pre) hN) 1
  have hKR : (dualLiftRounds (RowTable.ofMatrix (lllColsMatrix M)) inp.maxDualDistSq : ℝ) ≤
      ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hbasis ▸ hK)
  have hstep0 : 0 ≤ inp.stepError ε δ_lwe := by
    unfold QuantumDGSInput.stepError
    positivity
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr hSN) ?_ hstep0 (Nat.cast_nonneg _))
  simp only [QuantumDGSInput.stepError, hbasis, RowTable.numRows_ofMatrix]
  gcongr

/-! ### 2. Finite-Parameter Hybrid-QPT `SIVP` from Rounded Search-LWE -/

/-- Finite-parameter hybrid-QPT `SIVP` reduction from a classical strict-PPT rounded search-LWE
solver `W` (intermediate step toward `#1213`, not registered in `CslibFrontierResults/`). Applies
`3/4`-LLL column reduction `basisRed = lllIntTableCols inp.basisB`, sets
`scaleSq = ⌈4 * basisRed.numRows / P.alphaSq inp.secParam⌉₊`, and runs `sivpGridPMFOfDGS` with
`quantumDGSFromLWE` over the dyadic grid of length `sivpGridLen scaleSq invEps basisRed` and
`blockCount` blocks of `n` samples per width. -/
noncomputable def regevSIVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount : ℕ) (inp : GIVPInput) : PMF IntTable :=
  let basisRed := lllIntTableCols inp.basisB
  let scaleSq := ⌈4 * (basisRed.numRows : ℚ) / P.alphaSq inp.secParam⌉₊
  sivpGridPMFOfDGS (quantumDGSFromLWE (computableInPolyTime_dgsCfg hP) (isPPTOn_dgsSolver hW))
    1 (sivpGridLen scaleSq invEps basisRed) blockCount ⟨inp.secParam, basisRed⟩

/-- Unconditional `IsHybridQPTOn` certificate for `regevSIVPFromLWE` given a binary-polytime
inverse smoothing schedule `invEps` and a unary-polytime `blockCount` (valid on all `GIVPInput`s,
including `n = 0`, singular bases, and zero parameters). -/
theorem isHybridQPTOn_regevSIVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {invEps blockCount : ℕ → ℕ}
    (hinvEps : ComputableInPolyTime invEps encUnary encNat)
    (hblockCount : ComputableInPolyTime blockCount encUnary encUnary) :
    IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp => regevSIVPFromLWE P hP hW (invEps inp.secParam) (blockCount inp.secParam) inp) :=
  by
  have hid : ComputableInPolyTime (fun g : GIVPInput => g) GIVPInput.enc GIVPInput.enc := id'
  have hκ : ComputableInPolyTime (fun g : GIVPInput => g.secParam) GIVPInput.enc encUnary :=
    GIVPInput.enc_secParam_polyTime hid
  have hB : ComputableInPolyTime (fun g : GIVPInput => g.basisB) GIVPInput.enc IntTable.enc :=
    GIVPInput.enc_basisB_polyTime hid
  have hrows : ComputableInPolyTime (fun g : GIVPInput => (g.basisB.numRows : ℚ))
      GIVPInput.enc encRat :=
    rat_natCast.comp (unary_to_binary.comp (IntTable.enc_numRows_polyTime hB))
  have hscale : ComputableInPolyTime
      (fun g : GIVPInput => ⌈4 * (g.basisB.numRows : ℚ) / P.alphaSq g.secParam⌉₊)
      GIVPInput.enc encNat :=
    rat_natCeil' (rat_div' (rat_mul' (const (4 : ℚ)) hrows) (hP.alphaSq.comp hκ))
  have hgrid : ComputableInPolyTime
      (fun g : GIVPInput =>
        sivpGridLen ⌈4 * (g.basisB.numRows : ℚ) / P.alphaSq g.secParam⌉₊
          (invEps g.secParam) g.basisB)
      GIVPInput.enc encUnary :=
    computableInPolyTime_sivpGridLen hscale (hinvEps.comp hκ) hB
  have hS := isHybridQPTOn_quantumDGSFromLWE (computableInPolyTime_dgsCfg hP) (isPPTOn_dgsSolver hW)
  have hprep : ComputableInPolyTime
      (fun inp : GIVPInput => (⟨inp.secParam, lllIntTableCols inp.basisB⟩ : GIVPInput))
      GIVPInput.enc GIVPInput.enc :=
    GIVPInput.enc_mk_polyTime hκ (computableInPolyTime_lllIntTableCols.comp hB)
  have hinner := isHybridQPTOn_sivpGridPMFOfDGS hS (const (1 : ℚ)) hgrid (hblockCount.comp hκ)
  have hres := hinner.preprocess hprep
  dsimp only [regevSIVPFromLWE]
  exact hres

private theorem sivp_isSolution_of_eq {n : ℕ} {γ : ℝ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : L₁ = L₂)
    (v : Fin n → EuclideanSpace ℝ (Fin n))
    (hr₁ : Module.finrank ℤ L₁ = n) (hr₂ : Module.finrank ℤ L₂ = n)
    (h : SIVP.IsSolution γ L₁ (v ∘ Fin.cast hr₁)) :
    SIVP.IsSolution γ L₂ (v ∘ Fin.cast hr₂) := by
  subst hL
  exact h

private theorem half_le_lweFailProb_of_m_eq_zero {n q m : ℕ} [NeZero q] (hn : 1 ≤ n)
    (hq : 2 ≤ q) (hm : m = 0) (alphaSq : ℚ) {δ_lwe : ℝ}
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    1 / 2 ≤ δ_lwe := by
  subst hm
  have hmem : √(alphaSq : ℝ) ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) :=
    ⟨div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by norm_num)), le_rfl⟩
  let E₀ : Set (List ℤ) := {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = 0}
  let E₁ : Set (List ℤ) := {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = 1}
  have h0 : 1 - δ_lwe ≤ ((ProbComp.eval (W [])).toOuterMeasure E₀).toReal := by
    simpa only [List.ofFn_zero, PMF.bind_const, Pi.zero_apply] using hW 0 √(alphaSq : ℝ) hmem
  have h1 : 1 - δ_lwe ≤ ((ProbComp.eval (W [])).toOuterMeasure E₁).toReal := by
    simpa only [List.ofFn_zero, PMF.bind_const] using hW (fun _ => 1) √(alphaSq : ℝ) hmem
  have : Fact (1 < q) := ⟨hq⟩
  have hsub : E₀ ⊆ E₁ᶜ := fun _ ha hb => one_ne_zero ((hb ⟨0, hn⟩).symm.trans (ha ⟨0, hn⟩))
  linarith [h0, h1, PMF.toOuterMeasure_toReal_mono (ProbComp.eval (W [])) hsub,
    PMF.toOuterMeasure_toReal_add_compl (ProbComp.eval (W [])) E₁]

private theorem regevSIVP_lhs_nonpos_of_gt_tenth {n m noiseBits precBits invStepEps blockCount : ℕ}
    (hn : 1 ≤ n) {scaleSq : ℕ} {ε δ_lwe : ℝ} (hε_gt : 1 / 10 < ε) (hδlwe0 : 0 ≤ δ_lwe)
    (hm0 : m = 0 → 1 / 2 ≤ δ_lwe) :
    1 - ((n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount
        + ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((blockCount * n : ℕ) : ℝ) *
          regevLLLDGSError n m noiseBits precBits invStepEps ε δ_lwe) ≤ 0 := by
  rcases Nat.eq_zero_or_pos blockCount with rfl | hbc
  · simp only [pow_zero, mul_one, zero_mul, Nat.cast_zero, add_zero]
    linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
  have hK1 : (1 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hδ1 : 1 ≤ regevLLLDGSError n m noiseBits precBits invStepEps ε δ_lwe := by
    dsimp only [regevLLLDGSError]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]
      have hsq : (1 : ℝ) ≤ √2 * √(((2 * n - 1 : ℕ) : ℝ) * δ_lwe) :=
        (Real.sqrt_mul zero_le_two _).symm ▸ Real.one_le_sqrt.mpr (by nlinarith [hm0 rfl])
      linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) (max 1 invStepEps)),
        Real.exp_pos (-4 * (n : ℝ))]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hinner : (3 / 10 : ℝ) ≤ δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits) := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) noiseBits]
      have hsq : (1 / 2 : ℝ) ≤ √2 * √(((2 * n - 1 : ℕ) : ℝ) *
          (δ_lwe + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits))) :=
        (Real.sqrt_mul zero_le_two _).symm ▸ Real.le_sqrt_of_sq_le (by nlinarith)
      have hSN : (2 : ℝ) ≤
          (((4 * n + Nat.clog 2 (precBits + 1) + 1) * ((2 * n - 1) * m) + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by nlinarith [Nat.mul_pos (by omega : 0 < 2 * n - 1) hm])
      nlinarith [show (0 : ℝ) ≤ (((2 * n - 1) * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ precBits by positivity,
        show (0 : ℝ) ≤ 1 / ((max 1 invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) by positivity]
  have hbn : (1 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hbc hn)
  have h1 : (0 : ℝ) ≤ (n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount :=
    mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg (scaleSq : ℝ))) _)
  nlinarith [show (0 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n by positivity]

/-- Concrete finite-parameter `SIVP` success-probability bound for `regevSIVPFromLWE` (intermediate
step toward `#1213`) from an all-secret rounded search-LWE solver `W κ` across
`β ∈ [√(P.alphaSq κ) / √2, √(P.alphaSq κ)]`. Holds for every nonsingular `B ∈ ℤ^{n × n}`
(including `n = 0`) with no entry-size bound on `B`. Here `invEps` is a general binary parameter
satisfying `1 ≤ invEps * ε`; at `scaleSq = ⌈4 * n / P.alphaSq κ⌉₊`, the
approximation factor is `√2 * √n * √scaleSq * √(log (2 * n * (1 + 1 / ε)) / π)`. Note that for
large `ε` (such as `ε = 1 / 10` at `n = 2, m = 1`), `regevLLLDGSError` can exceed `1`, making the
lower bound negative; choosing `invEps = poly(n, m)` keeps it close to `1`. -/
theorem regevSIVPFromLWE_isSolution_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount κ : ℕ) [NeZero (P.q κ)] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    {ε δ_lwe : ℝ} (hinv : 1 ≤ (invEps : ℝ) * ε)
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / ε) / π)
    (hW_succ : ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
      β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
        discreteLWESample (P.q κ) s (roundedGaussian (P.q κ) β)).bind fun X =>
        ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let scaleSq : ℕ := ⌈4 * (n : ℚ) / P.alphaSq κ⌉₊
    let δ : ℝ := regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - ((n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount
        + ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((blockCount * n : ℕ) : ℝ) * δ) ≤
      ((regevSIVPFromLWE P hP hW invEps blockCount ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (√2 * √(n : ℝ) * √(scaleSq : ℝ) * √(Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π))
            (intLattice B) (intColCast B U hB)}).toReal := by
  intro scaleSq δ
  let B' := lllColsMatrix B
  obtain ⟨hB'_tbl, hB'_abs, hspan, -, -⟩ := lllColsMatrix_spec hB
  have hB' : B'.det ≠ 0 := abs_ne_zero.mp (hB'_abs ▸ abs_ne_zero.mpr hB)
  have hε0 : 0 < ε := by nlinarith [Nat.cast_nonneg (α := ℝ) invEps]
  have hδ0 : 0 ≤ δ := regevLLLDGSError_nonneg _ _ _ _ _ _ _
  let S := quantumDGSFromLWE (computableInPolyTime_dgsCfg hP) (isPPTOn_dgsSolver hW)
  rw [show regevSIVPFromLWE P hP hW invEps blockCount ⟨κ, RowTable.ofMatrix B⟩ =
      sivpGridPMFOfDGS S 1 (sivpGridLen scaleSq invEps (RowTable.ofMatrix B')) blockCount
        ⟨κ, RowTable.ofMatrix B'⟩ by
    simp only [regevSIVPFromLWE, ← hB'_tbl, RowTable.numRows_ofMatrix, S, scaleSq, B']]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show sivpGridLen scaleSq invEps (RowTable.ofMatrix B') =
        sivpGridLen 2 10 (RowTable.ofMatrix B') by simp [sivpGridLen]]
    have h0 := sivpGridPMFOfDGS_isSolution_sivp_prob_ge S 2 10 blockCount κ B' hB' le_rfl
      (by norm_num : (1 : ℝ) ≤ (10 : ℕ) * (1 / 10)) le_rfl 0 fun w hw1 _ hw_hi => by
        simp only [successiveMinimum_zero, mul_zero] at hw_hi
        linarith
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, mul_zero, add_zero, sub_zero] at h0 ⊢
    exact h0.trans (PMF.toOuterMeasure_toReal_mono _ fun _ ⟨U, hU, hsol⟩ =>
      ⟨U, hU, sivp_isSolution_of_eq hspan (intCol U) _ _ hsol⟩)
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  by_cases hsc2 : 2 ≤ scaleSq
  · have hδlwe0 : 0 ≤ δ_lwe := lweFailProb_nonneg_of_succProb_ge (P.alphaSq κ) (W κ) hW_succ
    have hq : 2 ≤ P.q κ := two_le_q_of_two_le_ceil hα0 hαq hsc2
    by_cases hε_le : ε ≤ 1 / 10
    · have hsc_ge : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) ≤ √(scaleSq : ℝ) :=
        Real.le_sqrt_of_sq_le <| by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
            Real.sq_sqrt (Rat.cast_nonneg.mpr hα0.le), show (2 : ℝ) ^ 2 = 4 by norm_num]
          simpa only [scaleSq, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using
            (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (4 * (n : ℚ) / P.alphaSq κ))
      have hbase := sivpGridPMFOfDGS_isSolution_sivp_prob_ge S scaleSq invEps blockCount κ B' hB'
        hsc2 hinv hε_le δ.toNNReal fun w hw1 hw_lo _ => by
          have hw_pos : 0 < w := Rat.cast_pos.mp (Real.sqrt_pos.mp (lt_of_lt_of_le one_pos hw1))
          have ht : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) * smoothingParameter (intLattice B') ε ≤
              √(w : ℝ) :=
            (mul_le_mul_of_nonneg_right hsc_ge (smoothingParameter_nonneg _ _)).trans hw_lo
          exact (closeTo_quantumDGSFromLWE (computableInPolyTime_dgsCfg hP) (isPPTOn_dgsSolver hW)
            ⟨κ, RowTable.ofMatrix B', w⟩ rfl hB' hq hw_pos hαq hε0 hα_lt ht hW_succ).mono
            (ENNReal.ofReal_le_ofReal (dgsError_lll_le (inp := dgsCfg P
              ⟨κ, RowTable.ofMatrix B', w⟩) hB hn rfl (by omega : 0 < P.q κ) hα0 hε0 (by linarith)
              hδlwe0 hα_lt ht))
      rw [Real.coe_toNNReal δ hδ0] at hbase
      exact hbase.trans (PMF.toOuterMeasure_toReal_mono _ fun _ ⟨U, hU, hsol⟩ =>
        ⟨U, hU, sivp_isSolution_of_eq hspan (intCol U) _ _ hsol⟩)
    · exact (regevSIVP_lhs_nonpos_of_gt_tenth hn (not_le.mp hε_le) hδlwe0 fun hm0 =>
        half_le_lweFailProb_of_m_eq_zero hn hq hm0 (P.alphaSq κ) (W κ) hW_succ).trans
        ENNReal.toReal_nonneg
  · have hpow : (1 : ℝ) ≤ ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount := one_le_pow₀ <| by
      rw [le_antisymm (Nat.lt_succ_iff.mp (not_le.mp hsc2)) (Nat.ceil_pos.mpr (by positivity)),
        Nat.cast_one, Real.sqrt_one, div_one]
      linarith
    exact (show _ ≤ (0 : ℝ) by
      nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hn,
        show (0 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n by positivity,
        show (0 : ℝ) ≤ ((blockCount * n : ℕ) : ℝ) * δ by positivity]).trans ENNReal.toReal_nonneg

/-- Average-case (uniform-secret) finite-parameter `SIVP` success bound for `regevSIVPFromLWE`
(intermediate step toward `#1213`), wrapping `W j` in `rerandomizeLWESolver (n j) (P.q j) (width j)`
at an additive `n κ * P.q κ / 2 ^ width κ` increase in `δ_lwe`. -/
theorem regevSIVPFromLWE_isSolution_prob_ge_avgLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {n width : ℕ → ℕ} (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hwidth_pt : ComputableInPolyTime width encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (invEps blockCount κ : ℕ) [NeZero (P.q κ)]
    (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0)
    (hαq : 2 * √(n κ : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    {ε δ_lwe : ℝ} (hinv : 1 ≤ (invEps : ℝ) * ε)
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / ε) / π)
    (hW_succ : ∀ β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin (n κ) → ZMod (P.q κ))).bind fun s' =>
        (PMF.pi fun _ : Fin (P.m κ) =>
          discreteLWESample (P.q κ) s' (roundedGaussian (P.q κ) β)).bind fun X =>
          (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (P.q κ)) = s' j)) true).toReal) :
    let scaleSq : ℕ := ⌈4 * (n κ : ℚ) / P.alphaSq κ⌉₊
    let δ : ℝ := regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε
      (δ_lwe + (n κ : ℝ) * (P.q κ : ℝ) / (2 : ℝ) ^ width κ)
    1 - ((n κ : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ blockCount
        + ((blockCount * n κ : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n κ
        + ((blockCount * n κ : ℕ) : ℝ) * δ) ≤
      ((regevSIVPFromLWE P hP (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
          (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
          invEps blockCount ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (√2 * √(n κ : ℝ) * √(scaleSq : ℝ) * √(Real.log (2 * (n κ : ℝ) * (1 + 1 / ε)) / π))
            (intLattice B) (intColCast B U hB)}).toReal :=
  regevSIVPFromLWE_isSolution_prob_ge P hP
    (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
    (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
    invEps blockCount κ B hB hαq hinv hα_lt fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian (P.q κ) β) (W κ) (hW_succ β hβ)

/-! ### 3. Finite-Parameter Hybrid-QPT Primal `BDD` and `GapSVP` from Rounded Search-LWE -/

/-- Finite-parameter hybrid-QPT primal-lattice `BDD` reduction from a classical strict-PPT rounded
search-LWE solver `W` (intermediate step toward `#1213`). Maps `inp` to the `3/4`-LLL-reduced
scaled dual basis `D' = LLL(B.adjugateᵀ)`, draws `bddPoolSize` independent basis-coordinate samples
from `quantumDGSCoordsFromLWE` at the radius-matched squared width
`r² = (det B)² * alphaSq * q² / (2 * distSq)`, runs `bddFromPoolAndLWE`, and pulls the recovered
dual-basis coordinates back to `ℤⁿ`. -/
noncomputable def regevPrimalBDDFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (inp : BDDInput) : PMF (List ℤ) :=
  let dualInp := primalToScaledDualBDDInput inp
  let rSq := primalBDDWidthSq inp.basisB (P.q inp.secParam) (P.alphaSq inp.secParam) inp.distSq
  let μ := quantumDGSCoordsFromLWE (computableInPolyTime_dgsCfg hP) (isPPTOn_dgsSolver hW)
    ⟨inp.secParam, dualInp.basisB, rSq⟩
  let N := bddPoolSize (P.m inp.secParam) dualInp.basisB dualInp.distSq
  (((PMF.iid μ N).map List.ofFn).bind fun pool =>
    ProbComp.eval (bddFromPoolAndLWE (P.q inp.secParam) (P.m inp.secParam)
      (P.alphaSq inp.secParam) (P.noiseBits inp.secParam) (W inp.secParam) pool dualInp)).map
    (primalDualPullback inp.basisB)

/-- Dimension-zero boundary contract: on any zero-row basis table, `regevPrimalBDDFromLWE` returns
`PMF.pure []`. -/
theorem regevPrimalBDDFromLWE_of_numRows_eq_zero (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {inp : BDDInput} (h0 : inp.basisB.numRows = 0) :
    regevPrimalBDDFromLWE P hP hW inp = PMF.pure [] := by
  unfold regevPrimalBDDFromLWE
  rw [show primalDualPullback inp.basisB = Function.const (List ℤ) [] from
    funext (primalDualPullback_of_numRows_eq_zero h0), PMF.map_const]

/-- Unconditional `IsHybridQPTOn` certificate for `regevPrimalBDDFromLWE` (valid on all
`BDDInput`s, including `n = 0`, singular bases, `distSq ≤ 0`, and `q = 0`). -/
theorem isHybridQPTOn_regevPrimalBDDFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn BDDInput.enc (encList encIntBin) (regevPrimalBDDFromLWE P hP hW) := by
  have hid := id' (encIn := BDDInput.enc)
  have hκ := BDDInput.enc_secParam_polyTime hid
  have hB := BDDInput.enc_basisB_polyTime hid
  have hdual := computableInPolyTime_primalToScaledDualBDDInput hid
  have hdualB := BDDInput.enc_basisB_polyTime hdual
  have hdualD := BDDInput.enc_distSq_polyTime hdual
  have hrSq := computableInPolyTime_primalBDDWidthSq hB (hP.q.comp hκ) (hP.alphaSq.comp hκ)
    (BDDInput.enc_distSq_polyTime hid)
  have hdgs := (isHybridQPTOn_quantumDGSCoordsFromLWE (computableInPolyTime_dgsCfg hP)
    (isPPTOn_dgsSolver hW)).preprocess (DGSInput.enc_mk_polyTime hκ hdualB hrSq)
  have hpool := hdgs.iid_ofFn (computableInPolyTime_bddPoolSize (hP.m.comp hκ) hdualB hdualD)
  have hfst : ComputableInPolyTime Prod.fst (encProd BDDInput.enc encDGSPool) BDDInput.enc :=
    fst _ _
  have hκ' := hκ.comp hfst
  have hW' : IsPPTOn (encProd (encProd BDDInput.enc encDGSPool) encLWESamples) (encList encIntBin)
      (fun p => W p.1.1.secParam p.2) :=
    hW.preprocess
      (prepare := fun p : (BDDInput × List (List ℤ)) × List (List ℕ × ℕ) => (p.1.1.secParam, p.2))
      ((hκ'.comp (fst _ _)).prod (snd _ _))
  have hbdd := (isPPTOn_bddFromPoolAndLWE (W := fun p => W p.1.secParam)
    (hP.q.comp hκ') (hP.m.comp hκ') (hP.alphaSq.comp hκ')
    (hP.noiseBits.comp hκ') (snd _ _) (hdual.comp hfst) hW').isHybridQPTOn
  exact (hpool.bind_with hbdd).map_with
    (computableInPolyTime_primalDualPullback (hB.comp (fst _ _)) (snd _ _))

private theorem sqrt_lt_sqrt_smoothBits {smoothBits : ℕ} {alphaSq : ℚ}
    (hsm : 1 ≤ smoothBits) (hα : 0 < alphaSq)
    (hα_lt : (alphaSq : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π) :
    √(alphaSq : ℝ) < √(smoothBits : ℝ) := by
  have hpow : (2 : ℝ) / (1 / 2 : ℝ) ^ smoothBits = 2 ^ (smoothBits + 1) := by
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm, ← pow_succ]
  have hlog : Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) = ((smoothBits : ℝ) + 1) * Real.log 2 := by
    rw [hpow, Real.log_pow]
    push_cast
    ring
  have hs1 : (1 : ℝ) ≤ (smoothBits : ℝ) := Nat.one_le_cast.mpr hsm
  have h2log : 2 * Real.log 2 < π := by linarith only [Real.log_two_lt_d9, Real.pi_gt_three]
  have hlt : (alphaSq : ℝ) < (smoothBits : ℝ) := by
    refine hα_lt.trans ((div_lt_iff₀ Real.pi_pos).mpr ?_)
    rw [hlog]
    nlinarith [Real.log_pos one_lt_two]
  exact Real.sqrt_lt_sqrt (Rat.cast_nonneg.mpr hα.le) hlt

/-- Concrete finite-parameter primal-lattice `BDD.IsSolution` recovery bound for
`regevPrimalBDDFromLWE` on `intLattice B` with no exponential-modulus requirement: whenever
`n ≤ smoothBits`, `2 ≤ P.q κ`, `2 * √n ≤ √(P.alphaSq κ) * P.q κ`,
`2 * √distSq * √smoothBits ≤ √(P.alphaSq κ) * λ₁(intLattice B)`, and
`P.alphaSq κ < log (2 / (1 / 2) ^ smoothBits) / π`, every valid length-`n` `BDD` instance is solved
with probability at least
`1 - (2 * n - 1) * (δ_lwe + m * (3 * (1 / 2) ^ smoothBits + (δ_dgs + (1 / 2) ^ noiseBits)))`. -/
theorem regevPrimalBDDFromLWE_isSolution_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {n smoothBits κ : ℕ} [NeZero (P.q κ)] (hsm : n ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (target : List ℚ) (hlen : target.length = n) (distSq : ℚ) (hdistSq : 0 < distSq)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    (hsmooth : 2 * √(distSq : ℝ) * √(smoothBits : ℝ) ≤
      √(P.alphaSq κ : ℝ) * minimum (intLattice B))
    (hval : BDD.IsValidInstance (intLattice B) √(distSq : ℝ)
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)))
    {δ_lwe : ℝ}
    (hW_succ : ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
      β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
        discreteLWESample (P.q κ) s (roundedGaussian (P.q κ) β)).bind fun X =>
        ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_dgs : ℝ :=
      regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - ((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) ≤
      ((regevPrimalBDDFromLWE P hP hW ⟨κ, RowTable.ofMatrix B, target, distSq⟩).toOuterMeasure
        {x : List ℤ | BDD.IsSolution (intLattice B) √(distSq : ℝ)
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal := by
  intro ε δ_dgs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀, hx₀, hd₀⟩ := hval
    have hsol0 : BDD.IsSolution (intLattice B) √(distSq : ℝ)
        (WithLp.toLp 2 fun i : Fin 0 => (target.getD i.val 0 : ℝ))
        (WithLp.toLp 2 fun i : Fin 0 => (([] : List ℤ).getD i.val 0 : ℝ)) := by
      simpa only [Subsingleton.elim _ x₀] using (⟨hx₀, hd₀⟩ : BDD.IsSolution _ _ _ x₀)
    rw [regevPrimalBDDFromLWE_of_numRows_eq_zero P hP hW (RowTable.numRows_ofMatrix B),
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    simpa only [mul_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, sub_zero, hsol0, ↓reduceIte,
      ENNReal.toReal_one] using (le_refl (1 : ℝ))
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin])
  have hmin : 2 * √(distSq : ℝ) < minimum (intLattice B) := by
    have hlt := mul_lt_mul_of_pos_right (sqrt_lt_sqrt_smoothBits (hn.trans_le hsm) hα0 hα_lt)
      (minimum_pos (ne_bot (intLattice B)))
    rw [mul_comm √(smoothBits : ℝ)] at hlt
    exact lt_of_mul_lt_mul_right (hsmooth.trans_lt hlt) (Real.sqrt_nonneg _)
  have hD := det_scaledDualBasis_ne_zero hB
  let D' := lllColsMatrix (scaledDualBasis B)
  have hD' : D'.det ≠ 0 := abs_ne_zero.mp ((lllColsMatrix_spec hD).2.1 ▸ abs_ne_zero.mpr hD)
  let rSq : ℚ := primalBDDWidthSq (RowTable.ofMatrix B) (P.q κ) (P.alphaSq κ) distSq
  have hε0 : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hn.trans_le hsm)
  have hη_ok := smoothing_lllScaledDual_le_sqrt_primalBDDWidthSq (q := P.q κ) hsm hB
    hdistSq hsmooth
  have htarget : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) * smoothingParameter (intLattice D') ε ≤
      √(rSq : ℝ) := by
    have hq_le : 2 * √(n : ℝ) / √(P.alphaSq κ : ℝ) ≤ √2 * (P.q κ : ℝ) :=
      ((div_le_iff₀ (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hα0))).mpr (by linarith)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr (by norm_num)))
    exact (mul_le_mul_of_nonneg_right hq_le (smoothingParameter_nonneg _ _)).trans hη_ok
  have hδlwe0 : 0 ≤ δ_lwe := lweFailProb_nonneg_of_succProb_ge (P.alphaSq κ) (W κ) hW_succ
  have hδdgs0 : 0 ≤ δ_dgs := regevLLLDGSError_nonneg _ _ _ _ _ _ _
  have hK_le : (dualLiftRounds (RowTable.ofMatrix D') (distSq / (B.det : ℚ) ^ 2) : ℝ) ≤
      ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (dualLiftRounds_lllScaledDual_le hB hmin)
  let S := quantumDGSCoordsFromLWE (computableInPolyTime_dgsCfg hP) (isPPTOn_dgsSolver hW)
  refine primalBDD_isSolution_prob_ge_of_dual hB hlen hval
    (fun b => ((PMF.iid (S ⟨κ, b.basisB, rSq⟩) (bddPoolSize (P.m κ) b.basisB b.distSq)).map
        List.ofFn).bind fun pool =>
      ProbComp.eval (bddFromPoolAndLWE (P.q κ) (P.m κ) (P.alphaSq κ) (P.noiseBits κ) (W κ) pool b))
    fun t₀ c₀ hnorm_le => ?_
  obtain ⟨hrSq, hdist_ok, hsq_ok⟩ := primalBDD_dual_dist_bounds hB (by omega : 0 < P.q κ) hα0
    hdistSq (norm_nonneg _) hnorm_le
  have hμ := (closeTo_quantumDGSCoordsFromLWE (computableInPolyTime_dgsCfg hP)
    (isPPTOn_dgsSolver hW) ⟨κ, RowTable.ofMatrix D', rSq⟩ rfl hD' hq hrSq hαq hε0 hα_lt htarget
    hW_succ).mono (ENNReal.ofReal_le_ofReal (dgsError_lll_le
      (inp := dgsCfg P ⟨κ, RowTable.ofMatrix D', rSq⟩) hD hn rfl (by omega : 0 < P.q κ) hα0 hε0
      hε_half hδlwe0 hα_lt htarget))
  have hbdd := bddFromPoolAndLWE_iid_succProb_ge (noiseBits := P.noiseBits κ) (secParam := κ) hq
    D' hD' t₀ c₀ (distSq / (B.det : ℚ) ^ 2) (P.alphaSq κ) hα0
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) hε0 hδdgs0 hη_ok hdist_ok hsq_ok _ hμ (W κ) hW_succ
  have hper0 : 0 ≤ δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ)) := by
    positivity
  exact le_trans (by nlinarith) hbdd

/-- Finite-parameter hybrid-QPT `GapSVP` reduction composing `gapSVPOfBDDPMF` with
`regevPrimalBDDFromLWE` over `k` independent fine-grid Gaussian distance trials (intermediate step
toward `#1213`, not registered in `CslibFrontierResults/`). Outputs `true` (`YES`) or `false`
(`NO`). -/
noncomputable def regevGapSVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k : ℕ) (inp : GapSVPInput) : PMF Bool :=
  gapSVPOfBDDPMF (regevPrimalBDDFromLWE P hP hW) k inp

/-- Unconditional `IsHybridQPTOn` certificate for `regevGapSVPFromLWE` for any unary-polytime trial
schedule `k` (valid on all `GapSVPInput`s, including `n = 0`, singular bases, and `dSq ≤ 0`). -/
theorem isHybridQPTOn_regevGapSVPFromLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {k : GapSVPInput → ℕ} (hk : ComputableInPolyTime k GapSVPInput.enc encUnary) :
    IsHybridQPTOn GapSVPInput.enc encBool
      (fun inp => regevGapSVPFromLWE P hP hW (k inp) inp) :=
  isHybridQPTOn_gapSVPOfBDDPMF (isHybridQPTOn_regevPrimalBDDFromLWE P hP hW) hk

/-- Unconditional YES-instance soundness for `regevGapSVPFromLWE` (no correctness hypothesis on
`W`): whenever `1 ≤ n`, `B.det ≠ 0`, `0 < dSq`, and `GapSVP.IsYes (intLattice B) √dSq`, outputs
`true` with probability at least `1 - (2 / 3) ^ k` (at least `65 / 81 > 3 / 4` at `k = 4`). -/
theorem regevGapSVPFromLWE_yes_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k κ : ℕ) {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) (hyes : GapSVP.IsYes (intLattice B) √(dSq : ℝ)) :
    1 - (2 / 3 : ℝ) ^ k ≤
      (regevGapSVPFromLWE P hP hW k ⟨κ, RowTable.ofMatrix B, dSq⟩ true).toReal :=
  gapSVPOfBDDPMF_yes_prob_ge _ hn k κ B hB hdSq hyes

/-- Concrete finite-parameter NO-instance completeness for `regevGapSVPFromLWE` (intermediate step
toward `#1213`) from an all-secret rounded search-LWE solver `W κ` across
`β ∈ [√(P.alphaSq κ) / √2, √(P.alphaSq κ)]`, with no exponential-modulus condition and no
entry-size bound on `B`. Under `n ≤ smoothBits`,
`16 * √n * √smoothBits ≤ √(P.alphaSq κ) * γ` (giving `γ = O(n / α)` at `smoothBits = n`),
`P.alphaSq κ < log (2 / (1 / 2) ^ smoothBits) / π`, and `2 * √n ≤ √(P.alphaSq κ) * P.q κ`, every
NO instance is rejected (`false`) with probability at least
`1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))`. -/
theorem regevGapSVPFromLWE_no_prob_ge (P : RegevDGSParams) (hP : P.PolyTime)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k κ : ℕ) [NeZero (P.q κ)] {n smoothBits : ℕ} (hsm : n ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) {dSq : ℚ} (hdSq : 0 < dSq)
    (hαq : 2 * √(n : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    {γ δ_lwe : ℝ}
    (hγ_smooth : 16 * √(n : ℝ) * √(smoothBits : ℝ) ≤ √(P.alphaSq κ : ℝ) * γ)
    (hno : GapSVP.IsNo γ (intLattice B) √(dSq : ℝ))
    (hW_succ : ∀ (s : Fin n → ZMod (P.q κ)) (β : ℝ),
      β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (P.m κ) =>
        discreteLWESample (P.q κ) s (roundedGaussian (P.q κ) β)).bind fun X =>
        ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (P.q κ)) = s j}).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_dgs : ℝ :=
      regevLLLDGSError n (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_lwe
    1 - (k : ℝ) * (((2 * n - 1 : ℕ) : ℝ) *
          (δ_lwe + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) +
          (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))) ≤
      (regevGapSVPFromLWE P hP hW k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [regevGapSVPFromLWE]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hzero : 1 - (k : ℝ) * (((2 * 0 - 1 : ℕ) : ℝ) *
          (δ_lwe + (P.m κ : ℝ) * (3 * ((1 / 2 : ℝ) ^ smoothBits) +
            (regevLLLDGSError 0 (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ)
              ((1 / 2 : ℝ) ^ smoothBits) δ_lwe + (1 / 2 : ℝ) ^ P.noiseBits κ))) +
          (1 / 4 : ℝ) ^ 0 + 1 / (64 * ((k : ℝ) + 1))) ≤ 0 := by
        simp only [mul_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, pow_zero, zero_add]
        nlinarith [show (0 : ℝ) < 1 / (64 * ((k : ℝ) + 1)) by positivity]
      exact hzero.trans ENNReal.toReal_nonneg
  have hα0 : 0 < P.alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have hγ : 16 * √(n : ℝ) ≤ γ := by
    have hα_pos : 0 < √(P.alphaSq κ : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hα0)
    have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hsm_pos : (0 : ℝ) < √(smoothBits : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn.trans_le hsm))
    have hγ_pos : 0 < γ :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hγ_smooth) hα_pos.le
    have hlt := mul_lt_mul_of_pos_right (sqrt_lt_sqrt_smoothBits (hn.trans_le hsm) hα0 hα_lt) hγ_pos
    rw [mul_comm √(smoothBits : ℝ) γ] at hlt
    exact (lt_of_mul_lt_mul_right (hγ_smooth.trans_lt hlt) (Real.sqrt_nonneg _)).le
  obtain ⟨hd'_pos, hd'_sqrt, -, hsmooth⟩ :=
    gapSVP_no_primalBDD_bounds hdSq hγ hγ_smooth hno
  refine gapSVPOfBDDPMF_no_prob_ge _ k κ B hB hdSq hγ hno fun target hlen hval => ?_
  simpa only [hd'_sqrt] using regevPrimalBDDFromLWE_isSolution_prob_ge P hP hW hsm hq B hB target
    hlen (64 * (n : ℚ) * dSq) hd'_pos hαq hα_lt hsmooth (hd'_sqrt.symm ▸ hval) hW_succ

/-- Average-case (uniform-secret) finite-parameter NO-instance completeness for `regevGapSVPFromLWE`
(intermediate step toward `#1213`), wrapping `W j` in `rerandomizeLWESolver (n j) (P.q j) (width j)`
at an additive `n κ * P.q κ / 2 ^ width κ` increase in `δ_lwe`. -/
theorem regevGapSVPFromLWE_no_prob_ge_avgLWE (P : RegevDGSParams) (hP : P.PolyTime)
    {n width : ℕ → ℕ} (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hwidth_pt : ComputableInPolyTime width encUnary encUnary)
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (k κ : ℕ) [NeZero (P.q κ)] {smoothBits : ℕ} (hsm : n κ ≤ smoothBits) (hq : 2 ≤ P.q κ)
    (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0) {dSq : ℚ} (hdSq : 0 < dSq)
    (hαq : 2 * √(n κ : ℝ) ≤ √(P.alphaSq κ : ℝ) * (P.q κ : ℝ))
    (hα_lt : (P.alphaSq κ : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ smoothBits) / π)
    {γ δ_lwe : ℝ}
    (hγ_smooth : 16 * √(n κ : ℝ) * √(smoothBits : ℝ) ≤ √(P.alphaSq κ : ℝ) * γ)
    (hno : GapSVP.IsNo γ (intLattice B) √(dSq : ℝ))
    (hW_succ : ∀ β ∈ Set.Icc (√(P.alphaSq κ : ℝ) / √2) √(P.alphaSq κ : ℝ),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin (n κ) → ZMod (P.q κ))).bind fun s' =>
        (PMF.pi fun _ : Fin (P.m κ) =>
          discreteLWESample (P.q κ) s' (roundedGaussian (P.q κ) β)).bind fun X =>
          (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (P.q κ)) = s' j)) true).toReal) :
    let ε : ℝ := (1 / 2 : ℝ) ^ smoothBits
    let δ_eff : ℝ := δ_lwe + (n κ : ℝ) * (P.q κ : ℝ) / (2 : ℝ) ^ width κ
    let δ_dgs : ℝ :=
      regevLLLDGSError (n κ) (P.m κ) (P.noiseBits κ) (P.precBits κ) (P.invStepEps κ) ε δ_eff
    1 - (k : ℝ) * (((2 * n κ - 1 : ℕ) : ℝ) *
          (δ_eff + (P.m κ : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ P.noiseBits κ))) +
          (1 / 4 : ℝ) ^ n κ + 1 / (64 * ((k : ℝ) + 1))) ≤
      (regevGapSVPFromLWE P hP (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
        (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
        k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal :=
  regevGapSVPFromLWE_no_prob_ge P hP
    (W := fun j => rerandomizeLWESolver (n j) (P.q j) (width j) (W j))
    (isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW)
    k κ hsm hq B hB hdSq hαq hα_lt hγ_smooth hno fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian (P.q κ) β) (W κ) (hW_succ β hβ)

/-! ### 4. Unified Asymptotic Schedule and Worst-Case-to-Average-Case Reductions -/

private def regevAsympParams (n q m : ℕ → ℕ) (alphaSq : ℕ → ℚ) : RegevDGSParams where
  q := q
  m := m
  alphaSq := alphaSq
  noiseBits κ := 32 + 8 * Nat.clog 2 (n κ * (m κ + 1))
  precBits κ := 11 + 2 * Nat.clog 2 (n κ * (m κ + 1))
  invStepEps κ :=
    let U := n κ * (m κ + 1)
    2 ^ 14 * (U * U * U)

private theorem regevAsympParams_polyTime {n q m : ℕ → ℕ} {alphaSq : ℕ → ℚ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hα : ComputableInPolyTime alphaSq encUnary encRat) :
    (regevAsympParams n q m alphaSq).PolyTime ∧
      ComputableInPolyTime
        (fun κ => Nat.log 2 (q κ) + 1 + (32 + 8 * Nat.clog 2 (n κ * (m κ + 1))))
        encUnary encUnary := by
  have hU := unary_mul' hn (unary_add' hm (const 1))
  have hc := binary_clog_two.comp (unary_to_binary.comp hU)
  have hnoise := unary_add' (const 32) (unary_mul' (const 8) hc)
  have hprec := unary_add' (const 11) (unary_mul' (const 2) hc)
  have hinv := unary_mul' (const (2 ^ 14)) (unary_mul' (unary_mul' hU hU) hU)
  exact ⟨⟨hq, hm, hα, hnoise, hprec, hinv⟩,
    unary_add' (unary_add' (binary_log_two.comp hq) (const 1)) hnoise⟩

private theorem eventually_budget_le_two_pow {n m : ℕ → ℕ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ) :
    ∀ᶠ κ in atTop, 34 ≤ n κ ∧ 2 ^ 34 * (n κ * (m κ + 1)) ^ 8 ≤ 2 ^ n κ := by
  have hn_pb : PolynomiallyBounded n := by
    simpa only [encUnary_apply, List.length_replicate] using hn_pt.polynomiallyBounded_length_unary
  have hm_pb : PolynomiallyBounded m := by
    simpa only [encUnary_apply, List.length_replicate] using hm_pt.polynomiallyBounded_length_unary
  have hbud_pb : PolynomiallyBounded (fun κ => 2 ^ 34 * (n κ * (m κ + 1)) ^ 8) := by fun_prop
  obtain ⟨d, hd⟩ := hbud_pb
  filter_upwards [hd, hn_grow (2 * d + 1), eventually_ge_atTop 1] with κ hle hng hκ1
  have hlog1 : 1 ≤ Nat.log 2 (κ + 1) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hn1 : 1 ≤ n κ := by nlinarith
  have hκ_le : κ ≤ 2 ^ (2 * Nat.log 2 (κ + 1)) := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two (κ + 1)
    exact (by omega : κ ≤ 2 ^ (Nat.log 2 (κ + 1) + 1)).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  have hbud : 2 ^ 34 * (n κ * (m κ + 1)) ^ 8 ≤ 2 ^ n κ :=
    hle.trans ((Nat.pow_le_pow_left hκ_le d).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)))
  have hU1 : 1 ≤ (n κ * (m κ + 1)) ^ 8 := Nat.one_le_pow _ _ (by nlinarith)
  exact ⟨(Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (by nlinarith), hbud⟩

private theorem half_pow_add_mul_clog_le {U : ℕ} (hU : 1 ≤ U) (a b : ℕ) :
    (1 / 2 : ℝ) ^ (a + b * Nat.clog 2 U) ≤ 1 / ((2 : ℝ) ^ a * (U : ℝ) ^ b) := by
  have hpow : 2 ^ a * U ^ b ≤ 2 ^ (a + b * Nat.clog 2 U) := by
    rw [pow_add, mul_comm b, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two U) b)
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow)

private theorem regevAsymp_inner_le {n q m : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / ((2 : ℝ) ^ 34 * ((n * (m + 1) : ℕ) : ℝ) ^ 8)) :
    let U : ℕ := n * (m + 1)
    let noiseBits : ℕ := 32 + 8 * Nat.clog 2 U
    let δ_eff : ℝ := 1 / ((2 : ℝ) ^ 32 * (U : ℝ) ^ 7) +
      (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1 + noiseBits)
    ((2 * n - 1 : ℕ) : ℝ) * (δ_eff + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits)) ≤
      1 / ((2 : ℝ) ^ 29 * (U : ℝ) ^ 6) := by
  intro U noiseBits δ_eff
  change ε ≤ 1 / ((2 : ℝ) ^ 34 * (U : ℝ) ^ 8) at hε
  have hnU : n ≤ U := Nat.le_mul_of_pos_right n (Nat.succ_pos m)
  have hmU : m ≤ U := (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ hn)
  have hU1 : 1 ≤ U := hn.trans hnU
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU1
  have hnoise := half_pow_add_mul_clog_le hU1 32 8
  have hq1 : (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1) ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two q).le)
  have hrerand : (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1 + noiseBits) ≤
      1 / ((2 : ℝ) ^ 32 * (U : ℝ) ^ 7) := by
    rw [mul_comm (n : ℝ), pow_add, ← div_mul_div_comm, div_eq_mul_one_div (n : ℝ), ← one_div_pow]
    exact (mul_le_mul hq1 (mul_le_mul (Nat.cast_le.mpr hnU) hnoise (by positivity)
      (Nat.cast_nonneg _)) (by positivity) zero_le_one).trans_eq (by field_simp [hUpos.ne'])
  have hmε : (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits) ≤
      2 * (1 / ((2 : ℝ) ^ 32 * (U : ℝ) ^ 7)) := by
    refine (mul_le_mul (Nat.cast_le.mpr hmU)
      (add_le_add (mul_le_mul_of_nonneg_left hε (by norm_num)) hnoise)
      (by positivity) (Nat.cast_nonneg _)).trans ?_
    field_simp [hUpos.ne']
    norm_num
  have hKR : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast (by omega : 2 * n - 1 ≤ 2 * U)
  have hsum : δ_eff + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits) ≤
      4 * (1 / ((2 : ℝ) ^ 32 * (U : ℝ) ^ 7)) := by
    dsimp only [δ_eff]
    linarith only [hrerand, hmε]
  refine (mul_le_mul hKR hsum (by positivity) (by positivity)).trans_eq ?_
  field_simp [hUpos.ne']
  norm_num

private theorem regevAsymp_dgsError_le {n q m : ℕ} {ε : ℝ}
    (hn : 34 ≤ n) (hbud : 2 ^ 34 * (n * (m + 1)) ^ 8 ≤ 2 ^ n)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / ((2 : ℝ) ^ 34 * ((n * (m + 1) : ℕ) : ℝ) ^ 8)) :
    let U : ℕ := n * (m + 1)
    let noiseBits : ℕ := 32 + 8 * Nat.clog 2 U
    let precBits : ℕ := 11 + 2 * Nat.clog 2 U
    let δ_eff : ℝ := 1 / ((2 : ℝ) ^ 32 * (U : ℝ) ^ 7) +
      (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1 + noiseBits)
    4 * (U : ℝ) * regevLLLDGSError n m noiseBits precBits (2 ^ 14 * (U * U * U)) ε δ_eff ≤
      1 / 32 := by
  intro U noiseBits precBits δ_eff
  change 2 ^ 34 * U ^ 8 ≤ 2 ^ n at hbud
  have hnU : n ≤ U := Nat.le_mul_of_pos_right n (Nat.succ_pos m)
  have hU1 : 1 ≤ U := by omega
  have hUpos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU1
  have hU8 : U ≤ U ^ 8 := Nat.le_self_pow (by decide) U
  have hclogU : Nat.clog 2 U ≤ n :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by nlinarith [show 1 ≤ 2 ^ 34 by norm_num])
  have hclogP : Nat.clog 2 (precBits + 1) ≤ n := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    (show 11 + 2 * Nat.clog 2 U + 1 ≤ 2 ^ n by nlinarith [show 14 ≤ 2 ^ 34 by norm_num])
  have hN : (2 * n - 1) * m ≤ 2 * U :=
    ((Nat.mul_le_mul_right m (Nat.sub_le (2 * n) 1)).trans
      (Nat.mul_le_mul_left (2 * n) (Nat.le_succ m))).trans_eq (mul_assoc 2 n (m + 1))
  have hNR : (((2 * n - 1) * m : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hN
  have hSNR : (((4 * n + Nat.clog 2 (precBits + 1) + 1) * ((2 * n - 1) * m) + 1 : ℕ) : ℝ) ≤
      16 * (U : ℝ) ^ 2 := by exact_mod_cast (show _ ≤ 16 * U ^ 2 by
    nlinarith [show 4 * n + Nat.clog 2 (precBits + 1) + 1 ≤ 6 * U by omega])
  have hsqrt : √2 * √(((2 * n - 1 : ℕ) : ℝ) *
      (δ_eff + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits))) ≤
      1 / ((2 : ℝ) ^ 14 * (U : ℝ) ^ 3) := by
    rw [← Real.sqrt_mul zero_le_two, Real.sqrt_le_left (by positivity)]
    refine (mul_le_mul_of_nonneg_left (regevAsymp_inner_le (q := q) (by omega) hε0 hε)
      zero_le_two).trans_eq ?_
    field_simp [hUpos.ne']
    rfl
  have hexp : 8 * Real.exp (-4 * (n : ℝ)) ≤ 1 / ((2 : ℝ) ^ 14 * (U : ℝ) ^ 3) := by
    have h1 := Real.exp_le_half_pow n (by linarith [Nat.cast_nonneg (α := ℝ) n] : -4 * (n : ℝ) ≤ -n)
    rw [one_div_pow] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hU38 : U ^ 3 ≤ U ^ 8 := Nat.pow_le_pow_right hU1 (by decide)
    exact_mod_cast (show 8 * (2 ^ 14 * U ^ 3) ≤ 2 ^ n by
      nlinarith [show 8 * 2 ^ 14 ≤ 2 ^ 34 by norm_num])
  have hinv_le : 1 / ((max 1 (2 ^ 14 * (U * U * U)) : ℕ) : ℝ) ≤
      1 / ((2 : ℝ) ^ 14 * (U : ℝ) ^ 3) := by
    rw [max_eq_right (Nat.mul_pos (by norm_num) (by positivity))]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_three, mul_assoc, le_refl]
  have ht1 : 4 * (U : ℝ) * ((((2 * n - 1) * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ precBits) ≤ 1 / 256 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hNR (half_pow_add_mul_clog_le hU1 11 2)
      (by positivity) (by positivity)) (by positivity)).trans_eq ?_
    field_simp [hUpos.ne']
    norm_num
  have ht2 : 4 * (U : ℝ) *
      ((((4 * n + Nat.clog 2 (precBits + 1) + 1) * ((2 * n - 1) * m) + 1 : ℕ) : ℝ) *
        (3 * (1 / ((2 : ℝ) ^ 14 * (U : ℝ) ^ 3)))) ≤ 3 / 256 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSNR (by positivity))
      (by positivity)).trans_eq ?_
    field_simp [hUpos.ne']
    norm_num
  dsimp only [regevLLLDGSError]
  have hmul := mul_le_mul_of_nonneg_left (by linarith only [hinv_le, hexp, hsqrt] :
      1 / ((max 1 (2 ^ 14 * (U * U * U)) : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) +
        √2 * √(((2 * n - 1 : ℕ) : ℝ) *
          (δ_eff + (m : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ noiseBits))) ≤
        3 * (1 / ((2 : ℝ) ^ 14 * (U : ℝ) ^ 3)))
    (by positivity : (0 : ℝ) ≤ 4 * (U : ℝ) *
      (((4 * n + Nat.clog 2 (precBits + 1) + 1) * ((2 * n - 1) * m) + 1 : ℕ) : ℝ))
  linarith only [ht1, ht2, hmul]

private theorem sivp_asymp_factor_le {n m : ℕ} {alphaSq : ℚ} {γ : ℝ}
    (hn : 34 ≤ n) (hα0 : 0 < alphaSq) (hα1 : alphaSq ≤ 1)
    (hγ : 8 * (n : ℝ) * √(Real.log ((n * (m + 1) + 1 : ℕ) : ℝ)) ≤ √(alphaSq : ℝ) * γ) :
    let U : ℕ := n * (m + 1)
    let ε : ℝ := 1 / ((2 : ℝ) ^ 34 * (U : ℝ) ^ 8)
    let scaleSq : ℕ := ⌈4 * (n : ℚ) / alphaSq⌉₊
    √2 * √(n : ℝ) * √(scaleSq : ℝ) * √(Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π) ≤ γ := by
  intro U ε scaleSq
  change 8 * (n : ℝ) * √(Real.log ((U + 1 : ℕ) : ℝ)) ≤ √(alphaSq : ℝ) * γ at hγ
  have hnU : n ≤ U := Nat.le_mul_of_pos_right n (Nat.succ_pos m)
  have hαR0 : (0 : ℝ) < (alphaSq : ℝ) := Rat.cast_pos.mpr hα0
  have hnR : (34 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsc_hi : (alphaSq : ℝ) * (scaleSq : ℝ) ≤ 5 * (n : ℝ) := by
    have h1 : alphaSq * ((scaleSq : ℚ) - 1) < 4 * (n : ℚ) := (lt_div_iff₀' hα0).mp
      (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
    have hq : alphaSq * (scaleSq : ℚ) ≤ 5 * (n : ℚ) := by
      linarith [show (1 : ℚ) ≤ (n : ℚ) by exact_mod_cast (by omega : 1 ≤ n)]
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq
  have hnat : 2 * n * (1 + 2 ^ 34 * U ^ 8) ≤ (U + 1) ^ 17 := by
    have h36 : 2 ^ 36 ≤ (U + 1) ^ 8 :=
      (by norm_num : 2 ^ 36 ≤ 35 ^ 8).trans (Nat.pow_le_pow_left (by omega) 8)
    have h1 : 1 ≤ 2 ^ 34 * U ^ 8 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))
    have hm : 2 * n * (1 + 2 ^ 34 * U ^ 8) ≤ 2 ^ 36 * U ^ 9 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnU) (Nat.add_le_add_right h1 _)).trans_eq (by ring)
    exact (hm.trans (Nat.mul_le_mul h36 (Nat.pow_le_pow_left (Nat.le_succ U) 9))).trans_eq
      (pow_add _ 8 9).symm
  have harg : 2 * (n : ℝ) * (1 + 1 / ε) ≤ ((U + 1 : ℕ) : ℝ) ^ (17 : ℕ) := by
    rw [show 1 / ε = (2 : ℝ) ^ 34 * (U : ℝ) ^ 8 from one_div_one_div _]
    exact_mod_cast hnat
  have hlog_le : Real.log (2 * (n : ℝ) * (1 + 1 / ε)) ≤ 17 * Real.log ((U + 1 : ℕ) : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) harg
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) * (1 + 1 / ε)) :=
    Real.log_nonneg (by nlinarith only [hnR, one_div_nonneg.mpr (show 0 ≤ ε by positivity)])
  have hdiv : Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / π ≤ 17 / 3 * Real.log ((U + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [Real.pi_gt_three, hlog_le, hlog_nn])
  refine le_of_mul_le_mul_left ((le_of_sq_le_sq ?_ (by positivity)).trans hγ)
    (Real.sqrt_pos.mpr hαR0)
  simp only [mul_pow, Real.sq_sqrt hαR0.le, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg scaleSq),
    Real.sq_sqrt (div_nonneg hlog_nn Real.pi_pos.le),
    Real.sq_sqrt (by linarith only [hlog_nn, hlog_le] : 0 ≤ Real.log ((U + 1 : ℕ) : ℝ))]
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hsc_hi (by positivity : 0 ≤ 2 * (n : ℝ)))
    hdiv (div_nonneg hlog_nn Real.pi_pos.le) (by positivity)
  nlinarith only [h2, sq_nonneg (n : ℝ), hlog_nn, hlog_le]

private theorem sivp_asymp_prob_ge {n m : ℕ} {alphaSq : ℚ} {ε δ : ℝ}
    (hn : 34 ≤ n) (hbud : 2 ^ 34 * (n * (m + 1)) ^ 8 ≤ 2 ^ n)
    (hα0 : 0 < alphaSq) (hα1 : alphaSq ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10)
    (hδ0 : 0 ≤ δ) (hδ : 4 * ((n * (m + 1) : ℕ) : ℝ) * δ ≤ 1 / 32) :
    let scaleSq : ℕ := ⌈4 * (n : ℚ) / alphaSq⌉₊
    (2 / 3 : ℝ) ≤ 1 - ((n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ 4 +
      ((4 * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n + ((4 * n : ℕ) : ℝ) * δ) := by
  intro scaleSq
  set U : ℕ := n * (m + 1)
  have hnU : n ≤ U := Nat.le_mul_of_pos_right n (Nat.succ_pos m)
  have hnR : (34 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsc_lo : 4 * (n : ℝ) ≤ (scaleSq : ℝ) := by
    have hq : 4 * (n : ℚ) ≤ (scaleSq : ℚ) := ((le_div_iff₀ hα0).mpr
      (mul_le_of_le_one_right (by positivity) hα1)).trans (Nat.le_ceil _)
    simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hq
  have hsq : ((1 + ε) / √(scaleSq : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [show (1 + ε) ^ 2 ≤ 4 by nlinarith]
  have ht1 : (n : ℝ) * ((1 + ε) / √(scaleSq : ℝ)) ^ 4 ≤ 1 / 16 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq 2)
      (Nat.cast_nonneg n)).trans ?_
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hnR]
  have ht2 : ((4 * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) n) (Nat.cast_nonneg _)).trans ?_
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast (show 4 * n * 16 ≤ 2 ^ n by
      nlinarith [Nat.le_self_pow (by decide : 8 ≠ 0) U, show 64 ≤ 2 ^ 34 by norm_num])
  have ht3 : ((4 * n : ℕ) : ℝ) * δ ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 4 hnU) hδ0).trans hδ
  linarith only [ht1, ht2, ht3]

/-- **Asymptotic worst-case `SIVP_{Õ(n / α)}` to average-case rounded search-LWE reduction**
(intermediate step toward `#1213`, not registered in `CslibFrontierResults/`). Given unary-polytime
`n, m`, binary-polytime `q` (including polynomial-size `q`) and `alphaSq`, super-logarithmic rank
`∀ c, ∀ᶠ κ, c * Nat.log 2 (κ + 1) ≤ n κ`, and eventually `alphaSq κ ≤ 1` (covering `α ≤ 1 / 2`),
`2 * √(n κ) ≤ √(alphaSq κ) * q κ`, and
`8 * n κ * √(log (n κ * (m κ + 1) + 1)) ≤ √(alphaSq κ) * γ κ`, any classical strict-PPT solver `W`
yields a single uniform `IsHybridQPTOn` algorithm `A` that, for all sufficiently large `κ` at which
`W κ` recovers a uniform secret with probability at least `1 - 1 / (2 ^ 32 * (n κ * (m κ + 1)) ^ 7)`
across all `β ∈ [√(alphaSq κ) / √2, √(alphaSq κ)]`, solves `SIVP_{γ κ}` with probability at least
`2 / 3` on every nonsingular `B ∈ ℤ^{n κ × n κ}`. -/
theorem exists_hybridQPT_sivp_of_avgSearchLWE
    {n q m : ℕ → ℕ} [∀ κ, NeZero (q κ)] {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (halphaSq_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop,
      8 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) + 1 : ℕ) : ℝ)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        (∀ β ∈ Set.Icc (√(alphaSq κ : ℝ) / √2) √(alphaSq κ : ℝ),
          1 - 1 / ((2 : ℝ) ^ 32 * ((n κ * (m κ + 1) : ℕ) : ℝ) ^ 7) ≤
            (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
              (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) β)).bind fun X =>
                (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
                  decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal := by
  let P := regevAsympParams n q m alphaSq
  obtain ⟨hP, hwidth_pt⟩ := regevAsympParams_polyTime hn_pt hq_pt hm_pt halphaSq_pt
  let invEps : ℕ → ℕ := fun κ => 2 ^ 34 * (n κ * (m κ + 1)) ^ 8
  have hinv_pt : ComputableInPolyTime invEps encUnary encNat :=
    binary_mul.comp ((const (2 ^ 34)).prod (binary_pow'
      (unary_to_binary.comp (unary_mul' hn_pt (unary_add' hm_pt (const 1)))) (const 8)))
  let W' := fun j => rerandomizeLWESolver (n j) (P.q j) (Nat.log 2 (q j) + 1 + P.noiseBits j) (W j)
  have hW' : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W' p.1 p.2) :=
    isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW_pt
  refine ⟨fun inp => regevSIVPFromLWE P hP hW' (invEps inp.secParam) 4 inp,
    isHybridQPTOn_regevSIVPFromLWE P hP hW' hinv_pt (const 4), ?_⟩
  filter_upwards [eventually_budget_le_two_pow hn_pt hm_pt hn_grow, hα, hαq, hγ]
    with κ ⟨hn34, hbud⟩ hα1 hαqκ hγκ hWκ B hB
  have : NeZero (P.q κ) := inferInstanceAs (NeZero (q κ))
  set U : ℕ := n κ * (m κ + 1)
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (by omega) (Nat.succ_pos _))
  set ε : ℝ := 1 / ((2 : ℝ) ^ 34 * (U : ℝ) ^ 8)
  have hε0 : 0 < ε := by positivity
  have hε32 : ε ≤ 1 / 32 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ hU1 (n := 8)])
  have hinv_ok : 1 ≤ (invEps κ : ℝ) * ε := by
    rw [show (invEps κ : ℝ) = (2 : ℝ) ^ 34 * (U : ℝ) ^ 8 by
      simp only [invEps, U, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]]
    exact (mul_one_div_cancel (by positivity)).ge
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  have hprob_ge := sivp_asymp_prob_ge hn34 hbud hα0 hα1 hε0.le (by linarith)
    (regevLLLDGSError_nonneg _ _ _ _ _ _ _)
    (regevAsymp_dgsError_le (q := q κ) hn34 hbud hε0.le le_rfl)
  have hbase := regevSIVPFromLWE_isSolution_prob_ge_avgLWE P hP hn_pt hwidth_pt hW_pt
    (invEps κ) 4 κ B hB hαqκ hinv_ok (alphaSq_lt_log_of_le_one hε0 hε32 hα1) hWκ
  exact (hprob_ge.trans hbase).trans
    (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ ⟨V, hV, hsol⟩ =>
      ⟨V, hV, hsol.mono (sivp_asymp_factor_le hn34 hα0 hα1 hγκ)⟩)

/-- Specialization of `exists_hybridQPT_sivp_of_avgSearchLWE` to word-level prime-modulus
`PrimeLWE.searchGame` solvers (`IsPPT encBits`) via `wordSolverToListSolver` (intermediate step
toward `#1213`). -/
theorem exists_hybridQPT_sivp_of_primeSearchLWE
    {n q m : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (halphaSq_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop,
      8 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) + 1 : ℕ) : ℝ)) ≤ √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List Bool → ProbComp (List Bool)) (hW_pt : IsPPT encBits W) :
    ∃ A : GIVPInput → PMF IntTable, IsHybridQPTOn GIVPInput.enc IntTable.enc A ∧
      ∀ᶠ κ in atTop,
        (∀ β ∈ Set.Icc (√(alphaSq κ : ℝ) / √2) √(alphaSq κ : ℝ),
          1 - 1 / ((2 : ℝ) ^ 32 * ((n κ * (m κ + 1) : ℕ) : ℝ) ^ 7) ≤
            (Game.succProbability
              (PrimeLWE.searchGame (n κ) (m κ) (q κ) (roundedGaussian (q κ) β) (W κ)) : ℝ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0),
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
            {T | ∃ U : Matrix (Fin (n κ)) (Fin (n κ)) ℤ, T = RowTable.ofMatrix U ∧
              SIVP.IsSolution (γ κ) (intLattice B) (intColCast B U hB)}).toReal := by
  obtain ⟨A, hA, hev⟩ := exists_hybridQPT_sivp_of_avgSearchLWE hn_pt hq_pt hm_pt halphaSq_pt hn_grow
    hα hαq hγ (fun κ => wordSolverToListSolver (q κ) (W κ))
    (isPPTOn_wordSolverToListSolver hq_pt hW_pt.on)
  exact ⟨A, hA, hev.mono fun κ hκ hWκ => hκ fun β hβ =>
    (hWκ β hβ).trans
      (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian (q κ) β) (W κ))⟩

/-- **Asymptotic worst-case `GapSVP_{O(n / α)}` to average-case rounded search-LWE reduction**
(intermediate step toward `#1213`, not registered in `CslibFrontierResults/`). Under the same
parameter conditions as `exists_hybridQPT_sivp_of_avgSearchLWE` (any binary-polytime modulus `q`,
including polynomial-size `q`, `alphaSq κ ≤ 1`, `2 * √(n κ) ≤ √(alphaSq κ) * q κ`, and
`n = ω(log κ)`) with `16 * n κ ≤ √(alphaSq κ) * γ κ`, any classical strict-PPT solver `W` yields a
single uniform `IsHybridQPTOn` algorithm `A` deciding `GapSVP_{γ κ}` correctly with probability at
least `2 / 3` on every nonsingular `B ∈ ℤ^{n κ × n κ}` and every `dSq > 0` at all sufficiently
large `κ` where `W κ` succeeds with probability at least
`1 - 1 / (2 ^ 32 * (n κ * (m κ + 1)) ^ 7)` across `β ∈ [√(alphaSq κ) / √2, √(alphaSq κ)]`. -/
theorem exists_hybridQPT_gapSVP_of_avgSearchLWE
    {n q m : ℕ → ℕ} [∀ κ, NeZero (q κ)] {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (halphaSq_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        (∀ β ∈ Set.Icc (√(alphaSq κ : ℝ) / √2) √(alphaSq κ : ℝ),
          1 - 1 / ((2 : ℝ) ^ 32 * ((n κ * (m κ + 1) : ℕ) : ℝ) ^ 7) ≤
            (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
              (PMF.pi fun _ : Fin (m κ) =>
                discreteLWESample (q κ) s' (roundedGaussian (q κ) β)).bind fun X =>
                (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
                  decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal := by
  let P := regevAsympParams n q m alphaSq
  obtain ⟨hP, hwidth_pt⟩ := regevAsympParams_polyTime hn_pt hq_pt hm_pt halphaSq_pt
  let W' := fun j => rerandomizeLWESolver (n j) (P.q j) (Nat.log 2 (q j) + 1 + P.noiseBits j) (W j)
  have hW' : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W' p.1 p.2) :=
    isPPTOn_rerandomizeLWESolver hn_pt hP.q hwidth_pt hW_pt
  refine ⟨regevGapSVPFromLWE P hP hW' 4,
    isHybridQPTOn_regevGapSVPFromLWE P hP hW' (k := fun _ => 4) (const 4), ?_⟩
  filter_upwards [eventually_budget_le_two_pow hn_pt hm_pt hn_grow, hα, hαq, hγ]
    with κ ⟨hn34, hbud⟩ hα1 hαqκ hγκ hWκ B hB dSq hdSq
  have hn1 : (1 : ℝ) ≤ (n κ : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hα0 : 0 < alphaSq κ := alphaSq_pos_of_alpha_mul_q_ge (by omega) hαqκ
  have hsα_pos : 0 < √(alphaSq κ : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hα0)
  have hsα_le : √(alphaSq κ : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast hα1)
  have hγ16n : 16 * (n κ : ℝ) ≤ γ κ := by
    have hγ0 : 0 ≤ γ κ := nonneg_of_mul_nonneg_right (by linarith) hsα_pos
    nlinarith
  refine GapSVP.isCorrect_prob_ge_of_yes_no (by linarith) (by norm_num) (fun hyes => ?_)
    (fun hno => ?_)
  · have hy := regevGapSVPFromLWE_yes_prob_ge P hP hW' 4 κ (by omega) B hB hdSq hyes
    linarith [show (2 / 3 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]
  · have hq2 : 2 ≤ q κ := two_le_q_of_alpha_mul_q_ge (by omega) hα1 hαqκ
    have hε_le : (1 / 2 : ℝ) ^ n κ ≤
        1 / ((2 : ℝ) ^ 34 * ((n κ * (m κ + 1) : ℕ) : ℝ) ^ 8) := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbud)
    have hε32 : (1 / 2 : ℝ) ^ n κ ≤ 1 / 32 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 5 ≤ n κ)).trans (by norm_num)
    have hγ_sm : 16 * √(n κ : ℝ) * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ := by
      rwa [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hU1 : (1 : ℝ) ≤ ((n κ * (m κ + 1) : ℕ) : ℝ) := Nat.one_le_cast.mpr (by nlinarith)
    have hinner := (regevAsymp_inner_le (q := q κ) (by omega : 1 ≤ n κ) (by positivity) hε_le).trans
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
        (by nlinarith [one_le_pow₀ hU1 (n := 6)]))
    have hdgs := regevAsymp_dgsError_le (q := q κ) hn34 hbud (by positivity) hε_le
    have : NeZero (P.q κ) := inferInstanceAs (NeZero (q κ))
    have hbase := regevGapSVPFromLWE_no_prob_ge_avgLWE P hP hn_pt hwidth_pt hW_pt 4 κ le_rfl hq2
      B hB hdSq hαqκ (alphaSq_lt_log_of_le_one (by positivity) hε32 hα1) hγ_sm hno hWκ
    have hKm : ((2 * n κ - 1 : ℕ) : ℝ) * (m κ : ℝ) ≤ 4 * ((n κ * (m κ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show (2 * n κ - 1) * m κ ≤ 4 * (n κ * (m κ + 1)) by
        nlinarith [Nat.sub_le (2 * n κ) 1])
    have hδ0 := regevLLLDGSError_nonneg (n κ) (m κ) (P.noiseBits κ) (P.precBits κ)
      (P.invStepEps κ) ((1 / 2 : ℝ) ^ n κ)
      (1 / ((2 : ℝ) ^ 32 * ((n κ * (m κ + 1) : ℕ) : ℝ) ^ 7) +
        (n κ : ℝ) * (q κ : ℝ) / (2 : ℝ) ^ (Nat.log 2 (q κ) + 1 + P.noiseBits κ))
    have hKm_dgs := (mul_le_mul_of_nonneg_right hKm hδ0).trans hdgs
    have h4 : (1 / 4 : ℝ) ^ n κ ≤ 1 / 256 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ n κ)).trans (by norm_num)
    refine le_trans ?_ hbase
    dsimp only [P, regevAsympParams] at hKm_dgs ⊢
    rw [Nat.cast_ofNat]
    linarith only [hinner, hKm_dgs, h4]

/-- Specialization of `exists_hybridQPT_gapSVP_of_avgSearchLWE` to word-level prime-modulus
`PrimeLWE.searchGame` solvers (`IsPPT encBits`) via `wordSolverToListSolver` (intermediate step
toward `#1213`). -/
theorem exists_hybridQPT_gapSVP_of_primeSearchLWE
    {n q m : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (halphaSq_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hn_grow : ∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ)
    (hα : ∀ᶠ κ in atTop, alphaSq κ ≤ 1)
    (hαq : ∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ))
    (hγ : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ κ)
    (W : ℕ → List Bool → ProbComp (List Bool)) (hW_pt : IsPPT encBits W) :
    ∃ A : GapSVPInput → PMF Bool, IsHybridQPTOn GapSVPInput.enc encBool A ∧
      ∀ᶠ κ in atTop,
        (∀ β ∈ Set.Icc (√(alphaSq κ : ℝ) / √2) √(alphaSq κ : ℝ),
          1 - 1 / ((2 : ℝ) ^ 32 * ((n κ * (m κ + 1) : ℕ) : ℝ) ^ 7) ≤
            (Game.succProbability
              (PrimeLWE.searchGame (n κ) (m κ) (q κ) (roundedGaussian (q κ) β) (W κ)) : ℝ)) →
        ∀ (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ), B.det ≠ 0 → ∀ dSq : ℚ, 0 < dSq →
          (2 / 3 : ℝ) ≤ ((A ⟨κ, RowTable.ofMatrix B, dSq⟩).toOuterMeasure
            {b | GapSVP.IsCorrect (γ κ) (intLattice B) √(dSq : ℝ) b}).toReal := by
  obtain ⟨A, hA, hev⟩ := exists_hybridQPT_gapSVP_of_avgSearchLWE hn_pt hq_pt hm_pt halphaSq_pt
    hn_grow hα hαq hγ (fun κ => wordSolverToListSolver (q κ) (W κ))
    (isPPTOn_wordSolverToListSolver hq_pt hW_pt.on)
  exact ⟨A, hA, hev.mono fun κ hκ hWκ => hκ fun β hβ =>
    (hWκ β hβ).trans
      (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian (q κ) β) (W κ))⟩

end Cslib.Crypto

end

/-! ### 5. Checked Non-Vacuity and Boundary Witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.Quantum Filter ProbabilityTheory Turing.MultiTapeTM
open Cslib.ForMathlib.ProbabilityTheory
  (roundedGaussian_apply_le roundedGaussian_tail_le uniformMatrix_mulVec_add_val_le)
open Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal Real _root_.Matrix

/-- Unconditional `IsHybridQPTOn` witnesses for `regevSIVPFromLWE` (including `invEps = 10`) and
`regevGapSVPFromLWE` with an input-reading `wordSolverToListSolver` wrapped in
`rerandomizeLWESolver`, plus the `n = 0` boundary (`regevPrimalBDDFromLWE = PMF.pure []`,
`regevSIVPFromLWE` achieves success probability at least `1` (hence `1`), and `GapSVP.IsYes` holds
while `GapSVP.IsNo` fails). -/
private example :
    let P : RegevDGSParams :=
      ⟨fun _ => 5, fun _ => 1, fun _ => 1 / 4, fun _ => 8, fun _ => 8, fun _ => 16⟩
    let hP : P.PolyTime :=
      ⟨const 5, const 1, const (1 / 4), const 8, const 8, const 16⟩
    let W₀ : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ _ => pure []
    let hW₀ : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
        (fun p => W₀ p.1 p.2) := (const ([] : List ℤ)).isPPTOn
    let B₀ : Matrix (Fin 0) (Fin 0) ℤ := 1
    let W₁ : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) :=
      fun _ => rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 (fun w => pure (w.take 4)))
    (∃ (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W₁ p.1 p.2)),
        IsHybridQPTOn GIVPInput.enc IntTable.enc (regevSIVPFromLWE P hP hW 10 2) ∧
        IsHybridQPTOn GapSVPInput.enc encBool (regevGapSVPFromLWE P hP hW 4)) ∧
      regevPrimalBDDFromLWE P hP hW₀ ⟨0, RowTable.ofMatrix B₀, [], 1⟩ = PMF.pure [] ∧
      (1 : ℝ) ≤ ((regevSIVPFromLWE P hP hW₀ 10 2 ⟨0, RowTable.ofMatrix B₀⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin 0) (Fin 0) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution 0 (intLattice B₀) (intColCast B₀ U (by simp))}).toReal ∧
      GapSVP.IsYes (intLattice B₀) 1 ∧ ¬ GapSVP.IsNo 1 (intLattice B₀) 1 := by
  intro P hP W₀ hW₀ B₀ W₁
  have hword : IsPPTOn (encProd encUnary encBits) encBits (fun p => pure (p.2.take 4)) :=
    (by realize_ppt : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take 4)
      (encProd encUnary encBits) encBits).isPPTOn
  have hlist := isPPTOn_wordSolverToListSolver (W := fun _ w => pure (w.take 4)) (const 5) hword
  have hrerand : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin)
      (fun p => W₁ p.1 p.2) := isPPTOn_rerandomizeLWESolver
    (W := fun _ => wordSolverToListSolver 5 (fun w => pure (w.take 4)))
    (const 1) (const 5) (const 4) hlist
  have hα_lt : ((1 / 4 : ℚ) : ℝ) < Real.log (2 / (1 / 10 : ℝ)) / π := by
    have hlog : (1 : ℝ) < Real.log (2 / (1 / 10 : ℝ)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
    exact (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])
  have hsivp0 := regevSIVPFromLWE_isSolution_prob_ge P hP hW₀ 10 2 0 B₀ (by simp)
    (by norm_num [P]) (ε := 1 / 10) (δ_lwe := 1) (by norm_num) hα_lt
    fun _ _ _ => by
      simp only [sub_self]
      exact ENNReal.toReal_nonneg
  have hbot : intLattice B₀ = ⊥ := Submodule.eq_bot_of_subsingleton
  refine ⟨⟨hrerand,
      isHybridQPTOn_regevSIVPFromLWE P hP hrerand (invEps := fun _ => 10)
        (blockCount := fun _ => 2) (const 10) (const 2),
      isHybridQPTOn_regevGapSVPFromLWE P hP hrerand (k := fun _ => 4) (const 4)⟩,
    regevPrimalBDDFromLWE_of_numRows_eq_zero P hP hW₀ rfl,
    by simpa only [Nat.cast_zero, Real.sqrt_zero, zero_mul, mul_zero, add_zero, sub_zero]
      using hsivp0,
    by simp [GapSVP.IsYes, hbot, minimum_bot],
    by simp [GapSVP.IsNo, hbot, minimum_bot]⟩

/-- Boundary witness explaining why `invEps` is a general binary parameter rather than fixed to
`10`: at `ε = 1 / 10` (forced by `1 ≤ 10 * ε` and `ε ≤ 1 / 10`), `n = 2`, and `m = 1`, even with
`δ_lwe = 0` and large precision budgets, `regevLLLDGSError` already exceeds `1`. -/
private example :
    (1 : ℝ) < √(2 * 3 * (3 / 10 : ℝ)) ∧
      (1 : ℝ) < regevLLLDGSError 2 1 100 100 1000 (1 / 10) 0 := by
  have h1 : (1 : ℝ) < √(2 * 3 * (3 / 10 : ℝ)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨h1, ?_⟩
  dsimp only [regevLLLDGSError]
  have hsq : √(2 * 3 * (3 / 10 : ℝ)) ≤
      √2 * √(((2 * 2 - 1 : ℕ) : ℝ) * (0 + ((1 : ℕ) : ℝ) * (3 * (1 / 10) + (1 / 2 : ℝ) ^ 100))) :=
    by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hSN : (1 : ℝ) ≤
      (((4 * 2 + Nat.clog 2 (100 + 1) + 1) * ((2 * 2 - 1) * 1) + 1 : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hstep : (1 : ℝ) < 1 / ((max 1 1000 : ℕ) : ℝ) + 8 * Real.exp (-4 * ((2 : ℕ) : ℝ)) +
      √2 * √(((2 * 2 - 1 : ℕ) : ℝ) * (0 + ((1 : ℕ) : ℝ) * (3 * (1 / 10) + (1 / 2 : ℝ) ^ 100))) :=
    (h1.trans_le hsq).trans_le (le_add_of_nonneg_left (by positivity))
  have hinit : (0 : ℝ) ≤ (((2 * 2 - 1) * 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 100 := by positivity
  nlinarith

private noncomputable def unboundedWordDecoder (n m q rad : ℕ)
    (word : List Bool) : ProbComp (List Bool) :=
  open Classical in
  if h : ∃ p : (Fin n → ZMod q) × Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q),
      word = PrimeLWE.encMatrix m (n + 1) q (LWE.augmentedMatrix p.2.1 p.2.2) ∧
      ∀ i, (p.2.2 i - (p.2.1 *ᵥ p.1) i + (rad : ZMod q)).val ≤ 2 * rad then
    pure (PrimeLWE.encZModVec n q h.choose.1)
  else
    pure []

private lemma unboundedWordDecoder_eq_pure {n m q rad : ℕ} [NeZero q] (hrad : 4 * rad < q)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q)
    (he : ∀ i, (e i + (rad : ZMod q)).val ≤ 2 * rad)
    (hsep : ∀ s' : Fin n → ZMod q, s' ≠ s →
      ¬ ∀ i, ((A *ᵥ (s - s')) i + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad) :
    unboundedWordDecoder n m q rad
      (PrimeLWE.encMatrix m (n + 1) q (LWE.publicMatrix A s e)) =
      pure (PrimeLWE.encZModVec n q s) := by
  unfold unboundedWordDecoder
  split_ifs with hex
  · obtain ⟨hA', hb'⟩ := LWE.augmentedMatrix_inj.mp
      ((PrimeLWE.encMatrix m (n + 1) q).injective hex.choose_spec.1).symm
    refine congrArg (pure ∘ PrimeLWE.encZModVec n q)
      (Classical.byContradiction fun hne => hsep _ hne fun i => ?_)
    have hu := he i
    have hv : ((A *ᵥ s) i + e i - (A *ᵥ hex.choose.1) i + (rad : ZMod q)).val ≤ 2 * rad :=
      by simpa only [hA', hb', Pi.add_apply] using hex.choose_spec.2 i
    rw [show (A *ᵥ (s - hex.choose.1)) i + ((2 * rad : ℕ) : ZMod q) =
        ((((A *ᵥ s) i + e i - (A *ᵥ hex.choose.1) i + (rad : ZMod q)).val + 2 * rad -
          (e i + (rad : ZMod q)).val : ℕ) : ZMod q) by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        Matrix.mulVec_sub, Pi.sub_apply]
      ring, ZMod.val_natCast_of_lt (by omega)]
    omega
  · exact (hex ⟨⟨s, A, A *ᵥ s + e⟩, rfl, fun i => by simpa [add_sub_cancel_left] using he i⟩).elim

private lemma unboundedWordDecoder_succProb_ge {n m q rad : ℕ} [Fact q.Prime]
    (hrad : 4 * rad < q) (β : ℝ) :
    1 - (2 * (m : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2) +
        (q : ℝ) ^ n * (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m) ≤
      (Game.succProbability
        (PrimeLWE.searchGame n m q (roundedGaussian q β)
          (unboundedWordDecoder n m q rad)) : ℝ) := by
  set err : ℝ := 2 * (m : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2) +
    (q : ℝ) ^ n * (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m
  refine (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mp ?_
  rw [PrimeLWE.searchGame, PMF.monad_bind_eq_bind, PMF.bind_apply, ← one_mul (ENNReal.ofReal _),
    ← PMF.tsum_coe (PMF.uniformOfFintype (Fin n → ZMod q)), ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun s => mul_le_mul_of_nonneg_left ?_ zero_le
  let μA := PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let res : PMF Bool := μA.bind fun A => (PMF.pi fun _ : Fin m => roundedGaussian q β).bind fun e =>
    (ProbComp.eval (unboundedWordDecoder n m q rad (PrimeLWE.encMatrix m (n + 1) q
      (LWE.publicMatrix A s e)))).bind fun g => PMF.pure (decide (g = PrimeLWE.encZModVec n q s))
  have hfail : res false ≤ ENNReal.ofReal err := by
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine (Probability.PMF.toOuterMeasure_bind_le_add μA _ (⋃ s' ∈ Finset.univ.erase s,
          {A | ∀ i, ((A *ᵥ (s - s')) i + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad}) {false}
        (ENNReal.ofReal (2 * (m : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2)))
        fun A _ hAn => ?_).trans ((add_le_add (b := ENNReal.ofReal ((q : ℝ) ^ n *
          (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ m)) ?_ le_rfl).trans_eq
          (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]))
    · refine (Probability.PMF.toOuterMeasure_bind_le_add (PMF.pi fun _ => roundedGaussian q β)
          _ {e | ∃ i, 2 * rad < (e i + (rad : ZMod q)).val} {false} 0 fun e _ hEn => ?_).trans
        ((add_zero _).trans_le ((Probability.PMF.toOuterMeasure_pi_exists_le _ _).trans
          ((Finset.sum_le_sum fun _ _ => (ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _))
            |>.symm.trans_le (ENNReal.ofReal_le_ofReal (roundedGaussian_tail_le q rad β)))
            |>.trans_eq ?_)))
      · simp only [unboundedWordDecoder_eq_pure hrad A s e (fun i => not_lt.mp fun h => hEn ⟨i, h⟩)
          (fun s' hne h => hAn (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) h)),
          ProbComp.eval_pure, PMF.pure_bind, decide_true, PMF.toOuterMeasure_pure_apply,
          Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, le_rfl]
      · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] using
          congrArg ENNReal.ofReal (by ring : (m : ℝ) * (2 * Real.exp _) = 2 * (m : ℝ) * Real.exp _)
    · refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s' hs' =>
          uniformMatrix_mulVec_add_val_le (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs').symm)
            ((2 * rad : ℕ) : ZMod q) (4 * rad)).trans ?_)
      simpa only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] using ENNReal.ofReal_le_ofReal <|
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_erase_le.trans_eq (by simp)) (by positivity)
  change ENNReal.ofReal (1 - err) ≤ res true
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal (res.apply_ne_top _))
  linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) hfail,
    Probability.PMF.toReal_false_eq_one_sub res]

private lemma bertrand_asymp_lwe_err_le {κ L q : ℕ}
    (hL17 : 17 ≤ L) (h2L : 2 ^ L ≤ κ + 2) (hlt2L : κ + 2 < 2 ^ (L + 1))
    (hlo : 2 * (κ + 2) ^ 2 < q) (hhi : q ≤ 4 * (κ + 2) ^ 2)
    {β : ℝ} (hβ : β ∈ Set.Icc (1 / ((κ : ℝ) + 2) / √2) (1 / ((κ : ℝ) + 2))) :
    let rad := 4 * (κ + 2) * L
    4 * rad < q ∧
    2 * ((4 * (κ + 2) : ℕ) : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2) +
      (q : ℝ) ^ κ * (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (4 * (κ + 2)) ≤
      1 / ((2 : ℝ) ^ 32 * ((κ * (4 * (κ + 2) + 1) : ℕ) : ℝ) ^ 7) := by
  intro rad
  have h256 : 256 * L ^ 2 ≤ 2 ^ L := Nat.le_induction (by norm_num)
    (fun r _ ih => (pow_succ' 2 r).symm ▸ by nlinarith) L hL17
  have hrad_lt : 4 * (4 * (κ + 2) * L) < q := by nlinarith only [hlo, h256, h2L, hL17]
  set U : ℕ := 2 ^ 32 * (κ * (4 * (κ + 2) + 1)) ^ 7
  have hU0 : 0 < U := Nat.mul_pos (by positivity)
    (Nat.pow_pos (Nat.mul_pos (by nlinarith only [h256, h2L, hL17]) (Nat.succ_pos _)))
  have hU7 : U ≤ 2 ^ (32 + (3 + (L + 1) * 2) * 7) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((show κ * (4 * (κ + 2) + 1) ≤ 2 ^ 3 * (κ + 2) ^ 2
      by nlinarith only []).trans <| (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hlt2L.le 2)).trans_eq (by rw [← pow_mul, ← pow_add])) 7)).trans_eq
      (by rw [← pow_mul, ← pow_add])
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ.1
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hbq : β * (q : ℝ) ≤ 4 * ((κ : ℝ) + 2) := ((mul_le_mul_of_nonneg_right hβ.2 hq0.le).trans
    (mul_le_mul_of_nonneg_left (show (q : ℝ) ≤ 4 * ((κ : ℝ) + 2) ^ 2 by exact_mod_cast hhi)
      (by positivity))).trans_eq (by field_simp [show (κ : ℝ) + 2 ≠ 0 by positivity])
  have htail : 2 * ((4 * (κ + 2) : ℕ) : ℝ) * Real.exp (-π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2) ≤
      1 / (2 * (U : ℝ)) := by
    have hdiv : -π * (rad : ℝ) ^ 2 / (β * (q : ℝ)) ^ 2 ≤ -((3 * L ^ 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity), neg_mul, neg_mul, neg_le_neg_iff]
      refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbq 2)
        (by positivity)).trans_eq (by
          simp only [rad, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
          ring)).trans (mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity))
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_half_pow (3 * L ^ 2) hdiv)
      (by positivity)).trans ?_
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hR : (4 : ℝ) * ((4 * (κ + 2) : ℕ) : ℝ) * (U : ℝ) ≤ (2 : ℝ) ^ (3 * L ^ 2) := by
      exact_mod_cast (Nat.mul_le_mul ((show 4 * (4 * (κ + 2)) ≤ 2 ^ 4 * 2 ^ (L + 1) by
        nlinarith only [hlt2L]).trans_eq (pow_add 2 4 (L + 1)).symm) hU7).trans
        ((pow_add 2 _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by nlinarith only [hL17])))
    linarith only [hR]
  have hwrong : (q : ℝ) ^ κ * (((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)) ^ (4 * (κ + 2)) ≤
      1 / (2 * (U : ℝ)) := by
    set r : ℝ := ((4 * rad + 1 : ℕ) : ℝ) / (q : ℝ)
    have hqr4 : (q : ℝ) * r ^ 4 ≤ 1 / 2 := by
      rw [div_pow, mul_div_left_comm, show (q : ℝ) / (q : ℝ) ^ 4 = 1 / (q : ℝ) ^ 3 by field_simp,
        mul_one_div, div_le_div_iff₀ (by positivity) two_pos, mul_comm _ (2 : ℝ), one_mul]
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
        (show 4 * (4 * (κ + 2) * L) + 1 ≤ 17 * (κ + 2) * L by nlinarith only [hL17]) 4)).trans <|
        ((show 2 * (17 * (κ + 2) * L) ^ 4 = 167042 * (L ^ 4 * (κ + 2) ^ 4) by ring).trans_le <|
          (Nat.mul_le_mul_right _ (by norm_num : 167042 ≤ 524288)).trans_eq
            (by ring : 524288 * (L ^ 4 * (κ + 2) ^ 4) = 8 * (256 * L ^ 2) ^ 2 * (κ + 2) ^ 4)).trans
          (((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8
            (Nat.pow_le_pow_left (h256.trans h2L) 2))).trans_eq
              (by ring : 8 * (κ + 2) ^ 2 * (κ + 2) ^ 4 = (2 * (κ + 2) ^ 2) ^ 3)).trans
            (Nat.pow_le_pow_left hlo.le 3))
    refine ((show (q : ℝ) ^ κ * r ^ (4 * (κ + 2)) = ((q : ℝ) * r ^ 4) ^ κ * r ^ 8 by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show 4 * (κ + 2) = 4 * κ + 8 by omega]).trans_le
      ((mul_le_mul (pow_le_pow_left₀ (by positivity) hqr4 κ) (pow_le_one₀ (by positivity)
        ((div_le_one hq0).mpr (by exact_mod_cast hrad_lt))) (by positivity) (by positivity))
        |>.trans_eq (mul_one _))).trans ?_
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_left 2 hU7).trans
      ((pow_succ' 2 _).symm.trans_le
        (Nat.pow_le_pow_right (by omega) (by nlinarith only [h256, h2L, hL17])))
  refine ⟨hrad_lt, (add_le_add htail hwrong).trans_eq ?_⟩
  simp only [U, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma sqrt_inv_add_two_sq (κ : ℕ) :
    √(((1 / ((κ + 2 : ℕ) : ℚ) ^ 2 : ℚ) : ℝ)) = 1 / ((κ : ℝ) + 2) := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Nat.cast_add, Nat.cast_ofNat,
    Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]

/-- Simultaneous satisfiability of every asymptotic parameter hypothesis of
`exists_hybridQPT_sivp_of_primeSearchLWE` and `exists_hybridQPT_gapSVP_of_primeSearchLWE` in the
**polynomial-modulus prime** regime with `α ≤ 1 / 2` and non-vacuous sample count
`m κ = 4 * (κ + 2)`: `n = id`, `q κ = bertrandPrime (2 * (κ + 2) ^ 2) ≤ 4 * (κ + 2) ^ 2`,
`alphaSq κ = 1 / (κ + 2) ^ 2 ≤ 1 / 4`, `γ_sivp κ = 16 * κ * (κ + 2) * √(log (κ + 3))`,
`γ_gap κ = 16 * κ * (κ + 2)`, together with an unbounded decoder achieving the search-LWE
recovery premise eventually for all `β ∈ [√(alphaSq κ) / √2, √(alphaSq κ)]`. -/
private example :
    let n : ℕ → ℕ := id
    let m : ℕ → ℕ := fun κ => 4 * (κ + 2)
    let q : ℕ → ℕ := fun κ => Cslib.bertrandPrime (2 * ((κ + 2) * (κ + 2)))
    let alphaSq : ℕ → ℚ := fun κ => 1 / ((κ + 2 : ℕ) : ℚ) ^ 2
    let γ_sivp : ℕ → ℝ := fun κ => 16 * (κ : ℝ) * ((κ : ℝ) + 2) * √(Real.log ((κ : ℝ) + 3))
    let γ_gap : ℕ → ℝ := fun κ => 16 * (κ : ℝ) * ((κ : ℝ) + 2)
    (∀ κ, (q κ).Prime ∧ q κ ≤ 4 * (κ + 2) ^ 2) ∧
    (∀ κ, alphaSq κ ≤ 1 / 4) ∧
    ComputableInPolyTime n encUnary encUnary ∧
    ComputableInPolyTime m encUnary encUnary ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime alphaSq encUnary encRat ∧
    (∀ c : ℕ, ∀ᶠ κ in atTop, c * Nat.log 2 (κ + 1) ≤ n κ) ∧
    (∀ᶠ κ in atTop, alphaSq κ ≤ 1) ∧
    (∀ᶠ κ in atTop, 2 * √(n κ : ℝ) ≤ √(alphaSq κ : ℝ) * (q κ : ℝ)) ∧
    (∀ᶠ κ in atTop,
      8 * (n κ : ℝ) * √(Real.log ((n κ * (m κ + 1) + 1 : ℕ) : ℝ)) ≤
        √(alphaSq κ : ℝ) * γ_sivp κ) ∧
    (∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ √(alphaSq κ : ℝ) * γ_gap κ) ∧
    (∃ W : ℕ → List Bool → ProbComp (List Bool),
      ∀ᶠ κ in atTop,
        ∀ β ∈ Set.Icc (√(alphaSq κ : ℝ) / √2) √(alphaSq κ : ℝ),
          have : Fact (q κ).Prime :=
            ⟨(Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)).1⟩
          1 - 1 / ((2 : ℝ) ^ 32 * ((n κ * (m κ + 1) : ℕ) : ℝ) ^ 7) ≤
            (Game.succProbability
              (PrimeLWE.searchGame (n κ) (m κ) (q κ) (roundedGaussian (q κ) β) (W κ)) : ℝ)) := by
  intro n m q alphaSq γ_sivp γ_gap
  have hk2_pt : ComputableInPolyTime (fun κ => κ + 2) encUnary encUnary := unary_add' id' (const 2)
  have hα_qtr (κ : ℕ) : alphaSq κ ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by
      have h2 : (2 : ℚ) ≤ ((κ + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ κ + 2)
      nlinarith)
  refine ⟨fun κ => ?_, hα_qtr, id', unary_mul' (const 4) hk2_pt,
    unary_to_binary.comp (unary_bertrandPrime (unary_mul' (const 2) (unary_mul' hk2_pt hk2_pt))),
    rat_div' (const 1) (rat_pow' (rat_natCast.comp (unary_to_binary.comp hk2_pt)) (const 2)),
    fun c => (Nat.eventually_add_mul_log_add_le 0 c 1 Nat.one_lt_two).mono fun _ h => by
      simpa only [zero_add, n, id_eq] using h,
    Eventually.of_forall fun κ => (hα_qtr κ).trans (by norm_num),
    Eventually.of_forall fun κ => ?_, Eventually.of_forall fun κ => ?_,
    Eventually.of_forall fun κ => ?_,
    ⟨fun κ => unboundedWordDecoder (n κ) (m κ) (q κ) (4 * (κ + 2) * Nat.log 2 (κ + 2)),
      (eventually_ge_atTop (2 ^ 17)).mono fun κ hκ β hβ => ?_⟩⟩
  · obtain ⟨hp, -, hhi⟩ := Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)
    exact ⟨hp, by nlinarith⟩
  · have hlo : 2 * ((κ : ℝ) + 2) ^ 2 < (q κ : ℝ) := by
      have h := (Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)).2.1
      exact_mod_cast (by nlinarith : 2 * (κ + 2) ^ 2 < q κ)
    have hsk : √(κ : ℝ) ≤ (κ : ℝ) + 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    rw [sqrt_inv_add_two_sq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    simp only [n, id_eq]
    nlinarith
  · have hlog : Real.log ((κ * (4 * (κ + 2) + 1) + 1 : ℕ) : ℝ) ≤ 4 * Real.log ((κ : ℝ) + 3) := by
      have hle : ((κ * (4 * (κ + 2) + 1) + 1 : ℕ) : ℝ) ≤ ((κ : ℝ) + 3) ^ (4 : ℕ) := by
        exact_mod_cast (show κ * (4 * (κ + 2) + 1) + 1 ≤ (κ + 3) ^ 4 by
          have h9 : 9 ≤ (κ + 3) ^ 2 := Nat.pow_le_pow_left (by omega : 3 ≤ κ + 3) 2
          have h4 : (κ + 3) ^ 4 = (κ + 3) ^ 2 * (κ + 3) ^ 2 := by ring
          nlinarith)
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hle
    have hsr : √(Real.log ((κ * (4 * (κ + 2) + 1) + 1 : ℕ) : ℝ)) ≤
        2 * √(Real.log ((κ : ℝ) + 3)) :=
      (Real.sqrt_le_sqrt hlog).trans_eq <| by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    rw [sqrt_inv_add_two_sq]
    simp only [n, m, id_eq, γ_sivp]
    rw [show 1 / ((κ : ℝ) + 2) * (16 * (κ : ℝ) * ((κ : ℝ) + 2) * √(Real.log ((κ : ℝ) + 3))) =
        16 * (κ : ℝ) * √(Real.log ((κ : ℝ) + 3)) by
      field_simp [show (κ : ℝ) + 2 ≠ 0 by positivity]]
    nlinarith only [hsr, Nat.cast_nonneg (α := ℝ) κ]
  · rw [sqrt_inv_add_two_sq]
    simp only [n, id_eq, γ_gap]
    exact le_of_eq (by field_simp [show (κ : ℝ) + 2 ≠ 0 by positivity])
  · obtain ⟨hp, hlo, hhi⟩ := Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)
    have : Fact (q κ).Prime := ⟨hp⟩
    obtain ⟨hrad, herr⟩ := bertrand_asymp_lwe_err_le
      (Nat.le_log_of_pow_le Nat.one_lt_two (by omega))
      (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self Nat.one_lt_two (κ + 2))
      (by nlinarith) (by nlinarith) (by simpa only [alphaSq, sqrt_inv_add_two_sq] using hβ)
    have hdec := unboundedWordDecoder_succProb_ge (n := κ) (m := 4 * (κ + 2)) (q := q κ)
      (rad := 4 * (κ + 2) * Nat.log 2 (κ + 2)) hrad β
    dsimp only [n, m, id_eq]
    linarith only [herr, hdec]

private lemma lwe_eq_dim_succProb_le {n q : ℕ} [NeZero q] (χ : PMF (ZMod q)) {M : ℝ≥0∞}
    (hM : ∀ z, χ z ≤ M) (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
      (PMF.pi fun _ : Fin n => discreteLWESample q s' χ).bind fun X =>
        (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true) ≤ M ^ n := by
  have hpi (s' : Fin n → ZMod q) :
      (PMF.pi fun _ : Fin n => discreteLWESample q s' χ) =
        (PMF.uniformOfFintype (Matrix (Fin n) (Fin n) (ZMod q))).bind fun A =>
          (PMF.pi fun _ : Fin n => χ).bind fun e =>
            PMF.pure fun i => (A i, (A *ᵥ s' + e) i) := by
    simp only [discreteLWESample, PMF.pi_bind, PMF.pi_uniformOfFintype]
    refine congrArg _ (funext fun A => ?_)
    exact (PMF.pi_map (fun _ : Fin n => χ) fun i e => (A i, (A *ᵥ s') i + e)).trans rfl
  simp_rw [hpi, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm, PMF.bind_apply]
  refine (tsum_le_tsum fun A => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  let P (b : Fin n → ZMod q) : PMF (Fin n → ZMod q) :=
    (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (A i, b i)))).map
      fun raw j => (raw.getD j.val 0 : ZMod q)
  have hdec (s' b : Fin n → ZMod q) :
      ((ProbComp.eval (W (List.ofFn fun i => lweSampleToList (A i, b i)))).map fun raw =>
        decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true = P b s' := by
    simp only [P, PMF.map_apply]
    refine tsum_congr fun raw => ?_
    have hiff : (true = decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) ↔
        (s' = fun j => (raw.getD j.val 0 : ZMod q)) := by
      rw [eq_comm, decide_eq_true_eq, funext_iff]
      exact forall_congr' fun _ => eq_comm
    by_cases h1 : true = decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)
    · simp only [h1, hiff.mp h1, ↓reduceIte]
    · simp only [h1, mt hiff.mpr h1, ↓reduceIte]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, hdec]
  calc ∑ s' : Fin n → ZMod q, ((q : ℝ≥0∞) ^ n)⁻¹ *
        ∑ e : Fin n → ZMod q, (PMF.pi fun _ : Fin n => χ) e * P (A *ᵥ s' + e) s'
      = ((q : ℝ≥0∞) ^ n)⁻¹ * ∑ s' : Fin n → ZMod q,
          ∑ b : Fin n → ZMod q, (PMF.pi fun _ : Fin n => χ) (b - A *ᵥ s') * P b s' := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s' _ =>
          Fintype.sum_equiv (Equiv.addLeft (A *ᵥ s')) _ _ fun e => by
            change (PMF.pi fun _ : Fin n => χ) e * P (A *ᵥ s' + e) s' =
              (PMF.pi fun _ : Fin n => χ) (A *ᵥ s' + e - A *ᵥ s') * P (A *ᵥ s' + e) s'
            rw [add_sub_cancel_left]
    _ ≤ ((q : ℝ≥0∞) ^ n)⁻¹ * ∑ s' : Fin n → ZMod q, ∑ b : Fin n → ZMod q, M ^ n * P b s' := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ =>
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ zero_le) zero_le
        rw [PMF.pi_apply]
        exact (Finset.prod_le_prod fun _ _ => hM _).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    _ = ((q : ℝ≥0∞) ^ n)⁻¹ * (M ^ n * ∑ b : Fin n → ZMod q, ∑ s' : Fin n → ZMod q, P b s') := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
    _ = M ^ n := by
        have hP1 (b : Fin n → ZMod q) : ∑ s' : Fin n → ZMod q, P b s' = 1 := by
          simpa only [tsum_fintype] using (P b).tsum_coe
        simp only [hP1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow]
        rw [← mul_assoc, mul_comm (((q : ℝ≥0∞) ^ n)⁻¹), mul_assoc, mul_comm (M ^ n),
          ENNReal.inv_mul_cancel (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q)))
            (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)), one_mul]

/-- Negative witness demonstrating why `m = n` is information-theoretically vacuous on the
polynomial-modulus prime schedule (`q κ = bertrandPrime (2 * (κ + 2) ^ 2)`,
`alphaSq κ = 1 / (κ + 2) ^ 2`): for every `κ ≥ 1`, at `β = √(alphaSq κ) = 1 / (κ + 2)`, every
(even computationally unbounded) list- or word-level search-LWE solver achieves recovery
probability at most `(5 / 9) ^ κ < 1 - 1 / (2 ^ 32 * (κ * (κ + 1)) ^ 7)`. -/
private example (κ : ℕ) (hκ : 1 ≤ κ) :
    let q : ℕ := Cslib.bertrandPrime (2 * ((κ + 2) * (κ + 2)))
    let alphaSq : ℚ := 1 / ((κ + 2 : ℕ) : ℚ) ^ 2
    let β : ℝ := √(alphaSq : ℝ)
    have : Fact q.Prime :=
      ⟨(Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)).1⟩
    β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) ∧
    (∀ W : List (List ℕ × ℕ) → ProbComp (List ℤ),
      (((PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin κ =>
          discreteLWESample q s' (roundedGaussian q β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin κ, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal <
        1 - 1 / ((2 : ℝ) ^ 32 * ((κ * (κ + 1) : ℕ) : ℝ) ^ 7)) ∧
    (∀ W : List Bool → ProbComp (List Bool),
      (Game.succProbability (PrimeLWE.searchGame κ κ q (roundedGaussian q β) W) : ℝ) <
        1 - 1 / ((2 : ℝ) ^ 32 * ((κ * (κ + 1) : ℕ) : ℝ) ^ 7)) := by
  intro q alphaSq β
  obtain ⟨hp, hlo, -⟩ := Cslib.bertrandPrime_spec (B := 2 * ((κ + 2) * (κ + 2))) (by positivity)
  have : Fact q.Prime := ⟨hp⟩
  have hβ_eq : β = 1 / ((κ : ℝ) + 2) := sqrt_inv_add_two_sq κ
  have hβ_pos : 0 < β := hβ_eq ▸ by positivity
  have hmem : β ∈ Set.Icc (√(alphaSq : ℝ) / √2) √(alphaSq : ℝ) :=
    ⟨div_le_self hβ_pos.le (Real.one_le_sqrt.mpr (by norm_num)), le_rfl⟩
  have hmax : ∀ z : ZMod q, roundedGaussian q β z ≤ ENNReal.ofReal (5 / 9) := fun z => by
    refine (roundedGaussian_apply_le hβ_pos z).trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_loR : 2 * ((κ : ℝ) + 2) ^ 2 < (q : ℝ) := by
      have hR : ((2 * ((κ + 2) * (κ + 2)) : ℕ) : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlo
      push_cast at hR
      linarith
    have hk3 : (3 : ℝ) ≤ (κ : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ κ + 2)
    have h1q : 1 / (q : ℝ) ≤ 1 / 18 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hbq : 6 ≤ β * (q : ℝ) := by
      rw [hβ_eq, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h3bq : 3 / (β * (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  have hlist (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
      (((PMF.uniformOfFintype (Fin κ → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin κ =>
          discreteLWESample q s' (roundedGaussian q β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin κ, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal <
        1 - 1 / ((2 : ℝ) ^ 32 * ((κ * (κ + 1) : ℕ) : ℝ) ^ 7) := by
    have hle := lwe_eq_dim_succProb_le (n := κ) (roundedGaussian q β) hmax W
    rw [← ENNReal.ofReal_pow (by norm_num)] at hle
    have htr := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    have hpow : (5 / 9 : ℝ) ^ κ ≤ 5 / 9 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hκ).trans_eq (pow_one _)
    have hden : (1 : ℝ) ≤ ((κ * (κ + 1) : ℕ) : ℝ) ^ 7 :=
      one_le_pow₀ (Nat.one_le_cast.mpr (Nat.mul_pos hκ (Nat.succ_pos _)))
    have hinv : 1 / ((2 : ℝ) ^ 32 * ((κ * (κ + 1) : ℕ) : ℝ) ^ 7) ≤ 1 / (2 : ℝ) ^ 32 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith [show (5 / 9 : ℝ) < 1 - 1 / (2 : ℝ) ^ 32 by norm_num]
  exact ⟨hmem, hlist, fun W =>
    lt_of_le_of_lt (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian q β) W)
      (hlist (wordSolverToListSolver q W))⟩

end Witnesses
