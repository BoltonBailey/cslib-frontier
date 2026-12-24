/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.QuantumDGSPool
public import CslibFrontier.Crypto.Computational.Lattice.SIVPFromDGS

import CslibFrontier.Computability.Circuit.Quantum.ProductGaussianStatePrep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Finite-Parameter Iterative Quantum `DGS` from Rounded Search-LWE

This module is a finite-parameter intermediate step toward the `ROADMAP.md` worst-case to
average-case LWE landmark (tracked in `#1213`, after [Regev2009], using the smoothing parameter of
[MicciancioRegev2007] and the Klein–GPV initial sampler of [GentryPeikertVaikuntanathan2008]). It is
not registered in `CslibFrontierResults/`, claims no exact theorem-level correspondence with
[Regev2009], and leaves `#1213` open.

Building on the input encoding, pool-reuse kernel, additive `CloseTo` induction, and initial
`sampleDComp` pool publicly imported from
`CslibFrontier.Crypto.Computational.Lattice.QuantumDGSPool`, it composes:

* the two-stage rational width schedule and parameter selector (`Cslib.Crypto.RegevScheduleInput`,
  `Cslib.Crypto.regevStepParams`),
* the pool-fed scaled-dual `BDD` solver and deterministic saved-coin extractor
  (`Cslib.Crypto.scaledDualBDDFromPool`, `Cslib.Crypto.exists_seeded_scaledDualBDDFromPool`),
* the uniform `2n`-coordinate discrete Gaussian state-preparation family
  (`Cslib.Quantum.exists_productGaussianPrepFamily`), and
* the partial-failure native `GateCode` compiled quantum step
  (`Cslib.Crypto.exists_regevQuantumStepCompiledPrimal_of_prep`)

into a uniform hybrid quantum-classical polynomial-time (`Cslib.Quantum.IsHybridQPTOn`) discrete
Gaussian sampler for `intLattice B`.

## Construction and error accounting

1. **Uniform coin budget over unbounded ideal pools.** At round `k`, the saved-coin tape length
   `coinLen (a, k, pool)` is computed in unary as a polynomial in the encoded length of
   `(a, k, pool)` plus a uniform upper bound `n * (4 * t + 2 * (encNat M).length + 13)` on
   `(encList encRat (qftGridTargetList M (2 ^ t) y)).length`. Hence every `pool` in the
   infinite-support ideal pool receives enough coins simultaneously for all superposition grid
   targets `y : Fin n → ZMod (2 ^ t)`, without truncating the ideal pool. Passing
   `(det B)² * maxDualDistSq` to `scaledDualBDDFromPool` keeps the lifting-round count `K` and pool
   size `N = poolSize` constant across all rounds `k ≤ S` (`S = schedule.stepCount`).
2. **Loop-state-size bound and `IsHybridQPTOn` certificates.** On every `IntTable`,
   `qftDualDecodeCoordsBits` depends only on the first `n * t` measured bits, so the encoded length
   of every decoded sample at round `k ≤ S` is bounded by a polynomial in the outer input alone,
   independent of the previous pool's size or the compiled circuit width. This discharges the
   support-only invariant of `IsHybridQPTOn.finFoldlM_spec` unconditionally (including on singular,
   non-square, or zero-parameter inputs).
3. **Pool, basis-coordinate, and ambient `DGS` samplers.** Given any context-parametric strict-PPT
   rounded search-LWE solver `W` and polynomial-time schedule `cfg : α → QuantumDGSInput` (in
   particular `α = DGSInput` for direct composition with `sivpGridPMFOfDGS` and
   `isHybridQPTOn_sivpGridPMFOfDGS`):
   * `quantumDGSPoolFromLWE` runs all `S + 1` pool-reuse rounds, outputting a pool of `N`
     `intLatticeBasis B hB` coordinate lists with error
     `N * (1 / 2) ^ precBits + (S + 1) * N * stepError`.
   * `quantumDGSCoordsFromLWE` runs `S` pool-reuse rounds to reach `preFinalWidthSq` and then one
     final `regevDGSStepSample` call to reach `targetWidthSq`, outputting a single
     `intLatticeBasis B hB` coordinate list with error
     `N * (1 / 2) ^ precBits + (S * N + 1) * stepError` (requiring no `1 ≤ m` assumption, and
     strictly tighter than `(S + 1) * N` when `N ≥ 2` and `0 < stepError`).
   * `quantumDGSFromLWE` maps the basis coordinates `c` of `quantumDGSCoordsFromLWE` to ambient
     integer coordinates `intLatticeCoords` (`B *ᵥ c` via `intTableMulVec`) with the same error
     bound, matching `SIVPFromDGS`.

## Scope and limitations

* **Noncomputable `PMF` laws with machine certificates.** `quantumDGSPoolFromLWE`,
  `quantumDGSCoordsFromLWE`, and `quantumDGSFromLWE` are `noncomputable` (both because `PMF` and
  `measureOut` are noncomputable and because they extract the seeded `BDD` evaluator,
  product-Gaussian preparation family, and compiled `GateCode` family from their existential
  theorems via `Classical.choice`). They are not executable Lean programs; their `IsHybridQPTOn`
  certificates witness single uniform strict oracle-PPT multi-tape Turing machines querying
  `Cslib.Quantum.circuitSampleOracle` with fresh-register, well-formed `GateCode` circuits.
* **Parameter and solver regime.** Correctness assumes `2 ≤ q`, `0 < targetWidthSq`,
  `2 * √n ≤ √alphaSq * q`, `0 < ε`, `alphaSq < log (2 / ε) / π` (satisfied in particular whenever
  `alphaSq ≤ 1 / 4` and `ε ≤ 1 / 2`, or `alphaSq < 1` and `ε ≤ 1 / 32`),
  `2 * √n / √alphaSq * η_ε(intLattice B) ≤ √targetWidthSq`, and an all-secret rounded search-LWE
  solver `W a` failing with probability at most `δ_lwe` across every
  `β ∈ [√alphaSq / √2, √alphaSq]`. All three `CloseTo` bounds also hold at `n = 0` (where
  `quantumDGSCoordsFromLWE` and `quantumDGSFromLWE` equal `PMF.pure []`); for `n ≥ 1`,
  `0 < alphaSq` is derived from `2 * √n ≤ √alphaSq * q`.
* **Remaining open work (`#1213`).** Wrapping uniform-secret / `PrimeLWE.searchGame` solvers (via
  `rerandomizeLWESolver` and `wordSolverToListSolver`), handling fixed-noise or decision-LWE or
  inverse-polynomial-advantage amplification, composing with `sivpGridPMFOfDGS` and `GapSVPFromBDD`
  into asymptotic `SIVP` / `GapSVP` reductions, and registering a cited endpoint in
  `CslibFrontierResults/` remain outside this module. Note also the `8 * exp (-4 * n)` `z`-ball tail
  term inherited from `regevStepParams_totalError_le` and the `poly(invStepEps)` gate-synthesis
  dependence (so `invStepEps` is unary).

## Main definitions

* `Cslib.Crypto.quantumDGSPoolFromLWE`, `Cslib.Crypto.quantumDGSCoordsFromLWE`,
  `Cslib.Crypto.quantumDGSFromLWE`: iterative quantum `DGS` pool, single-sample basis-coordinate,
  and single-sample ambient-coordinate (`intLatticeCoords`) `PMF` laws from a strict-PPT rounded
  search-LWE solver.

## Main results

* `Cslib.Crypto.isHybridQPTOn_quantumDGSPoolFromLWE`,
  `Cslib.Crypto.isHybridQPTOn_quantumDGSCoordsFromLWE`,
  `Cslib.Crypto.isHybridQPTOn_quantumDGSFromLWE`: unconditional `IsHybridQPTOn` certificates.
* `Cslib.Crypto.quantumDGSFromLWE_of_numRows_eq_zero`: exact `PMF.pure []` boundary contract when
  `basisB.numRows = 0`.
* `Cslib.Crypto.closeTo_quantumDGSPoolFromLWE`, `Cslib.Crypto.closeTo_quantumDGSCoordsFromLWE`,
  `Cslib.Crypto.closeTo_quantumDGSFromLWE`: finite-parameter `CloseTo` bounds to
  `ZLattice.discreteGaussian (intLattice B) √targetWidthSq _ 0` (as an `N`-sample pool in basis
  coordinates, a single sample in basis coordinates, and a single sample in `intLatticeCoords`).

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
open Module ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal IntTable Matrix.Norms.L2Operator Real RealInnerProductSpace
  _root_.Matrix
open scoped QuantumDGSInput RegevScheduleInput RegevStepInput RegevStepParams

/-! ### 1. Coordinate conversion, grid-target encoding bound, and per-round parameters -/

/-- In positive dimension `n`, the Regev modulus-noise inequality `2 * √n ≤ √alphaSq * q` forces
`0 < alphaSq`. -/
theorem alphaSq_pos_of_alpha_mul_q_ge {n q : ℕ} {alphaSq : ℚ} (hn : 0 < n)
    (hαq : 2 * √(n : ℝ) ≤ √(alphaSq : ℝ) * (q : ℝ)) : 0 < alphaSq := by
  have hprod : 0 < √(alphaSq : ℝ) * (q : ℝ) := lt_of_lt_of_le (by positivity) hαq
  exact Rat.cast_pos.mp (Real.sqrt_pos.mp (pos_of_mul_pos_left hprod (Nat.cast_nonneg q)))

private theorem stepError_nonneg (inp : QuantumDGSInput) (ε δ_lwe : ℝ) :
    0 ≤ inp.stepError ε δ_lwe := by
  unfold QuantumDGSInput.stepError
  positivity

private theorem intTableMulVec_repr_eq_intLatticeCoords {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (v : intLattice B) :
    intTableMulVec (RowTable.ofMatrix B)
        (List.ofFn fun j => (intLatticeBasis B hB).repr v j) =
      intLatticeCoords v := by
  refine List.ext_getElem (by simp [intLatticeCoords]) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  rw [← List.getD_eq_getElem _ 0 hi]
  simp only [intLatticeCoords, List.getElem_ofFn]
  rw [intTableMulVec_getD (RowTable.ofMatrix B) B rfl rfl
    (fun r c => RowTable.entry_ofMatrix_of_lt B r.isLt c.isLt)
    (List.ofFn fun j => (intLatticeBasis B hB).repr v j) ⟨i, hin⟩]
  have hv : (v : EuclideanSpace ℝ (Fin n)) ⟨i, hin⟩ =
      ((B *ᵥ fun j => (intLatticeBasis B hB).repr v j) ⟨i, hin⟩ : ℝ) := by
    have hrepr := congrArg (fun x : intLattice B => (x : EuclideanSpace ℝ (Fin n)) ⟨i, hin⟩)
      ((intLatticeBasis B hB).sum_repr v)
    simpa only [Submodule.coe_sum, SetLike.val_smul, coe_intLatticeBasis_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.intCast_apply,
      zsmul_eq_mul, intCol, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Int.cast_sum,
      Int.cast_mul, mul_comm] using hrepr.symm
  rw [hv, Int.floor_intCast]
  exact congrArg (fun f => (B *ᵥ f) ⟨i, hin⟩) (funext fun j => by simp)

private def gridTargetEncBound (n t M : ℕ) : ℕ :=
  n * (4 * t + 2 * (encNat M).length + 13)

private theorem length_encList_qftGridTargetList_le {n : ℕ} (M t : ℕ)
    (y : Fin n → ZMod (2 ^ t)) :
    (encList encRat (qftGridTargetList M (2 ^ t) y)).length ≤ gridTargetEncBound n t M := by
  have : NeZero (2 ^ t) := ⟨(Nat.two_pow_pos t).ne'⟩
  refine (length_encList_le encRat (qftGridTargetList M (2 ^ t) y)
    (b := 2 * t + (encNat M).length + 6) fun q hq => ?_).trans_eq ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    rw [show ((y i).valMinAbs : ℚ) / (M : ℚ) = Rat.divInt (y i).valMinAbs M by
      rw [Rat.divInt_eq_div, Int.cast_natCast]]
    refine (length_encRat_divInt_le (y i).valMinAbs (M : ℤ)).trans ?_
    have hsz : (y i).valMinAbs.natAbs.size ≤ t + 1 :=
      (Nat.size_le_size ((ZMod.natAbs_valMinAbs_le (y i)).trans (Nat.div_le_self _ 2))).trans_eq
        Nat.size_pow
    rw [length_encIntBin, length_encIntBin, Int.natAbs_natCast, encNat_apply,
      Nat.size_eq_bits_len]
    omega
  · simp only [qftGridTargetList, List.length_ofFn, gridTargetEncBound]
    ring

private theorem qftDualDecodeCoordsBits_scaledDual_take (T : IntTable) (M t : ℕ)
    (yWord : List Bool) :
    qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable T⟩ yWord =
      qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable T⟩
        (yWord.take (T.numRows * t)) := by
  have htab := scaledDualIntTable_of_entry (T := T) rfl
    (B := Matrix.of fun i j => T.entry i.val j.val) (fun _ _ => rfl)
  rw [htab, qftDualDecodeCoordsBits_ofMatrix, qftDualDecodeCoordsBits_ofMatrix]
  congr 3
  funext i
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]

private theorem qftDualDecodeCoordsBits_scaledDual_of_numRows_zero {T : IntTable}
    (h0 : T.numRows = 0) (M t : ℕ) (yWord : List Bool) :
    qftDualDecodeCoordsBits ⟨t, (M : ℤ), scaledDualIntTable T⟩ yWord = [] := by
  have htab := scaledDualIntTable_of_entry (T := T) h0
    (B := (default : Matrix (Fin 0) (Fin 0) ℤ)) (fun i => i.elim0)
  rw [htab, qftDualDecodeCoordsBits_ofMatrix]
  simp

private def stepPrepInst (inp : RegevStepInput) : ProductGaussianPrepInstance :=
  let p := regevStepParams inp
  ⟨inp.basisB.numRows, p.bitWidth, p.prepU.sSq, p.prepZ.sSq,
    p.prepU.tail, p.prepU.prec, p.prepU.quadPoints⟩

private def roundStepInput (inp : QuantumDGSInput) (k : ℕ) : RegevStepInput :=
  inp.schedule.stepInput k inp.invStepEps

private def roundPrimalInst (inp : QuantumDGSInput) (k : ℕ) : AffineShiftInstance :=
  let p := regevStepParams (roundStepInput inp k)
  ⟨p.bitWidth, (p.gridScale : ℤ), inp.basisB⟩

private def roundDecodeInst (inp : QuantumDGSInput) (k : ℕ) : AffineShiftInstance :=
  let p := regevStepParams (roundStepInput inp k)
  ⟨p.bitWidth, (p.gridScale : ℤ), scaledDualIntTable inp.basisB⟩

private def roundScaledDistSq (inp : QuantumDGSInput) : ℚ :=
  (detIntTable inp.basisB : ℚ) ^ 2 * inp.maxDualDistSq

private abbrev RoundTuple (α : Type) : Type := α × ℕ × List (List ℤ)

private abbrev encRoundTuple {α : Type} (encCtx : α ↪ List Bool) : RoundTuple α ↪ List Bool :=
  encProd encCtx (encProd encUnary encDGSPool)

section StepPolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc
  encAffineShiftInstance encGaussianStatePrepInstance encProductGaussianPrepInstance
  RegevScheduleInput.enc RegevStepInput.enc RegevStepParams.enc QuantumDGSInput.enc

private theorem computableInPolyTime_roundStepInput :
    ComputableInPolyTime (fun p : QuantumDGSInput × ℕ => roundStepInput p.1 p.2)
      (encProd QuantumDGSInput.enc encUnary) RegevStepInput.enc := by
  polytime [roundStepInput]

private theorem computableInPolyTime_roundPrimalInst :
    ComputableInPolyTime (fun p : QuantumDGSInput × ℕ => roundPrimalInst p.1 p.2)
      (encProd QuantumDGSInput.enc encUnary) encAffineShiftInstance := by
  have _ := computableInPolyTime_roundStepInput
  polytime [roundPrimalInst]

private theorem computableInPolyTime_roundDecodeInst :
    ComputableInPolyTime (fun p : QuantumDGSInput × ℕ => roundDecodeInst p.1 p.2)
      (encProd QuantumDGSInput.enc encUnary) encAffineShiftInstance := by
  have _ := computableInPolyTime_roundStepInput
  have _ := computableInPolyTime_scaledDualIntTable
  polytime [roundDecodeInst]

private theorem computableInPolyTime_stepPrepInst :
    ComputableInPolyTime stepPrepInst RegevStepInput.enc encProductGaussianPrepInstance :=
  let hp := computableInPolyTime_regevStepParams
  let hpU := RegevStepParams.enc_prepU_polyTime hp
  encProductGaussianPrepInstance_mk_polyTime
    (IntTable.enc_numRows_polyTime (RegevStepInput.enc_basisB_polyTime id'))
    (RegevStepParams.enc_bitWidth_polyTime hp) (encGaussianStatePrepInstance_sSq_polyTime hpU)
    (encGaussianStatePrepInstance_sSq_polyTime (RegevStepParams.enc_prepZ_polyTime hp))
    (encGaussianStatePrepInstance_tail_polyTime hpU)
    (encGaussianStatePrepInstance_prec_polyTime hpU)
    (encGaussianStatePrepInstance_quadPoints_polyTime hpU)

private theorem computableInPolyTime_roundScaledDistSq :
    ComputableInPolyTime roundScaledDistSq QuantumDGSInput.enc encRat := by
  have _ : ComputableInPolyTime (fun inp : QuantumDGSInput => (detIntTable inp.basisB : ℚ))
      QuantumDGSInput.enc encRat := rat_intCast.comp
    (computableInPolyTime_detIntTable.comp (QuantumDGSInput.enc_basisB_polyTime id'))
  have _ := QuantumDGSInput.computableInPolyTime_maxDualDistSq
  polytime [roundScaledDistSq]

private theorem computableInPolyTime_coinBudget {α : Type} {encCtx : α ↪ List Bool}
    {cfg : α → QuantumDGSInput}
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc) (c d : ℕ) :
    ComputableInPolyTime
      (fun r : RoundTuple α =>
        let inp := cfg r.1
        let p := regevStepParams (roundStepInput inp r.2.1)
        c * (2 * (encRoundTuple encCtx r).length + 1 +
          gridTargetEncBound inp.basisB.numRows p.bitWidth p.gridScale + 1) ^ d)
      (encRoundTuple encCtx) encUnary := by
  let eR := encRoundTuple encCtx
  have hlenBits : ComputableInPolyTime List.length encBits encUnary := by polytime
  have hinp := hcfg.comp (fst encCtx (encProd encUnary encDGSPool))
  have hp := computableInPolyTime_regevStepParams.comp (computableInPolyTime_roundStepInput.comp
    (hinp.prod ((fst encUnary encDGSPool).comp (snd encCtx _))))
  have hn := IntTable.enc_numRows_polyTime (QuantumDGSInput.enc_basisB_polyTime hinp)
  have hgrid := unary_mul' hn (unary_add' (unary_add'
    (unary_mul' (const 4) (RegevStepParams.enc_bitWidth_polyTime hp))
    (unary_mul' (const 2)
      (hlenBits.comp (RegevStepParams.enc_gridScale_polyTime hp).encoding_comp))) (const 13))
  exact unary_mul' (const c) ((unary_pow d).comp (unary_add' (unary_add' (unary_add'
    (unary_mul' (const 2) (hlenBits.comp (id' (encIn := eR)).encoding_comp)) (const 1))
    hgrid) (const 1)))

end StepPolyTime

/-! ### 2. Compiled single-step assembly and loop invariants -/

/-- Bundled witness for the compiled single-round `GateCode` step extracted from `(hcfg, hW)`. -/
private structure CompiledRegevStep {α : Type} (encCtx : α ↪ List Bool)
    (cfg : α → QuantumDGSInput) (W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)) where
  coinLen : RoundTuple α → ℕ
  width : RoundTuple α × List Bool → ℕ
  gates : RoundTuple α × List Bool → List GateCode
  solve : (RoundTuple α × List Bool) × List ℚ → List ℤ
  hcoinLen : ComputableInPolyTime coinLen (encRoundTuple encCtx) encUnary
  hwidth : ComputableInPolyTime width (encProd (encRoundTuple encCtx) encBits) encUnary
  hgates : ComputableInPolyTime gates (encProd (encRoundTuple encCtx) encBits) (encList encGateCode)
  hwellFormed : ∀ s, ∀ g ∈ gates s, g.WellFormed (width s)
  hlaw : ∀ (r : RoundTuple α) {n : ℕ}, (cfg r.1).basisB.numRows = n →
    let p := regevStepParams (roundStepInput (cfg r.1) r.2.1)
    ∀ y : Fin n → ZMod (2 ^ p.bitWidth),
      (BitString.uniformList (coinLen r)).map
          (fun coins => solve ((r, coins), qftGridTargetList p.gridScale (2 ^ p.bitWidth) y)) =
        ProbComp.eval (scaledDualBDDFromPool (cfg r.1).modulus (cfg r.1).sampleCount
          (cfg r.1).alphaSq (cfg r.1).noiseBits (W r.1) r.2.2
          ⟨(cfg r.1).secParam, (cfg r.1).basisB,
            qftGridTargetList p.gridScale (2 ^ p.bitWidth) y, roundScaledDistSq (cfg r.1)⟩)
  hclose : ∀ (a : α) (k : ℕ) (pool : List (List ℤ)) (coins : List Bool)
    {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ},
    (cfg a).basisB = RowTable.ofMatrix B → ∀ (hB : B.det ≠ 0),
    let sInp := roundStepInput (cfg a) k
    let p := regevStepParams sInp
    let B₀ := scaledDualBasis B
    ∀ (hnext : 0 < sInp.nextWidthSq) {d₀ : ℝ},
      0 ≤ d₀ → d₀ ≤ |(B.det : ℝ)| * √(sInp.dualDistSq : ℝ) →
      2 * d₀ < minimum (intLattice B₀) →
      √2 * √(n : ℝ) ≤ d₀ / (|(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))) →
      CloseTo
        (measureOut
          ((Circuit.ofCodes (width ((a, k, pool), coins)) (gates ((a, k, pool), coins))).run
            (inputState (width ((a, k, pool), coins)) []))
          (Circuit.norm_run _ _)
          (fun y => qftDualDecodeCoordsBits (roundDecodeInst (cfg a) k) (List.ofFn y)))
        ((discreteGaussian (intLattice B) √(sInp.nextWidthSq : ℝ)
            (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hnext)) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (ENNReal.ofReal (1 / ((max 1 (cfg a).invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)) +
          √2 * √(bddBallBadMass B₀ p.gridScale (2 ^ p.bitWidth) (p.windowWidth : ℝ)
            (|(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))) (p.uRadius : ℝ) d₀
            (fun tgt => solve (((a, k, pool), coins), tgt)))))

private theorem step_prep_error_of_family
    {wP : ProductGaussianPrepInstance → ℕ}
    {gP : ProductGaussianPrepInstance → List DyadicGateCode}
    (hacc : ∀ inst (T rZ : ℝ),
      (inst.sSqU : ℝ) = T ^ 2 / 2 → (inst.sSqZ : ℝ) = rZ ^ 2 / 2 →
      1 ≤ inst.sSqU → 1 ≤ inst.sSqZ → 1 ≤ inst.tail → 1 ≤ inst.quadPoints →
      ‖(Circuit.ofDyadicCodes (wP inst) (gP inst)).run (inputState (wP inst) []) -
          productGaussianInputState inst.dim inst.depth (wP inst) T rZ‖ ≤
        (inst.dim : ℝ) * gaussianStatePrepError inst.instU +
          (inst.dim : ℝ) * gaussianStatePrepError inst.instZ)
    {n : ℕ} {sInp : RegevStepInput} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : sInp.basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0) (hnext : 0 < sInp.nextWidthSq) :
    let p := regevStepParams sInp
    let s₀ := |(B.det : ℝ)| / (√2 * √(sInp.nextWidthSq : ℝ))
    let inst := stepPrepInst sInp
    ‖(Circuit.ofDyadicCodes (wP inst) (gP inst)).run (inputState (wP inst) []) -
        productGaussianInputState n p.bitWidth (wP inst) (p.windowWidth : ℝ)
          ((p.gridScale : ℝ) * s₀)‖ ≤
      (n : ℝ) * gaussianStatePrepError p.prepU + (n : ℝ) * gaussianStatePrepError p.prepZ := by
  intro p s₀ inst
  obtain ⟨hsU_eq, hsU1, hdU, htail1, hquad1⟩ := regevStepParams_prepU_spec sInp
  obtain ⟨hsZ_eq, -, hsZ1⟩ := regevStepParams_prepZ_sSq_ofMatrix hbasis hB hnext
  obtain ⟨-, hdZ, htZ, hpZ, hqZ⟩ := regevStepParams_prepZ_spec sInp
  have hsU_R : (inst.sSqU : ℝ) = (p.windowWidth : ℝ) ^ 2 / 2 := by
    simpa [show inst.sSqU = p.prepU.sSq from rfl, p] using
      (congrArg (Rat.cast (K := ℝ)) hsU_eq).trans (by simp)
  cases hU : (regevStepParams sInp).prepU
  cases hZ : (regevStepParams sInp).prepZ
  simp only [hU, hZ] at hdU hdZ htZ hpZ hqZ
  simpa only [inst, p, stepPrepInst, ProductGaussianPrepInstance.instU,
    ProductGaussianPrepInstance.instZ, hbasis, RowTable.numRows_ofMatrix, hU, hZ, hdU, hdZ, htZ,
    hpZ, hqZ] using hacc inst (p.windowWidth : ℝ) ((p.gridScale : ℝ) * s₀) hsU_R hsZ_eq hsU1
    hsZ1 htail1 hquad1

private abbrev IntervalLWESolverOk (n : ℕ) (inp : QuantumDGSInput) (hq : 2 ≤ inp.modulus)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (δ_lwe : ℝ) : Prop :=
  letI : NeZero inp.modulus := ⟨by omega⟩
  ∀ (s : Fin n → ZMod inp.modulus) (β : ℝ),
    β ∈ Set.Icc (√(inp.alphaSq : ℝ) / √2) √(inp.alphaSq : ℝ) →
    1 - δ_lwe ≤ (((PMF.pi fun _ : Fin inp.sampleCount =>
      discreteLWESample inp.modulus s (roundedGaussian inp.modulus β)).bind fun X =>
      ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
      {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod inp.modulus) = s j}).toReal

section CompiledStep

variable {α : Type} {encCtx : α ↪ List Bool} {cfg : α → QuantumDGSInput}
  {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}

private theorem nonempty_compiledRegevStep
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    Nonempty (CompiledRegevStep encCtx cfg W) := by
  let eR := encRoundTuple encCtx
  have hinp := hcfg.comp (fst encCtx (encProd encUnary encDGSPool))
  obtain ⟨c, d, solve, hsolve, -, hlaw⟩ := exists_seeded_scaledDualBDDFromPool
    (W := fun r : RoundTuple α => W r.1)
    (QuantumDGSInput.enc_modulus_polyTime hinp) (QuantumDGSInput.enc_sampleCount_polyTime hinp)
    (QuantumDGSInput.enc_alphaSq_polyTime hinp) (QuantumDGSInput.enc_noiseBits_polyTime hinp)
    (QuantumDGSInput.enc_secParam_polyTime hinp) (QuantumDGSInput.enc_basisB_polyTime hinp)
    (computableInPolyTime_roundScaledDistSq.comp hinp)
    ((snd encUnary encDGSPool).comp (snd _ _))
    (hW.preprocess (((fst _ _).comp (fst _ _)).prod (snd _ _)))
  have hpairS := (hinp.prod ((fst encUnary encDGSPool).comp (snd _ _))).comp (fst eR encBits)
  have hsInpS := computableInPolyTime_roundStepInput.comp hpairS
  have hpInstS := computableInPolyTime_stepPrepInst.comp hsInpS
  obtain ⟨wP, gP, _, _, hwP, hgP, hwP_le, _, _, hgP_wf, hgP_acc⟩ := exists_productGaussianPrepFamily
  obtain ⟨w, G, hw, hG, -, hG_wf, hsem⟩ := exists_regevQuantumStepCompiledPrimal_of_prep
    (enc := encProd eR encBits) (computableInPolyTime_roundPrimalInst.comp hpairS) hsolve
    (hwP.comp hpInstS) (hgP.comp hpInstS) (fun _ => hgP_wf _)
    (RegevStepParams.enc_invEps_polyTime (computableInPolyTime_regevStepParams.comp hsInpS))
  refine ⟨⟨_, w, G, solve, computableInPolyTime_coinBudget hcfg c d, hw, hG, hG_wf, ?_, ?_⟩⟩
  · intro r n hrows p y
    refine hlaw r _ _ (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
    simpa only [length_encProd, hrows] using Nat.add_le_add_right
      (Nat.add_le_add_left (length_encList_qftGridTargetList_le p.gridScale p.bitWidth y) _) 1
  · intro a k pool coins n B hbasis hB sInp p B₀ hnext d₀ hd0 hd_le hmin hds
    have hδ := regevStepParams_delta_bounds sInp
    rw [show roundDecodeInst (cfg a) k = ⟨p.bitWidth, (p.gridScale : ℤ),
      scaledDualIntTable (RowTable.ofMatrix B)⟩ by simp [roundDecodeInst, sInp, p, hbasis]]
    exact (hsem ((a, k, pool), coins) (by simp [roundPrimalInst, sInp, hbasis])
      hB (by
        change (n + n) * p.bitWidth ≤ wP (stepPrepInst sInp)
        simpa only [stepPrepInst, show sInp.basisB = RowTable.ofMatrix B from hbasis,
          RowTable.numRows_ofMatrix, p] using hwP_le (stepPrepInst sInp))
      (Nat.cast_pos.mpr (regevStepParams_windowWidth_bounds sInp).1)
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hnext)) (Nat.cast_nonneg _) hd0 hmin
      (regevStepParams_noWrap hbasis hd_le) (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr hδ.1.le)
      (lt_of_le_of_lt (by simpa using (Rat.cast_le (K := ℝ)).mpr hδ.2) (by norm_num))
      (regevStepParams_gridScale_spec hbasis hB).2
      (step_prep_error_of_family hgP_acc hbasis hB hnext)
      (ε_comp := 1 / (p.invEps : ℝ))
      (mul_one_div_cancel (Nat.cast_pos.mpr (regevStepParams_invEps sInp ▸ by positivity)).ne').ge
      (w ((a, k, pool), coins)) le_rfl).mono (ENNReal.ofReal_le_ofReal
      (add_le_add (regevStepParams_totalError_le hbasis hB hnext hds) le_rfl))

private noncomputable def chooseCompiledStep
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    CompiledRegevStep encCtx cfg W :=
  Classical.choice (nonempty_compiledRegevStep hcfg hW)

private noncomputable def CompiledRegevStep.sample
    (cs : CompiledRegevStep encCtx cfg W) (a : α) (k : ℕ) (pool : List (List ℤ)) : PMF (List ℤ) :=
  regevDGSStepSample (cs.coinLen (a, k, pool))
    (fun coins => cs.width ((a, k, pool), coins))
    (fun coins => cs.gates ((a, k, pool), coins))
    (roundDecodeInst (cfg a) k)

private noncomputable def CompiledRegevStep.nextPool
    (cs : CompiledRegevStep encCtx cfg W) (a : α) (k : ℕ) (pool : List (List ℤ)) :
    PMF (List (List ℤ)) :=
  regevDGSNextPool (cfg a).poolSize
    (fun p => cs.coinLen (a, k, p))
    (fun p coins => cs.width ((a, k, p), coins))
    (fun p coins => cs.gates ((a, k, p), coins))
    (roundDecodeInst (cfg a) k) pool

private noncomputable def CompiledRegevStep.poolLoop
    (cs : CompiledRegevStep encCtx cfg W) (rounds : ℕ) (a : α) : PMF (List (List ℤ)) :=
  (regevDGSInitPool (cfg a)).bind fun p₀ =>
    Fin.foldlM rounds (fun p i => cs.nextPool a i.val p) p₀

private theorem CompiledRegevStep.isHybridQPTOn_sample
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (cs : CompiledRegevStep encCtx cfg W) :
    IsHybridQPTOn (encRoundTuple encCtx) (encList encIntBin)
      (fun r => cs.sample r.1 r.2.1 r.2.2) := by
  let eR := encRoundTuple encCtx
  let eS := encProd eR encBits
  let dec (s : RoundTuple α × List Bool) (y : List Bool) : List ℤ :=
    let r := s.1
    qftDualDecodeCoordsBits (roundDecodeInst (cfg r.1) r.2.1) y
  have hcoins : IsHybridQPTOn eR encBits (fun r => BitString.uniformList (cs.coinLen r)) :=
    cs.hcoinLen.sampleList.isHybridQPTOn.congr fun r => BitString.eval_sampleList (cs.coinLen r)
  have hdecInst : ComputableInPolyTime
      (fun r : RoundTuple α => roundDecodeInst (cfg r.1) r.2.1) eR encAffineShiftInstance :=
    computableInPolyTime_roundDecodeInst.comp
      ((hcfg.comp (fst _ _)).prod ((fst encUnary encDGSPool).comp (snd _ _)))
  have hdec : ComputableInPolyTime (fun p : (RoundTuple α × List Bool) × List Bool => dec p.1 p.2)
      (encProd eS encBits) (encList encIntBin) :=
    computableInPolyTime_qftDualDecodeCoordsBits.comp
      ((hdecInst.comp ((fst eR encBits).comp (fst eS encBits))).prod (snd eS encBits))
  have hmeas := IsHybridQPTOn.measureCircuitOut (init := fun _ => []) (decode := dec)
    cs.hwidth cs.hgates (const []) (fun _ => Nat.zero_le _) cs.hwellFormed hdec
  exact hcoins.bind_with hmeas

private theorem CompiledRegevStep.isHybridQPTOn_poolLoop
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (cs : CompiledRegevStep encCtx cfg W)
    {rounds : α → ℕ} (hrounds : ComputableInPolyTime rounds encCtx encUnary) :
    IsHybridQPTOn encCtx encDGSPool (fun a => cs.poolLoop (rounds a) a) := by
  have hinit := isHybridQPTOn_regevDGSInitPool.preprocess hcfg
  have hN := QuantumDGSInput.computableInPolyTime_poolSize.comp hcfg
  have hstep : IsHybridQPTOn (encRoundTuple encCtx) encDGSPool
      (fun r => cs.nextPool r.1 r.2.1 r.2.2) :=
    (cs.isHybridQPTOn_sample hcfg).iid_ofFn (hN.comp (fst _ _))
  have hpair := (hcfg.comp (fst encCtx encUnary)).prod (snd encCtx encUnary)
  have hdecInst := computableInPolyTime_roundDecodeInst.comp hpair
  have hnt := unary_mul'
    (IntTable.enc_numRows_polyTime ((QuantumDGSInput.enc_basisB_polyTime hcfg).comp (fst _ _)))
    (RegevStepParams.enc_bitWidth_polyTime
      (computableInPolyTime_regevStepParams.comp (computableInPolyTime_roundStepInput.comp hpair)))
  obtain ⟨c₀, d₀, hlen₀⟩ := hinit.length_le
  obtain ⟨cD, dD, hlenD⟩ :=
    computableInPolyTime_qftDualDecodeCoordsBits.polyBounded_length.exists_le
  obtain ⟨cI, dI, hlenI⟩ := hdecInst.polyBounded_length.exists_le
  obtain ⟨cT, dT, hlenT⟩ := hnt.polyBounded.exists_le
  let idxB (a : α) : ℕ := 2 * (encCtx a).length + 1 + rounds a + 1
  let elemB (a : α) : ℕ := cD * (2 * (cI * idxB a ^ dI) + 1 + cT * idxB a ^ dT + 1) ^ dD
  let size (a : α) : ℕ :=
    max (c₀ * ((encCtx a).length + 1) ^ d₀) ((cfg a).poolSize * (2 * elemB a + 1))
  have hsize : PolyBounded (fun a => (encCtx a).length) size := by
    have hrP := hrounds.polyBounded
    have hNP : PolyBounded (fun a => (encCtx a).length) (fun a => (cfg a).poolSize) :=
      hN.polyBounded
    dsimp only [size, elemB, idxB]
    growth_poly
  refine (IsHybridQPTOn.finFoldlM_spec hrounds hinit hstep
    (fun a _ pool => (encDGSPool pool).length ≤ size a)
    (fun a pool hp => (hlen₀ a pool hp).trans (le_max_left _ _))
    (fun a i pool hi _ next hnext => ?_) hsize (fun _ _ _ _ h => h)).1
  obtain ⟨f, hf, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hnext
  have hfi := (Cslib.Probability.PMF.mem_support_iid_iff _ _).mp hf
  refine (length_encList_le (encList encIntBin) (List.ofFn f) (b := elemB a) fun v hv => ?_).trans
    (by simpa only [List.length_ofFn] using le_max_right _ _)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
  obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp (hfi j)
  obtain ⟨y, -, hy_eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  rw [← hy_eq]
  let p := regevStepParams (roundStepInput (cfg a) i)
  let nt := (cfg a).basisB.numRows * p.bitWidth
  change (encList encIntBin (qftDualDecodeCoordsBits
    ⟨p.bitWidth, (p.gridScale : ℤ), scaledDualIntTable (cfg a).basisB⟩ (List.ofFn y))).length ≤ _
  rw [qftDualDecodeCoordsBits_scaledDual_take (cfg a).basisB p.gridScale p.bitWidth (List.ofFn y)]
  refine (hlenD (roundDecodeInst (cfg a) i, (List.ofFn y).take nt)).trans ?_
  have hidx : (encProd encCtx encUnary (a, i)).length + 1 ≤ idxB a := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    dsimp only [idxB]
    omega
  have hI : (encAffineShiftInstance (roundDecodeInst (cfg a) i)).length ≤ cI * idxB a ^ dI :=
    (hlenI (a, i)).trans (Nat.mul_le_mul_left cI (Nat.pow_le_pow_left hidx dI))
  have hT : ((List.ofFn y).take nt).length ≤ cT * idxB a ^ dT :=
    (List.length_take_le _ _).trans
      ((hlenT (a, i)).trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hidx dT)))
  rw [length_encProd, encBits_apply]
  dsimp only
  exact Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (by omega) dD)

private theorem CompiledRegevStep.bdd_failProb_le
    (cs : CompiledRegevStep encCtx cfg W) (a : α) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hq : 2 ≤ (cfg a).modulus) (hα : 0 < (cfg a).alphaSq)
    (hpre : 0 < (cfg a).schedule.preFinalWidthSq)
    {k : ℕ} (hk : k ≤ (cfg a).schedule.stepCount)
    (hwk : 0 < (cfg a).schedule.widthSq k)
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hη : √2 * ((cfg a).modulus : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).schedule.widthSq k : ℝ))
    (hW_succ : IntervalLWESolverOk n (cfg a) hq (W a) δ_lwe)
    {d₀ : ℝ}
    (hd₀_eq : d₀ = |(B.det : ℝ)| * √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ) /
      (√2 * √((cfg a).schedule.widthSq k : ℝ)))
    (hnoWrap :
      let p := regevStepParams (roundStepInput (cfg a) k)
      2 * (p.gridScale : ℝ) * (‖matR (scaledDualBasis B)‖ * (p.uRadius : ℝ) + d₀) <
        ((2 ^ p.bitWidth : ℕ) : ℝ))
    (u z : Fin n → ℤ)
    (hu : ‖toVecℤ u‖ ≤ ((regevStepParams (roundStepInput (cfg a) k)).uRadius : ℝ))
    (hz : ‖toVecℤ z‖ ≤ ((regevStepParams (roundStepInput (cfg a) k)).gridScale : ℝ) * d₀) :
    let p := regevStepParams (roundStepInput (cfg a) k)
    let B₀ := scaledDualBasis B
    let μ_pool := (PMF.iid ((discreteGaussian (intLattice B) √((cfg a).schedule.widthSq k : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk)) 0).map
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) (cfg a).poolSize).map List.ofFn
    let y := affineLatticeShift B₀ p.gridScale (2 ^ p.bitWidth) u z
    ((μ_pool.bind fun pool =>
        (BitString.uniformList (cs.coinLen (a, k, pool))).map (pool, ·)).toOuterMeasure
      {q | ¬ BDD.IsSolution (intLattice B₀) d₀ (qftGridTarget p.gridScale (2 ^ p.bitWidth) y)
        (toVecℤ fun i : Fin n =>
          (cs.solve (((a, k, q.1), q.2),
            qftGridTargetList p.gridScale (2 ^ p.bitWidth) y)).getD i.val 0)}).toReal ≤
      (dualLiftRounds (cfg a).basisB (cfg a).maxDualDistSq : ℝ) *
        (δ_lwe + ((cfg a).sampleCount : ℝ) * (3 * ε + (1 / 2 : ℝ) ^ (cfg a).noiseBits)) := by
  intro p B₀ μ_pool y
  have : NeZero (cfg a).modulus := ⟨by omega⟩
  set tgt := qftGridTargetList p.gridScale (2 ^ p.bitWidth) y
  have hMpos : 0 < p.gridScale := (regevStepParams_gridScale_spec hbasis hB).1
  have hsol := (bdd_isSolution_affineLatticeShift B₀ hMpos hnoWrap hu hz).2
  have hvalid : BDD.IsValidInstance (intLattice B₀) d₀
      (WithLp.toLp 2 fun i : Fin n => (tgt.getD i.val 0 : ℝ)) := by
    rw [toLp_qftGridTargetList]
    exact ⟨_, hsol.mem, hsol.dist_le⟩
  have hdetQ : (B.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hdiv : roundScaledDistSq (cfg a) / (B.det : ℚ) ^ 2 = (cfg a).maxDualDistSq := by
    rw [roundScaledDistSq, hbasis, detIntTable_ofMatrix,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hdetQ)]
  have hd₀Sq : d₀ ^ 2 ≤ (roundScaledDistSq (cfg a) : ℝ) := by
    have hwk_ge : ((cfg a).schedule.preFinalWidthSq : ℝ) ≤ ((cfg a).schedule.widthSq k : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr ((cfg a).schedule.preFinalWidthSq_le_widthSq hpre.le hk)
    have hpreR : (0 : ℝ) < ((cfg a).schedule.preFinalWidthSq : ℝ) := Rat.cast_pos.mpr hpre
    rw [hd₀_eq, div_pow, mul_pow, mul_pow, mul_pow, sq_abs,
      Real.sq_sqrt (Rat.cast_nonneg.mpr hα.le), Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (Rat.cast_nonneg.mpr hwk.le), roundScaledDistSq, hbasis, detIntTable_ofMatrix,
      QuantumDGSInput.maxDualDistSq]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat]
    rw [mul_assoc ((B.det : ℝ) ^ 2), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) (sq_nonneg _)
  have hpool : CloseTo μ_pool
      ((PMF.iid ((discreteGaussian (intLattice B) √((cfg a).schedule.widthSq k : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (bddPoolSize (cfg a).sampleCount (RowTable.ofMatrix B)
          (roundScaledDistSq (cfg a) / (B.det : ℚ) ^ 2))).map List.ofFn)
      (ENNReal.ofReal 0) := by
    rw [hdiv, ← hbasis, ENNReal.ofReal_zero]
    exact CloseTo.refl _
  have hsucc := scaledDualBDDFromPool_isSolution_prob_ge (noiseBits := (cfg a).noiseBits)
    (secParam := (cfg a).secParam) hq B hB tgt (roundScaledDistSq (cfg a)) (cfg a).alphaSq hα
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk)) hε le_rfl hη hvalid hd₀_eq.le hd₀Sq μ_pool hpool
    (W a) hW_succ
  dsimp only at hsucc
  rw [hdiv, ← hbasis, sub_zero, toLp_qftGridTargetList] at hsucc
  let Good : Set (List ℤ) := {v | BDD.IsSolution (intLattice B₀) d₀
    (qftGridTarget p.gridScale (2 ^ p.bitWidth) y) (toVecℤ fun i : Fin n => v.getD i.val 0)}
  let joint := μ_pool.bind fun pool =>
    (BitString.uniformList (cs.coinLen (a, k, pool))).map (pool, ·)
  let run (q : List (List ℤ) × List Bool) := cs.solve (((a, k, q.1), q.2), tgt)
  have hmarg : joint.map run =
      μ_pool.bind fun pool => ProbComp.eval (scaledDualBDDFromPool (cfg a).modulus
        (cfg a).sampleCount (cfg a).alphaSq (cfg a).noiseBits (W a) pool
        ⟨(cfg a).secParam, (cfg a).basisB, tgt, roundScaledDistSq (cfg a)⟩) := by
    simp only [joint, run, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg μ_pool.bind (funext fun pool => cs.hlaw (a, k, pool) (by simp [hbasis]) y)
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (joint.map run) Good
  rw [hmarg] at hcompl
  change (joint.toOuterMeasure (run ⁻¹' Goodᶜ)).toReal ≤ _
  rw [← PMF.toOuterMeasure_map_apply, hmarg]
  linarith

private theorem CompiledRegevStep.closeTo_round_nextPool
    (cs : CompiledRegevStep encCtx cfg W) (a : α) (outSize : ℕ) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hn : 0 < n) (hq : 2 ≤ (cfg a).modulus)
    (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hW_succ : IntervalLWESolverOk n (cfg a) hq (W a) δ_lwe)
    {k : ℕ} (hk : k ≤ (cfg a).schedule.stepCount)
    (hwk : 0 < (cfg a).schedule.widthSq k) (hwk1 : 0 < (cfg a).schedule.widthSq (k + 1)) :
    let toCoords : intLattice B → List ℤ :=
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
    let μk := (PMF.iid ((discreteGaussian (intLattice B) √((cfg a).schedule.widthSq k : ℝ)
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk)) 0).map toCoords) (cfg a).poolSize).map List.ofFn
    let νk1 := (discreteGaussian (intLattice B) √((cfg a).schedule.widthSq (k + 1) : ℝ)
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwk1)) 0).map toCoords
    CloseTo
      (μk.bind (regevDGSNextPool outSize (fun p => cs.coinLen (a, k, p))
        (fun p coins => cs.width ((a, k, p), coins))
        (fun p coins => cs.gates ((a, k, p), coins)) (roundDecodeInst (cfg a) k)))
      ((PMF.iid νk1 outSize).map List.ofFn)
      (ENNReal.ofReal ((outSize : ℝ) * (cfg a).stepError ε δ_lwe)) := by
  intro toCoords μk νk1
  have hα : 0 < (cfg a).alphaSq := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have hrows : (cfg a).schedule.basisB.numRows = n := by
    simp [QuantumDGSInput.schedule, hbasis]
  have hq0 : 0 < (cfg a).schedule.modulus := Nat.lt_of_lt_of_le (by decide) hq
  have hpre : 0 < (cfg a).schedule.preFinalWidthSq :=
    (cfg a).schedule.preFinalWidthSq_pos (hrows.symm ▸ hn) hq0 hα htarget_pos
  have hη := (cfg a).schedule.smoothing_le_sqrt_widthSq B hrows hn hα ε htarget hk
  obtain ⟨hd_eq, hds, -⟩ :=
    (cfg a).schedule.step_radius_div_width_ge hbasis hB hn htarget_pos hαq k (cfg a).invStepEps
  have hmin := two_mul_scaledDualRadius_lt_minimum hn hB (cfg a).modulus hε
    (Real.sqrt_lt_sqrt (Rat.cast_nonneg.mpr hα.le) hα_lt) hη
  have hnw := regevStepParams_noWrap (inp := roundStepInput (cfg a) k) hbasis hd_eq.le
  have hres := closeTo_bind_regevDGSNextPool_of_bdd_prob μk νk1 outSize
    (fun p => cs.coinLen (a, k, p))
    (fun p coins => cs.width ((a, k, p), coins))
    (fun p coins => cs.gates ((a, k, p), coins)) (roundDecodeInst (cfg a) k)
    (ε_base := 1 / ((max 1 (cfg a).invStepEps : ℕ) : ℝ) + 8 * Real.exp (-4 * (n : ℝ)))
    (solve := fun pool coins tgt => cs.solve (((a, k, pool), coins), tgt))
    (by positivity)
    (fun pool _ coins _ =>
      cs.hclose a k pool coins hbasis hB hwk1 (by positivity) hd_eq.le hmin hds)
    (cs.bdd_failProb_le a hbasis hB hq hα hpre hk hwk hε hη hW_succ rfl hnw)
  simpa only [QuantumDGSInput.stepError, hbasis, RowTable.numRows_ofMatrix] using hres

private theorem CompiledRegevStep.closeTo_poolLoop
    (cs : CompiledRegevStep encCtx cfg W) (a : α) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hbasis : (cfg a).basisB = RowTable.ofMatrix B)
    (hB : B.det ≠ 0) (hn : 0 < n) (hq : 2 ≤ (cfg a).modulus)
    (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hW_succ : IntervalLWESolverOk n (cfg a) hq (W a) δ_lwe)
    {rounds : ℕ} (hrounds : rounds ≤ (cfg a).schedule.stepCount + 1)
    (hwr : 0 < (cfg a).schedule.widthSq rounds) :
    CloseTo (cs.poolLoop rounds a)
      ((PMF.iid ((discreteGaussian (intLattice B) √((cfg a).schedule.widthSq rounds : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwr)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) (cfg a).poolSize).map
        List.ofFn)
      (ENNReal.ofReal (((cfg a).poolSize : ℝ) * (1 / 2 : ℝ) ^ (cfg a).precBits +
        (rounds : ℝ) * ((cfg a).poolSize : ℝ) * (cfg a).stepError ε δ_lwe)) := by
  have hα : 0 < (cfg a).alphaSq := alphaSq_pos_of_alpha_mul_q_ge hn hαq
  have hq0 : 0 < (cfg a).schedule.modulus := Nat.lt_of_lt_of_le (by decide) hq
  have hw (k : ℕ) : 0 < (cfg a).schedule.widthSq k :=
    (cfg a).schedule.widthSq_pos (by simp [QuantumDGSInput.schedule, hbasis, hn])
      hq0 hα htarget_pos k
  let ideal (k : ℕ) : PMF (List ℤ) :=
    (discreteGaussian (intLattice B) √((cfg a).schedule.widthSq k : ℝ)
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr (hw k))) 0).map
      fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j
  exact closeTo_iterativeQuantumDGS_pool (regevDGSInitPool (cfg a)) ideal (cfg a).poolSize rounds
    (fun k p => cs.coinLen (a, k, p))
    (fun k p coins => cs.width ((a, k, p), coins))
    (fun k p coins => cs.gates ((a, k, p), coins))
    (fun k => roundDecodeInst (cfg a) k)
    (by positivity) (stepError_nonneg (cfg a) ε δ_lwe)
    (closeTo_regevDGSInitPool hbasis hB hn hq0 hα htarget_pos)
    (fun k hk => cs.closeTo_round_nextPool a (cfg a).poolSize hbasis hB hn hq htarget_pos hαq hε
      hα_lt htarget hW_succ (by omega) (hw k) (hw (k + 1)))

private theorem CompiledRegevStep.sample_of_numRows_zero
    (cs : CompiledRegevStep encCtx cfg W) {a : α} (h0 : (cfg a).basisB.numRows = 0)
    (k : ℕ) (pool : List (List ℤ)) :
    cs.sample a k pool = PMF.pure [] := by
  simp only [CompiledRegevStep.sample, regevDGSStepSample, roundDecodeInst,
    qftDualDecodeCoordsBits_scaledDual_of_numRows_zero h0, measureOut]
  exact (congrArg _ (funext fun _ => PMF.map_const _ [])).trans (PMF.bind_const _ _)

end CompiledStep

/-! ### 3. Iterative quantum `DGS` samplers, `IsHybridQPTOn`, and `CloseTo` theorems -/

section MainSamplers

variable {α : Type} {encCtx : α ↪ List Bool}
  {cfg : α → QuantumDGSInput}
  {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}

/-- Finite-parameter iterative quantum `DGS` **pool** sampler from a strict-PPT rounded search-LWE
solver `W` (intermediate step toward `#1213`, after [Regev2009]). Starts from `regevDGSInitPool` at
`widthSq 0` and runs `S + 1` rounds (`S = (cfg a).schedule.stepCount`) of `regevDGSNextPool` down to
`targetWidthSq`, returning `(cfg a).poolSize` `intLatticeBasis` coordinate lists.

Noncomputable `PMF` law (selects the uniform seeded `BDD` evaluator, product-Gaussian preparation
family, and compiled `GateCode` family via `Classical.choice`); see
`isHybridQPTOn_quantumDGSPoolFromLWE` for its uniform hybrid-QPT machine certificate. -/
noncomputable def quantumDGSPoolFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) : PMF (List (List ℤ)) :=
  (chooseCompiledStep hcfg hW).poolLoop ((cfg a).schedule.stepCount + 1) a

/-- Finite-parameter iterative quantum `DGS` **basis-coordinate** sampler from a strict-PPT rounded
search-LWE solver `W` (intermediate step toward `#1213`, after [Regev2009]). Runs `S` pool-reuse
rounds (`S = (cfg a).schedule.stepCount`) from `regevDGSInitPool` to `preFinalWidthSq`, then
executes one final `regevDGSStepSample` call to `targetWidthSq`, returning a single
`intLatticeBasis` coordinate list (also well defined at `sampleCount = 0`).

Noncomputable `PMF` law (uses `Classical.choice` to extract the uniform compiled circuit family);
see `isHybridQPTOn_quantumDGSCoordsFromLWE` for its uniform hybrid-QPT machine certificate. -/
noncomputable def quantumDGSCoordsFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) : PMF (List ℤ) :=
  let cs := chooseCompiledStep hcfg hW
  let S := (cfg a).schedule.stepCount
  (cs.poolLoop S a).bind (cs.sample a S)

/-- Finite-parameter iterative quantum `DGS` **ambient-coordinate** sampler from a strict-PPT
rounded search-LWE solver `W` (intermediate step toward `#1213`, after [Regev2009]). Maps the
`intLatticeBasis` coordinate list of `quantumDGSCoordsFromLWE` to ambient `ℤⁿ` coordinates
(`intLatticeCoords`) via `intTableMulVec`, matching `SIVPFromDGS` (`basisPMFOfDGS`,
`sivpGridPMFOfDGS`) directly when instantiated at `α = DGSInput`.

Noncomputable `PMF` law (uses `Classical.choice` to extract the uniform compiled circuit family);
see `isHybridQPTOn_quantumDGSFromLWE` for its uniform hybrid-QPT machine certificate. -/
noncomputable def quantumDGSFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) : PMF (List ℤ) :=
  (quantumDGSCoordsFromLWE hcfg hW a).map (intTableMulVec (cfg a).basisB)

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDGSPoolFromLWE` (valid on all inputs,
including singular, non-square, and zero-parameter instances). -/
theorem isHybridQPTOn_quantumDGSPoolFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn encCtx encDGSPool (quantumDGSPoolFromLWE hcfg hW) :=
  (chooseCompiledStep hcfg hW).isHybridQPTOn_poolLoop hcfg
    (unary_add' (RegevScheduleInput.computableInPolyTime_stepCount.comp
      (QuantumDGSInput.computableInPolyTime_schedule.comp hcfg)) (const 1))

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDGSCoordsFromLWE` (valid on all inputs,
including singular, non-square, and zero-parameter instances). -/
theorem isHybridQPTOn_quantumDGSCoordsFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn encCtx (encList encIntBin) (quantumDGSCoordsFromLWE hcfg hW) := by
  let cs := chooseCompiledStep hcfg hW
  have hS := RegevScheduleInput.computableInPolyTime_stepCount.comp
    (QuantumDGSInput.computableInPolyTime_schedule.comp hcfg)
  have hprep : ComputableInPolyTime
      (fun p : α × List (List ℤ) => (p.1, (cfg p.1).schedule.stepCount, p.2))
      (encProd encCtx encDGSPool) (encRoundTuple encCtx) :=
    (fst _ _).prod ((hS.comp (fst _ _)).prod (snd _ _))
  exact (cs.isHybridQPTOn_poolLoop hcfg hS).bind_with
    ((cs.isHybridQPTOn_sample hcfg).preprocess hprep)

/-- Unconditional `IsHybridQPTOn` certificate for `quantumDGSFromLWE` (valid on all inputs,
including singular, non-square, and zero-parameter instances). -/
theorem isHybridQPTOn_quantumDGSFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsHybridQPTOn encCtx (encList encIntBin) (quantumDGSFromLWE hcfg hW) :=
  (isHybridQPTOn_quantumDGSCoordsFromLWE hcfg hW).map_with
    (computableInPolyTime_intTableMulVec.comp
      (((QuantumDGSInput.enc_basisB_polyTime hcfg).comp (fst _ _)).prod (snd _ _)))

/-- Dimension-zero boundary contract: whenever `(cfg a).basisB.numRows = 0`, both
`quantumDGSCoordsFromLWE` and `quantumDGSFromLWE` return `PMF.pure []`. -/
theorem quantumDGSFromLWE_of_numRows_eq_zero
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    {a : α} (h0 : (cfg a).basisB.numRows = 0) :
    quantumDGSCoordsFromLWE hcfg hW a = PMF.pure [] ∧
      quantumDGSFromLWE hcfg hW a = PMF.pure [] := by
  have hc : quantumDGSCoordsFromLWE hcfg hW a = PMF.pure [] := by
    unfold quantumDGSCoordsFromLWE
    dsimp only
    exact (congrArg _ (funext fun p =>
      (chooseCompiledStep hcfg hW).sample_of_numRows_zero h0 _ p)).trans (PMF.bind_const _ _)
  exact ⟨hc, by simp [quantumDGSFromLWE, hc,
    List.eq_nil_of_length_eq_zero ((length_intTableMulVec _ _).trans h0)]⟩

/-- **Finite-parameter pool `CloseTo` bound for `quantumDGSPoolFromLWE`** (intermediate step toward
`#1213`, after [Regev2009]): across all `S + 1` rounds of the two-stage schedule, the returned
`N`-sample pool is within `N * (1 / 2) ^ precBits + (S + 1) * N * stepError` of `N` i.i.d. draws
from `discreteGaussian (intLattice B) √targetWidthSq _ 0` in `intLatticeBasis B hB` coordinates.
Also holds at `n = 0` and `sampleCount = 0`. -/
theorem closeTo_quantumDGSPoolFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hq : 2 ≤ (cfg a).modulus) (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hW_succ :
      letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          discreteLWESample (cfg a).modulus s (roundedGaussian (cfg a).modulus β)).bind fun X =>
          ProbComp.eval (W a (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal) :
    let inp := cfg a
    let S := inp.schedule.stepCount
    let N := inp.poolSize
    CloseTo (quantumDGSPoolFromLWE hcfg hW a)
      ((PMF.iid ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) N).map List.ofFn)
      (ENNReal.ofReal ((N : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((S + 1 : ℕ) : ℝ) * (N : ℝ) * inp.stepError ε δ_lwe)) := by
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (cfg a).basisB.numRows = 0 := by simp [hbasis]
    have hnext (k : ℕ) (p : List (List ℤ)) :
        (chooseCompiledStep hcfg hW).nextPool a k p =
          (PMF.iid (PMF.pure ([] : List ℤ)) (cfg a).poolSize).map List.ofFn := by
      change (PMF.iid ((chooseCompiledStep hcfg hW).sample a k p) _).map List.ofFn = _
      rw [(chooseCompiledStep hcfg hW).sample_of_numRows_zero h0]
    have hlhs : quantumDGSPoolFromLWE hcfg hW a =
        (PMF.iid (PMF.pure ([] : List ℤ)) (cfg a).poolSize).map List.ofFn := by
      simp only [quantumDGSPoolFromLWE, CompiledRegevStep.poolLoop, Fin.foldlM_succ_last,
        PMF.monad_bind_eq_bind, hnext, PMF.bind_const]
    have hrhs : (discreteGaussian (intLattice B) √((cfg a).targetWidthSq : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map
        (fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) = PMF.pure [] := by
      simp only [List.ofFn_zero]
      exact PMF.map_const _ []
    rw [hlhs, hrhs]
    exact (CloseTo.refl _).mono bot_le
  · have hwr : 0 < (cfg a).schedule.widthSq ((cfg a).schedule.stepCount + 1) := by
      simpa only [RegevScheduleInput.widthSq_stepCount_succ, QuantumDGSInput.schedule] using
        htarget_pos
    have h := (chooseCompiledStep hcfg hW).closeTo_poolLoop a hbasis hB hn hq htarget_pos hαq hε
      hα_lt htarget hW_succ le_rfl hwr
    simpa only [quantumDGSPoolFromLWE, RegevScheduleInput.widthSq_stepCount_succ,
      QuantumDGSInput.schedule] using h

/-- **Finite-parameter basis-coordinate `CloseTo` bound for `quantumDGSCoordsFromLWE`**
(intermediate step toward `#1213`, after [Regev2009]): `S` pool-reuse halving rounds followed by one
final quantum step to `targetWidthSq` produce a single `intLatticeBasis B hB` coordinate list within
`N * (1 / 2) ^ precBits + (S * N + 1) * stepError` of
`discreteGaussian (intLattice B) √targetWidthSq _ 0`. Also holds at `n = 0` and `sampleCount = 0`.
-/
theorem closeTo_quantumDGSCoordsFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hq : 2 ≤ (cfg a).modulus) (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hW_succ :
      letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          discreteLWESample (cfg a).modulus s (roundedGaussian (cfg a).modulus β)).bind fun X =>
          ProbComp.eval (W a (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal) :
    let inp := cfg a
    let S := inp.schedule.stepCount
    let N := inp.poolSize
    CloseTo (quantumDGSCoordsFromLWE hcfg hW a)
      ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal ((N : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((S * N + 1 : ℕ) : ℝ) * inp.stepError ε δ_lwe)) := by
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(quantumDGSFromLWE_of_numRows_eq_zero hcfg hW (by simp [hbasis])).1]
    have hrhs : (discreteGaussian (intLattice B) √((cfg a).targetWidthSq : ℝ)
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map
        (fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) = PMF.pure [] := by
      simp only [List.ofFn_zero]
      exact PMF.map_const _ []
    rw [hrhs]
    exact (CloseTo.refl _).mono bot_le
  · let cs := chooseCompiledStep hcfg hW
    set S := (cfg a).schedule.stepCount
    have hα : 0 < (cfg a).alphaSq := alphaSq_pos_of_alpha_mul_q_ge hn hαq
    have hq0 : 0 < (cfg a).schedule.modulus := Nat.lt_of_lt_of_le (by decide) hq
    have hwS : 0 < (cfg a).schedule.widthSq S :=
      (cfg a).schedule.widthSq_pos (by simp [QuantumDGSInput.schedule, hbasis, hn])
        hq0 hα htarget_pos S
    have hwS1 : 0 < (cfg a).schedule.widthSq (S + 1) := by
      simpa only [S, RegevScheduleInput.widthSq_stepCount_succ, QuantumDGSInput.schedule] using
        htarget_pos
    have hloop := cs.closeTo_poolLoop a hbasis hB hn hq htarget_pos hαq hε hα_lt htarget hW_succ
      (Nat.le_succ S) hwS
    have hlast1 := (cs.closeTo_round_nextPool a 1 hbasis hB hn hq htarget_pos hαq hε hα_lt htarget
      hW_succ le_rfl hwS hwS1).map (fun xs : List (List ℤ) => xs.headD [])
    have hiid1 (μ : PMF (List ℤ)) :
        ((PMF.iid μ 1).map List.ofFn).map (fun xs => xs.headD []) = μ := by
      simp [PMF.iid, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.pure_map]
    rw [PMF.map_bind, hiid1, Nat.cast_one, one_mul] at hlast1
    simp only [regevDGSNextPool, hiid1, RegevScheduleInput.widthSq_stepCount_succ] at hlast1
    refine ((hloop.bind_left (cs.sample a S)).trans hlast1).mono ?_
    have herr0 := stepError_nonneg (cfg a) ε δ_lwe
    rw [← ENNReal.ofReal_add (by positivity) herr0]
    exact ENNReal.ofReal_le_ofReal (by cast_linarith)

/-- **Finite-parameter ambient-coordinate `CloseTo` bound for `quantumDGSFromLWE`** (intermediate
step toward `#1213`, after [Regev2009]): maps `closeTo_quantumDGSCoordsFromLWE` into ambient
`intLatticeCoords`, matching the `PMF (List ℤ)` sampler premise of
`basisPMFOfDGS_isSolution_sivp_prob_ge` and `sivpGridPMFOfDGS_isSolution_sivp_prob_ge` in
`SIVPFromDGS` (with `ENNReal.ofReal r = (r.toNNReal : ℝ≥0∞)`). Also holds at `n = 0` and
`sampleCount = 0`. -/
theorem closeTo_quantumDGSFromLWE
    (hcfg : ComputableInPolyTime cfg encCtx QuantumDGSInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2))
    (a : α) {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hbasis : (cfg a).basisB = RowTable.ofMatrix B) (hB : B.det ≠ 0)
    (hq : 2 ≤ (cfg a).modulus) (htarget_pos : 0 < (cfg a).targetWidthSq)
    (hαq : 2 * √(n : ℝ) ≤ √((cfg a).alphaSq : ℝ) * ((cfg a).modulus : ℝ))
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hα_lt : ((cfg a).alphaSq : ℝ) < Real.log (2 / ε) / π)
    (htarget : 2 * √(n : ℝ) / √((cfg a).alphaSq : ℝ) * smoothingParameter (intLattice B) ε ≤
      √((cfg a).targetWidthSq : ℝ))
    (hW_succ :
      letI : NeZero (cfg a).modulus := ⟨by omega⟩
      ∀ (s : Fin n → ZMod (cfg a).modulus) (β : ℝ),
        β ∈ Set.Icc (√((cfg a).alphaSq : ℝ) / √2) √((cfg a).alphaSq : ℝ) →
        1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (cfg a).sampleCount =>
          discreteLWESample (cfg a).modulus s (roundedGaussian (cfg a).modulus β)).bind fun X =>
          ProbComp.eval (W a (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
          {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (cfg a).modulus) = s j}).toReal) :
    let inp := cfg a
    let S := inp.schedule.stepCount
    let N := inp.poolSize
    CloseTo (quantumDGSFromLWE hcfg hW a)
      ((discreteGaussian (intLattice B) √(inp.targetWidthSq : ℝ)
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr htarget_pos)) 0).map intLatticeCoords)
      (ENNReal.ofReal ((N : ℝ) * (1 / 2 : ℝ) ^ inp.precBits +
        ((S * N + 1 : ℕ) : ℝ) * inp.stepError ε δ_lwe)) := by
  have h := (closeTo_quantumDGSCoordsFromLWE hcfg hW a hbasis hB hq htarget_pos hαq hε hα_lt
    htarget hW_succ).map (intTableMulVec (cfg a).basisB)
  rw [PMF.map_comp] at h
  have hcomp : intTableMulVec (cfg a).basisB ∘
      (fun v : intLattice B => List.ofFn fun j => (intLatticeBasis B hB).repr v j) =
      intLatticeCoords := funext fun v => by
    simp only [Function.comp_apply, hbasis, intTableMulVec_repr_eq_intLatticeCoords hB v]
  rwa [hcomp] at h

end MainSamplers

end Cslib.Crypto

end

/-! ### 4. Concrete non-vacuity, boundary, and `SIVPFromDGS` compatibility witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum
open Cslib.ForMathlib.ProbabilityTheory
  (discreteLWESample_wrongSecret_prob_le roundedGaussian_tail_le)
open Cslib.ForMathlib.ZLattice (smoothingParameter_halfPow_le_of_gramSchmidt)
open InnerProductSpace MeasureTheory ProbabilityTheory Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped ENNReal NNReal Real _root_.Matrix DGSInput QuantumDGSInput

/-- Check whether candidate 1-D secret `s` keeps every sample's residual `b - a * s` within
`[-rad, rad]` modulo `q`. -/
private def lwe1DMatches (q rad : ℕ) (samples : List (List ℕ × ℕ)) (s : ℕ) : Bool :=
  samples.all fun p => decide ((p.2 + rad + q - (p.1.getD 0 0 * s) % q) % q ≤ 2 * rad)

/-- Fixed-modulus 1-D exhaustive search-LWE solver (strict PPT for every fixed `q, rad : ℕ`, since
the candidate list `List.range q` is constant while `samples` is scanned linearly). -/
private def bruteForceLWE1D (q rad : ℕ) (samples : List (List ℕ × ℕ)) : List ℤ :=
  [(((List.range q).filter (lwe1DMatches q rad samples)).getD 0 0 : ℤ)]

private theorem isPPTOn_bruteForceLWE1D {α : Type} (encCtx : α ↪ List Bool) (q rad : ℕ) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => pure (bruteForceLWE1D q rad p.2)) := by
  let eSamp := encProd (encList encNat) encNat
  have hs : ComputableInPolyTime (fun x : ℕ × (List ℕ × ℕ) => x.1) (encProd encNat eSamp) encNat :=
    fst _ _
  have ha0 := listGetDWithInput ((fst (encList encNat) encNat).comp (snd encNat eSamp))
    (const 0) 0
  have hb := (snd (encList encNat) encNat).comp (snd encNat eSamp)
  have htest : ComputableInPolyTime
      (fun x : ℕ × (List ℕ × ℕ) =>
        decide ((x.2.2 + rad + q - (x.2.1.getD 0 0 * x.1) % q) % q ≤ 2 * rad))
      (encProd encNat eSamp) encBool :=
    binary_le'
      (binary_mod'
        (binary_sub'
          (binary_add' (binary_add' hb (const rad)) (const q))
          (binary_mod' (binary_mul.comp (ha0.prod hs)) (const q)))
        (const q))
      (const (2 * rad))
  have hmatch : ComputableInPolyTime
      (fun p : List (List ℕ × ℕ) × ℕ => lwe1DMatches q rad p.1 p.2)
      (encProd encLWESamples encNat) encBool :=
    allWith htest (snd encLWESamples encNat) (fst encLWESamples encNat)
  have hfilt := filterWithInput (const (List.range q)) hmatch
  have hint := intBin_natCast.comp (listGetDWithInput hfilt (const 0) 0)
  have hsolve : ComputableInPolyTime (bruteForceLWE1D q rad) encLWESamples (encList encIntBin) :=
    (cons encIntBin).comp (hint.prod (const []))
  exact (hsolve.comp (snd encCtx encLWESamples)).isPPTOn

private theorem lwe1D_res_eq_val {q : ℕ} [NeZero q] (rad : ℕ) (a b : ZMod q) (s : ℕ) :
    (b.val + rad + q - (a.val * s) % q) % q = (b - a * (s : ZMod q) + (rad : ZMod q)).val := by
  have hmod : (a.val * s) % q < q := Nat.mod_lt _ (NeZero.pos q)
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  ring

private theorem bruteForceLWE1D_eq_of_good {q rad m : ℕ} [NeZero q] (hrad : 4 * rad < q)
    (s : ZMod q) (X : Fin m → (Fin 1 → ZMod q) × ZMod q)
    (he : ∀ i, ((X i).2 - (X i).1 0 * s + (rad : ZMod q)).val ≤ 2 * rad)
    (hsep : ∀ s' : ZMod q, s' ≠ s →
      ¬ ∀ i, ((X i).1 0 * (s' - s) + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad) :
    ((bruteForceLWE1D q rad (List.ofFn fun i => lweSampleToList (X i))).getD 0 0 : ZMod q) = s := by
  let samps := List.ofFn fun i => lweSampleToList (X i)
  have hmatch_iff (t : ℕ) : lwe1DMatches q rad samps t = true ↔
      ∀ i, ((X i).2 - (X i).1 0 * (t : ZMod q) + (rad : ZMod q)).val ≤ 2 * rad := by
    simp [lwe1DMatches, samps, lweSampleToList, lwe1D_res_eq_val]
  set L := (List.range q).filter (lwe1DMatches q rad samps)
  have hmem : s.val ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),
    (hmatch_iff _).mpr fun i => by simpa only [ZMod.natCast_zmod_val] using he i⟩
  have hhd : L.getD 0 0 ∈ L := by
    cases hL : L with
    | nil => exact (List.ne_nil_of_mem hmem hL).elim
    | cons _ _ => simp
  have hhd_m := (hmatch_iff (L.getD 0 0)).mp (List.mem_filter.mp hhd).2
  have heq : (L.getD 0 0 : ZMod q) = s := by
    by_contra hne
    refine hsep (L.getD 0 0 : ZMod q) hne fun i => ?_
    set u := ((X i).2 - (X i).1 0 * s + (rad : ZMod q)).val
    set v := ((X i).2 - (X i).1 0 * (L.getD 0 0 : ZMod q) + (rad : ZMod q)).val
    have hu := he i
    have hv := hhd_m i
    have hc : (X i).1 0 * ((L.getD 0 0 : ZMod q) - s) + ((2 * rad : ℕ) : ZMod q) =
        ((u + 2 * rad - v : ℕ) : ZMod q) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [hc, ZMod.val_natCast_of_lt (by omega)]
    omega
  simpa [bruteForceLWE1D, L, samps] using heq

private theorem bruteForceLWE1D_two_succProb_ge {q rad : ℕ} [Fact q.Prime] (hrad : 4 * rad < q)
    (s : Fin 1 → ZMod q) {β : ℝ} (hβ0 : 0 < β) (hvar : (β * (q : ℝ)) ^ 2 / (2 * π) ≤ 1) :
    1 - (4 * Real.exp (-((rad : ℝ) ^ 2) / 2) + ((4 * rad + 1 : ℕ) : ℝ) ^ 2 / (q : ℝ)) ≤
      (((PMF.pi fun _ : Fin 2 =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (pure (bruteForceLWE1D q rad (List.ofFn fun i => lweSampleToList (X i))))
        ).toOuterMeasure {raw | ∀ j : Fin 1, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  let μ := PMF.pi fun _ : Fin 2 => discreteLWESample q s (roundedGaussian q β)
  let BadE (i : Fin 2) : Set (Fin 2 → (Fin 1 → ZMod q) × ZMod q) :=
    {X | 2 * rad < ((X i).2 - (X i).1 0 * s 0 + (rad : ZMod q)).val}
  let BadS (s' : ZMod q) : Set (Fin 2 → (Fin 1 → ZMod q) × ZMod q) :=
    {X | ∀ i : Fin 2, ((X i).1 0 * (s' - s 0) + ((2 * rad : ℕ) : ZMod q)).val ≤ 4 * rad}
  let run (X : Fin 2 → (Fin 1 → ZMod q) × ZMod q) :=
    bruteForceLWE1D q rad (List.ofFn fun i => lweSampleToList (X i))
  let Good : Set (Fin 2 → (Fin 1 → ZMod q) × ZMod q) :=
    {X | ∀ j : Fin 1, ((run X).getD j.val 0 : ZMod q) = s j}
  have hsub : Goodᶜ ⊆ (BadE 0 ∪ BadE 1) ∪ ⋃ s' ∈ Finset.univ.erase (s 0), BadS s' := by
    intro X hX
    by_contra hnot
    obtain ⟨⟨he0, he1⟩, hs'⟩ := by
      simpa only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] using hnot
    refine hX fun j => (Fin.eq_zero j).symm ▸ bruteForceLWE1D_eq_of_good hrad (s 0) X
      (fun i => by fin_cases i <;> exact not_lt.mp (by assumption))
      (fun s' hne => hs' s' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
  have hE (i : Fin 2) : μ.toOuterMeasure (BadE i) ≤
      ENNReal.ofReal (2 * Real.exp (-((rad : ℝ) ^ 2) / 2)) := by
    let res (X : Fin 2 → (Fin 1 → ZMod q) × ZMod q) := (X i).2 - (X i).1 0 * s 0
    have hmarg : μ.map res = roundedGaussian q β := by
      change μ.map ((fun p : (Fin 1 → ZMod q) × ZMod q => p.2 - p.1 0 * s 0) ∘ (· i)) = _
      rw [← PMF.map_comp, PMF.pi_map_eval]
      simp only [discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def,
        Fin.sum_univ_one, add_sub_cancel_left, PMF.bind_const]
      exact PMF.map_id _
    change μ.toOuterMeasure (res ⁻¹' {e | 2 * rad < (e + (rad : ZMod q)).val}) ≤ _
    rw [← PMF.toOuterMeasure_map_apply, hmarg,
      ← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ((roundedGaussian_tail_le q rad β).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((div_le_div_iff₀ (pow_pos (mul_pos hβ0 (Nat.cast_pos.mpr (NeZero.pos q))) 2)
          two_pos).mpr (by nlinarith [sq_nonneg (rad : ℝ),
            (div_le_one (by positivity : (0 : ℝ) < 2 * π)).mp hvar]))) zero_le_two))
  have hS_sum : μ.toOuterMeasure (⋃ s' ∈ Finset.univ.erase (s 0), BadS s') ≤
      ENNReal.ofReal (((4 * rad + 1 : ℕ) : ℝ) ^ 2 / (q : ℝ)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun s' hs' =>
      discreteLWESample_wrongSecret_prob_le s (roundedGaussian q β) (Finset.ne_of_mem_erase hs')
        ((2 * rad : ℕ) : ZMod q) (4 * rad)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
      (show ((Finset.univ.erase (s 0)).card : ℝ) ≤ (q : ℝ) by
        exact_mod_cast Finset.card_erase_le.trans_eq (by simp)) (sq_nonneg _)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]))
  have hbad : (μ.toOuterMeasure Goodᶜ).toReal ≤
      4 * Real.exp (-((rad : ℝ) ^ 2) / 2) + ((4 * rad + 1 : ℕ) : ℝ) ^ 2 / q := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (((measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add (hE 0) (hE 1))) hS_sum))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good
  have hlhs : (μ.bind fun X => ProbComp.eval (pure (run X))) = μ.map run := by
    simpa only [ProbComp.eval_pure, Function.comp_def] using PMF.bind_pure_comp run μ
  change _ ≤ ((μ.bind fun X => ProbComp.eval (pure (run X))).toOuterMeasure _).toReal
  rw [hlhs, PMF.toOuterMeasure_map_apply]
  change _ ≤ (μ.toOuterMeasure Good).toReal
  linarith

private theorem negTwo_smoothing_and_maxCol :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    intTableMaxColSqNorm (RowTable.ofMatrix B) = 4 ∧
      smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 20) ≤ 10 := by
  intro B
  have hc0 : intTableColSqNorm (RowTable.ofMatrix B) 0 = 4 := by
    rw [intTableColSqNorm_eq_sum_sq]
    decide
  refine ⟨le_antisymm (intTableMaxColSqNorm_le _ fun j hj => by
      have : j = 0 := Nat.lt_one_iff.mp hj
      simp [this, hc0])
    (hc0 ▸ intTableColSqNorm_le_max _ (by decide : 0 < 1)), ?_⟩
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  refine smoothingParameter_halfPow_le_of_gramSchmidt
    ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB) (L := intLattice B) rfl 20
    (by norm_num) fun j => ?_
  have hgs : ‖gramSchmidt ℝ (intCol B) j‖ ≤ 2 :=
    (norm_gramSchmidt_le ℝ (intCol B) j).trans (by
      rw [Fin.eq_zero j, EuclideanSpace.norm_eq]
      simp [B, intCol])
  have hsq : √((20 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ) ≤ 5 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [show Nat.clog 2 2 = 1 by decide]⟩
  nlinarith [Real.sqrt_nonneg ((20 + Nat.clog 2 (1 + 1) + 3 : ℕ) : ℝ)]

private theorem witness1D_pool_and_err (c : ℕ)
    (hmax : intTableMaxColSqNorm (RowTable.ofMatrix !![(-2 : ℤ)]) = 4)
    (ht : 2 * √((1 : ℕ) : ℝ) / √(((1 / 32768 ^ 2 : ℚ) : ℝ)) *
      smoothingParameter (intLattice (!![-2] : Matrix (Fin 1) (Fin 1) ℤ)) ((1 / 2 : ℝ) ^ 20) ≤
      √(((c : ℚ) * 32768 ^ 2 : ℚ) : ℝ)) :
    let inp : QuantumDGSInput :=
      ⟨1, RowTable.ofMatrix !![(-2 : ℤ)], (c : ℚ) * 32768 ^ 2, 65537, 2, 1 / 32768 ^ 2,
        20, 20, 200⟩
    inp.poolSize = 2 ∧
      inp.schedule.stepCount = Nat.clog 2 ⌈(416 : ℚ) / (c : ℚ)⌉₊ ∧
      inp.stepError ((1 / 2 : ℝ) ^ 20)
        (4 * Real.exp (-((5 : ℝ) ^ 2) / 2) + ((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / (65537 : ℝ)) ≤
        29 / 100 := by
  intro inp
  have hKle := (QuantumDGSInput.dualLiftRounds_maxDualDistSq_le_of_smoothing (inp := inp)
    (B := !![(-2 : ℤ)]) rfl (by decide) (by norm_num) (by positivity) (by norm_num) ht).2
  have hKcap : dualLiftRounds inp.basisB inp.alphaSq = 1 := by
    have hfrob : intTableFrobSq (RowTable.ofMatrix !![(-2 : ℤ)]) = 4 := by decide
    simp only [dualLiftRounds, inp, hfrob]
    norm_num
  have hK : dualLiftRounds inp.basisB inp.maxDualDistSq = 1 :=
    le_antisymm (hKle.trans_eq hKcap) (Nat.succ_le_succ (Nat.zero_le _))
  have hS : inp.schedule.stepCount = Nat.clog 2 ⌈(416 : ℚ) / (c : ℚ)⌉₊ := by
    simp only [QuantumDGSInput.schedule, RegevScheduleInput.stepCount,
      RegevScheduleInput.initWidthSq, RegevScheduleInput.preFinalWidthSq, inp,
      RowTable.numRows_ofMatrix, hmax, show Nat.clog 2 (1 + 1) = 1 by decide]
    congr 2
    norm_num
    ring
  have he4 : Real.exp (-4 : ℝ) ≤ 1 / 53 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have h4 := pow_le_pow_left₀ (by norm_num) (show (2.7 : ℝ) ≤ Real.exp 1 by
      linarith [Real.exp_one_gt_d9]) 4
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h4
    linarith
  have he25 : Real.exp (-((5 : ℝ) ^ 2) / 2) ≤ (1 / 2 : ℝ) ^ 12 :=
    Real.exp_le_half_pow 12 (by norm_num)
  have hbdd : √2 * √((1 : ℝ) *
      ((4 * Real.exp (-((5 : ℝ) ^ 2) / 2) + ((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / (65537 : ℝ)) +
        2 * (3 * (1 / 2 : ℝ) ^ 20 + (1 / 2 : ℝ) ^ 20))) ≤ 13 / 100 := by
    rw [← Real.sqrt_mul zero_le_two, Real.sqrt_le_left (by norm_num)]
    norm_num at he25 ⊢
    linarith
  refine ⟨by rw [QuantumDGSInput.poolSize, bddPoolSize, hK, one_mul], hS, ?_⟩
  simp only [QuantumDGSInput.stepError, hK, show inp.basisB.numRows = 1 from rfl,
    show inp.sampleCount = 2 from rfl, show inp.noiseBits = 20 from rfl,
    show inp.invStepEps = 200 from rfl, show max 1 200 = 200 from rfl,
    Nat.cast_one, Nat.cast_ofNat, mul_one]
  linarith

/-- Unconditional concrete non-vacuity witness (`n = 1`, negative-determinant `B = !![-2]`,
prime `q = 65537`, `α = 1 / 32768`, `m = 2`, concrete strict-PPT input-reading solver
`bruteForceLWE1D 65537 5`):
* at `targetWidthSq = 400 * 32768 ^ 2`, exercises **both** stages of the schedule (`stepCount = 1`,
  one halving round plus the final jump) and yields `CloseTo ≤ 9 / 10 < 1` in both basis and
  ambient (`intLatticeCoords`) coordinates, plus `IsHybridQPTOn`;
* at `targetWidthSq = 500 * 32768 ^ 2` (`stepCount = 0`), yields `CloseTo ≤ 3 / 5 < 1` for the
  full 2-sample pool `quantumDGSPoolFromLWE`. -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
    let hB : B.det ≠ 0 := by decide
    let hcfg := id' (encIn := QuantumDGSInput.enc)
    let W : QuantumDGSInput → List (List ℕ × ℕ) → ProbComp (List ℤ) :=
      fun _ xs => pure (bruteForceLWE1D 65537 5 xs)
    let hW : IsPPTOn (encProd QuantumDGSInput.enc encLWESamples) (encList encIntBin)
        (fun p => W p.1 p.2) := isPPTOn_bruteForceLWE1D QuantumDGSInput.enc 65537 5
    let inp1 : QuantumDGSInput :=
      ⟨1, RowTable.ofMatrix B, 400 * 32768 ^ 2, 65537, 2, 1 / 32768 ^ 2, 20, 20, 200⟩
    let inp0 : QuantumDGSInput :=
      ⟨1, RowTable.ofMatrix B, 500 * 32768 ^ 2, 65537, 2, 1 / 32768 ^ 2, 20, 20, 200⟩
    IsHybridQPTOn QuantumDGSInput.enc (encList encIntBin) (quantumDGSFromLWE hcfg hW) ∧
      inp1.schedule.stepCount = 1 ∧
      CloseTo (quantumDGSCoordsFromLWE hcfg hW inp1)
        ((discreteGaussian (intLattice B) √(inp1.targetWidthSq : ℝ) (by norm_num) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
        (ENNReal.ofReal (9 / 10)) ∧
      CloseTo (quantumDGSFromLWE hcfg hW inp1)
        ((discreteGaussian (intLattice B) √(inp1.targetWidthSq : ℝ) (by norm_num) 0).map
          intLatticeCoords)
        (ENNReal.ofReal (9 / 10)) ∧
      CloseTo (quantumDGSPoolFromLWE hcfg hW inp0)
        ((PMF.iid ((discreteGaussian (intLattice B) √(inp0.targetWidthSq : ℝ) (by norm_num) 0).map
          fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j) 2).map List.ofFn)
        (ENNReal.ofReal (3 / 5)) := by
  intro B hB hcfg W hW inp1 inp0
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  obtain ⟨hmax, hη⟩ := negTwo_smoothing_and_maxCol
  have hα_sqrt : √(((1 / 32768 ^ 2 : ℚ) : ℝ)) = 1 / 32768 := by
    rw [show (((1 / 32768 ^ 2 : ℚ) : ℝ)) = (1 / 32768 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hαq : 2 * √((1 : ℕ) : ℝ) ≤ √(((1 / 32768 ^ 2 : ℚ) : ℝ)) * ((65537 : ℕ) : ℝ) :=
    hα_sqrt.symm ▸ by norm_num
  have hα_lt : (((1 / 32768 ^ 2 : ℚ) : ℝ)) < Real.log (2 / (1 / 2 : ℝ) ^ 20) / π := by
    have hlog : (1 : ℝ) < Real.log (2 / (1 / 2 : ℝ) ^ 20) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
    exact (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])
  have hW_succ (s : Fin 1 → ZMod 65537) (β : ℝ)
      (hβ : β ∈ Set.Icc (√(((1 / 32768 ^ 2 : ℚ) : ℝ)) / √2) √(((1 / 32768 ^ 2 : ℚ) : ℝ))) :=
    bruteForceLWE1D_two_succProb_ge (q := 65537) (rad := 5) (by norm_num) s
      (lt_of_lt_of_le (hα_sqrt.symm ▸ by positivity) hβ.1) (by
        rw [hα_sqrt] at hβ
        rw [div_le_one (by positivity), Nat.cast_ofNat]
        nlinarith [Real.pi_gt_three, hβ.1, hβ.2, show (0 : ℝ) < 1 / 32768 / √2 by positivity])
  have ht1 : 2 * √((1 : ℕ) : ℝ) / √(((1 / 32768 ^ 2 : ℚ) : ℝ)) *
      smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 20) ≤ √(inp1.targetWidthSq : ℝ) := by
    rw [hα_sqrt, show √(inp1.targetWidthSq : ℝ) = 20 * 32768 by
      rw [show (inp1.targetWidthSq : ℝ) = (20 * 32768 : ℝ) ^ 2 by norm_num [inp1],
        Real.sqrt_sq (by norm_num)]]
    norm_num
    linarith
  have ht0 := ht1.trans (Real.sqrt_le_sqrt
    (show (inp1.targetWidthSq : ℝ) ≤ (inp0.targetWidthSq : ℝ) by norm_num [inp1, inp0]))
  obtain ⟨hN1, hS1', he1⟩ := witness1D_pool_and_err 400 hmax (by simpa [inp1] using ht1)
  obtain ⟨hN0, hS0', he0⟩ := witness1D_pool_and_err 500 hmax (by simpa [inp0] using ht0)
  have hS1 : inp1.schedule.stepCount = 1 := (show inp1.schedule.stepCount = _ from hS1').trans (by
    rw [(Nat.ceil_eq_iff (by decide : 2 ≠ 0)).mpr (by norm_num)]
    decide)
  have hS0 : inp0.schedule.stepCount = 0 := (show inp0.schedule.stepCount = _ from hS0').trans (by
    rw [(Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr (by norm_num)]
    decide)
  let δ : ℝ := 4 * Real.exp (-((5 : ℕ) : ℝ) ^ 2 / 2) + ((4 * 5 + 1 : ℕ) : ℝ) ^ 2 / ((65537 : ℕ) : ℝ)
  have hbd1 : (inp1.poolSize : ℝ) * (1 / 2 : ℝ) ^ inp1.precBits +
      ((inp1.schedule.stepCount * inp1.poolSize + 1 : ℕ) : ℝ) *
        inp1.stepError ((1 / 2 : ℝ) ^ 20) δ ≤ 9 / 10 := by
    rw [show inp1.poolSize = 2 from hN1, hS1]
    norm_num [inp1, B, δ] at he1 ⊢
    linarith
  have hbd0 : (inp0.poolSize : ℝ) * (1 / 2 : ℝ) ^ inp0.precBits +
      ((inp0.schedule.stepCount + 1 : ℕ) : ℝ) * (inp0.poolSize : ℝ) *
        inp0.stepError ((1 / 2 : ℝ) ^ 20) δ ≤ 3 / 5 := by
    rw [show inp0.poolSize = 2 from hN0, hS0]
    norm_num [inp0, B, δ] at he0 ⊢
    linarith
  refine ⟨isHybridQPTOn_quantumDGSFromLWE hcfg hW, hS1,
    (closeTo_quantumDGSCoordsFromLWE hcfg hW inp1 rfl hB (by norm_num) (by norm_num) hαq
      (by positivity) hα_lt ht1 hW_succ).mono (ENNReal.ofReal_le_ofReal hbd1),
    (closeTo_quantumDGSFromLWE hcfg hW inp1 rfl hB (by norm_num) (by norm_num) hαq
      (by positivity) hα_lt ht1 hW_succ).mono (ENNReal.ofReal_le_ofReal hbd1), ?_⟩
  have hp0 := (closeTo_quantumDGSPoolFromLWE hcfg hW inp0 rfl hB (by norm_num) (by norm_num) hαq
    (by positivity) hα_lt ht0 hW_succ).mono (ENNReal.ofReal_le_ofReal hbd0)
  rwa [show inp0.poolSize = 2 from hN0] at hp0

/-- Boundary and `SIVPFromDGS` composition witness:
* at `n = 0`, `quantumDGSCoordsFromLWE` and `quantumDGSFromLWE` return `PMF.pure []` exactly;
* instantiating `quantumDGSFromLWE` at `α = DGSInput` plugs directly into
  `isHybridQPTOn_sivpGridPMFOfDGS` (and handles `sampleCount = 0` and arbitrary `GIVPInput` bases);
* on the skewed negative-determinant 2-D matrix `B = !![1, 2; 3, 0]` (`det = -6`),
  `intTableMulVec` maps `intLatticeBasis` coordinates `[1, -2]` to `[-3, 3]`, matching
  `intLatticeCoords v`. -/
private example :
    let cfg : DGSInput → QuantumDGSInput := fun d =>
      ⟨d.secParam, d.basisB, d.widthSq, 5, 0, 1 / 4, 8, 8, 16⟩
    let hcfg : ComputableInPolyTime cfg DGSInput.enc QuantumDGSInput.enc := by
      have hid := id' (encIn := DGSInput.enc)
      exact QuantumDGSInput.enc_mk_polyTime (DGSInput.enc_secParam_polyTime hid)
        (DGSInput.enc_basisB_polyTime hid) (DGSInput.enc_widthSq_polyTime hid)
        (const 5) (const 0) (const (1 / 4)) (const 8) (const 8) (const 16)
    let W : DGSInput → List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ _ => pure []
    let hW : IsPPTOn (encProd DGSInput.enc encLWESamples) (encList encIntBin)
        (fun p => W p.1 p.2) := (const ([] : List ℤ)).isPPTOn
    let d0 : DGSInput := ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 0) (Fin 0) ℤ), 1⟩
    quantumDGSCoordsFromLWE hcfg hW d0 = PMF.pure [] ∧
      quantumDGSFromLWE hcfg hW d0 = PMF.pure [] ∧
      IsHybridQPTOn GIVPInput.enc IntTable.enc
        (fun g => sivpGridPMFOfDGS (quantumDGSFromLWE hcfg hW) 1
          (sivpGridLen 32 10 g.basisB) 2 g) ∧
      (let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 0]
       have hB : B.det ≠ 0 := by decide
       let v : intLattice B := (1 : ℤ) • intLatticeBasis B hB 0 + (-2 : ℤ) • intLatticeBasis B hB 1
       intTableMulVec (RowTable.ofMatrix B) [1, -2] = [-3, 3] ∧
         intLatticeCoords v = [-3, 3]) := by
  intro cfg hcfg W hW d0
  obtain ⟨hc0, ha0⟩ := quantumDGSFromLWE_of_numRows_eq_zero hcfg hW (a := d0) rfl
  refine ⟨hc0, ha0,
    isHybridQPTOn_sivpGridPMFOfDGS (isHybridQPTOn_quantumDGSFromLWE hcfg hW) (const 1)
      (computableInPolyTime_sivpGridLen (const 32) (const 10)
        (GIVPInput.enc_basisB_polyTime id')) (const 2), ?_⟩
  intro B hB v
  have hv : intLatticeCoords v = [-3, 3] := by
    refine List.ext_getElem (by simp [intLatticeCoords]) fun i hi _ => ?_
    have hin : i < 2 := by simpa [intLatticeCoords] using hi
    rcases i with _ | _ | i
    · simp [intLatticeCoords, v, B, intCol]
      norm_num
    · simp [intLatticeCoords, v, B, intCol]
    · omega
  have hrepr : (List.ofFn fun j => (intLatticeBasis B hB).repr v j) = [1, -2] := by
    simp [List.ofFn_succ, v]
  refine ⟨?_, hv⟩
  rw [← hrepr, intTableMulVec_repr_eq_intLatticeCoords hB v, hv]

end Witnesses
