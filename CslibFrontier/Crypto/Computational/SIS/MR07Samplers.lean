/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Crypto.Computational.SIS.MR07Core
public import CslibFrontier.Foundations.Data.List.DotProduct
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD
import CslibFrontier.Probability.PMF.Marginal

/-!
# Strict-PPT discrete-grid Gaussian and HNF-free quotient samplers

This module constructs the two lattice-specific strict probabilistic polynomial-time (`IsPPTOn`)
samplers supporting the Micciancio–Regev `IncGDD` to `ℓ₂`-SIS reduction (`MR07Core`):

1. `Cslib.Crypto.SIS.MR07.sampleGridGaussian`: draws `dim` independent 1-D discrete Gaussian
   coordinates via `sampleZ` at width `q · √(sSq)` and center `q · t_i`, then reduces into the
   fundamental parallelepiped via `gridReduceInt` (built on `solveFloorMul`, `ratSolve`,
   `Rat.floor`, and `ListMatrix.dotProduct`).
2. `Cslib.Crypto.SIS.MR07.sampleQuotientModS`: computes the quotient index
   `D = |det S| / |det B|` via staged Bird determinants (`quotientIndex`), samples `dim`
   near-uniform coordinates in `ZMod D` via `sampleModNat`, and reduces modulo `P(S)` via
   `quotientReduceInt` (built on `solveFloorMul` and `ListMatrix.dotProduct`).

In addition to unconditional strict-PPT and product-pushforward `CloseTo` certificates, this module
proves exact matrix specifications (`solveFloorMul_spec`, `quotientIndex_eq_natAbs_div_det`,
`gridReduceInt_spec`, `quotientReduceInt_spec`) and typed-law bridges connecting the executable
list samplers directly to `idealGridSample` on `GridRep B q × intLattice B` (via
`gridPairToLists` / `decodeGridPair`) and to `PMF.uniformOfFintype (SublatticeQuot B S)` (via
`sublatticeQuotToList` / `decodeSublatticeQuot`).

## Main definitions

* `Cslib.Crypto.SIS.MR07.intTableMulVec`, `Cslib.Crypto.SIS.MR07.solveFloorMul`: shared
  polynomial-time integer matrix-vector multiplication (`ListMatrix.dotProduct`), rational solve,
  and `Rat.floor` multiply-back helpers.
* `Cslib.Crypto.SIS.MR07.GridSampleInput`, `gridReduceInt`, `sampleGridGaussian`: discrete-grid
  Gaussian sampler and input encoding.
* `Cslib.Crypto.SIS.MR07.QuotientSampleInput`, `quotientIndex`, `quotientReduceInt`,
  `sampleQuotientModS`: HNF-free quotient sampler and input encoding.
* `Cslib.Crypto.SIS.MR07.gridEmbed`, `gridPairToLists`, `decodeGridPair`,
  `sublatticeQuotToList`, `decodeSublatticeQuot`: canonical injective list encodings and
  left-inverse decoders between list outputs and `MR07Core`'s typed lattice interfaces.

## Main results

* `Cslib.Crypto.SIS.MR07.computableInPolyTime_intTableToRatTable`,
  `Cslib.Crypto.SIS.MR07.computableInPolyTime_intTableMulVec`,
  `Cslib.Crypto.SIS.MR07.length_intTableMulVec`,
  `Cslib.Crypto.SIS.MR07.intTableMulVec_getD`,
  `Cslib.Crypto.SIS.MR07.ratSolve_intTable_real_spec`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleModNat_clog_add_zmod`: shared polynomial-time
  linear-algebra and modular-sampling helpers reused by `MR07Reduction`.
* `Cslib.Crypto.SIS.MR07.isPPTOn_sampleGridGaussian`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleGridGaussian_pi`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleGridGaussian_pi_of_smoothingParameter_le`,
  `Cslib.Crypto.SIS.MR07.mem_support_sampleGridGaussian`: strict-PPT, product-pushforward
  `CloseTo`, and support certificates for `sampleGridGaussian`.
* `Cslib.Crypto.SIS.MR07.isPPTOn_sampleQuotientModS`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleQuotientModS_pi`,
  `Cslib.Crypto.SIS.MR07.mem_support_sampleQuotientModS`: strict-PPT, product-pushforward
  `CloseTo`, and support certificates for `sampleQuotientModS`.
* `Cslib.Crypto.SIS.MR07.solveFloorMul_spec`,
  `Cslib.Crypto.SIS.MR07.quotientIndex_eq_natAbs_div_det`,
  `Cslib.Crypto.SIS.MR07.gridReduceInt_spec`,
  `Cslib.Crypto.SIS.MR07.quotientReduceInt_spec`: exact `IntTable` / `WellFormed`
  specifications connecting executable list reductions to `MR07Core` lattice geometry.
* `Cslib.Crypto.SIS.MR07.gridPairToLists_fst`,
  `Cslib.Crypto.SIS.MR07.gridPairToLists_snd`,
  `Cslib.Crypto.SIS.MR07.gridPairToLists_fst_getD_div`,
  `Cslib.Crypto.SIS.MR07.gridPairToLists_snd_getD`: coordinate specifications of
  `gridPairToLists`.
* `Cslib.Crypto.SIS.MR07.piFin_discreteGaussianInt_map_gridEmbed`,
  `Cslib.Crypto.SIS.MR07.map_gridReduceInt_piFin_eq_map_idealGridSample`,
  `Cslib.Crypto.SIS.MR07.map_gridPairToLists_idealGridSample_eq`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleGridGaussian_idealGridSample`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleGridGaussian_idealGridSample_of_smoothingParameter_le`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleGridGaussian_lists`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleGridGaussian_lists_of_smoothingParameter_le`,
  `Cslib.Crypto.SIS.MR07.sampleGridGaussian_hprec_ok`,
  `Cslib.Crypto.SIS.MR07.sampleGridGaussian_threeTermErr_le`,
  `Cslib.Crypto.SIS.MR07.mem_support_sampleGridGaussian_exists_gridRep`: typed-law bridge,
  parameter-schedule error bounds, and lossless support recovery from `sampleGridGaussian` to
  `idealGridSample`.
* `Cslib.Crypto.SIS.MR07.quotientReduceInt_eq_quotientHom`,
  `Cslib.Crypto.SIS.MR07.map_quotientReduceInt_piFin_eq_map_uniform`,
  `Cslib.Crypto.SIS.MR07.closeTo_eval_sampleQuotientModS_uniform`,
  `Cslib.Crypto.SIS.MR07.mem_support_sampleQuotientModS_exists_sublatticeQuot`: typed-law bridge
  and lossless support recovery from `sampleQuotientModS` to
  `PMF.uniformOfFintype (SublatticeQuot B S)`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], §2 (p. 8) and §5.2 (Lemmas 5.7–5.8, pp. 20–21 of the
  December 27, 2005 author's copy).
-/

public section

namespace Cslib.Crypto.SIS.MR07

open Turing.MultiTapeTM Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Mathlib.Tactic.Matrix ZLattice
open scoped IntTable RatTable LinearSystemInput LinearSolveResult SampleZInput
open scoped ENNReal RealInnerProductSpace _root_.Matrix

attribute [local irreducible] SampleZInput.enc IntTable.enc RatTable.enc
  LinearSystemInput.enc LinearSolveResult.enc encRat encIntBin encNat encUnary

/-! ### 1. Shared linear-algebra helpers (`ListMatrix.dotProduct`, `Rat.floor`, `solveFloorMul`) -/

/-- Polynomial-time certificate for casting an `IntTable` entrywise to a `RatTable`. -/
@[local fun_prop]
theorem computableInPolyTime_intTableToRatTable :
    ComputableInPolyTime (Cslib.RowTable.map (Int.cast : ℤ → ℚ)) IntTable.enc RatTable.enc := by
  open ComputableInPolyTime in
  have hid := id' (encIn := IntTable.enc)
  exact RatTable.enc_mk_polyTime (IntTable.enc_numRows_polyTime hid)
    (IntTable.enc_numCols_polyTime hid)
    ((map (map rat_intCast)).comp (IntTable.enc_rows_polyTime hid))

/-- Row-wise integer matrix-vector multiplication `B *ᵥ v` via `ListMatrix.dotProduct`. -/
def intTableMulVec (B : IntTable) (v : List ℤ) : List ℤ :=
  (List.range B.numRows).map fun r =>
    ListMatrix.dotProduct B.numCols (B.rows.getD r []) v

@[simp] theorem length_intTableMulVec (B : IntTable) (v : List ℤ) :
    (intTableMulVec B v).length = B.numRows := by
  simp [intTableMulVec]

/-- Polynomial-time certificate for `intTableMulVec`. -/
@[local fun_prop]
theorem computableInPolyTime_intTableMulVec :
    ComputableInPolyTime (fun p : IntTable × List ℤ => intTableMulVec p.fst p.snd)
      (encProd IntTable.enc (encList encIntBin)) (encList encIntBin) := by
  open ComputableInPolyTime in
  let encP := encProd IntTable.enc (encList encIntBin)
  have hB := (fst IntTable.enc (encList encIntBin)).comp (fst encP encUnary)
  exact mapWithInput (f := fun (p : IntTable × List ℤ) r =>
      ListMatrix.dotProduct p.1.numCols (p.1.rows.getD r []) p.2)
    (unary_range' (IntTable.enc_numRows_polyTime (fst IntTable.enc (encList encIntBin))))
    (listDotProduct.comp ((IntTable.enc_numCols_polyTime hB).prod
      ((listGetDWithInput (IntTable.enc_rows_polyTime hB) (snd encP encUnary) []).prod
        ((snd IntTable.enc (encList encIntBin)).comp (fst encP encUnary)))))

/-- Shared exact rational-solve, coordinatewise `Rat.floor`, and integer multiply-back helper:
solves `mat *ᵥ ξ = rhs`, sets `k = ⌊ξ⌋`, and returns `mat *ᵥ k` via `intTableMulVec`. -/
def solveFloorMul (dim : ℕ) (mat : IntTable) (rhs : List ℚ) : List ℤ :=
  let sol := (ratSolve ⟨mat.map (Int.cast : ℤ → ℚ), rhs⟩).solution.getD (List.replicate dim 0)
  let k := (List.range dim).map fun i => (sol.getD i 0).floor
  intTableMulVec mat k

@[local fun_prop]
private theorem computableInPolyTime_solveFloorMul {α : Type} {encIn : α ↪ List Bool}
    {dim : α → ℕ} {mat : α → IntTable} {rhs : α → List ℚ}
    (hdim : ComputableInPolyTime dim encIn encUnary)
    (hmat : ComputableInPolyTime mat encIn IntTable.enc)
    (hrhs : ComputableInPolyTime rhs encIn (encList encRat)) :
    ComputableInPolyTime (fun a => solveFloorMul (dim a) (mat a) (rhs a))
      encIn (encList encIntBin) := by
  open ComputableInPolyTime in
  have hsol := optionGetDWithInput (LinearSolveResult.enc_solution_polyTime
      (ratSolve_computableInPolyTime.comp (LinearSystemInput.enc_mk_polyTime
        (computableInPolyTime_intTableToRatTable.comp hmat) hrhs)))
    (replicate hdim (const 0))
  exact computableInPolyTime_intTableMulVec.comp (hmat.prod <|
    mapWithInput (f := fun a i => (((ratSolve ⟨(mat a).map (Int.cast : ℤ → ℚ), rhs a⟩).solution.getD
        (List.replicate (dim a) 0)).getD i 0).floor)
      (unary_range' hdim)
      (rat_floor.comp (listGetDWithInput (hsol.comp (fst encIn encUnary)) (snd encIn encUnary) 0)))

/-! ### 2. Strict-PPT discrete-grid Gaussian sampler (`sampleGridGaussian`) -/

/-- Input specification for the discrete-grid Gaussian sampler `sampleGridGaussian`
([MicciancioRegev2007], Lemma 5.7, p. 20). -/
structure GridSampleInput where
  /-- Ambient lattice dimension `n`. -/
  dim : ℕ
  /-- Integer grid modulus `q > 0`. -/
  modulus : ℕ
  /-- Basis matrix `B` of the lattice `L(B)` (columns are basis vectors). -/
  basis : IntTable
  /-- Rational squared Gaussian width `s² > 0`. -/
  sSq : ℚ
  /-- Target center `t ∈ ℚ^n`. -/
  target : List ℚ
  /-- Unary tail-cutoff multiplier `t_tail` passed to `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic acceptance-coin precision `prec` passed to `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials` passed to `sampleZ`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace GridSampleInput

/-- Framing encoding of `GridSampleInput` (binary `modulus` to permit super-polynomial `q`). -/
enc_structure enc : GridSampleInput where
  dim : encUnary, modulus : encNat, basis : IntTable.enc, sSq : encRat,
  target : (encList encRat), tail : encUnary, prec : encUnary, maxTrials : encUnary

end GridSampleInput

open scoped GridSampleInput
attribute [local irreducible] GridSampleInput.enc

/-- Exact integer grid reduction: given `r' ∈ ℤ^dim`, computes `bk = solveFloorMul dim B (-r' / q)`
and returns `(u, y) = (-r' - q • bk, -bk)`. -/
def gridReduceInt (dim q : ℕ) (B : IntTable) (r' : List ℤ) : List ℤ × List ℤ :=
  let rhs : List ℚ := (List.range dim).map fun i => Rat.divInt (-(r'.getD i 0)) (q : ℤ)
  let bk : List ℤ := solveFloorMul dim B rhs
  ((List.range dim).map fun i => -(r'.getD i 0) - (q : ℤ) * bk.getD i 0,
   (List.range dim).map fun i => -(bk.getD i 0))

/-- Coordinate `i` 1-D input for `sampleGridGaussian`. -/
private def gridCoordInput (inp : GridSampleInput) (i : ℕ) : SampleZInput :=
  ⟨((inp.modulus : ℚ) ^ 2) * inp.sSq, (inp.modulus : ℚ) * inp.target.getD i 0,
    inp.tail, inp.prec, inp.maxTrials⟩

/-- Strict-PPT discrete-grid Gaussian sampler (`r' ~ D_{ℤ^dim, q*s, q*t}` followed by exact
`gridReduceInt`). -/
noncomputable def sampleGridGaussian (inp : GridSampleInput) : ProbComp (List ℤ × List ℤ) := do
  let r' ← (List.range inp.dim).mapM fun i => sampleZ (gridCoordInput inp i)
  pure (gridReduceInt inp.dim inp.modulus inp.basis r')

private theorem computableInPolyTime_gridCoordInput :
    ComputableInPolyTime (fun p : GridSampleInput × ℕ => gridCoordInput p.1 p.2)
      (encProd GridSampleInput.enc encUnary) SampleZInput.enc := by
  open ComputableInPolyTime in
  have hf := fst GridSampleInput.enc encUnary
  have hmodQ := rat_natCast.comp (GridSampleInput.enc_modulus_polyTime hf)
  exact SampleZInput.enc_mk_polyTime
    (rat_mul' (rat_pow' hmodQ (const 2)) (GridSampleInput.enc_sSq_polyTime hf))
    (rat_mul' hmodQ
      (listGetDWithInput (GridSampleInput.enc_target_polyTime hf)
        (snd GridSampleInput.enc encUnary) 0))
    (GridSampleInput.enc_tail_polyTime hf) (GridSampleInput.enc_prec_polyTime hf)
    (GridSampleInput.enc_maxTrials_polyTime hf)

attribute [local irreducible] solveFloorMul gridCoordInput in
/-- Strict-PPT certificate for `sampleGridGaussian`. -/
theorem isPPTOn_sampleGridGaussian :
    IsPPTOn GridSampleInput.enc (encProd (encList encIntBin) (encList encIntBin))
      sampleGridGaussian := by
  open ComputableInPolyTime in
  let encGR := encProd GridSampleInput.enc (encList encIntBin)
  have hinp := fst GridSampleInput.enc (encList encIntBin)
  have hr' := snd GridSampleInput.enc (encList encIntBin)
  have hdim := GridSampleInput.enc_dim_polyTime hinp
  have hqZ := intBin_natCast.comp (GridSampleInput.enc_modulus_polyTime hinp)
  let rhsFn (p : GridSampleInput × List ℤ) :=
    (List.range p.1.dim).map fun i => Rat.divInt (-(p.2.getD i 0)) (p.1.modulus : ℤ)
  have hnegr' :=
    intBin_neg.comp (listGetDWithInput (hr'.comp (fst encGR encUnary)) (snd encGR encUnary) 0)
  have hbk := computableInPolyTime_solveFloorMul hdim (GridSampleInput.enc_basis_polyTime hinp) <|
    mapWithInput
      (f := fun (p : GridSampleInput × List ℤ) i => Rat.divInt (-(p.2.getD i 0)) (p.1.modulus : ℤ))
      (unary_range' hdim) (rat_divInt' hnegr' (hqZ.comp (fst encGR encUnary)))
  have hbkEntry := listGetDWithInput (hbk.comp (fst encGR encUnary)) (snd encGR encUnary) 0
  have hred : ComputableInPolyTime
      (fun p : GridSampleInput × List ℤ => gridReduceInt p.1.dim p.1.modulus p.1.basis p.2)
      encGR (encProd (encList encIntBin) (encList encIntBin)) :=
    (mapWithInput
      (f := fun p i =>
        -(p.2.getD i 0) - (p.1.modulus : ℤ) * (solveFloorMul p.1.dim p.1.basis (rhsFn p)).getD i 0)
      (unary_range' hdim)
      (intBin_sub' hnegr' (intBin_mul' (hqZ.comp (fst encGR encUnary)) hbkEntry))).prod
    (mapWithInput (f := fun p i => -((solveFloorMul p.1.dim p.1.basis (rhsFn p)).getD i 0))
      (unary_range' hdim) (intBin_neg.comp hbkEntry))
  have hsamp : IsPPTOn GridSampleInput.enc (encList encIntBin)
      (fun inp => (List.range inp.dim).mapM fun i => sampleZ (gridCoordInput inp i)) :=
    IsPPTOn.mapMWith (element := encUnary)
      (isPPTOn_sampleZ.preprocess computableInPolyTime_gridCoordInput)
      (unary_range' (GridSampleInput.enc_dim_polyTime (id' (encIn := GridSampleInput.enc))))
  unfold sampleGridGaussian
  exact hsamp.bind_with
    (second := fun inp r' => pure (gridReduceInt inp.dim inp.modulus inp.basis r')) hred.isPPTOn

/-- `CloseTo` bound for `sampleGridGaussian` against `PMF.piFin` of 1-D discrete Gaussians at
width `q * √sSq` and centers `q * t_i`, pushed forward by `gridReduceInt`. -/
theorem closeTo_eval_sampleGridGaussian_pi
    (inp : GridSampleInput) (hsSq : 0 < inp.sSq) (hq : 0 < inp.modulus)
    (hqs1 : 1 ≤ (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hdual : ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
      (1 / ((inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))) 0 - 1 ≤ ε)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleGridGaussian inp))
      ((PMF.piFin fun i : Fin inp.dim =>
          discreteGaussianInt ((inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))
            (by positivity) ((inp.modulus : ℝ) * (inp.target.getD i.val 0 : ℝ))).map
        fun r => gridReduceInt inp.dim inp.modulus inp.basis (List.ofFn r))
      (ENNReal.ofReal ((inp.dim : ℝ) *
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))))) := by
  set qs := (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ)
  have hqs_pos : 0 < qs := by positivity
  set Δ := (1 - 1 / (16 * (2 * (inp.tail : ℝ) + 6))) ^ inp.maxTrials
      + (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec
      + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))
  have hcoord (i : Fin inp.dim) :
      CloseTo (ProbComp.eval (sampleZ (gridCoordInput inp i.val)))
        (discreteGaussianInt qs hqs_pos ((inp.modulus : ℝ) * (inp.target.getD i.val 0 : ℝ)))
        (ENNReal.ofReal Δ) := by
    have hq_pos_q : (0 : ℚ) < (inp.modulus : ℚ) := by exact_mod_cast hq
    have hsSq' : 0 < (gridCoordInput inp i.val).sSq := mul_pos (sq_pos_of_pos hq_pos_q) hsSq
    have hsqrt_eq : Real.sqrt (((gridCoordInput inp i.val).sSq : ℚ) : ℝ) = qs := by
      dsimp only [gridCoordInput, qs]
      push_cast
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hcenter_eq : ((gridCoordInput inp i.val).center : ℝ) =
        (inp.modulus : ℝ) * (inp.target.getD i.val 0 : ℝ) := by
      dsimp only [gridCoordInput]
      push_cast
      rfl
    have h := closeTo_eval_sampleZ_discreteGaussian (gridCoordInput inp i.val) hsSq'
      (by rwa [hsqrt_eq]) ht hε0 hε (by rwa [hsqrt_eq]) hprec
    have hdg : discreteGaussianInt (Real.sqrt (((gridCoordInput inp i.val).sSq : ℚ) : ℝ))
        (by positivity) ((gridCoordInput inp i.val).center : ℝ) =
        discreteGaussianInt qs hqs_pos ((inp.modulus : ℝ) * (inp.target.getD i.val 0 : ℝ)) := by
      congr 1
    rwa [hdg] at h
  have hpi := CloseTo.piFin hcoord
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  unfold sampleGridGaussian
  rw [bind_pure_comp, ProbComp.eval_map, ProbComp.eval_mapM_range, PMF.map_comp]
  exact hpi.map _

/-- Smoothing-parameter (`η_ε(ℤ) ≤ q · √sSq`) form of `closeTo_eval_sampleGridGaussian_pi`. -/
theorem closeTo_eval_sampleGridGaussian_pi_of_smoothingParameter_le
    (inp : GridSampleInput) (hsSq : 0 < inp.sSq) (hq : 0 < inp.modulus)
    (hqs1 : 1 ≤ (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter intLatticeReal ε ≤
      (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleGridGaussian inp))
      ((PMF.piFin fun i : Fin inp.dim =>
          discreteGaussianInt ((inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))
            (by positivity) ((inp.modulus : ℝ) * (inp.target.getD i.val 0 : ℝ))).map
        fun r => gridReduceInt inp.dim inp.modulus inp.basis (List.ofFn r))
      (ENNReal.ofReal ((inp.dim : ℝ) *
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))))) :=
  closeTo_eval_sampleGridGaussian_pi inp hsSq hq hqs1 ht hε.le hε_le
    ((ZLattice.smoothingParameter_le_iff intLatticeReal (by positivity) hε).mp hη) hprec

/-- Every output pair in the support of `sampleGridGaussian inp` is the exact `gridReduceInt`
image of some length-`inp.dim` integer vector. -/
theorem mem_support_sampleGridGaussian (inp : GridSampleInput) {p : List ℤ × List ℤ}
    (hp : p ∈ (ProbComp.eval (sampleGridGaussian inp)).support) :
    ∃ r' : List ℤ, r'.length = inp.dim ∧
      p = gridReduceInt inp.dim inp.modulus inp.basis r' := by
  unfold sampleGridGaussian at hp
  rw [bind_pure_comp, ProbComp.eval_map, ProbComp.eval_mapM_range, PMF.map_comp] at hp
  obtain ⟨r, _, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact ⟨List.ofFn r, List.length_ofFn, hr.symm⟩

/-! ### 3. Strict-PPT HNF-free quotient sampler (`sampleQuotientModS`) -/

/-- Input specification for the HNF-free quotient sampler `sampleQuotientModS`. -/
structure QuotientSampleInput where
  /-- Ambient lattice dimension `n`. -/
  dim : ℕ
  /-- Basis matrix `B` of the outer lattice `L(B)`. -/
  basis : IntTable
  /-- Basis matrix `S` of the sublattice `L(S) ⊆ L(B)`. -/
  sublattice : IntTable
  /-- Extra random bits per coordinate above `Nat.clog 2 D`. -/
  extraBits : ℕ
  deriving DecidableEq, Repr

namespace QuotientSampleInput

/-- Framing encoding of `QuotientSampleInput`. -/
enc_structure enc : QuotientSampleInput where
  dim : encUnary, basis : IntTable.enc, sublattice : IntTable.enc, extraBits : encUnary

end QuotientSampleInput

open scoped QuotientSampleInput
attribute [local irreducible] QuotientSampleInput.enc

/-- Integer quotient index `D = |det S| / |det B|` computed via staged Bird determinants. -/
def quotientIndex (B S : IntTable) : ℕ :=
  (Cslib.Circuits.Rational.detRows S.rows).natAbs /
    (Cslib.Circuits.Rational.detRows B.rows).natAbs

@[local fun_prop]
private theorem computableInPolyTime_intTableRows :
    ComputableInPolyTime (Cslib.RowTable.rows : IntTable → _) IntTable.enc Cslib.encIntTable :=
  IntTable.enc_rows_polyTime (ComputableInPolyTime.id' (encIn := IntTable.enc))

@[local fun_prop]
private theorem computableInPolyTime_quotientIndex :
    ComputableInPolyTime (fun p : IntTable × IntTable => quotientIndex p.1 p.2)
      (encProd IntTable.enc IntTable.enc) encNat := by
  open ComputableInPolyTime in
  exact binary_div'
    (intBin_natAbs.comp (Cslib.Circuits.Rational.detRows_polytime.comp
      (IntTable.enc_rows_polyTime (snd _ _))))
    (intBin_natAbs.comp (Cslib.Circuits.Rational.detRows_polytime.comp
      (IntTable.enc_rows_polyTime (fst _ _))))

/-- Exact integer quotient representative reduction: given `x ∈ ℕ^dim`, computes `v0 = B *ᵥ x` via
`intTableMulVec`, `sk = solveFloorMul dim S v0`, and returns `v0 - sk`. -/
def quotientReduceInt (dim : ℕ) (B S : IntTable) (x : List ℕ) : List ℤ :=
  let v0 : List ℤ := intTableMulVec B (x.map (Nat.cast : ℕ → ℤ))
  let rhs : List ℚ := (List.range dim).map fun i => (v0.getD i 0 : ℚ)
  let sk : List ℤ := solveFloorMul dim S rhs
  (List.range dim).map fun i => v0.getD i 0 - sk.getD i 0

/-- HNF-free strict-PPT quotient sampler for `L(B) ∩ P(S)`. Returns `0` if `D = 0`. -/
noncomputable def sampleQuotientModS (inp : QuotientSampleInput) : ProbComp (List ℤ) :=
  let D := quotientIndex inp.basis inp.sublattice
  let width := if D = 0 then 0 else Nat.clog 2 D + inp.extraBits
  do
    let coords ← (List.range inp.dim).mapM fun _ => sampleModNat width D
    pure (if D = 0 then List.replicate inp.dim 0
      else quotientReduceInt inp.dim inp.basis inp.sublattice coords)

attribute [local irreducible] sampleModNat solveFloorMul quotientIndex in
/-- Strict-PPT certificate for `sampleQuotientModS`. -/
theorem isPPTOn_sampleQuotientModS :
    IsPPTOn QuotientSampleInput.enc (encList encIntBin) sampleQuotientModS := by
  open ComputableInPolyTime in
  let encQ := QuotientSampleInput.enc
  let encQC := encProd encQ (encList encNat)
  have hid := id' (encIn := encQ)
  have hD0 := computableInPolyTime_quotientIndex.comp
    ((QuotientSampleInput.enc_basis_polyTime hid).prod
      (QuotientSampleInput.enc_sublattice_polyTime hid))
  have hwidth0 := ite_decide (decide_eq' hD0 (const 0)) (const 0)
    (unary_add' (binary_clog_two.comp hD0) (QuotientSampleInput.enc_extraBits_polyTime hid))
  have hinp := fst encQ (encList encNat)
  have hdim := QuotientSampleInput.enc_dim_polyTime hinp
  have hv0 := computableInPolyTime_intTableMulVec.comp
    ((QuotientSampleInput.enc_basis_polyTime hinp).prod
      ((map intBin_natCast).comp (snd encQ (encList encNat))))
  let v0Fn (p : QuotientSampleInput × List ℕ) :=
    intTableMulVec p.1.basis (p.2.map (Nat.cast : ℕ → ℤ))
  have hsk :=
    computableInPolyTime_solveFloorMul hdim (QuotientSampleInput.enc_sublattice_polyTime hinp) <|
    mapWithInput (f := fun p i => ((v0Fn p).getD i 0 : ℚ)) (unary_range' hdim)
      (rat_intCast.comp (listGetDWithInput (hv0.comp (fst encQC encUnary)) (snd encQC encUnary) 0))
  have hred : ComputableInPolyTime
      (fun p : QuotientSampleInput × List ℕ =>
        quotientReduceInt p.1.dim p.1.basis p.1.sublattice p.2)
      encQC (encList encIntBin) :=
    mapWithInput (f := fun p i => (v0Fn p).getD i 0 -
        (solveFloorMul p.1.dim p.1.sublattice
          ((List.range p.1.dim).map fun j => ((v0Fn p).getD j 0 : ℚ))).getD i 0)
      (unary_range' hdim) (intBin_sub'
        (listGetDWithInput (hv0.comp (fst encQC encUnary)) (snd encQC encUnary) 0)
        (listGetDWithInput (hsk.comp (fst encQC encUnary)) (snd encQC encUnary) 0))
  have hsamp : IsPPTOn encQ (encList encNat)
      (fun inp => (List.range inp.dim).mapM fun _ => sampleModNat
        (if quotientIndex inp.basis inp.sublattice = 0 then 0
          else Nat.clog 2 (quotientIndex inp.basis inp.sublattice) + inp.extraBits)
        (quotientIndex inp.basis inp.sublattice)) :=
    IsPPTOn.mapMWith (element := encUnary)
      (isPPTOn_sampleModNat (hwidth0.comp (fst encQ encUnary)) (hD0.comp (fst encQ encUnary)))
      (unary_range' (QuotientSampleInput.enc_dim_polyTime hid))
  unfold sampleQuotientModS
  exact hsamp.bind_with
    (second := fun inp coords => pure (if quotientIndex inp.basis inp.sublattice = 0
      then List.replicate inp.dim 0 else quotientReduceInt inp.dim inp.basis inp.sublattice coords))
    (ite_decide (decide_eq' (hD0.comp hinp) (const 0)) (replicate hdim (const 0)) hred).isPPTOn

/-- `sampleModNat (Nat.clog 2 D + extraBits) D` read in `ZMod D` is within `1 / 2 ^ extraBits`
of `PMF.uniformOfFintype (ZMod D)` in `CloseTo`. -/
theorem closeTo_eval_sampleModNat_clog_add_zmod (extraBits D : ℕ) [NeZero D] :
    CloseTo
      ((ProbComp.eval (sampleModNat (Nat.clog 2 D + extraBits) D)).map
        (Nat.cast : ℕ → ZMod D))
      (PMF.uniformOfFintype (ZMod D))
      (1 / 2 ^ extraBits) := by
  refine (closeTo_uniform_sampleModNat (Nat.clog 2 D + extraBits) D).symm.mono ?_
  have hDle : (D : ℝ≥0∞) ≤ 2 ^ Nat.clog 2 D := by
    exact_mod_cast Nat.le_pow_clog (by omega) D
  rw [pow_add]
  calc
    (D : ℝ≥0∞) / (2 ^ Nat.clog 2 D * 2 ^ extraBits) ≤
        (2 ^ Nat.clog 2 D) / (2 ^ Nat.clog 2 D * 2 ^ extraBits) :=
      ENNReal.div_le_div_right hDle _
    _ = 1 / 2 ^ extraBits := by
      conv_lhs =>
        arg 1
        rw [← mul_one ((2 : ℝ≥0∞) ^ Nat.clog 2 D)]
      rw [ENNReal.mul_div_mul_left 1 (2 ^ extraBits) (by positivity) (by simp)]

/-- `CloseTo` bound for `sampleQuotientModS` against `PMF.piFin` of `uniformOfFintype (ZMod D)`
pushed forward by `quotientReduceInt`. -/
theorem closeTo_eval_sampleQuotientModS_pi (inp : QuotientSampleInput)
    (hDpos : 0 < quotientIndex inp.basis inp.sublattice) :
    let D := quotientIndex inp.basis inp.sublattice
    letI : NeZero D := ⟨hDpos.ne'⟩
    CloseTo (ProbComp.eval (sampleQuotientModS inp))
      ((PMF.piFin fun _ : Fin inp.dim => PMF.uniformOfFintype (ZMod D)).map
        fun z => quotientReduceInt inp.dim inp.basis inp.sublattice
          (List.ofFn fun i => (z i).val))
      ((inp.dim : ℝ≥0∞) / 2 ^ inp.extraBits) := by
  dsimp only
  set D := quotientIndex inp.basis inp.sublattice
  have : NeZero D := ⟨hDpos.ne'⟩
  set width := Nat.clog 2 D + inp.extraBits
  have hpi := CloseTo.piFin fun _ : Fin inp.dim =>
    closeTo_eval_sampleModNat_clog_add_zmod inp.extraBits D
  rw [mul_one_div] at hpi
  have heval : ProbComp.eval (sampleQuotientModS inp) =
      (PMF.piFin fun _ : Fin inp.dim =>
        (ProbComp.eval (sampleModNat width D)).map (Nat.cast : ℕ → ZMod D)).map
        fun z => quotientReduceInt inp.dim inp.basis inp.sublattice
          (List.ofFn fun i => (z i).val) := by
    rw [PMF.piFin_map (p := fun _ : Fin inp.dim => ProbComp.eval (sampleModNat width D))
      (g := fun _ => (Nat.cast : ℕ → ZMod D)), PMF.map_comp]
    have hprog : sampleQuotientModS inp = (do
        let coords ← (List.range inp.dim).mapM fun _ => sampleModNat width D
        pure (quotientReduceInt inp.dim inp.basis inp.sublattice coords)) := by
      unfold sampleQuotientModS
      simp only [show quotientIndex inp.basis inp.sublattice ≠ 0 from hDpos.ne', ↓reduceIte]
      rfl
    rw [hprog, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_mapM_range, PMF.map_comp]
    apply PMF.map_congr_on_support
    intro r hr
    simp only [Function.comp_apply]
    refine congrArg _ (List.ext_getElem (by simp only [List.length_ofFn]) fun i hi _ => ?_)
    simp only [List.getElem_ofFn]
    have hri := (PMF.mem_support_piFin_iff _ _).mp hr ⟨i, by simpa only [List.length_ofFn] using hi⟩
    rw [sampleModNat, ProbComp.eval_map] at hri
    obtain ⟨n, _, hn⟩ := (PMF.mem_support_map_iff _ _ _).mp hri
    exact (ZMod.val_natCast_of_lt (hn ▸ Nat.mod_lt n hDpos)).symm
  rw [heval]
  exact hpi.map _

/-- Every vector in the support of `sampleQuotientModS inp` is either the zero fallback (when
`quotientIndex = 0`) or the exact `quotientReduceInt` image of some length-`inp.dim` list. -/
theorem mem_support_sampleQuotientModS (inp : QuotientSampleInput) {v : List ℤ}
    (hv : v ∈ (ProbComp.eval (sampleQuotientModS inp)).support) :
    v = List.replicate inp.dim 0 ∨
      ∃ x : List ℕ, x.length = inp.dim ∧
        v = quotientReduceInt inp.dim inp.basis inp.sublattice x := by
  unfold sampleQuotientModS at hv
  dsimp only at hv
  rw [bind_pure_comp, ProbComp.eval_map, ProbComp.eval_mapM_range, PMF.map_comp] at hv
  obtain ⟨r, _, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
  by_cases hD : quotientIndex inp.basis inp.sublattice = 0
  · left
    simpa [hD] using hr.symm
  · right
    exact ⟨List.ofFn r, List.length_ofFn, by simpa [hD] using hr.symm⟩

/-! ### 4. Exact `IntTable.toMatrix` / `WellFormed` specifications -/

/-- Coordinatewise matrix specification of `intTableMulVec`: for any square `IntTable` `T`
representing `B : Matrix (Fin n) (Fin n) ℤ`, `(intTableMulVec T v).getD i 0 = (B *ᵥ v) i`. -/
theorem intTableMulVec_getD {n : ℕ} (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (v : List ℤ) (i : Fin n) :
    (intTableMulVec T v).getD i.val 0 =
      (B *ᵥ fun j : Fin n => v.getD j.val 0) i := by
  unfold intTableMulVec
  have hi : i.val < ((List.range T.numRows).map fun r =>
      ListMatrix.dotProduct T.numCols (T.rows.getD r []) v).length := by
    simp only [List.length_map, List.length_range, hrows]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range, hcols,
    ListMatrix.dotProduct_eq]
  simp only [Matrix.mulVec, dotProduct, ofList_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hentry : (T.rows.getD i.val []).getD j.val 0 = B i j := hmat i j
  rw [hentry]

/-- Exact real-cast specification of `ratSolve` on a square invertible `IntTable`: for any `T`
representing `B : Matrix (Fin n) (Fin n) ℤ` with `B.det ≠ 0`, `ratSolve` returns a solution whose
real cast equals `(B_ℝ)⁻¹ *ᵥ rhs` coordinatewise (regardless of the `.getD` fallback). -/
theorem ratSolve_intTable_real_spec {n : ℕ} (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (rhs : List ℚ) (fallback : List ℚ) (i : Fin n) :
    (((ratSolve ⟨T.map (Int.cast : ℤ → ℚ), rhs⟩).solution.getD fallback).getD i.val 0 : ℝ) =
      ((B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun k : Fin n => (rhs.getD k.val 0 : ℝ)) i := by
  rcases T with ⟨nr, nc, rows⟩
  dsimp only at hrows hcols
  cases hrows
  cases hcols
  let T : IntTable := ⟨n, n, rows⟩
  let M : RatTable := T.map (Int.cast : ℤ → ℚ)
  let sys : LinearSystemInput := ⟨M, rhs⟩
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map Int.cast
  let BR : Matrix (Fin n) (Fin n) ℝ := B.map Int.cast
  have hM_eq : M.toMatrix = BQ := Matrix.ext fun r j => by
    rw [Cslib.RowTable.toMatrix_apply,
      Cslib.RowTable.entry_map (Int.cast : ℤ → ℚ) Int.cast_zero, hmat r j]
    rfl
  have hBQ_det : BQ.det ≠ 0 := by
    have hdet : BQ.det = (B.det : ℚ) := ((Int.castRingHom ℚ).map_det B).symm
    exact hdet.symm ▸ Int.cast_ne_zero.mpr hB
  let bQ : Fin n → ℚ := fun k => rhs.getD k.val 0
  let ξQ : Fin n → ℚ := BQ⁻¹ *ᵥ bQ
  have h1 : BQ *ᵥ ξQ = bQ := by
    dsimp only [ξQ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv BQ (isUnit_iff_ne_zero.mpr hBQ_det),
      Matrix.one_mulVec]
  have hcons : ∃ x : Fin M.numCols → ℚ,
      M.toMatrix *ᵥ x = fun r : Fin M.numRows => rhs.getD r.val 0 :=
    ⟨ξQ, (congrArg (· *ᵥ ξQ) hM_eq).trans h1⟩
  have hspec := ratSolve_spec sys
  obtain ⟨sol, hsol⟩ := Option.ne_none_iff_exists'.mp fun hnone => hspec.right.mp hnone hcons
  have ⟨_, hsol_eq⟩ := hspec.left sol hsol
  change (((ratSolve sys).solution.getD fallback).getD i.val 0 : ℝ) = _
  rw [hsol, Option.getD_some]
  have hmul_eq : BR *ᵥ (fun j : Fin n => (sol.getD j.val 0 : ℝ)) =
      fun k : Fin n => (rhs.getD k.val 0 : ℝ) := funext fun k => by
    have hk_q : (BQ *ᵥ fun j : Fin n => sol.getD j.val 0) k = rhs.getD k.val 0 :=
      hM_eq ▸ congrFun hsol_eq k
    simpa only [BQ, BR, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_intCast] using congrArg (Rat.cast : ℚ → ℝ) hk_q
  have h1 := congrFun (congrArg (BR⁻¹ *ᵥ ·) hmul_eq) i
  rwa [Matrix.mulVec_mulVec, matR_inv_mul hB, Matrix.one_mulVec] at h1

/-- Exact matrix specification of `solveFloorMul`: for any square invertible `IntTable` `T`
representing `B : Matrix (Fin n) (Fin n) ℤ`, `solveFloorMul n T rhs` equals
`B *ᵥ ⌊(B_ℝ)⁻¹ *ᵥ rhs⌋` coordinatewise. -/
theorem solveFloorMul_spec {n : ℕ} (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (rhs : List ℚ) (i : Fin n) :
    (solveFloorMul n T rhs).getD i.val 0 =
      (B *ᵥ fun j : Fin n =>
        Int.floor (((B.map Int.cast : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ
          fun k : Fin n => (rhs.getD k.val 0 : ℝ)) j)) i := by
  unfold solveFloorMul
  rw [intTableMulVec_getD T B hrows hcols hmat _ i]
  congr 1
  funext j
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using j.isLt),
    List.getElem_map, List.getElem_range,
    show (((ratSolve ⟨T.map (Int.cast : ℤ → ℚ), rhs⟩).solution.getD
          (List.replicate n 0)).getD j.val 0).floor =
      Int.floor (((ratSolve ⟨T.map (Int.cast : ℤ → ℚ), rhs⟩).solution.getD
        (List.replicate n 0)).getD j.val 0) from rfl,
    ← Rat.floor_cast (α := ℝ)]
  exact congrArg Int.floor
    (ratSolve_intTable_real_spec T B hrows hcols hmat hB rhs (List.replicate n 0) j)

/-- Exact determinant-index specification of `quotientIndex`: for well-formed square `IntTable`s
representing `B, S : Matrix (Fin n) (Fin n) ℤ` with `B.det ≠ 0` and `intLattice S ≤ intLattice B`,
`quotientIndex TB TS = (S.det / B.det).natAbs`. -/
theorem quotientIndex_eq_natAbs_div_det {n : ℕ} (TB TS : IntTable)
    (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBwf : TB.WellFormed) (hSwf : TS.WellFormed)
    (hBrows : TB.numRows = n) (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hB : B.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    quotientIndex TB TS = (S.det / B.det).natAbs := by
  have hdetB : Cslib.Circuits.Rational.detRows TB.rows = B.det :=
    Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry B (hBwf.1.trans hBrows) hBmat
  have hdetS : Cslib.Circuits.Rational.detRows TS.rows = S.det :=
    Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry S (hSwf.1.trans hSrows) hSmat
  have hdet_mul : S.det = B.det * (sublatticeMat B S hSB).det := by
    rw [← Matrix.det_mul, mul_sublatticeMat]
  unfold quotientIndex
  rw [hdetB, hdetS, hdet_mul, Int.natAbs_mul,
    Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr hB),
    Int.mul_ediv_cancel_left _ hB]

private theorem sub_solveFloorMul_eq_modParallelepiped {n : ℕ} (T : IntTable)
    (B : Matrix (Fin n) (Fin n) ℤ) (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j) (hB : B.det ≠ 0)
    (rhs : List ℚ) (xVec : EuclideanSpace ℝ (Fin n))
    (hrhs : ∀ k : Fin n, (rhs.getD k.val 0 : ℝ) = xVec k) (i : Fin n) :
    xVec i - ((solveFloorMul n T rhs).getD i.val 0 : ℝ) = modParallelepiped B xVec i := by
  let BR : Matrix (Fin n) (Fin n) ℝ := B.map Int.cast
  have hbk_real : ((solveFloorMul n T rhs).getD i.val 0 : ℝ) =
      (BR *ᵥ fun j : Fin n => (Int.floor ((BR⁻¹ *ᵥ WithLp.ofLp xVec) j) : ℝ)) i := by
    rw [solveFloorMul_spec T B hrows hcols hmat hB rhs i, funext hrhs]
    simp only [BR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [hbk_real, show xVec i = (BR *ᵥ (BR⁻¹ *ᵥ WithLp.ofLp xVec)) i by
      rw [Matrix.mulVec_mulVec, matR_mul_inv hB, Matrix.one_mulVec],
    ← Pi.sub_apply, ← Matrix.mulVec_sub]
  rfl

/-- Exact geometric specification of `gridReduceInt` against `modParallelepiped` and
`intLattice`: for invertible `B` and `0 < q`, `(u, y)` from `gridReduceInt n q T r'` satisfies
`u / q = (-r' / q) mod P(B)` and `y = r' / q + u / q ∈ intLattice B`. -/
theorem gridReduceInt_spec {n q : ℕ} (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hq : 0 < q) (r' : List ℤ) :
    let p := gridReduceInt n q T r'
    let rVec : EuclideanSpace ℝ (Fin n) :=
      ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i : Fin n => (r'.getD i.val 0 : ℝ))
    let uVec : EuclideanSpace ℝ (Fin n) :=
      ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i : Fin n => (p.1.getD i.val 0 : ℝ))
    let yVec : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i : Fin n => (p.2.getD i.val 0 : ℝ))
    p.1.length = n ∧ p.2.length = n ∧
      uVec = modParallelepiped B (-rVec) ∧
      yVec = rVec + uVec ∧
      yVec ∈ intLattice B := by
  intro p rVec uVec yVec
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let rhs : List ℚ := (List.range n).map fun i => Rat.divInt (-(r'.getD i 0)) (q : ℤ)
  have hrhs_real (k : Fin n) : (rhs.getD k.val 0 : ℝ) = (-rVec) k := by
    rw [List.getD_eq_getElem _ _
        (by simpa only [rhs, List.length_map, List.length_range] using k.isLt),
      List.getElem_map, List.getElem_range, Rat.divInt_eq_div]
    push_cast
    change -(r'.getD k.val 0 : ℝ) / (q : ℝ) = -((q : ℝ)⁻¹ * (r'.getD k.val 0 : ℝ))
    ring
  have hp1_len : p.1.length = n := by
    simp only [p, gridReduceInt, List.length_map, List.length_range]
  have hp2_len : p.2.length = n := by
    simp only [p, gridReduceInt, List.length_map, List.length_range]
  have hu_coord (i : Fin n) : p.1.getD i.val 0 =
      -(r'.getD i.val 0) - (q : ℤ) * (solveFloorMul n T rhs).getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ (hp1_len.symm ▸ i.isLt)]
    simp only [p, gridReduceInt, rhs, List.getElem_map, List.getElem_range]
  have hy_coord (i : Fin n) : p.2.getD i.val 0 = -((solveFloorMul n T rhs).getD i.val 0) := by
    rw [List.getD_eq_getElem _ _ (hp2_len.symm ▸ i.isLt)]
    simp only [p, gridReduceInt, rhs, List.getElem_map, List.getElem_range]
  refine ⟨hp1_len, hp2_len, PiLp.ext fun i => ?_, PiLp.ext fun i => ?_,
    (mem_intLattice_iff _ _).mpr ?_⟩
  · rw [← sub_solveFloorMul_eq_modParallelepiped T B hrows hcols hmat hB rhs (-rVec) hrhs_real i]
    change (q : ℝ)⁻¹ * (p.1.getD i.val 0 : ℝ) = -((q : ℝ)⁻¹ * (r'.getD i.val 0 : ℝ)) - _
    rw [hu_coord i]
    push_cast
    field_simp [hq0]
  · change (p.2.getD i.val 0 : ℝ) =
      (q : ℝ)⁻¹ * (r'.getD i.val 0 : ℝ) + (q : ℝ)⁻¹ * (p.1.getD i.val 0 : ℝ)
    rw [hy_coord i, hu_coord i]
    push_cast
    field_simp [hq0]
    ring
  · refine ⟨fun j => -(Int.floor (((B.map Int.cast : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ
        fun k : Fin n => (rhs.getD k.val 0 : ℝ)) j)), PiLp.ext fun i => ?_⟩
    change (p.2.getD i.val 0 : ℝ) = _
    rw [hy_coord i, solveFloorMul_spec T B hrows hcols hmat hB rhs i]
    simp only [Matrix.mulVec, dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, mul_neg,
      Finset.sum_neg_distrib]

/-- Exact geometric specification of `quotientReduceInt` against `MR07Core.modParallelepiped`:
for `B = TB.toMatrix` and invertible `S = TS.toMatrix`, `v = quotientReduceInt n TB TS x`
has length `n` and equals `modParallelepiped S (B *ᵥ x)`. -/
theorem quotientReduceInt_spec {n : ℕ} (TB TS : IntTable) (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBrows : TB.numRows = n) (hBcols : TB.numCols = n)
    (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hScols : TS.numCols = n)
    (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hS : S.det ≠ 0) (x : List ℕ) :
    let v := quotientReduceInt n TB TS x
    v.length = n ∧
      WithLp.toLp 2 (fun i : Fin n => (v.getD i.val 0 : ℝ)) =
        modParallelepiped S
          (WithLp.toLp 2 (fun i : Fin n =>
            ((B *ᵥ fun j : Fin n => (x.getD j.val 0 : ℤ)) i : ℝ))) := by
  intro v
  have hv_len : v.length = n := by
    simp only [v, quotientReduceInt, List.length_map, List.length_range]
  let v0 : List ℤ := intTableMulVec TB (x.map (Nat.cast : ℕ → ℤ))
  have hv0_coord (i : Fin n) :
      v0.getD i.val 0 = (B *ᵥ fun j : Fin n => (x.getD j.val 0 : ℤ)) i := by
    rw [intTableMulVec_getD TB B hBrows hBcols hBmat _ i]
    congr 1
    funext j
    by_cases hj : j.val < x.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.not_lt.mp hj), Option.map_none, Option.getD_none, Nat.cast_zero]
  let rhs : List ℚ := (List.range n).map fun i => (v0.getD i 0 : ℚ)
  let xVec : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n => ((B *ᵥ fun j : Fin n => (x.getD j.val 0 : ℤ)) i : ℝ))
  have hrhs_real (k : Fin n) : (rhs.getD k.val 0 : ℝ) = xVec k := by
    rw [List.getD_eq_getElem _ _
        (by simpa only [rhs, List.length_map, List.length_range] using k.isLt),
      List.getElem_map, List.getElem_range]
    simpa only [Rat.cast_intCast] using congrArg (Int.cast : ℤ → ℝ) (hv0_coord k)
  refine ⟨hv_len, PiLp.ext fun i => ?_⟩
  rw [← sub_solveFloorMul_eq_modParallelepiped TS S hSrows hScols hSmat hS rhs xVec hrhs_real i]
  change (v.getD i.val 0 : ℝ) = ((B *ᵥ fun j : Fin n => (x.getD j.val 0 : ℤ)) i : ℝ) - _
  rw [List.getD_eq_getElem _ _ (hv_len.symm ▸ i.isLt)]
  simp only [v, quotientReduceInt, v0, rhs, List.getElem_map, List.getElem_range, Int.cast_sub,
    hv0_coord i]

/-! ### 5. Typed-law bridges to `MR07Core.idealGridSample` and `SublatticeQuot` -/

private theorem getD_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  have hi : i.val < (List.ofFn f).length := by simp [i.isLt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_ofFn]

private theorem list_ofFn_getD_eq {α : Type*} {n : ℕ} {l : List α} (hl : l.length = n) (d : α) :
    List.ofFn (fun i : Fin n => l.getD i.val d) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i hi _
  have hi' : i < l.length := by simpa [hl] using hi
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    Option.getD_some]

/-! #### 5.1 Discrete-grid Gaussian sampler ↔ `MR07.idealGridSample` -/

/-- Bijection identifying `Fin n → ℤ` with the fine grid lattice `G_q = (1 / q) ℤⁿ`. -/
noncomputable def gridEmbed (n q : ℕ) (hq : 0 < q) : (Fin n → ℤ) ≃ gridLattice n q :=
  Equiv.ofBijective
    (fun r' => ⟨((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i => (r' i : ℝ)),
      (mem_gridLattice_iff _).2 ⟨r', rfl⟩⟩)
    ⟨by
      intro a b hab
      have hqR : ((q : ℝ)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')
      have hvec : WithLp.toLp 2 (fun i => (a i : ℝ)) = WithLp.toLp 2 (fun i => (b i : ℝ)) :=
        smul_right_injective _ hqR (congrArg Subtype.val hab)
      funext i
      exact Int.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hvec),
     by
      intro x
      obtain ⟨r', hr'⟩ := (mem_gridLattice_iff x.val).1 x.property
      exact ⟨r', Subtype.ext hr'.symm⟩⟩

/-- Canonical injective encoding of a typed `GridRep B q × intLattice B` sample into
`List ℤ × List ℤ`. -/
noncomputable def gridPairToLists {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {q : ℕ} :
    GridRep B q × intLattice B → List ℤ × List ℤ
  | (g, y) => (List.ofFn g.val, List.ofFn fun i => Int.floor ((y : EuclideanSpace ℝ (Fin n)) i))

/-- The first list of `gridPairToLists gy` is the integer coordinate list of `gy.1`. -/
theorem gridPairToLists_fst {n q : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (gy : GridRep B q × intLattice B) :
    (gridPairToLists gy).1 = List.ofFn gy.1.val := by
  rfl

/-- The second list of `gridPairToLists gy` is the integer coordinate list of `gy.2`. -/
theorem gridPairToLists_snd {n q : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (gy : GridRep B q × intLattice B) :
    (gridPairToLists gy).2 =
      List.ofFn fun i => Int.floor ((gy.2 : EuclideanSpace ℝ (Fin n)) i) := by
  rfl

/-- The `i`-th entry of `(gridPairToLists gy).1` divided by `q` equals `gy.1.toVec i`. -/
theorem gridPairToLists_fst_getD_div {n q : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (gy : GridRep B q × intLattice B) (i : Fin n) :
    ((gridPairToLists gy).1.getD i.val 0 : ℝ) / (q : ℝ) = gy.1.toVec i := by
  simp only [gridPairToLists, getD_ofFn_eq, GridRep.toVec, PiLp.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- The `i`-th entry of `(gridPairToLists gy).2` casts to the `i`-th real coordinate of `gy.2`. -/
theorem gridPairToLists_snd_getD {n q : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (gy : GridRep B q × intLattice B) (i : Fin n) :
    ((gridPairToLists gy).2.getD i.val 0 : ℝ) = (gy.2 : EuclideanSpace ℝ (Fin n)) i := by
  obtain ⟨m, hm⟩ := (mem_intLattice_iff B gy.2.val).1 gy.2.property
  have hi : gy.2.val i = ((B *ᵥ m) i : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hm
  simp only [gridPairToLists, getD_ofFn_eq, hi, Int.floor_intCast]

/-- `gridPairToLists` is injective on `GridRep B q × intLattice B`. -/
theorem gridPairToLists_injective {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {q : ℕ} :
    Function.Injective (gridPairToLists (B := B) (q := q)) := by
  intro ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ h
  simp only [gridPairToLists, Prod.mk.injEq] at h
  refine Prod.ext (Subtype.ext (funext fun i => by
    simpa only [getD_ofFn_eq] using congrArg (fun l : List ℤ => l.getD i.val 0) h.1))
    (Subtype.ext (PiLp.ext fun i => ?_))
  obtain ⟨m₁, hm₁⟩ := (mem_intLattice_iff B y₁.val).1 y₁.property
  obtain ⟨m₂, hm₂⟩ := (mem_intLattice_iff B y₂.val).1 y₂.property
  have h1 : y₁.val i = ((B *ᵥ m₁) i : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hm₁
  have h2 : y₂.val i = ((B *ᵥ m₂) i : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hm₂
  have hfl : Int.floor (y₁.val i) = Int.floor (y₂.val i) := by
    simpa only [getD_ofFn_eq] using congrArg (fun l : List ℤ => l.getD i.val 0) h.2
  rw [h1, h2, Int.floor_intCast, Int.floor_intCast] at hfl
  rw [h1, h2, hfl]

/-- Left-inverse decoder from `List ℤ × List ℤ` to `GridRep B q × intLattice B`. -/
noncomputable def decodeGridPair {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) :
    List ℤ × List ℤ → GridRep B q × intLattice B :=
  Function.invFun (gridPairToLists (B := B) (q := q))

/-- `decodeGridPair` is a left inverse to `gridPairToLists`. -/
theorem decodeGridPair_gridPairToLists {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {q : ℕ}
    (p : GridRep B q × intLattice B) :
    decodeGridPair B q (gridPairToLists p) = p :=
  Function.leftInverse_invFun gridPairToLists_injective p

/-- Exact product factorization: `PMF.piFin` of 1-D integer discrete Gaussians at `(q · s, q · t_i)`
pushed through `gridEmbed` equals `ZLattice.discreteGaussian (gridLattice n q) s hs t`. -/
theorem piFin_discreteGaussianInt_map_gridEmbed {n q : ℕ} (hq : 0 < q)
    (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    let hqs : 0 < (q : ℝ) * s := mul_pos (Nat.cast_pos.mpr hq) hs
    (PMF.piFin fun i : Fin n => discreteGaussianInt ((q : ℝ) * s) hqs ((q : ℝ) * t i)).map
        (gridEmbed n q hq) =
      ZLattice.discreteGaussian (gridLattice n q) s hs t := by
  classical
  intro hqs
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hweight (r' : Fin n → ℤ) :
      ∏ i : Fin n, ProbabilityTheory.gaussianWeight ((q : ℝ) * s) ((r' i : ℝ) - (q : ℝ) * t i) =
        ProbabilityTheory.gaussianWeight s ((gridEmbed n q hq r').val - t) := by
    simp only [ProbabilityTheory.gaussianWeight, ← Real.exp_sum]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((gridEmbed n q hq r').val - t) i = ((r' i : ℝ) - (q : ℝ) * t i) / (q : ℝ) by
      change (q : ℝ)⁻¹ * (r' i : ℝ) - t i = _
      field_simp [hqR.ne'], Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp [hqR.ne', hs.ne']
  let Zprod : ℝ := ∏ i : Fin n, ZLattice.gaussianMass intLatticeReal ((q : ℝ) * s) ((q : ℝ) * t i)
  have hZprod_pos : 0 < Zprod :=
    Finset.prod_pos fun i _ => ZLattice.gaussianMass_pos intLatticeReal _ hqs _
  have hLHS_apply (x : gridLattice n q) :
      ((PMF.piFin fun i : Fin n => discreteGaussianInt ((q : ℝ) * s) hqs ((q : ℝ) * t i)).map
          (gridEmbed n q hq)) x =
        ENNReal.ofReal (ProbabilityTheory.gaussianWeight s (x.val - t)) / ENNReal.ofReal Zprod := by
    set r' := (gridEmbed n q hq).symm x
    rw [PMF.map_apply, tsum_eq_single r']
    · simp only [show x = gridEmbed n q hq r' from ((gridEmbed n q hq).apply_symm_apply x).symm,
        ↓reduceIte, PMF.piFin_apply]
      simp_rw [discreteGaussianInt_apply,
        ← ENNReal.ofReal_div_of_pos (ZLattice.gaussianMass_pos _ _ hqs _)]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => div_nonneg
          (ProbabilityTheory.gaussianWeight_pos _ _).le (ZLattice.gaussianMass_pos _ _ hqs _).le),
        Finset.prod_div_distrib, hweight r', ENNReal.ofReal_div_of_pos hZprod_pos]
    · exact fun r'' hr'' =>
        ite_eq_right fun heq => hr'' ((gridEmbed n q hq).symm_apply_eq.mpr heq).symm
  have hZ_of_pmf (p : PMF (gridLattice n q)) (Z : ℝ) (hZ : 0 < Z)
      (hp : ∀ x, p x =
        ENNReal.ofReal (ProbabilityTheory.gaussianWeight s (x.val - t)) / ENNReal.ofReal Z) :
      ∑' x : gridLattice n q,
        ENNReal.ofReal (ProbabilityTheory.gaussianWeight s (x.val - t)) = ENNReal.ofReal Z := by
    have hsum := PMF.tsum_coe p
    simp_rw [hp, div_eq_mul_inv, ENNReal.tsum_mul_right] at hsum
    have h' := congrArg (· * ENNReal.ofReal Z) hsum
    rwa [mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top,
      mul_one, one_mul] at h'
  have hZ_eq := (hZ_of_pmf _ Zprod hZprod_pos hLHS_apply).symm.trans
    (hZ_of_pmf _ _ (ZLattice.gaussianMass_pos (gridLattice n q) s hs t)
      (ZLattice.discreteGaussian_apply _ s hs t))
  exact PMF.ext fun x => by rw [hLHS_apply x, hZ_eq, ZLattice.discreteGaussian_apply]

/-- Build the typed `GridRep B q × intLattice B` witness from `gridReduceInt_spec` on any
`r' : List ℤ` (zero decoding loss). -/
theorem gridReduceInt_exists_gridRep {n q : ℕ} (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hq : 0 < q) (r' : List ℤ) :
    let rVec : EuclideanSpace ℝ (Fin n) :=
      ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2 (fun i : Fin n => (r'.getD i.val 0 : ℝ))
    ∃ gy : GridRep B q × intLattice B,
      gridReduceInt n q T r' = gridPairToLists gy ∧
        gy.1.toVec = modParallelepiped B (-rVec) ∧
        (gy.2 : EuclideanSpace ℝ (Fin n)) = rVec + gy.1.toVec := by
  intro rVec
  obtain ⟨hp1_len, hp2_len, hu_eq, hy_eq, hy_mem⟩ :=
    gridReduceInt_spec T B hrows hcols hmat hB hq r'
  set p := gridReduceInt n q T r'
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let u : Fin n → ℤ := fun i => p.1.getD i.val 0
  have hu_bound (i : Fin n) : |u i| ≤ (q : ℤ) * ∑ j : Fin n, |B i j| := by
    have h1 := modParallelepiped_abs_le B (-rVec) i
    rw [show modParallelepiped B (-rVec) i = (q : ℝ)⁻¹ * (u i : ℝ) from
        congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hu_eq.symm,
      abs_mul, abs_inv, abs_of_pos hqR, inv_mul_le_iff₀ hqR] at h1
    exact_mod_cast (by
      simpa only [Int.cast_abs, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h1 :
      (|u i| : ℝ) ≤ ((q : ℤ) * ∑ j : Fin n, |B i j| : ℤ))
  refine ⟨(⟨u, hu_bound, hu_eq.symm ▸ modParallelepiped_idemp hB (-rVec)⟩,
      ⟨WithLp.toLp 2 (fun i : Fin n => (p.2.getD i.val 0 : ℝ)), hy_mem⟩),
    Prod.ext (list_ofFn_getD_eq hp1_len 0).symm
      (((congrArg List.ofFn (funext fun i => Int.floor_intCast (p.2.getD i.val 0))).trans
        (list_ofFn_getD_eq hp2_len 0)).symm), hu_eq, hy_eq⟩

/-- Every output pair in the support of `sampleGridGaussian inp` encodes a valid
`GridRep B inp.modulus × intLattice B` recovered losslessly by `decodeGridPair`. -/
theorem mem_support_sampleGridGaussian_exists_gridRep (inp : GridSampleInput)
    (B : Matrix (Fin inp.dim) (Fin inp.dim) ℤ)
    (hrows : inp.basis.numRows = inp.dim) (hcols : inp.basis.numCols = inp.dim)
    (hmat : ∀ (i j : Fin inp.dim), inp.basis.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hq : 0 < inp.modulus) {p : List ℤ × List ℤ}
    (hp : p ∈ (ProbComp.eval (sampleGridGaussian inp)).support) :
    ∃ gy : GridRep B inp.modulus × intLattice B,
      p = gridPairToLists gy ∧ decodeGridPair B inp.modulus p = gy := by
  obtain ⟨r', _, rfl⟩ := mem_support_sampleGridGaussian inp hp
  obtain ⟨gy, hlist, _, _⟩ :=
    gridReduceInt_exists_gridRep inp.basis B hrows hcols hmat hB hq r'
  exact ⟨gy, hlist, hlist ▸ decodeGridPair_gridPairToLists gy⟩

/-- Exact target-law equality connecting `sampleGridGaussian`'s product-pushforward `PMF` to
`MR07Core.idealGridSample` pushed through `gridPairToLists`. -/
theorem map_gridReduceInt_piFin_eq_map_idealGridSample {n q : ℕ}
    (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hq : 0 < q) (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    let hqs : 0 < (q : ℝ) * s := mul_pos (Nat.cast_pos.mpr hq) hs
    (PMF.piFin fun i : Fin n => discreteGaussianInt ((q : ℝ) * s) hqs ((q : ℝ) * t i)).map
        (fun r => gridReduceInt n q T (List.ofFn r)) =
      (idealGridSample B hB q hq s hs t).map gridPairToLists := by
  classical
  intro hqs
  have hEx (r : gridLattice n q) : ∃ gy : GridRep B q × intLattice B,
      gridReduceInt n q T (List.ofFn ((gridEmbed n q hq).symm r)) = gridPairToLists gy ∧
        gy.1.toVec = modParallelepiped B (-r.val) ∧
        (gy.2 : EuclideanSpace ℝ (Fin n)) = r.val + gy.1.toVec := by
    have hr_eq : ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2
        (fun i : Fin n => ((List.ofFn ((gridEmbed n q hq).symm r)).getD i.val 0 : ℝ)) = r.val := by
      have h1 : ((q : ℝ)⁻¹ : ℝ) • WithLp.toLp 2
          (fun i : Fin n => (((gridEmbed n q hq).symm r) i : ℝ)) = r.val :=
        congrArg Subtype.val ((gridEmbed n q hq).apply_symm_apply r)
      convert h1 using 3
      ext i
      exact congrArg (Int.cast : ℤ → ℝ) (getD_ofFn_eq _ 0 i)
    simpa only [hr_eq] using gridReduceInt_exists_gridRep T B hrows hcols hmat hB hq
      (List.ofFn ((gridEmbed n q hq).symm r))
  choose f hf_list hf_fst hf_snd using hEx
  rw [idealGridSample_eq_map B hB q hq s hs t f hf_fst hf_snd,
    ← piFin_discreteGaussianInt_map_gridEmbed hq s hs t, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun r' => by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hf_list (gridEmbed n q hq r'))

private theorem closeTo_decodeGridPair_idealGridSample {n q : ℕ}
    (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hq : 0 < q) (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n))
    (μ : PMF (List ℤ × List ℤ)) {δ : ℝ≥0∞}
    (hclose :
      let hqs : 0 < (q : ℝ) * s := mul_pos (Nat.cast_pos.mpr hq) hs
      CloseTo μ
        ((PMF.piFin fun i : Fin n => discreteGaussianInt ((q : ℝ) * s) hqs ((q : ℝ) * t i)).map
          fun r => gridReduceInt n q T (List.ofFn r)) δ) :
    CloseTo (μ.map (decodeGridPair B q)) (idealGridSample B hB q hq s hs t) δ := by
  have h1 := hclose.map (decodeGridPair B q)
  rwa [map_gridReduceInt_piFin_eq_map_idealGridSample T B hrows hcols hmat hB hq s hs t,
    PMF.map_map_eq_self _ decodeGridPair_gridPairToLists] at h1

/-- `CloseTo` guarantee for `sampleGridGaussian` decoded into the typed
`GridRep B inp.modulus × intLattice B` law `idealGridSample`. -/
theorem closeTo_eval_sampleGridGaussian_idealGridSample
    (inp : GridSampleInput) (B : Matrix (Fin inp.dim) (Fin inp.dim) ℤ)
    (hrows : inp.basis.numRows = inp.dim) (hcols : inp.basis.numCols = inp.dim)
    (hmat : ∀ (i j : Fin inp.dim), inp.basis.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hsSq : 0 < inp.sSq) (hq : 0 < inp.modulus)
    (hqs1 : 1 ≤ (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hdual : ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
      (1 / ((inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))) 0 - 1 ≤ ε)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let tVec : EuclideanSpace ℝ (Fin inp.dim) :=
      WithLp.toLp 2 fun i : Fin inp.dim => (inp.target.getD i.val 0 : ℝ)
    CloseTo ((ProbComp.eval (sampleGridGaussian inp)).map (decodeGridPair B inp.modulus))
      (idealGridSample B hB inp.modulus hq (Real.sqrt (inp.sSq : ℝ)) (by positivity) tVec)
      (ENNReal.ofReal ((inp.dim : ℝ) *
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))))) :=
  closeTo_decodeGridPair_idealGridSample inp.basis B hrows hcols hmat hB hq
    (Real.sqrt (inp.sSq : ℝ)) (by positivity)
    (WithLp.toLp 2 fun i : Fin inp.dim => (inp.target.getD i.val 0 : ℝ))
    (ProbComp.eval (sampleGridGaussian inp))
    (closeTo_eval_sampleGridGaussian_pi inp hsSq hq hqs1 ht hε0 hε hdual hprec)

/-- Smoothing-parameter (`η_ε(ℤ) ≤ q · √sSq`) form of
`closeTo_eval_sampleGridGaussian_idealGridSample`. -/
theorem closeTo_eval_sampleGridGaussian_idealGridSample_of_smoothingParameter_le
    (inp : GridSampleInput) (B : Matrix (Fin inp.dim) (Fin inp.dim) ℤ)
    (hrows : inp.basis.numRows = inp.dim) (hcols : inp.basis.numCols = inp.dim)
    (hmat : ∀ (i j : Fin inp.dim), inp.basis.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hsSq : 0 < inp.sSq) (hq : 0 < inp.modulus)
    (hqs1 : 1 ≤ (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter intLatticeReal ε ≤
      (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let tVec : EuclideanSpace ℝ (Fin inp.dim) :=
      WithLp.toLp 2 fun i : Fin inp.dim => (inp.target.getD i.val 0 : ℝ)
    CloseTo ((ProbComp.eval (sampleGridGaussian inp)).map (decodeGridPair B inp.modulus))
      (idealGridSample B hB inp.modulus hq (Real.sqrt (inp.sSq : ℝ)) (by positivity) tVec)
      (ENNReal.ofReal ((inp.dim : ℝ) *
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))))) :=
  closeTo_eval_sampleGridGaussian_idealGridSample inp B hrows hcols hmat hB hsSq hq hqs1 ht
    hε.le hε_le ((ZLattice.smoothingParameter_le_iff intLatticeReal (by positivity) hε).mp hη) hprec

/-- Pushforward of `idealGridSample` through `gridPairToLists` expressed directly as a map of
`ZLattice.discreteGaussian (gridLattice n q) s hs t` via `gridSplit`. -/
theorem map_gridPairToLists_idealGridSample_eq {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (q : ℕ) (hq : 0 < q)
    (s : ℝ) (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    (idealGridSample B hB q hq s hs t).map gridPairToLists =
      (ZLattice.discreteGaussian (gridLattice n q) s hs t).map
        (gridPairToLists ∘ gridSplit B hB q hq) := by
  rw [idealGridSample_eq_map B hB q hq s hs t (gridSplit B hB q hq)
    (gridSplit_fst_toVec B hB q hq) (gridSplit_snd_val B hB q hq), PMF.map_comp]

/-- Direct list-pair `CloseTo` guarantee for `sampleGridGaussian` against
`(idealGridSample ...).map gridPairToLists` (without decoding via `decodeGridPair`). -/
theorem closeTo_eval_sampleGridGaussian_lists
    (inp : GridSampleInput) (B : Matrix (Fin inp.dim) (Fin inp.dim) ℤ)
    (hrows : inp.basis.numRows = inp.dim) (hcols : inp.basis.numCols = inp.dim)
    (hmat : ∀ (i j : Fin inp.dim), inp.basis.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hsSq : 0 < inp.sSq) (hq : 0 < inp.modulus)
    (hqs1 : 1 ≤ (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hdual : ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
      (1 / ((inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))) 0 - 1 ≤ ε)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let tVec : EuclideanSpace ℝ (Fin inp.dim) :=
      WithLp.toLp 2 fun i : Fin inp.dim => (inp.target.getD i.val 0 : ℝ)
    CloseTo (ProbComp.eval (sampleGridGaussian inp))
      ((idealGridSample B hB inp.modulus hq (Real.sqrt (inp.sSq : ℝ)) (by positivity) tVec).map
        gridPairToLists)
      (ENNReal.ofReal ((inp.dim : ℝ) *
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))))) := by
  have h := closeTo_eval_sampleGridGaussian_pi inp hsSq hq hqs1 ht hε0 hε hdual hprec
  rwa [map_gridReduceInt_piFin_eq_map_idealGridSample inp.basis B hrows hcols hmat hB hq
    (Real.sqrt (inp.sSq : ℝ)) (by positivity)
    (WithLp.toLp 2 fun i : Fin inp.dim => (inp.target.getD i.val 0 : ℝ))] at h

/-- Smoothing-parameter (`η_ε(ℤ) ≤ q · √sSq`) form of `closeTo_eval_sampleGridGaussian_lists`. -/
theorem closeTo_eval_sampleGridGaussian_lists_of_smoothingParameter_le
    (inp : GridSampleInput) (B : Matrix (Fin inp.dim) (Fin inp.dim) ℤ)
    (hrows : inp.basis.numRows = inp.dim) (hcols : inp.basis.numCols = inp.dim)
    (hmat : ∀ (i j : Fin inp.dim), inp.basis.entry i.val j.val = B i j)
    (hB : B.det ≠ 0) (hsSq : 0 < inp.sSq) (hq : 0 < inp.modulus)
    (hqs1 : 1 ≤ (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter intLatticeReal ε ≤
      (inp.modulus : ℝ) * Real.sqrt (inp.sSq : ℝ))
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let tVec : EuclideanSpace ℝ (Fin inp.dim) :=
      WithLp.toLp 2 fun i : Fin inp.dim => (inp.target.getD i.val 0 : ℝ)
    CloseTo (ProbComp.eval (sampleGridGaussian inp))
      ((idealGridSample B hB inp.modulus hq (Real.sqrt (inp.sSq : ℝ)) (by positivity) tVec).map
        gridPairToLists)
      (ENNReal.ofReal ((inp.dim : ℝ) *
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))))) :=
  closeTo_eval_sampleGridGaussian_lists inp B hrows hcols hmat hB hsSq hq hqs1 ht
    hε.le hε_le ((ZLattice.smoothingParameter_le_iff intLatticeReal (by positivity) hε).mp hη) hprec

/-- Dyadic-precision side condition `8 * (2 * tail + 6) ≤ 2 ^ prec` for the standard
`sampleGridGaussian` parameter schedule keyed by a positive weight `W ≥ 1`. -/
theorem sampleGridGaussian_hprec_ok {W : ℕ} (hW : 1 ≤ W) :
    let t := Nat.clog 2 (W + 1) + 2
    8 * (2 * t + 6) ≤ 2 ^ (Nat.clog 2 (W * (8 * t + 24) + 1) + 4) := by
  intro t
  have hclog : W * (8 * t + 24) + 1 ≤ 2 ^ Nat.clog 2 (W * (8 * t + 24) + 1) :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hmul : 8 * t + 24 ≤ W * (8 * t + 24) := Nat.le_mul_of_pos_left _ hW
  rw [pow_add]
  omega

/-- Standard per-coordinate 3-term `sampleGridGaussian` error bound: with `t = ⌈log₂(W + 1)⌉ + 2`,
`prec = ⌈log₂(W * (8 t + 24) + 1)⌉ + 4`, `maxTrials = 16 * (2 t + 6) * t`, and
`ε ≤ 1 / 400`, the per-coordinate 3-term error in
`closeTo_eval_sampleGridGaussian_idealGridSample` is at most `3 / (4 * W)`. -/
theorem sampleGridGaussian_threeTermErr_le {W : ℕ} (hW : 1 ≤ W) {ε : ℝ}
    (hε : ε ≤ 1 / 400) :
    let t := Nat.clog 2 (W + 1) + 2
    let prec := Nat.clog 2 (W * (8 * t + 24) + 1) + 4
    let maxTrials := 16 * (2 * t + 6) * t
    (1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ maxTrials
      + (8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec
      + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2))
    ≤ 3 / (4 * (W : ℝ)) := by
  intro t prec maxTrials
  have hWR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.le_add_left 2 _)
  have h1t : 1 / (2 : ℝ) ^ t ≤ 1 / (4 * (W : ℝ)) := one_div_le_one_div_of_le (by positivity) <| by
    exact_mod_cast (show 4 * W ≤ 2 ^ t by
      dsimp only [t]
      rw [pow_add, show 2 ^ 2 = 4 by decide, mul_comm 4]
      exact Nat.mul_le_mul_right 4 ((Nat.le_succ W).trans (Nat.le_pow_clog (by decide) _)))
  have ht1 : (1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ maxTrials ≤ 1 / (4 * (W : ℝ)) :=
    ((Real.one_sub_pow_le_exp (div_le_one_of_le₀ (by linarith only [htR]) (by positivity))
      (le_of_eq <| by dsimp only [maxTrials]; push_cast; field_simp)).trans
      ((Real.exp_le_half_pow t le_rfl).trans_eq (one_div_pow 2 t))).trans h1t
  have ht2_le : (8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec ≤ 1 / (4 * (W : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (show (8 * t + 24) * (4 * W) ≤ 2 ^ prec by
      dsimp only [prec]
      rw [pow_add, show 2 ^ 4 = 16 by decide]
      have hclog := Nat.le_pow_clog (by decide : 1 < 2) (W * (8 * t + 24) + 1)
      have hmul : (8 * t + 24) * (4 * W) = 4 * (W * (8 * t + 24)) := by ring
      omega)
  have ht3 : (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2)) ≤ 1 / (4 * (W : ℝ)) := by
    have hfrac : (1 + ε) / (1 - ε) ≤ 3 / 2 :=
      (div_le_iff₀ (by linarith only [hε])).mpr (by linarith only [hε])
    have hsq : 2 * (t : ℝ) ≤ (t : ℝ) ^ 2 :=
      (sq (t : ℝ)).symm ▸ mul_le_mul_of_nonneg_right htR (Nat.cast_nonneg t)
    have hpi : 3 * (t : ℝ) ^ 2 ≤ Real.pi * (t : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg _)
    have hexp : Real.exp (-Real.pi * (t : ℝ) ^ 2) ≤ (1 / 3 : ℝ) * (1 / (2 : ℝ) ^ t) :=
      ((Real.exp_le_exp.mpr (by rw [neg_mul]; linarith only [hpi, hsq, htR])).trans_eq
        (Real.exp_add _ _)).trans <|
        mul_le_mul Real.exp_neg_two_le_one_third
          ((Real.exp_le_half_pow t le_rfl).trans_eq (one_div_pow 2 t))
          (Real.exp_pos _).le (by norm_num)
    exact ((mul_le_mul hfrac (mul_le_mul_of_nonneg_left hexp two_pos.le)
      (by positivity) (by norm_num)).trans_eq (by ring)).trans h1t
  exact (add_le_add (add_le_add ht1 ht2_le) ht3).trans_eq (by ring)

/-! #### 5.2 HNF-free quotient sampler ↔ `PMF.uniformOfFintype (SublatticeQuot B S)` -/

/-- Canonical injective encoding of a typed `SublatticeQuot B S` element into `List ℤ`. -/
def sublatticeQuotToList {n : ℕ} {B S : Matrix (Fin n) (Fin n) ℤ}
    (q : SublatticeQuot B S) : List ℤ :=
  List.ofFn q.val

/-- `sublatticeQuotToList` is injective on `SublatticeQuot B S`. -/
theorem sublatticeQuotToList_injective {n : ℕ} {B S : Matrix (Fin n) (Fin n) ℤ} :
    Function.Injective (sublatticeQuotToList (B := B) (S := S)) := by
  intro q₁ q₂ h
  apply Subtype.ext
  funext i
  have hi := congrArg (fun l : List ℤ => l.getD i.val 0) h
  simpa [sublatticeQuotToList, getD_ofFn_eq] using hi

/-- Left-inverse decoder from `List ℤ` to `SublatticeQuot B S`. -/
noncomputable def decodeSublatticeQuot {n : ℕ} (B S : Matrix (Fin n) (Fin n) ℤ) :
    List ℤ → SublatticeQuot B S :=
  Function.invFun (sublatticeQuotToList (B := B) (S := S))

/-- `decodeSublatticeQuot` is a left inverse to `sublatticeQuotToList`. -/
theorem decodeSublatticeQuot_sublatticeQuotToList {n : ℕ} {B S : Matrix (Fin n) (Fin n) ℤ}
    (q : SublatticeQuot B S) :
    decodeSublatticeQuot B S (sublatticeQuotToList q) = q :=
  Function.leftInverse_invFun sublatticeQuotToList_injective q

/-- Positivity of `quotientIndex TB TS` for invertible `B, S` with `intLattice S ≤ intLattice B`. -/
theorem quotientIndex_pos {n : ℕ} (TB TS : IntTable) (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBwf : TB.WellFormed) (hSwf : TS.WellFormed)
    (hBrows : TB.numRows = n) (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    0 < quotientIndex TB TS := by
  rw [quotientIndex_eq_natAbs_div_det TB TS B S hBwf hSwf hBrows hBmat hSrows hSmat hB hSB,
    ← det_sublatticeMat hB hSB]
  exact Int.natAbs_pos.mpr (det_sublatticeMat_ne_zero hS hSB)

/-- Every `quotientReduceInt n TB TS x` output is the exact `sublatticeQuotToList` image of a
typed `SublatticeQuot B S` representative (zero decoding loss). -/
private theorem quotientReduceInt_exists_sublatticeQuot {n : ℕ} (TB TS : IntTable)
    (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBrows : TB.numRows = n) (hBcols : TB.numCols = n)
    (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hScols : TS.numCols = n)
    (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) (x : List ℕ) :
    ∃ qv : SublatticeQuot B S, quotientReduceInt n TB TS x = sublatticeQuotToList qv := by
  obtain ⟨hv_len, hv_vec⟩ :=
    quotientReduceInt_spec TB TS B S hBrows hBcols hBmat hSrows hScols hSmat hS x
  set v := quotientReduceInt n TB TS x
  let xZ : Fin n → ℤ := fun j => (x.getD j.val 0 : ℤ)
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n => ((B *ᵥ xZ) i : ℝ))
  let c : Fin n → ℤ := fun i => v.getD i.val 0
  have hv_bound (i : Fin n) : |c i| ≤ ∑ j : Fin n, |S i j| := by
    have h1 := modParallelepiped_abs_le S xE i
    rw [show modParallelepiped S xE i = (c i : ℝ) from
      (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) hv_vec).symm] at h1
    exact_mod_cast (by simpa only [Int.cast_abs, Int.cast_sum] using h1 :
      (|c i| : ℝ) ≤ ((∑ j : Fin n, |S i j| : ℤ) : ℝ))
  exact ⟨⟨c, hv_bound,
    hv_vec.symm ▸ modParallelepiped_mem_of_le hS hSB ((mem_intLattice_iff B xE).2 ⟨xZ, rfl⟩),
    hv_vec.symm ▸ modParallelepiped_idemp hS xE⟩, (list_ofFn_getD_eq hv_len 0).symm⟩

/-- Every output in the support of `sampleQuotientModS inp` encodes a valid `SublatticeQuot B S`
representative recovered losslessly by `decodeSublatticeQuot B S`. -/
theorem mem_support_sampleQuotientModS_exists_sublatticeQuot (inp : QuotientSampleInput)
    (B S : Matrix (Fin inp.dim) (Fin inp.dim) ℤ)
    (hBrows : inp.basis.numRows = inp.dim) (hBcols : inp.basis.numCols = inp.dim)
    (hBmat : ∀ (i j : Fin inp.dim), inp.basis.entry i.val j.val = B i j)
    (hSrows : inp.sublattice.numRows = inp.dim) (hScols : inp.sublattice.numCols = inp.dim)
    (hSmat : ∀ (i j : Fin inp.dim), inp.sublattice.entry i.val j.val = S i j)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) {v : List ℤ}
    (hv : v ∈ (ProbComp.eval (sampleQuotientModS inp)).support) :
    ∃ qv : SublatticeQuot B S,
      v = sublatticeQuotToList qv ∧ decodeSublatticeQuot B S v = qv := by
  rcases mem_support_sampleQuotientModS inp hv with rfl | ⟨x, _, rfl⟩
  · have hlist : List.replicate inp.dim (0 : ℤ) =
        sublatticeQuotToList (SublatticeQuot.zero B S) := by
      apply List.ext_getElem (by simp [sublatticeQuotToList])
      intro i hi _
      simp [sublatticeQuotToList]
    exact ⟨SublatticeQuot.zero B S, hlist,
      hlist ▸ decodeSublatticeQuot_sublatticeQuotToList (SublatticeQuot.zero B S)⟩
  · obtain ⟨qv, hqv⟩ :=
      quotientReduceInt_exists_sublatticeQuot inp.basis inp.sublattice B S
        hBrows hBcols hBmat hSrows hScols hSmat hS hSB x
    exact ⟨qv, hqv, hqv ▸ decodeSublatticeQuot_sublatticeQuotToList qv⟩

/-- Pointwise identity: `quotientReduceInt` on `z : Fin n → ZMod (S.det / B.det).natAbs` equals
`sublatticeQuotToList (MR07Core.quotientHom B S hS hSB z)`. -/
theorem quotientReduceInt_eq_quotientHom {n : ℕ} (TB TS : IntTable)
    (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBrows : TB.numRows = n) (hBcols : TB.numCols = n)
    (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hScols : TS.numCols = n)
    (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (z : Fin n → ZMod (S.det / B.det).natAbs) :
    quotientReduceInt n TB TS (List.ofFn fun i => (z i).val) =
      sublatticeQuotToList (quotientHom B S hS hSB z) := by
  set xNat := List.ofFn fun i : Fin n => (z i).val
  obtain ⟨hv_len, hv_vec⟩ :=
    quotientReduceInt_spec TB TS B S hBrows hBcols hBmat hSrows hScols hSmat hS xNat
  have hvec_eq :
      WithLp.toLp 2 (fun i : Fin n => ((quotientReduceInt n TB TS xNat).getD i.val 0 : ℝ)) =
      (quotientHom B S hS hSB z).toVec := by
    rw [hv_vec, show (fun j : Fin n => (xNat.getD j.val 0 : ℤ)) = fun j => ((z j).val : ℤ) from
      funext fun j => congrArg Nat.cast (getD_ofFn_eq (fun i => (z i).val) 0 j), quotientHom_toVec]
  refine List.ext_getElem
    (by simp only [hv_len, sublatticeQuotToList, List.length_ofFn]) fun i hi _ => ?_
  have hi' : i < n := hv_len ▸ hi
  have hZ : (quotientReduceInt n TB TS xNat).getD i 0 = (quotientHom B S hS hSB z).val ⟨i, hi'⟩ :=
    Int.cast_injective (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w ⟨i, hi'⟩) hvec_eq)
  simpa only [sublatticeQuotToList, List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some] using hZ

private theorem map_quotientReduceInt_piFin_eq_map_uniform_aux {n : ℕ}
    (TB TS : IntTable) (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBrows : TB.numRows = n) (hBcols : TB.numCols = n)
    (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hScols : TS.numCols = n)
    (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (D : ℕ) [NeZero D] (hD : D = (S.det / B.det).natAbs) :
    (PMF.piFin fun _ : Fin n => PMF.uniformOfFintype (ZMod D)).map
        (fun z => quotientReduceInt n TB TS (List.ofFn fun i => (z i).val)) =
      (PMF.uniformOfFintype (SublatticeQuot B S)).map sublatticeQuotToList := by
  subst hD
  rw [(PMF.piFin_const _ n).trans (PMF.iid_uniformOfFintype n),
    ← map_quotientHom_uniform_eq_uniform_sublatticeQuot B S hB hS hSB, PMF.map_comp]
  congr 1
  funext z
  exact quotientReduceInt_eq_quotientHom TB TS B S hBrows hBcols hBmat hSrows hScols hSmat
    hS hSB z

/-- Exact target-law equality connecting `sampleQuotientModS`'s product-pushforward `PMF` to
`PMF.uniformOfFintype (SublatticeQuot B S)` pushed through `sublatticeQuotToList`. -/
theorem map_quotientReduceInt_piFin_eq_map_uniform {n : ℕ}
    (TB TS : IntTable) (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBwf : TB.WellFormed) (hSwf : TS.WellFormed)
    (hBrows : TB.numRows = n) (hBcols : TB.numCols = n)
    (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hScols : TS.numCols = n)
    (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    let D := quotientIndex TB TS
    letI : NeZero D :=
      ⟨(quotientIndex_pos TB TS B S hBwf hSwf hBrows hBmat hSrows hSmat hB hS hSB).ne'⟩
    (PMF.piFin fun _ : Fin n => PMF.uniformOfFintype (ZMod D)).map
        (fun z => quotientReduceInt n TB TS (List.ofFn fun i => (z i).val)) =
      (PMF.uniformOfFintype (SublatticeQuot B S)).map sublatticeQuotToList := by
  have : NeZero (quotientIndex TB TS) :=
    ⟨(quotientIndex_pos TB TS B S hBwf hSwf hBrows hBmat hSrows hSmat hB hS hSB).ne'⟩
  exact map_quotientReduceInt_piFin_eq_map_uniform_aux TB TS B S hBrows hBcols hBmat
    hSrows hScols hSmat hB hS hSB (quotientIndex TB TS)
    (quotientIndex_eq_natAbs_div_det TB TS B S hBwf hSwf hBrows hBmat hSrows hSmat hB hSB)

private theorem closeTo_decodeSublatticeQuot_uniform {n : ℕ}
    (TB TS : IntTable) (B S : Matrix (Fin n) (Fin n) ℤ)
    (hBwf : TB.WellFormed) (hSwf : TS.WellFormed)
    (hBrows : TB.numRows = n) (hBcols : TB.numCols = n)
    (hBmat : ∀ (i j : Fin n), TB.entry i.val j.val = B i j)
    (hSrows : TS.numRows = n) (hScols : TS.numCols = n)
    (hSmat : ∀ (i j : Fin n), TS.entry i.val j.val = S i j)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (μ : PMF (List ℤ)) {δ : ℝ≥0∞}
    (hclose :
      let D := quotientIndex TB TS
      letI : NeZero D :=
        ⟨(quotientIndex_pos TB TS B S hBwf hSwf hBrows hBmat hSrows hSmat hB hS hSB).ne'⟩
      CloseTo μ
        ((PMF.piFin fun _ : Fin n => PMF.uniformOfFintype (ZMod D)).map
          fun z => quotientReduceInt n TB TS (List.ofFn fun i => (z i).val)) δ) :
    CloseTo (μ.map (decodeSublatticeQuot B S)) (PMF.uniformOfFintype (SublatticeQuot B S)) δ := by
  have h1 := hclose.map (decodeSublatticeQuot B S)
  rw [map_quotientReduceInt_piFin_eq_map_uniform TB TS B S hBwf hSwf hBrows hBcols hBmat
    hSrows hScols hSmat hB hS hSB, PMF.map_comp] at h1
  have hid : (decodeSublatticeQuot B S ∘ sublatticeQuotToList (B := B) (S := S)) = id :=
    funext decodeSublatticeQuot_sublatticeQuotToList
  rwa [hid, PMF.map_id] at h1

/-- `CloseTo` guarantee for `sampleQuotientModS` decoded into the typed uniform law
`PMF.uniformOfFintype (SublatticeQuot B S)`. -/
theorem closeTo_eval_sampleQuotientModS_uniform
    (inp : QuotientSampleInput) (B S : Matrix (Fin inp.dim) (Fin inp.dim) ℤ)
    (hBwf : inp.basis.WellFormed) (hSwf : inp.sublattice.WellFormed)
    (hBrows : inp.basis.numRows = inp.dim) (hBcols : inp.basis.numCols = inp.dim)
    (hBmat : ∀ (i j : Fin inp.dim), inp.basis.entry i.val j.val = B i j)
    (hSrows : inp.sublattice.numRows = inp.dim) (hScols : inp.sublattice.numCols = inp.dim)
    (hSmat : ∀ (i j : Fin inp.dim), inp.sublattice.entry i.val j.val = S i j)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B) :
    CloseTo ((ProbComp.eval (sampleQuotientModS inp)).map (decodeSublatticeQuot B S))
      (PMF.uniformOfFintype (SublatticeQuot B S))
      ((inp.dim : ℝ≥0∞) / 2 ^ inp.extraBits) :=
  closeTo_decodeSublatticeQuot_uniform inp.basis inp.sublattice B S hBwf hSwf
    hBrows hBcols hBmat hSrows hScols hSmat hB hS hSB
    (ProbComp.eval (sampleQuotientModS inp))
    (closeTo_eval_sampleQuotientModS_pi inp
      (quotientIndex_pos inp.basis inp.sublattice B S hBwf hSwf
        hBrows hBmat hSrows hSmat hB hS hSB))

end Cslib.Crypto.SIS.MR07
