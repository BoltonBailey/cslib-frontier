/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LatticeReduction.SampleD
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log

import CslibFrontier.Algorithms.LatticeReduction.RationalGramSchmidt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Rat.DotProduct
import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# Strict-PPT Finite-Precision Klein–GPV Discrete Gaussian Sampler (`SampleD`)

This module constructs a finite-parameter strict probabilistic polynomial-time (`IsPPTOn`)
implementation `Cslib.Crypto.sampleDComp` of the descending randomized nearest-plane discrete
Gaussian lattice sampler (`SampleD`), together with explicit total-variation (`CloseTo`)
certificates against `ZLattice.discreteGaussian`. It is a finite-parameter intermediate step toward
the `ROADMAP.md` line 45 worst-case to average-case LWE direction (#1213), after
[GentryPeikertVaikuntanathan2008] and generalizing [Klein2000] (context: [Regev2009]).

## Scope and encodings

* **Input encoding (`Cslib.Crypto.SampleDInput.enc`):** `basis : IntTable` carries unary
  dimensions `numRows`, `numCols` and framed signed-binary (`encIntBin`) integer entries with basis
  vectors stored as **columns**; `center : List ℚ` and `sSq : ℚ` use binary `encRat` (with
  `s = √sSq`, supporting both irrational square-root widths and exponentially large widths); and
  `tail`, `prec`, `maxTrials : ℕ` use unary `encUnary`. As in `Cslib.Probability.SampleZInput`,
  `tail` is the dimensionless tail-cutoff multiplier `t` (number of standard deviations, not
  `t · s`), so the sampler runs in polynomial time in the bit-length of `sSq`.
* **Algorithm and machine certificate:** For each column index `i < n`, `sampleDComp` computes the
  exact rational Gram–Schmidt vector `b̃ᵢ ∈ ℚᵐ` independently by solving the `i × i` integer Gram
  system with `Cslib.LinearAlgebra.ratSolve`, then sweeps from `i = n - 1` down to `0`, calling
  `Cslib.Probability.sampleZ` with squared width `sSq / ‖b̃ᵢ‖²` and residual Gram–Schmidt center
  `⟨b̃ᵢ, c'⟩ / ‖b̃ᵢ‖²`. Although `sampleDComp` is `noncomputable` (like `ProbComp` and `sampleZ`),
  `isPPTOn_sampleDComp` certifies a single uniform finite-control fair-coin multi-tape Turing
  machine halting on every branch within a polynomial clock.
* **Degenerate inputs:** Every supported output has length `inp.basis.numCols`. When `inp.sSq ≤ 0`
  (or `inp.basis.numRows = 0`), `sampleDComp` deterministically returns
  `List.replicate inp.basis.numCols 0`; any column lying in the `ℝ`-span of strictly earlier
  columns yields coordinate `0`.
* **Closeness and `CloseTo` convention:** `Cslib.Probability.CloseTo` is total variation distance
  `sup_E (μ(E) - ν(E))` in `ℝ≥0∞`. `closeTo_eval_sampleDComp_sampleD` first couples `sampleDComp`
  step-by-step to the canonical idealized sampler `Cslib.Algorithms.LatticeReduction.sampleD` with
  error `n * sampleDOneDimErr tail prec maxTrials ε`, and
  `closeTo_eval_sampleDComp_discreteGaussian` composes that bridge with
  `Cslib.Algorithms.LatticeReduction.sampleD_closeTo_discreteGaussian` to obtain the bound
  `n * sampleDOneDimErr tail prec maxTrials ε + (1 - ((1 - ε) / (1 + ε)) ^ n)` against
  `ZLattice.discreteGaussian`.
* **Remaining open work:** The `ROADMAP.md` direction (#1213) remains open: downstream
  composition with Regev's rounded Gaussian sampling, BDD lifting, quantum DGS steps, iterative
  bootstrapping, and asymptotic `GapSVP`/`SIVP` reductions are not formalized here, and this module
  is not registered under `CslibFrontierResults/`.

## Main definitions

* `Cslib.Crypto.SampleDInput`, `Cslib.Crypto.SampleDInput.enc`: input record and framing
  multi-tape Turing machine encoding for `sampleDComp`.
* `Cslib.Crypto.SampleDInput.ofPrecision`: explicit polynomial-time parameter schedule choosing
  unary `tail`, `prec`, and `maxTrials` from a unary precision parameter `κ`.
* `Cslib.Crypto.sampleDOneDimErr`: three-term per-coordinate `sampleZ` error expression from
  `CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D`.
* `Cslib.Crypto.sampleDComp`: finite-parameter strict-PPT descending Klein–GPV sampler returning
  `ProbComp (List ℤ)` basis coordinates.

## Main results

* `Cslib.Crypto.SampleDInput.computableInPolyTime_ofPrecision`: deterministic polynomial-time
  certificate for `SampleDInput.ofPrecision` with respect to unary `precBits`.
* `Cslib.Crypto.isPPTOn_sampleDComp`: unconditional strict-PPT certificate for `sampleDComp`.
* `Cslib.Crypto.length_eq_of_mem_support_sampleDComp`,
  `Cslib.Crypto.eval_sampleDComp_of_sSq_le_zero`,
  `Cslib.Crypto.getD_eq_zero_of_mem_support_sampleDComp_of_mem_span`: output-length and
  degenerate-input contracts.
* `Cslib.Crypto.closeTo_eval_sampleDComp_sampleD`: direct total-variation bridge from `sampleDComp`
  to `Cslib.Algorithms.LatticeReduction.sampleD` with error `n * sampleDOneDimErr ...`.
* `Cslib.Crypto.closeTo_eval_sampleDComp_discreteGaussian`: total-variation bound against
  `ZLattice.discreteGaussian` for arbitrary linearly independent `m × n` integer column matrices.
* `Cslib.Crypto.closeTo_eval_sampleDComp_basis`,
  `Cslib.Crypto.closeTo_eval_sampleDComp_intLattice`: specializations to an arbitrary `ℤ`-basis
  `b : Module.Basis (Fin n) ℤ L` and to `Cslib.Crypto.SIS.MR07.intLattice B`.
* `Cslib.Crypto.closeTo_eval_sampleDComp_ofPrecision`,
  `Cslib.Crypto.closeTo_eval_sampleDComp_ofPrecision_basis_coords`: explicit `(1 / 2) ^ κ`
  total-variation bounds for `SampleDInput.ofPrecision` whenever
  `√(κ + Nat.clog 2 (n + 1) + 5) ≤ √sSq / ‖b̃ⱼ‖`, in lattice-element form and directly in `List ℤ`
  basis coordinates.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008] (§4.1, Lemmas 4.2–4.3, pp. 14–15
  of the August 25, 2008 full version ePrint 2007/432 for `SampleZ`, as recorded in
  `manual/sources.md`; `SampleD` follows customary attribution without firsthand PDF inspection of
  that section).
* [P. N. Klein, *Finding the Closest Lattice Vector When It's Unusually Close*][Klein2000]
  (predecessor randomized nearest-plane algorithm; bibliographic metadata only, internal locators
  omitted).
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*][Regev2009]
  (background context for the `ROADMAP.md` line 45 reduction; internal locators omitted).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.SIS.MR07 InnerProductSpace Mathlib.Tactic.Matrix ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal _root_.Matrix RealInnerProductSpace
open scoped IntTable RatTable LinearSystemInput LinearSolveResult SampleZInput

attribute [local irreducible] IntTable.enc RatTable.enc LinearSystemInput.enc
  LinearSolveResult.enc SampleZInput.enc encRat encIntBin encNat encUnary

/-! ### 1. Input record, parameter schedule, and `sampleDComp` -/

/-- Input specification for the strict-PPT descending Klein–GPV lattice Gaussian sampler
`sampleDComp`. The columns of `basis` are the integer lattice basis vectors, `center` and `sSq`
are encoded in binary (`encRat`), and `tail`, `prec`, and `maxTrials` are encoded in unary
(`encUnary`), with `tail` denoting the dimensionless standard-deviation cutoff multiplier. -/
structure SampleDInput where
  /-- Integer basis matrix `B` in row-major order; columns are the lattice basis vectors. -/
  basis : IntTable
  /-- Rational target center `c ∈ ℚᵐ`. -/
  center : List ℚ
  /-- Rational squared Gaussian width `s² > 0` (so `s = √sSq`). -/
  sSq : ℚ
  /-- Unary dimensionless tail-cutoff multiplier `t` passed to `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic acceptance-coin precision `prec` passed to `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials` passed to `sampleZ`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace SampleDInput

/-- Framing encoding of `SampleDInput`: `IntTable.enc` for `basis`, framed binary `encRat` for
`center` and `sSq`, and unary `encUnary` for `tail`, `prec`, and `maxTrials`. -/
enc_structure enc : SampleDInput where
  basis : IntTable.enc,
  center : (encList encRat),
  sSq : encRat,
  tail : encUnary,
  prec : encUnary,
  maxTrials : encUnary

/-- Explicit `sampleZ` parameter schedule targeting statistical distance at most
`(1 / 2) ^ precBits` on a basis of `n = basis.numCols` columns. -/
@[expose] def ofPrecision (basis : IntTable) (center : List ℚ) (sSq : ℚ) (precBits : ℕ) :
    SampleDInput :=
  let t := precBits + Nat.clog 2 (basis.numCols + 1) + 2
  let prec := t + Nat.clog 2 (8 * t + 24) + 1
  let maxTrials := 16 * (2 * t + 6) * t
  ⟨basis, center, sSq, t, prec, maxTrials⟩

end SampleDInput

open scoped SampleDInput
attribute [local irreducible] SampleDInput.enc

/-- Three-term per-coordinate statistical-distance bound for `Cslib.Probability.sampleZ` matching
`closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le`. -/
@[expose] noncomputable def sampleDOneDimErr (tail prec maxTrials : ℕ) (ε : ℝ) : ℝ :=
  (1 - 1 / (16 * (2 * (tail : ℝ) + 6))) ^ maxTrials +
    (8 * (tail : ℝ) + 24) / (2 : ℝ) ^ prec +
    (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (tail : ℝ) ^ 2))

/-- Rational inner product `⟨col u, col w⟩` of two columns of an `IntTable`. -/
private def colGramEntry (T : IntTable) (u w : ℕ) : ℚ :=
  ((List.range T.numRows).map fun k => (T.entry k u : ℚ) * (T.entry k w : ℚ)).sum

/-- Exact rational Gram–Schmidt vector `b̃ᵢ` of column `i` of `T`, computed by solving the
`i × i` Gram system via `ratSolve` (returning the zero vector if `ratSolve` finds no solution). -/
private def gsoColVec (T : IntTable) (i : ℕ) : List ℚ :=
  let gram : RatTable := RowTable.tabulate i i (colGramEntry T)
  let rhs : List ℚ := (List.range i).map (colGramEntry T · i)
  match (ratSolve ⟨gram, rhs⟩).solution with
  | some coeffs =>
      (List.range T.numRows).map fun k =>
        (T.entry k i : ℚ) -
          ((List.range i).map fun u => coeffs.getD u 0 * (T.entry k u : ℚ)).sum
  | none => List.replicate T.numRows 0

/-- Row-major `numCols × numRows` rational table whose row `i` is `gsoColVec T i`. -/
private def gsoColTable (T : IntTable) : RatTable :=
  ⟨T.numCols, T.numRows, (List.range T.numCols).map (gsoColVec T)⟩

/-- List of squared Euclidean norms `‖b̃ᵢ‖²` (`i < gso.numRows`) of the rows of `gso`. -/
private def rowNormSqList (gso : RatTable) : List ℚ :=
  (List.range gso.numRows).map fun i =>
    let g := gso.rows.getD i []
    ListMatrix.dotProduct gso.numCols g g

/-- Precomputed Gram–Schmidt context passed into the descending sampling iteration. -/
private structure SampleDCtx where
  inp : SampleDInput
  gso : RatTable
  normSq : List ℚ

private enc_structure encSampleDCtx : SampleDCtx where
  inp : SampleDInput.enc, gso : RatTable.enc, normSq : (encList encRat)

attribute [local irreducible] encSampleDCtx

/-- Residual rational center `c - ∑_{j < coords.length} coords[j] · col (start + j)`. -/
private def residualCenter (inp : SampleDInput) (start : ℕ) (coords : List ℤ) : List ℚ :=
  (List.range inp.basis.numRows).map fun k =>
    inp.center.getD k 0 -
      ((List.range coords.length).map fun j =>
        (coords.getD j 0 : ℚ) * (inp.basis.entry k (start + j) : ℚ)).sum

/-- One descending Klein–GPV step: given the suffix `coords = [z_{n-r}, …, z_{n-1}]` of length `r`,
samples `z_{n-1-r}` via `sampleZ` (or `0` when `sSq ≤ 0` or `‖b̃ᵢ‖² ≤ 0`) and prepends it. -/
private noncomputable def sampleDStep (ctx : SampleDCtx) (coords : List ℤ) : ProbComp (List ℤ) :=
  let inp := ctx.inp
  let i := inp.basis.numCols - 1 - coords.length
  let g := ctx.gso.rows.getD i []
  let d := ctx.normSq.getD i 0
  let res := residualCenter inp (i + 1) coords
  let cPrime := ListMatrix.dotProduct inp.basis.numRows g res / d
  (· :: coords) <$>
    if decide (0 < inp.sSq) && decide (0 < d) then
      sampleZ ⟨inp.sSq / d, cPrime, inp.tail, inp.prec, inp.maxTrials⟩
    else
      pure 0

/-- Precompute the Gram–Schmidt table and squared row norms for `inp`. -/
private def mkSampleDCtx (inp : SampleDInput) : SampleDCtx :=
  let gso := gsoColTable inp.basis
  ⟨inp, gso, rowNormSqList gso⟩

/-- Finite-parameter strict-PPT Klein–GPV randomized nearest-plane sampler returning integer
coordinates `z` of length `inp.basis.numCols` with respect to the columns of `inp.basis`
(after [GentryPeikertVaikuntanathan2008] and [Klein2000]). Returns `0` coordinates on degenerate
inputs (`sSq ≤ 0`, `numRows = 0`, or zero Gram–Schmidt norm). -/
noncomputable def sampleDComp (inp : SampleDInput) : ProbComp (List ℤ) :=
  OracleComp.iterate inp.basis.numCols (sampleDStep (mkSampleDCtx inp)) []

/-! ### 2. Exact rational Gram–Schmidt specification -/

section GramSchmidtSpec

private theorem colGramEntry_eq_inner {T : IntTable} {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    (hrows : T.numRows = m) (hmat : ∀ (i : Fin m) (j : Fin n), T.entry i.val j.val = B i j)
    (u w : Fin n) :
    (colGramEntry T u.val w.val : ℝ) =
      ⟪WithLp.toLp 2 (fun i : Fin m => (B i u : ℝ)),
        WithLp.toLp 2 (fun i : Fin m => (B i w : ℝ))⟫ := by
  simp only [colGramEntry, hrows, List.sum_map_range, Rat.cast_sum,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hmat k u, hmat k w]
  push_cast
  rfl

private theorem gsoColVec_getD_of_some {T : IntTable} {i k : ℕ} {coeffs : List ℚ}
    (hsol : (ratSolve ⟨RowTable.tabulate i i (colGramEntry T),
      (List.range i).map (colGramEntry T · i)⟩).solution = some coeffs)
    (hk : k < T.numRows) :
    (gsoColVec T i).getD k 0 =
      (T.entry k i : ℚ) -
        ∑ u : Fin i, coeffs.getD u.val 0 * (T.entry k u.val : ℚ) := by
  dsimp only [gsoColVec]
  rw [hsol]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some, List.sum_map_range]

private theorem gsoColVec_cast_eq_sub_sum {T : IntTable} {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℤ} (hrows : T.numRows = m)
    (hmat : ∀ (r : Fin m) (c : Fin n), T.entry r.val c.val = B r c)
    {i : Fin n} {coeffs : List ℚ}
    (hsol : (ratSolve ⟨RowTable.tabulate i.val i.val (colGramEntry T),
      (List.range i.val).map (colGramEntry T · i.val)⟩).solution = some coeffs) :
    let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
    ratToEuclidean (fun k : Fin m => (gsoColVec T i.val).getD k.val 0) =
      cols i - ∑ u : Fin i.val, (coeffs.getD u.val 0 : ℝ) • cols ⟨u.val, u.isLt.trans i.isLt⟩ := by
  intro cols
  ext k
  rw [ratToEuclidean_apply, gsoColVec_getD_of_some hsol (hrows ▸ k.isLt),
    PiLp.sub_apply, show (∑ u : Fin i.val, (coeffs.getD u.val 0 : ℝ) •
      cols ⟨u.val, u.isLt.trans i.isLt⟩) k = ∑ u : Fin i.val,
        ((coeffs.getD u.val 0 : ℝ) • cols ⟨u.val, u.isLt.trans i.isLt⟩) k from by
      simp [WithLp.ofLp_sum]]
  simp only [cols, PiLp.smul_apply, smul_eq_mul, hmat k i, Rat.cast_sub,
    Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul]
  congr 1
  exact Finset.sum_congr rfl fun u _ => by rw [hmat k ⟨u.val, u.isLt.trans i.isLt⟩]

private theorem sub_sum_cols_mem_orthogonal {T : IntTable} {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℤ} (hrows : T.numRows = m)
    (hmat : ∀ (r : Fin m) (c : Fin n), T.entry r.val c.val = B r c)
    {i : Fin n} (coeffs : Fin i.val → ℚ)
    (hgram : ∀ u : Fin i.val,
      ∑ w : Fin i.val, colGramEntry T u.val w.val * coeffs w = colGramEntry T u.val i.val) :
    let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
    cols i - ∑ u : Fin i.val, (coeffs u : ℝ) • cols ⟨u.val, u.isLt.trans i.isLt⟩ ∈
      (Submodule.span ℝ (cols '' Set.Iio i))ᗮ := by
  intro cols
  rw [Submodule.mem_orthogonal]
  refine fun x hx => Submodule.span_induction (p := fun y _ => ⟪y, _⟫ = 0) ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
    (fun a _ _ hy => by rw [inner_smul_left, hy, mul_zero]) hx
  rintro _ ⟨j, hj, rfl⟩
  rw [inner_sub_right, inner_sum, sub_eq_zero]
  have hcast := congrArg (Rat.cast : ℚ → ℝ) (hgram ⟨j.val, hj⟩)
  rw [colGramEntry_eq_inner hrows hmat j i, Rat.cast_sum] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Rat.cast_mul, inner_smul_right,
    colGramEntry_eq_inner hrows hmat j ⟨w.val, w.isLt.trans i.isLt⟩, mul_comm]

private theorem gram_submatrix_det_ne_zero {T : IntTable} {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℤ} (hrows : T.numRows = m)
    (hmat : ∀ (r : Fin m) (c : Fin n), T.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    (i : Fin n) :
    (Matrix.of fun u w : Fin i.val => colGramEntry T u.val w.val).det ≠ 0 := by
  let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
  let pref : Fin i.val → EuclideanSpace ℝ (Fin m) := fun u => cols ⟨u.val, u.isLt.trans i.isLt⟩
  have hliP : LinearIndependent ℝ pref :=
    hli.comp (fun u : Fin i.val => ⟨u.val, u.isLt.trans i.isLt⟩)
      fun _ _ h => Fin.ext (Fin.mk.inj h)
  let MQ : Matrix (Fin i.val) (Fin i.val) ℚ := Matrix.of fun u w => colGramEntry T u.val w.val
  have hmap : (Rat.castHom ℝ).mapMatrix MQ = Matrix.gram ℝ pref := by
    ext u w
    exact colGramEntry_eq_inner hrows hmat
      ⟨u.val, u.isLt.trans i.isLt⟩ ⟨w.val, w.isLt.trans i.isLt⟩
  intro hdet0
  have hdetR : (Matrix.gram ℝ pref).det = 0 := by
    rw [← hmap, ← RingHom.map_det, hdet0, map_zero]
  have hpos : 0 < (Matrix.gram ℝ pref).det := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq]
    exact Finset.prod_pos fun u _ => pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero u hliP)) 2
  exact hpos.ne' hdetR

private theorem gsoColVec_eq_gramSchmidt {T : IntTable} {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℤ} (hrows : T.numRows = m)
    (hmat : ∀ (r : Fin m) (c : Fin n), T.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    (i : Fin n) :
    ratToEuclidean (fun k : Fin m => (gsoColVec T i.val).getD k.val 0) =
      gramSchmidt ℝ (fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)) i := by
  let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
  let MQ : Matrix (Fin i.val) (Fin i.val) ℚ := Matrix.of fun u w => colGramEntry T u.val w.val
  let rhs : List ℚ := (List.range i.val).map (colGramEntry T · i.val)
  have htab : RowTable.tabulate i.val i.val (colGramEntry T) = RowTable.ofMatrix MQ := by
    refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
      (RowTable.wellFormed_ofMatrix _) rfl rfl fun u hu w hw => ?_
    change u < i.val at hu
    change w < i.val at hw
    rw [RowTable.entry_tabulate_of_lt _ hu hw, RowTable.entry_ofMatrix_of_lt _ hu hw]
    rfl
  let cQ : Fin i.val → ℚ := MQ⁻¹ *ᵥ fun w : Fin i.val => rhs.getD w.val 0
  have hdet : MQ.det ≠ 0 := gram_submatrix_det_ne_zero hrows hmat hli i
  have hsol : (ratSolve ⟨RowTable.tabulate i.val i.val (colGramEntry T), rhs⟩).solution =
      some (List.ofFn cQ) := htab ▸ ratSolve_ofMatrix_eq_inv_mulVec MQ hdet rhs
  have hvec := gsoColVec_cast_eq_sub_sum hrows hmat hsol
  simp only [List.getD_eq_getElem, List.length_ofFn, Fin.isLt, List.getElem_ofFn] at hvec
  rw [hvec]
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_
    (sub_sum_cols_mem_orthogonal hrows hmat cQ fun u => ?_)
  · rw [sub_sub_cancel_left]
    exact neg_mem <| Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u.val, u.isLt.trans i.isLt⟩, u.isLt, rfl⟩)
  · have hmul := congrFun (show MQ *ᵥ cQ = fun w : Fin i.val => rhs.getD w.val 0 by
      simp only [cQ, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv MQ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]) u
    simpa only [Matrix.mulVec, dotProduct, MQ, Matrix.of_apply, rhs, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range u.isLt, Option.map_some, Option.getD_some] using hmul

private theorem rowNormSqList_getD_eq (inp : SampleDInput) {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℤ} (hrows : inp.basis.numRows = m) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), inp.basis.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    (i : Fin n) :
    (((mkSampleDCtx inp).normSq.getD i.val 0 : ℚ) : ℝ) =
      ‖gramSchmidt ℝ (fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)) i‖ ^ 2 := by
  have hi : i.val < inp.basis.numCols := hcols ▸ i.isLt
  simp only [mkSampleDCtx, rowNormSqList, gsoColTable, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, hrows,
    ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]
  simp only [← List.getD_eq_getElem?_getD]
  rw [← gsoColVec_eq_gramSchmidt hrows hmat hli i, norm_sq_ratToEuclidean, dotProduct]

private theorem gsoColVec_eq_zero_of_mem_span {T : IntTable} {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℤ} (hrows : T.numRows = m)
    (hmat : ∀ (r : Fin m) (c : Fin n), T.entry r.val c.val = B r c) {i : Fin n}
    (hspan : (WithLp.toLp 2 fun r : Fin m => (B r i : ℝ)) ∈
      Submodule.span ℝ ((fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)) ''
        Set.Iio i)) :
    ∀ k < m, (gsoColVec T i.val).getD k 0 = 0 := by
  let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
  let MQ : RatTable := RowTable.tabulate i.val i.val (colGramEntry T)
  let rhs : List ℚ := (List.range i.val).map (colGramEntry T · i.val)
  cases hsol : (ratSolve ⟨MQ, rhs⟩).solution with
  | none =>
    intro k _
    dsimp only [gsoColVec]
    rw [hsol]
    simp
  | some coeffs =>
    have hmul := (ratSolve_spec ⟨MQ, rhs⟩).1 coeffs hsol
    have hvec := gsoColVec_cast_eq_sub_sum hrows hmat hsol
    have hv_mem : ratToEuclidean (fun k : Fin m => (gsoColVec T i.val).getD k.val 0) ∈
        Submodule.span ℝ (cols '' Set.Iio i) := by
      rw [hvec]
      exact sub_mem hspan <| Submodule.sum_mem _ fun u _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u.val, u.isLt.trans i.isLt⟩, u.isLt, rfl⟩)
    have hv_orth : ratToEuclidean (fun k : Fin m => (gsoColVec T i.val).getD k.val 0) ∈
        (Submodule.span ℝ (cols '' Set.Iio i))ᗮ := by
      rw [hvec]
      exact sub_sum_cols_mem_orthogonal hrows hmat (fun u => coeffs.getD u.val 0) fun u => by
        have hu := congrFun hmul.2 u
        dsimp only [Matrix.mulVec, dotProduct, RowTable.toMatrix, MQ, rhs] at hu
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.isLt,
          Option.map_some, Option.getD_some] at hu ⊢
        refine (Finset.sum_congr rfl fun w _ => ?_).symm.trans hu
        change (RowTable.tabulate i.val i.val (colGramEntry T)).entry u.val w.val * _ =
          colGramEntry T u.val w.val * _
        rw [RowTable.entry_tabulate_of_lt _ u.isLt w.isLt]
    have hv0 : ratToEuclidean (fun k : Fin m => (gsoColVec T i.val).getD k.val 0) = 0 :=
      (Submodule.orthogonal_disjoint _).le_bot ⟨hv_mem, hv_orth⟩
    intro k hk
    exact Rat.cast_injective (α := ℝ) (by
      simpa only [ratToEuclidean_apply, PiLp.zero_apply, Rat.cast_zero] using
        congrArg (fun x : EuclideanSpace ℝ (Fin m) => x ⟨k, hk⟩) hv0)

end GramSchmidtSpec

/-! ### 3. Polynomial-time certificate (`isPPTOn_sampleDComp`) -/

section PolyTimeCert

private theorem computableInPolyTime_gsoColVec :
    ComputableInPolyTime (fun p : IntTable × ℕ => gsoColVec p.1 p.2)
      (encProd IntTable.enc encUnary) (encList encRat) := by
  have heq : (fun p : IntTable × ℕ => gsoColVec p.1 p.2) = fun p =>
      let gram := RowTable.tabulate p.2 p.2 (colGramEntry p.1)
      let rhs := (List.range p.2).map (colGramEntry p.1 · p.2)
      ((ratSolve ⟨gram, rhs⟩).solution.map fun coeffs =>
        (List.range p.1.numRows).map fun k =>
          (p.1.entry k p.2 : ℚ) -
            ((List.range p.2).map fun u => coeffs.getD u 0 * (p.1.entry k u : ℚ)).sum).getD
        (List.replicate p.1.numRows 0) := by
    funext ⟨T, i⟩; dsimp only [gsoColVec]; cases (ratSolve _).solution <;> rfl
  rw [heq]
  realize_ppt [colGramEntry, RowTable.tabulate]

private theorem computableInPolyTime_mkSampleDCtx :
    ComputableInPolyTime mkSampleDCtx SampleDInput.enc encSampleDCtx := by
  have _ := computableInPolyTime_gsoColVec
  realize_ppt [mkSampleDCtx, gsoColTable, rowNormSqList]

private theorem computableInPolyTime_residualCenter :
    ComputableInPolyTime
      (fun p : SampleDInput × ℕ × List ℤ => residualCenter p.1 p.2.1 p.2.2)
      (encProd SampleDInput.enc (encProd encUnary (encList encIntBin))) (encList encRat) := by
  realize_ppt [residualCenter]

private theorem isPPTOn_sampleDStep :
    IsPPTOn (encProd encSampleDCtx (encList encIntBin)) (encList encIntBin)
      (fun p => sampleDStep p.1 p.2) := by
  have _ := isPPTOn_sampleZ
  have _ := computableInPolyTime_residualCenter
  realize_ppt [sampleDStep]

/-- The explicit parameter schedule `SampleDInput.ofPrecision` is computable in deterministic
polynomial time when `precBits` is encoded in unary (`encUnary`). -/
theorem SampleDInput.computableInPolyTime_ofPrecision {α : Type} {encIn : α ↪ List Bool}
    {basis : α → IntTable} {center : α → List ℚ} {sSq : α → ℚ} {precBits : α → ℕ}
    (hbasis : ComputableInPolyTime basis encIn IntTable.enc)
    (hcenter : ComputableInPolyTime center encIn (encList encRat))
    (hsSq : ComputableInPolyTime sSq encIn encRat)
    (hprecBits : ComputableInPolyTime precBits encIn encUnary) :
    ComputableInPolyTime
      (fun a => SampleDInput.ofPrecision (basis a) (center a) (sSq a) (precBits a))
      encIn SampleDInput.enc := by
  have _ := binary_clog_two
  realize_ppt [SampleDInput.ofPrecision]

private theorem rat_abs_cast_le_of_num_le {q : ℚ} {L : ℕ} (h : q.num.natAbs ≤ 2 ^ L) :
    |(q : ℝ)| ≤ (2 : ℝ) ^ L := by
  rw [Rat.cast_def, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.pos)).trans (by exact_mod_cast h)

private theorem rat_inv_cast_le_of_den_le {q : ℚ} {L : ℕ} (hq : 0 < q) (h : q.den ≤ 2 ^ L) :
    (q : ℝ)⁻¹ ≤ (2 : ℝ) ^ L := by
  rw [Rat.cast_def, inv_div]
  have hnum : (1 : ℝ) ≤ (q.num : ℝ) := by exact_mod_cast Rat.num_pos.mpr hq
  exact (div_le_self (Nat.cast_nonneg _) hnum).trans (by exact_mod_cast h)

private def SampleDSizeInv (ctx : SampleDCtx) (r : ℕ) (coords : List ℤ) : Prop :=
  coords.length = r ∧ ∀ z ∈ coords, z.natAbs ≤ (2 ^ (6 * (encSampleDCtx ctx).length + 6)) ^ r

private theorem sampleDSizeInv_abs_res_le (ctx : SampleDCtx) {r start k : ℕ} {coords : List ℤ}
    (hr : r ≤ (encSampleDCtx ctx).length) (hinv : SampleDSizeInv ctx r coords) :
    let L := (encSampleDCtx ctx).length
    let K := (2 : ℝ) ^ (6 * L + 6)
    |((ctx.inp.center.getD k 0 : ℚ) : ℝ) -
        ∑ j : Fin r, (coords.getD j.val 0 : ℝ) * (ctx.inp.basis.entry k (start + j.val) : ℝ)| ≤
      (2 : ℝ) ^ (2 * L + 1) * K ^ r := by
  intro L K
  have hinp : (SampleDInput.enc ctx.inp).length ≤ L := encSampleDCtx_inp_length_le ctx
  have hBlen : (IntTable.enc ctx.inp.basis).length ≤ L :=
    (SampleDInput.enc_basis_length_le ctx.inp).trans hinp
  have hc : |((ctx.inp.center.getD k 0 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ L :=
    rat_abs_cast_le_of_num_le
      (list_getD_rat_bounds ((SampleDInput.enc_center_length_le ctx.inp).trans hinp)).1
  have hKr : (1 : ℝ) ≤ K ^ r := one_le_pow₀ (by dsimp only [K]; norm_cast; exact Nat.one_le_two_pow)
  have hterm (j : Fin r) :
      |(coords.getD j.val 0 : ℝ) * (ctx.inp.basis.entry k (start + j.val) : ℝ)| ≤
        K ^ r * (2 : ℝ) ^ L := by
    have hj : j.val < coords.length := hinv.1.symm ▸ j.isLt
    have hz : |(coords.getD j.val 0 : ℝ)| ≤ K ^ r := by
      rw [List.getD_eq_getElem _ _ hj, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      dsimp only [K]
      exact_mod_cast hinv.2 _ (List.getElem_mem hj)
    have hb : |(ctx.inp.basis.entry k (start + j.val) : ℝ)| ≤ (2 : ℝ) ^ L := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (IntTable.natAbs_entry_lt_two_pow_enc ctx.inp.basis k _).le.trans
        (Nat.pow_le_pow_right (by omega) hBlen)
    rw [abs_mul]
    exact mul_le_mul hz hb (abs_nonneg _) (by positivity)
  have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum fun j _ => hterm j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hr1 : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast (Nat.add_le_add_right hr 1).trans Nat.lt_two_pow_self.le
  calc _ ≤ |((ctx.inp.center.getD k 0 : ℚ) : ℝ)| +
            |∑ j : Fin r, (coords.getD j.val 0 : ℝ) *
              (ctx.inp.basis.entry k (start + j.val) : ℝ)| := abs_sub _ _
    _ ≤ (2 : ℝ) ^ L * K ^ r + (r : ℝ) * (K ^ r * (2 : ℝ) ^ L) := by
          have h2L : (0 : ℝ) ≤ (2 : ℝ) ^ L := by positivity
          nlinarith [hKr, hc, hsum]
    _ = ((r : ℝ) + 1) * (2 : ℝ) ^ L * K ^ r := by ring
    _ ≤ (2 : ℝ) ^ (L + 1) * (2 : ℝ) ^ L * K ^ r := by gcongr
    _ = (2 : ℝ) ^ (2 * L + 1) * K ^ r := by rw [← pow_add, show L + 1 + L = 2 * L + 1 by omega]

private theorem sampleDSizeInv_abs_dot_le (ctx : SampleDCtx) {r i : ℕ} {coords : List ℤ}
    (hr : r ≤ ctx.inp.basis.numCols) (hinv : SampleDSizeInv ctx r coords) :
    let L := (encSampleDCtx ctx).length
    |((ListMatrix.dotProduct ctx.inp.basis.numRows (ctx.gso.rows.getD i [])
        (residualCenter ctx.inp (i + 1) coords) : ℚ) : ℝ)| ≤
      (2 : ℝ) ^ (4 * L + 1) * ((2 ^ (6 * L + 6) : ℕ) : ℝ) ^ r := by
  intro L
  set K : ℕ := 2 ^ (6 * L + 6)
  have hBlen : (IntTable.enc ctx.inp.basis).length ≤ L :=
    (SampleDInput.enc_basis_length_le ctx.inp).trans (encSampleDCtx_inp_length_le ctx)
  have hmL : ctx.inp.basis.numRows ≤ L := (IntTable.numRows_le_length_enc _).trans hBlen
  have hrL : r ≤ L := hr.trans ((IntTable.numCols_le_length_enc _).trans hBlen)
  rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range, Rat.cast_sum]
  have htk (k : Fin ctx.inp.basis.numRows) :
      |(((ctx.gso.rows.getD i []).getD k.val 0 *
          (residualCenter ctx.inp (i + 1) coords).getD k.val 0 : ℚ) : ℝ)| ≤
        (2 : ℝ) ^ (3 * L + 1) * (K : ℝ) ^ r := by
    rw [Rat.cast_mul, abs_mul]
    have hg : |((ctx.gso.rows.getD i []).getD k.val 0 : ℝ)| ≤ (2 : ℝ) ^ L := by
      by_cases hkl : k.val < (ctx.gso.rows.getD i []).length
      · rw [List.getD_eq_getElem _ _ hkl]
        exact rat_abs_cast_le_of_num_le <|
          (RatTable.natAbs_num_and_den_lt_two_pow_enc (List.getElem_mem hkl)).1.le.trans
            (Nat.pow_le_pow_right (by omega) (encSampleDCtx_gso_length_le ctx))
      · rw [List.getD_eq_default _ _ (not_lt.mp hkl)]; simp
    have hres : |((residualCenter ctx.inp (i + 1) coords).getD k.val 0 : ℝ)| ≤
        (2 : ℝ) ^ (2 * L + 1) * (K : ℝ) ^ r := by
      simp only [residualCenter, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range k.isLt, Option.map_some, Option.getD_some, hinv.1,
        List.sum_map_range, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
      simp only [← List.getD_eq_getElem?_getD]
      simpa only [K, Nat.cast_pow, Nat.cast_ofNat] using
        sampleDSizeInv_abs_res_le ctx (start := i + 1) (k := k.val) hrL hinv
    calc _ ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ (2 * L + 1) * (K : ℝ) ^ r) :=
          mul_le_mul hg hres (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (3 * L + 1) * (K : ℝ) ^ r := by
          rw [← mul_assoc, ← pow_add, show L + (2 * L + 1) = 3 * L + 1 by omega]
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    ((Finset.sum_le_sum fun k _ => htk k).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm2 : (ctx.inp.basis.numRows : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast hmL.trans Nat.lt_two_pow_self.le
  calc _ ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ (3 * L + 1) * (K : ℝ) ^ r) := by gcongr
    _ = (2 : ℝ) ^ (4 * L + 1) * (K : ℝ) ^ r := by
        rw [← mul_assoc, ← pow_add, show L + (3 * L + 1) = 4 * L + 1 by omega]

private theorem sampleDSizeInv_sqrt_tail_le (ctx : SampleDCtx) {d : ℚ}
    (hsPos : 0 < ctx.inp.sSq) (hdPos : 0 < d)
    (hdInv : (d : ℝ)⁻¹ ≤ (2 : ℝ) ^ (encSampleDCtx ctx).length) :
    let L := (encSampleDCtx ctx).length
    (ctx.inp.tail : ℝ) * Real.sqrt ((ctx.inp.sSq / d : ℚ) : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by
  intro L
  have hinp : (SampleDInput.enc ctx.inp).length ≤ L := encSampleDCtx_inp_length_le ctx
  have hsLe : (ctx.inp.sSq : ℝ) ≤ (2 : ℝ) ^ L := by
    have hsR : (0 : ℝ) < (ctx.inp.sSq : ℝ) := Rat.cast_pos.mpr hsPos
    simpa only [abs_of_pos hsR] using rat_abs_cast_le_of_num_le <|
      (natAbs_num_lt_two_pow_length_encRat _).le.trans
        (Nat.pow_le_pow_right (by omega) ((SampleDInput.enc_sSq_length_le ctx.inp).trans hinp))
  have hsq : ((ctx.inp.sSq / d : ℚ) : ℝ) ≤ ((2 : ℝ) ^ L) ^ 2 := by
    rw [Rat.cast_div, div_eq_mul_inv, sq]
    exact mul_le_mul hsLe hdInv (inv_nonneg.mpr (Rat.cast_nonneg.mpr hdPos.le)) (by positivity)
  have hsqrt : Real.sqrt ((ctx.inp.sSq / d : ℚ) : ℝ) ≤ (2 : ℝ) ^ L :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have ht2 : (ctx.inp.tail : ℝ) ≤ (2 : ℝ) ^ L := by
    have htL : ctx.inp.tail ≤ L := by
      simpa only [encUnary_apply, List.length_replicate] using
        (SampleDInput.enc_tail_length_le ctx.inp).trans hinp
    exact_mod_cast htL.trans Nat.lt_two_pow_self.le
  exact (mul_le_mul ht2 hsqrt (Real.sqrt_nonneg _) (by positivity)).trans_eq
    (by rw [← pow_add, two_mul])

private theorem sampleDSizeInv_step (ctx : SampleDCtx) {r : ℕ} {coords next : List ℤ}
    (hr : r ≤ ctx.inp.basis.numCols) (hinv : SampleDSizeInv ctx r coords)
    (hnext : next ∈ (ProbComp.eval (sampleDStep ctx coords)).support) :
    SampleDSizeInv ctx (r + 1) next := by
  set L := (encSampleDCtx ctx).length
  set K : ℕ := 2 ^ (6 * L + 6)
  rw [sampleDStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
  obtain ⟨z, hz, rfl⟩ := hnext
  refine ⟨by simp [hinv.1], fun w hw => ?_⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · split_ifs at hz with hcond
    · obtain ⟨hsPos, hdPos⟩ : 0 < ctx.inp.sSq ∧
          0 < ctx.normSq.getD (ctx.inp.basis.numCols - 1 - coords.length) 0 := by simpa using hcond
      set i := ctx.inp.basis.numCols - 1 - coords.length
      set g := ctx.gso.rows.getD i []
      set d := ctx.normSq.getD i 0
      set res := residualCenter ctx.inp (i + 1) coords
      set mu : ℝ := ((ListMatrix.dotProduct ctx.inp.basis.numRows g res / d : ℚ) : ℝ)
      have hsup : |(w : ℝ) - mu| ≤
          (ctx.inp.tail : ℝ) * Real.sqrt ((ctx.inp.sSq / d : ℚ) : ℝ) + 3 :=
        mem_support_sampleZ_abs_sub_le _ (div_pos hsPos hdPos) hz
      have hdInv : (d : ℝ)⁻¹ ≤ (2 : ℝ) ^ L := rat_inv_cast_le_of_den_le hdPos
        (list_getD_rat_bounds (encSampleDCtx_normSq_length_le ctx)).2
      have hcPrime : |mu| ≤ (2 : ℝ) ^ (5 * L + 1) * (K : ℝ) ^ r := by
        dsimp only [mu]
        rw [Rat.cast_div, div_eq_mul_inv, abs_mul, abs_inv,
          abs_of_pos (a := (d : ℝ)) (Rat.cast_pos.mpr hdPos)]
        exact (mul_le_mul (sampleDSizeInv_abs_dot_le ctx hr hinv) hdInv
          (by positivity) (by positivity)).trans_eq
          (by rw [mul_right_comm, ← pow_add, show 4 * L + 1 + L = 5 * L + 1 by omega])
      have hprod := sampleDSizeInv_sqrt_tail_le ctx hsPos hdPos hdInv
      have hKr : (1 : ℝ) ≤ (K : ℝ) ^ r := by exact_mod_cast Nat.one_le_pow r K Nat.one_le_two_pow
      have hpow_le : (2 : ℝ) ^ (5 * L + 1) + (2 : ℝ) ^ (2 * L) + 3 ≤ (K : ℝ) := by
        have h1 : (2 : ℝ) ^ (5 * L + 1) ≤ (2 : ℝ) ^ (6 * L + 4) :=
          pow_le_pow_right₀ one_le_two (by omega)
        have h2 : (2 : ℝ) ^ (2 * L) ≤ (2 : ℝ) ^ (6 * L + 4) :=
          pow_le_pow_right₀ one_le_two (by omega)
        have h3R : (3 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 4) :=
          (by norm_num : (3 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_right₀ one_le_two (by omega))
        have hKeq : (K : ℝ) = 4 * (2 : ℝ) ^ (6 * L + 4) := by
          rw [show K = 2 ^ (6 * L + 4) * 2 ^ 2 by rw [← pow_add]]
          push_cast
          ring
        linarith
      have habs : (w.natAbs : ℝ) ≤ |(w : ℝ) - mu| + |mu| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        simpa [sub_add_cancel] using abs_add_le ((w : ℝ) - mu) mu
      have htail_sc : (2 : ℝ) ^ (2 * L) + 3 ≤ ((2 : ℝ) ^ (2 * L) + 3) * (K : ℝ) ^ r :=
        le_mul_of_one_le_right (by positivity) hKr
      have htot := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (Nat.cast_nonneg K) r)
      have hwR : (w.natAbs : ℝ) ≤ (K : ℝ) ^ (r + 1) := by
        rw [pow_succ']
        linarith
      exact_mod_cast hwR
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
      subst hz
      exact Nat.zero_le _
  · exact (hinv.2 w hw).trans (Nat.pow_le_pow_right Nat.one_le_two_pow (Nat.le_succ r))

private theorem length_enc_of_sampleDSizeInv (ctx : SampleDCtx) {r : ℕ} {coords : List ℤ}
    (hr : r ≤ ctx.inp.basis.numCols) (hinv : SampleDSizeInv ctx r coords) :
    let L := (encSampleDCtx ctx).length
    (encList encIntBin coords).length ≤ L * (2 * ((6 * L + 6) * L + 2) + 1) := by
  intro L
  have hrL : r ≤ L := hr.trans ((IntTable.numCols_le_length_enc _).trans
    ((SampleDInput.enc_basis_length_le ctx.inp).trans (encSampleDCtx_inp_length_le ctx)))
  refine (length_encList_le encIntBin coords fun z hz => ?_).trans
    (hinv.1 ▸ Nat.mul_le_mul_right _ hrL)
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ ((6 * L + 6) * L) :=
    (hinv.2 z hz).trans ((Nat.pow_le_pow_right Nat.one_le_two_pow hrL).trans_eq (pow_mul ..).symm)
  have h2 := (Nat.size_le_size h1).trans_eq Nat.size_pow
  omega

/-- Unconditional strict-PPT certificate for `sampleDComp` on `SampleDInput.enc` outputting
framed signed-binary coordinate lists `encList encIntBin`. -/
theorem isPPTOn_sampleDComp :
    IsPPTOn SampleDInput.enc (encList encIntBin) sampleDComp := by
  have hloop : IsPPTOn encSampleDCtx (encList encIntBin)
      (fun ctx => OracleComp.iterate ctx.inp.basis.numCols (sampleDStep ctx) []) :=
    (IsPPTOn.iterateWith_spec
      (by realize_ppt) (by realize_ppt) isPPTOn_sampleDStep
      SampleDSizeInv
      (fun _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩)
      (fun ctx _ _ hi hinv _ hnext => sampleDSizeInv_step ctx hi.le hinv hnext)
      (size := fun ctx =>
        let L := (encSampleDCtx ctx).length
        L * (2 * ((6 * L + 6) * L + 2) + 1))
      (by growth_poly)
      (fun ctx _ _ hi hinv => length_enc_of_sampleDSizeInv ctx hi hinv)).1
  exact hloop.preprocess computableInPolyTime_mkSampleDCtx

end PolyTimeCert

/-! ### 4. Output-length and degenerate-input contracts -/

section Degenerate

private theorem mem_support_iterate_sampleDStep_length (ctx : SampleDCtx) :
    ∀ t z, z ∈ (ProbComp.eval (OracleComp.iterate t (sampleDStep ctx) [])).support →
      z.length = t := by
  intro t
  induction t with
  | zero => intro z hz; simp at hz; simp [hz]
  | succ t ih =>
    intro z hz
    simp only [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨prev, hprev, hstep⟩ := hz
    rw [sampleDStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨a, -, rfl⟩ := hstep
    simp [ih prev hprev]

/-- Every output in the support of `sampleDComp inp` has length `inp.basis.numCols`. -/
theorem length_eq_of_mem_support_sampleDComp (inp : SampleDInput) {z : List ℤ}
    (hz : z ∈ (ProbComp.eval (sampleDComp inp)).support) :
    z.length = inp.basis.numCols :=
  mem_support_iterate_sampleDStep_length (mkSampleDCtx inp) inp.basis.numCols z hz

/-- When `inp.sSq ≤ 0`, `sampleDComp inp` deterministically outputs `inp.basis.numCols` zeros. -/
theorem eval_sampleDComp_of_sSq_le_zero (inp : SampleDInput) (hs : inp.sSq ≤ 0) :
    ProbComp.eval (sampleDComp inp) = PMF.pure (List.replicate inp.basis.numCols 0) := by
  have hnot : ¬ (0 < inp.sSq) := not_lt.mpr hs
  have hgen : ∀ t, ProbComp.eval (OracleComp.iterate t (sampleDStep (mkSampleDCtx inp)) []) =
      PMF.pure (List.replicate t 0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih, PMF.pure_bind, sampleDStep,
        ProbComp.eval_map]
      simp only [mkSampleDCtx, hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_map, List.replicate_succ]
  exact hgen inp.basis.numCols

/-- Whenever column `j` of `inp.basis` lies in the `ℝ`-span of strictly earlier columns, entry `j`
of every supported output of `sampleDComp inp` is `0`. -/
theorem getD_eq_zero_of_mem_support_sampleDComp_of_mem_span (inp : SampleDInput) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (hrows : inp.basis.numRows = m) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), inp.basis.entry r.val c.val = B r c) {j : Fin n}
    (hspan : (WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)) ∈
      Submodule.span ℝ ((fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) ''
        Set.Iio j))
    {z : List ℤ} (hz : z ∈ (ProbComp.eval (sampleDComp inp)).support) :
    z.getD j.val 0 = 0 := by
  have hd0 : (mkSampleDCtx inp).normSq.getD j.val 0 = 0 := by
    have hj : j.val < inp.basis.numCols := hcols ▸ j.isLt
    simp only [mkSampleDCtx, rowNormSqList, gsoColTable, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, hrows,
      ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range]
    exact Finset.sum_eq_zero fun k _ => by
      simp only [← List.getD_eq_getElem?_getD]
      rw [gsoColVec_eq_zero_of_mem_span hrows hmat hspan k.val k.isLt, mul_zero]
  have hgen : ∀ t ≤ n, ∀ w ∈ (ProbComp.eval
      (OracleComp.iterate t (sampleDStep (mkSampleDCtx inp)) [])).support,
      n - t ≤ j.val → w.getD (j.val - (n - t)) 0 = 0 := by
    intro t
    induction t with
    | zero => intro _ _ _ h; omega
    | succ t ih =>
      intro ht w hw hj
      simp only [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hw
      obtain ⟨prev, hprev, hstep⟩ := hw
      have hlen : prev.length = t := mem_support_iterate_sampleDStep_length _ t prev hprev
      rw [sampleDStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
      obtain ⟨a, ha, rfl⟩ := hstep
      by_cases hjeq : j.val = n - (t + 1)
      · have hidx : (mkSampleDCtx inp).inp.basis.numCols - 1 - prev.length = j.val := by
          dsimp only [mkSampleDCtx]; omega
        rw [show (mkSampleDCtx inp).normSq.getD
            ((mkSampleDCtx inp).inp.basis.numCols - 1 - prev.length) 0 = 0 from hidx ▸ hd0] at ha
        simp only [lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
        rw [ha, hjeq, Nat.sub_self, List.getD_cons_zero]
      · have hsub : j.val - (n - (t + 1)) = (j.val - (n - t)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
        exact ih (Nat.le_of_succ_le ht) prev hprev (by omega)
  have h := hgen n le_rfl z (hcols ▸ hz) (by omega)
  simpa using h

end Degenerate

/-! ### 5. Statistical closeness (`CloseTo`) to `sampleD` and `ZLattice.discreteGaussian` -/

section Closeness

private noncomputable def idealStep {m n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin m))
    (hli : LinearIndependent ℝ cols) (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin m))
    (i : Fin n) (coords : List ℤ) : PMF (List ℤ) :=
  let s_i : ℝ := s / ‖gramSchmidt ℝ cols i‖
  let hs_i : 0 < s_i := div_pos hs (norm_pos_iff.mpr (gramSchmidt_ne_zero i hli))
  let res : EuclideanSpace ℝ (Fin m) :=
    c - ∑ l : Fin n, if i < l then coords.getD (l.val - (i.val + 1)) 0 • cols l else 0
  (ZLattice.discreteGaussianInt s_i hs_i
    (⟪gramSchmidt ℝ cols i, res⟫ / ‖gramSchmidt ℝ cols i‖ ^ 2)).map (· :: coords)

private noncomputable def idealIter {m n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin m))
    (hli : LinearIndependent ℝ cols) (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin m)) :
    (t : ℕ) → t ≤ n → PMF (List ℤ)
  | 0, _ => PMF.pure []
  | t + 1, ht =>
    (idealIter cols hli s hs c t (Nat.le_of_succ_le ht)).bind
      (idealStep cols hli s hs c ⟨n - 1 - t, by omega⟩)

private theorem mem_support_idealIter_length {m n : ℕ}
    (cols : Fin n → EuclideanSpace ℝ (Fin m)) (hli : LinearIndependent ℝ cols)
    (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin m)) :
    ∀ (t : ℕ) (ht : t ≤ n), ∀ l ∈ (idealIter cols hli s hs c t ht).support, l.length = t := by
  intro t
  induction t with
  | zero => intro _ l hl; simp [idealIter] at hl; simp [hl]
  | succ t ih =>
    intro ht l hl
    simp only [idealIter, PMF.mem_support_bind_iff] at hl
    obtain ⟨prev, hprev, hst⟩ := hl
    simp only [idealStep, PMF.mem_support_map_iff] at hst
    obtain ⟨_, -, rfl⟩ := hst
    simp [ih (Nat.le_of_succ_le ht) prev hprev]

private theorem residualCenter_cast {T : IntTable} {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ}
    {center : List ℚ} (hrows : T.numRows = m)
    (hmat : ∀ (r : Fin m) (c : Fin n), T.entry r.val c.val = B r c)
    {start : ℕ} {coords : List ℤ} (hbound : start + coords.length ≤ n) (inp : SampleDInput)
    (hb : inp.basis = T) (hc : inp.center = center) :
    ratToEuclidean (fun k : Fin m => (residualCenter inp start coords).getD k.val 0) =
      WithLp.toLp 2 (fun k : Fin m => (center.getD k.val 0 : ℝ)) -
        ∑ j : Fin coords.length, coords.getD j.val 0 •
          WithLp.toLp 2 fun k : Fin m => (B k ⟨start + j.val, by omega⟩ : ℝ) := by
  ext k
  rw [ratToEuclidean_apply, PiLp.sub_apply, show (∑ j : Fin coords.length, coords.getD j.val 0 •
      WithLp.toLp 2 fun k : Fin m => (B k ⟨start + j.val, by omega⟩ : ℝ)) k =
        ∑ j : Fin coords.length, (coords.getD j.val 0 •
          WithLp.toLp 2 fun k : Fin m => (B k ⟨start + j.val, by omega⟩ : ℝ)) k from by
      simp [WithLp.ofLp_sum]]
  simp only [residualCenter, hb, hc, hrows, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range k.isLt, Option.map_some, Option.getD_some,
    List.sum_map_range, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    PiLp.smul_apply, zsmul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hmat k ⟨start + j.val, by omega⟩]

private theorem sampleDOneDimErr_nonneg (t p mt : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    0 ≤ sampleDOneDimErr t p mt ε := by
  unfold sampleDOneDimErr
  have h1 : 0 ≤ 1 - 1 / (16 * (2 * (t : ℝ) + 6)) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have h3 : 0 < 1 - ε := by linarith
  have h4 : 0 ≤ 1 + ε := by linarith
  positivity

private theorem sampleDStep_center_eq (inp : SampleDInput) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (hrows : inp.basis.numRows = m) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), inp.basis.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    {coords : List ℤ} (hlt : coords.length < n) :
    let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
    let cVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
    let i : Fin n := ⟨n - 1 - coords.length, by omega⟩
    ((ListMatrix.dotProduct inp.basis.numRows ((mkSampleDCtx inp).gso.rows.getD i.val [])
        (residualCenter inp (i.val + 1) coords) /
          (mkSampleDCtx inp).normSq.getD i.val 0 : ℚ) : ℝ) =
      ⟪gramSchmidt ℝ cols i,
        cVec - ∑ l : Fin n, if i < l then coords.getD (l.val - (i.val + 1)) 0 • cols l else 0⟫ /
        ‖gramSchmidt ℝ cols i‖ ^ 2 := by
  intro cols cVec i
  have hd_cast := rowNormSqList_getD_eq inp hrows hcols hmat hli i
  have hg_row : (mkSampleDCtx inp).gso.rows.getD i.val [] = gsoColVec inp.basis i.val := by
    have hi : i.val < inp.basis.numCols := hcols ▸ i.isLt
    simp [mkSampleDCtx, gsoColTable, List.getD_eq_getElem?_getD, hi]
  rw [Rat.cast_div, hd_cast, hg_row, hrows, ListMatrix.dotProduct_eq_sum_map_range,
    List.sum_map_range]
  change ((dotProduct (fun k : Fin m => (gsoColVec inp.basis i.val).getD k.val 0)
      (fun k : Fin m => (residualCenter inp (i.val + 1) coords).getD k.val 0) : ℚ) : ℝ) / _ = _
  have hi_val : i.val = n - 1 - coords.length := rfl
  rw [← inner_ratToEuclidean, gsoColVec_eq_gramSchmidt hrows hmat hli i,
    residualCenter_cast hrows hmat (by omega) inp rfl rfl]
  congr 3
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun j => (⟨i.val + 1 + j.val, by have := j.isLt; omega⟩ : Fin n))
    (fun j _ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by have := j.isLt; omega)⟩)
    (fun _ _ _ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
    (fun l hl => by
      have hli' : i.val < l.val := (Finset.mem_filter.mp hl).2
      exact ⟨⟨l.val - (i.val + 1), by have := l.isLt; omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    fun j _ => by simp only [Nat.add_sub_cancel_left]; rfl

private theorem closeTo_sampleDStep_idealStep (inp : SampleDInput) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (hrows : inp.basis.numRows = m) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), inp.basis.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    (hsSq : 0 < inp.sSq)
    (hs1 : ∀ j : Fin n, 1 ≤ Real.sqrt (inp.sSq : ℝ) /
      ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hη : ∀ j : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt (inp.sSq : ℝ) /
        ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec)
    {coords : List ℤ} (hlt : coords.length < n) :
    let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
    let cVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
    CloseTo (ProbComp.eval (sampleDStep (mkSampleDCtx inp) coords))
      (idealStep cols hli (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq))
        cVec ⟨n - 1 - coords.length, by omega⟩ coords)
      (ENNReal.ofReal (sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε)) := by
  intro cols cVec
  by_cases ht : 1 ≤ inp.tail
  · let i : Fin n := ⟨n - 1 - coords.length, by omega⟩
    have hgn_pos : 0 < ‖gramSchmidt ℝ cols i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hli)
    have hd_cast := rowNormSqList_getD_eq inp hrows hcols hmat hli i
    have hd_pos : 0 < (mkSampleDCtx inp).normSq.getD i.val 0 :=
      Rat.cast_pos.mp (hd_cast ▸ pow_pos hgn_pos 2)
    have hsqrt_eq : Real.sqrt (((inp.sSq / (mkSampleDCtx inp).normSq.getD i.val 0 : ℚ) : ℝ)) =
        Real.sqrt (inp.sSq : ℝ) / ‖gramSchmidt ℝ cols i‖ := by
      rw [Rat.cast_div, hd_cast, Real.sqrt_div (by exact_mod_cast hsSq.le), Real.sqrt_sq hgn_pos.le]
    have hcenter_eq := sampleDStep_center_eq inp B hrows hcols hmat hli hlt
    have hz := (closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le
      ⟨inp.sSq / (mkSampleDCtx inp).normSq.getD i.val 0,
        ListMatrix.dotProduct inp.basis.numRows ((mkSampleDCtx inp).gso.rows.getD i.val [])
          (residualCenter inp (i.val + 1) coords) / (mkSampleDCtx inp).normSq.getD i.val 0,
        inp.tail, inp.prec, inp.maxTrials⟩
      (div_pos hsSq hd_pos) (hsqrt_eq.symm ▸ hs1 i) ht hε0 hε (hsqrt_eq.symm ▸ hη i) hprec).map
        (· :: coords)
    have hcond : (decide (0 < (mkSampleDCtx inp).inp.sSq) &&
        decide (0 < (mkSampleDCtx inp).normSq.getD
          ((mkSampleDCtx inp).inp.basis.numCols - 1 - coords.length) 0)) = true := by
      rw [Bool.and_eq_true, show (mkSampleDCtx inp).inp.basis.numCols - 1 - coords.length = i.val
        from by dsimp only [mkSampleDCtx]; rw [hcols]]
      exact ⟨decide_eq_true hsSq, decide_eq_true hd_pos⟩
    rw [sampleDStep, ProbComp.eval_map, ite_eq_left hcond, idealStep]
    simp only [show (mkSampleDCtx inp).inp = inp from rfl, hcols]
    dsimp only [cols, cVec, i] at hsqrt_eq hcenter_eq hz ⊢
    have hdg : ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) {c₁ c₂ : ℝ}, s₁ = s₂ → c₁ = c₂ →
        ZLattice.discreteGaussianInt s₁ h₁ c₁ = ZLattice.discreteGaussianInt s₂ h₂ c₂ := by
      rintro _ _ _ _ _ _ rfl rfl; rfl
    exact (hdg _ _ hsqrt_eq hcenter_eq) ▸ hz
  · have ht0 : inp.tail = 0 := by omega
    have hge1 : (1 : ℝ) ≤ sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε := by
      rw [ht0, sampleDOneDimErr]
      have h1 : 0 ≤ (1 - 1 / (16 * (2 * (0 : ℝ) + 6))) ^ inp.maxTrials :=
        pow_nonneg (by norm_num) _
      have h2 : 0 ≤ (8 * (0 : ℝ) + 24) / (2 : ℝ) ^ inp.prec := by positivity
      have h3 : (1 : ℝ) ≤ (1 + ε) / (1 - ε) := (one_le_div (by linarith)).mpr (by linarith)
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, mul_one] at h1 h2 ⊢
      linarith
    exact CloseTo.of_one_sub_mul_le fun _ => by
      rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr hge1), zero_mul]
      exact zero_le

private theorem idealIter_apply_suffix {m n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin m))
    (hli : LinearIndependent ℝ cols) (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin m))
    (z : Fin n → ℤ) :
    ∀ (t : ℕ) (ht : t ≤ n),
      idealIter cols hli s hs c t ht (List.ofFn fun j : Fin t => z ⟨n - t + j.val, by omega⟩) =
        ∏ j : Fin t,
          let idx : Fin n := ⟨n - t + j.val, by omega⟩
          let c' := ⟪gramSchmidt ℝ cols idx,
              c - ∑ l : Fin n, if idx < l then z l • cols l else 0⟫ /
            ‖gramSchmidt ℝ cols idx‖ ^ 2
          ZLattice.discreteGaussianInt (s / ‖gramSchmidt ℝ cols idx‖)
            (div_pos hs (norm_pos_iff.mpr (gramSchmidt_ne_zero idx hli))) c' (z idx) := by
  classical
  intro t
  induction t with
  | zero => intro _; simp [idealIter]
  | succ t ih =>
    intro ht
    let i : Fin n := ⟨n - (t + 1), by omega⟩
    let suf : List ℤ := List.ofFn fun j : Fin t => z ⟨n - t + j.val, by omega⟩
    have hcons : (List.ofFn fun j : Fin (t + 1) => z ⟨n - (t + 1) + j.val, by omega⟩) =
        z i :: suf := by
      rw [List.ofFn_succ]
      exact congrArg (z i :: ·) (congrArg List.ofFn (funext fun j =>
        congrArg z (Fin.ext (by dsimp only [Fin.val_succ]; omega))))
    rw [hcons, idealIter, PMF.bind_apply, tsum_eq_single suf]
    · have hidx : (⟨n - 1 - t, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only [i]; omega)
      rw [hidx, idealStep, PMF.map_apply_of_injective _ (fun _ _ h => (List.cons.inj h).1),
        ih (Nat.le_of_succ_le ht), Fin.prod_univ_succ, mul_comm]
      congr 1
      · have hsum_eq :
            (∑ l : Fin n, if i < l then suf.getD (l.val - (i.val + 1)) 0 • cols l else 0) =
            ∑ l : Fin n, if i < l then z l • cols l else 0 :=
          Finset.sum_congr rfl fun l _ => by
            split_ifs with hl
            · have hl' : n - (t + 1) < l.val := hl
              have hlt : l.val - (i.val + 1) < t := by
                have := l.isLt; dsimp only [i]; omega
              simp only [suf, List.getD_eq_getElem, List.length_ofFn, hlt, List.getElem_ofFn]
              congr 2
              exact Fin.ext (by dsimp only [i]; omega)
            · rfl
        have h0 : (⟨n - (t + 1) + 0, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only [i]; omega)
        simp only [Fin.val_zero, h0, hsum_eq]
      · exact Finset.prod_congr rfl fun j _ => by
          have he : (⟨n - (t + 1) + j.succ.val, by omega⟩ : Fin n) =
              ⟨n - t + j.val, by omega⟩ := Fin.ext (by dsimp only [Fin.val_succ]; omega)
          simp only [he]
    · intro prev hne
      have hzero : idealStep cols hli s hs c ⟨n - 1 - t, by omega⟩ prev (z i :: suf) = 0 := by
        rw [idealStep, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun a => ite_eq_right fun h => hne (List.cons.inj h).2.symm
      rw [hzero, mul_zero]

/-- Interpret the first `n` entries of `z` (zero-padded) as an element of
`Submodule.span ℤ (Set.range cols)`. -/
private def coordsToSpan {m n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin m)) (z : List ℤ) :
    Submodule.span ℤ (Set.range cols) :=
  ⟨∑ j : Fin n, z.getD j.val 0 • cols j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩

private theorem map_idealIter_apply {m n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin m))
    (hli : LinearIndependent ℝ cols) (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin m))
    (z : Fin n → ℤ) :
    (idealIter cols hli s hs c n le_rfl).map (coordsToSpan cols)
        ⟨∑ j : Fin n, z j • cols j,
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ =
      idealIter cols hli s hs c n le_rfl (List.ofFn z) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (List.ofFn z)]
  · rw [ite_eq_left]; · ext; simp [coordsToSpan, List.getElem_ofFn]
  · intro l hl
    by_cases hsup : l ∈ (idealIter cols hli s hs c n le_rfl).support
    · refine ite_eq_right fun heq => hl ?_
      have hlen : l.length = n := mem_support_idealIter_length cols hli s hs c n le_rfl l hsup
      have hval : ∑ j : Fin n, ((l.getD j.val 0 : ℝ) - z j) • cols j = 0 := by
        have hv := congrArg Subtype.val heq
        simp only [coordsToSpan, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul ℝ] at hv ⊢
        exact sub_eq_zero.mpr hv.symm
      have hcoeff := Fintype.linearIndependent_iff.mp hli _ hval
      refine List.ext_getElem (by simp [hlen]) fun j hj _ => ?_
      simp only [List.getElem_ofFn, ← List.getD_eq_getElem l 0 hj]
      exact_mod_cast sub_eq_zero.mp (hcoeff ⟨j, hlen ▸ hj⟩)
    · rw [PMF.mem_support_iff, not_not] at hsup
      split_ifs <;> simp [hsup]

private theorem map_idealIter_eq_sampleD {m n : ℕ} (cols : Fin n → EuclideanSpace ℝ (Fin m))
    (hli : LinearIndependent ℝ cols) (s : ℝ) (hs : 0 < s) (c : EuclideanSpace ℝ (Fin m)) :
    (idealIter cols hli s hs c n le_rfl).map (coordsToSpan cols) = sampleD cols hli s hs c := by
  ext v
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 v.property
  have hv : v = ⟨∑ j : Fin n, z j • cols j,
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :=
    Subtype.ext hz.symm
  rw [hv, map_idealIter_apply, sampleD_apply_sum]
  have hof : List.ofFn z = List.ofFn fun j : Fin n => z ⟨n - n + j.val, by omega⟩ :=
    List.ext_getElem (by simp) fun j hj _ => by simp
  rw [hof, idealIter_apply_suffix cols hli s hs c z n le_rfl]
  exact Finset.prod_congr rfl fun j _ => by
    have hj : (⟨n - n + j.val, by omega⟩ : Fin n) = j := Fin.ext (by simp)
    simp only [hj]

/-- Direct total-variation (`CloseTo`) bridge from `sampleDComp` mapped into
`Submodule.span ℤ (Set.range B)` to the canonical idealized sampler
`Cslib.Algorithms.LatticeReduction.sampleD`. -/
theorem closeTo_eval_sampleDComp_sampleD (inp : SampleDInput) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (hrows : inp.basis.numRows = m) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), inp.basis.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    (hsSq : 0 < inp.sSq)
    (hs1 : ∀ j : Fin n, 1 ≤ Real.sqrt (inp.sSq : ℝ) /
      ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hη : ∀ j : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt (inp.sSq : ℝ) /
        ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
    let cVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
    CloseTo
      ((ProbComp.eval (sampleDComp inp)).map fun z =>
        (⟨∑ j : Fin n, z.getD j.val 0 • cols j,
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :
          Submodule.span ℤ (Set.range cols)))
      (sampleD cols hli (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) cVec)
      (ENNReal.ofReal ((n : ℝ) * sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε)) := by
  intro cols cVec
  let s := Real.sqrt (inp.sSq : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hsSq)
  let δ := sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε
  have hδ0 : 0 ≤ δ := sampleDOneDimErr_nonneg _ _ _ hε0.le hε
  have hhyb : ∀ (t : ℕ) (ht' : t ≤ n), CloseTo
      (ProbComp.eval (OracleComp.iterate t (sampleDStep (mkSampleDCtx inp)) []))
      (idealIter cols hli s hs cVec t ht') (ENNReal.ofReal ((t : ℝ) * δ)) := by
    intro t
    induction t with
    | zero => intro _; simp [idealIter]
    | succ t ih =>
      intro ht'
      rw [OracleComp.iterate_succ, ProbComp.eval_bind, idealIter,
        show ((t + 1 : ℕ) : ℝ) * δ = (t : ℝ) * δ + δ by push_cast; ring,
        ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg t) hδ0) hδ0]
      exact (ih (Nat.le_of_succ_le ht')).bind fun coords hcoords => by
        have hlen := mem_support_idealIter_length cols hli s hs cVec t
          (Nat.le_of_succ_le ht') coords hcoords
        have hstep := closeTo_sampleDStep_idealStep inp B hrows hcols hmat hli hsSq hs1 hε0 hε hη
          hprec (hlen ▸ ht')
        dsimp only at hstep
        rwa [show (⟨n - 1 - coords.length, by omega⟩ : Fin n) = ⟨n - 1 - t, by omega⟩ from
          Fin.ext (by dsimp only; omega)] at hstep
  have hmap := (hhyb n le_rfl).map (coordsToSpan cols)
  rw [map_idealIter_eq_sampleD] at hmap
  dsimp only [sampleDComp]
  rw [hcols]
  exact hmap

/-- Total-variation (`CloseTo`) bound for `sampleDComp` mapped into `Submodule.span ℤ (Set.range B)`
against `ZLattice.discreteGaussian` for any linearly independent `m × n` integer column matrix `B`
and arbitrary rational center. -/
theorem closeTo_eval_sampleDComp_discreteGaussian (inp : SampleDInput) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (hrows : inp.basis.numRows = m) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), inp.basis.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    [DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)))]
    (hsSq : 0 < inp.sSq)
    (hs1 : ∀ j : Fin n, 1 ≤ Real.sqrt (inp.sSq : ℝ) /
      ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hη : ∀ j : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt (inp.sSq : ℝ) /
        ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
    let cVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
    CloseTo
      ((ProbComp.eval (sampleDComp inp)).map fun z =>
        (⟨∑ j : Fin n, z.getD j.val 0 • cols j,
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :
          Submodule.span ℤ (Set.range cols)))
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range cols))
        (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) cVec)
      (ENNReal.ofReal ((n : ℝ) * sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ n))) := by
  have h1 := closeTo_eval_sampleDComp_sampleD inp B hrows hcols hmat hli hsSq hs1 hε0 hε hη hprec
  have h2 := sampleD_closeTo_discreteGaussian
    (fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)) hli
    (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq))
    ε hε0 (by linarith) hη (WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ))
  have hcomb := h1.trans h2
  have hδ0 : 0 ≤ sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε :=
    sampleDOneDimErr_nonneg _ _ _ hε0.le hε
  have hle1 : ((1 - ε) / (1 + ε)) ^ n ≤ 1 :=
    pow_le_one₀ (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).mpr (by linarith))
  rwa [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hδ0) (sub_nonneg.mpr hle1)] at hcomb

/-- Specialization of `closeTo_eval_sampleDComp_discreteGaussian` to an arbitrary lattice `L`
equipped with a `ℤ`-basis `b : Module.Basis (Fin n) ℤ L` matching the columns of `B`. -/
theorem closeTo_eval_sampleDComp_basis (inp : SampleDInput) {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    [DiscreteTopology L] (b : Module.Basis (Fin n) ℤ L)
    (hb : ∀ j : Fin n,
      (b j : EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    (hrows : inp.basis.numRows = m) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), inp.basis.entry r.val c.val = B r c)
    (hsSq : 0 < inp.sSq)
    (hs1 : ∀ j : Fin n, 1 ≤ Real.sqrt (inp.sSq : ℝ) /
      ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hη : ∀ j : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt (inp.sSq : ℝ) /
        ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let cVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
    CloseTo
      ((ProbComp.eval (sampleDComp inp)).map fun z => ∑ j : Fin n, z.getD j.val 0 • b j)
      (ZLattice.discreteGaussian L
        (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) cVec)
      (ENNReal.ofReal ((n : ℝ) * sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ n))) := by
  have hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ) := by
    let G : Matrix (Fin n) (Fin n) ℤ := Bᵀ * B
    have hdet : G.det ≠ 0 := by
      intro h0
      obtain ⟨q, hq0, hGq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
        (show ((Int.castRingHom ℚ).mapMatrix G).det = 0 by rw [← RingHom.map_det, h0, map_zero])
      let D : ℕ := ∏ j : Fin n, (q j).den
      have hD0 : (D : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => (q j).pos).ne'
      let c : Fin n → ℤ := fun j => (q j).num * ((D / (q j).den : ℕ) : ℤ)
      have hc_cast (j : Fin n) : (c j : ℚ) = (D : ℚ) * q j := by
        have hdiv : ((D / (q j).den : ℕ) : ℚ) * (q j).den = D := by
          exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
        rw [← Rat.num_div_den (q j), mul_div_assoc', ← hdiv, mul_right_comm,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (q j).pos.ne'), mul_comm]
        simp only [c, Int.cast_mul, Int.cast_natCast]
      have hGc : G *ᵥ c = 0 := funext fun i => Int.cast_injective (α := ℚ) <| by
        simpa [Matrix.mulVec, dotProduct, hc_cast, Finset.mul_sum, mul_left_comm] using
          congrArg ((D : ℚ) * ·) (congrFun hGq i)
      have hBc : B *ᵥ c = 0 := funext fun r => mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).mp (by
          have hdot : (B *ᵥ c) ⬝ᵥ (B *ᵥ c) = c ⬝ᵥ (G *ᵥ c) := by
            rw [show G = Bᵀ * B from rfl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec c Bᵀ,
              Matrix.vecMul_transpose]
          simpa [dotProduct, hGc] using hdot) r (Finset.mem_univ _)
      have hc0 := Fintype.linearIndependent_iff.mp b.linearIndependent c (by
        ext r
        simpa [WithLp.ofLp_sum, hb, Matrix.mulVec, dotProduct, mul_comm] using
          congrArg (Int.cast : ℤ → ℝ) (congrFun hBc r))
      exact hq0 <| funext fun j => mul_left_cancel₀ hD0
        (by rw [← hc_cast j, hc0 j, Int.cast_zero, Pi.zero_apply, mul_zero])
    let Bℝ := B.map (Int.castRingHom ℝ)
    let Gℝ := (Int.castRingHom ℝ).mapMatrix G
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hBg : Bℝ *ᵥ g = 0 := funext fun r => by
      simpa [Bℝ, Matrix.mulVec, dotProduct, mul_comm] using
        congrArg (fun x : EuclideanSpace ℝ (Fin m) => x r) hg
    have hGg : Gℝ *ᵥ g = 0 := by
      have hG : Gℝ = Bℝᵀ * Bℝ := Matrix.ext fun i j => by simp [Gℝ, Bℝ, G, Matrix.mul_apply]
      rw [hG, ← Matrix.mulVec_mulVec, hBg, Matrix.mulVec_zero]
    have hdetR : IsUnit Gℝ.det :=
      RingHom.map_det (Int.castRingHom ℝ) G ▸ isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hdet)
    have h0 := congrArg (Gℝ⁻¹ *ᵥ ·) hGg
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetR, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h0
    exact congrFun h0
  have hL : L = Submodule.span ℤ (Set.range fun j : Fin n =>
      WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)) := by
    have hsp := congrArg (Submodule.map L.subtype) b.span_eq
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at hsp
    simpa only [Function.comp_def, Submodule.coe_subtype, hb] using hsp.symm
  subst hL
  have h := closeTo_eval_sampleDComp_discreteGaussian inp B hrows hcols hmat hli hsSq hs1 hε0 hε
    hη hprec
  dsimp only at h ⊢
  rwa [show (fun z : List ℤ => ∑ j : Fin n, z.getD j.val 0 • b j) =
      coordsToSpan (fun j => WithLp.toLp 2 fun r => (B r j : ℝ)) from
        funext fun z => Subtype.ext (by simp [coordsToSpan, hb])]

/-- Specialization of `closeTo_eval_sampleDComp_discreteGaussian` to the full-rank column lattice
`Cslib.Crypto.SIS.MR07.intLattice B` of a nonsingular square integer matrix `B`. -/
theorem closeTo_eval_sampleDComp_intLattice (inp : SampleDInput) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hrows : inp.basis.numRows = n) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (r c : Fin n), inp.basis.entry r.val c.val = B r c) (hB : B.det ≠ 0)
    (hsSq : 0 < inp.sSq)
    (hs1 : ∀ j : Fin n, 1 ≤ Real.sqrt (inp.sSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hη : ∀ j : Fin n, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt (inp.sSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    let cVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r => (inp.center.getD r.val 0 : ℝ)
    CloseTo
      ((ProbComp.eval (sampleDComp inp)).map fun z =>
        (⟨∑ j : Fin n, z.getD j.val 0 • intCol B j,
          Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : intLattice B))
      (ZLattice.discreteGaussian (intLattice B)
        (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) cVec)
      (ENNReal.ofReal ((n : ℝ) * sampleDOneDimErr inp.tail inp.prec inp.maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ n))) := by
  have hli : LinearIndependent ℝ (intCol B) :=
    (linearIndependent_intCol_iff_det_ne_zero B).mpr hB
  have : DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin n => WithLp.toLp 2 fun r : Fin n => (B r j : ℝ))) :=
    inferInstanceAs (DiscreteTopology (intLattice B))
  exact closeTo_eval_sampleDComp_discreteGaussian inp B hrows hcols hmat hli hsSq hs1 hε0 hε
    hη hprec

private theorem sampleDOneDimErr_le_two_mul_half_pow {t : ℕ} (ht : 2 ≤ t) {ε : ℝ}
    (hε : ε ≤ 1 / 2) :
    sampleDOneDimErr t (t + Nat.clog 2 (8 * t + 24) + 1) (16 * (2 * t + 6) * t) ε ≤
      2 * (1 / 2 : ℝ) ^ t := by
  have ht1 : (1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ (16 * (2 * t + 6) * t) ≤ (1 / 2 : ℝ) ^ t :=
    (Real.one_sub_pow_le_exp (div_le_one_of_le₀ (by linarith) (by positivity))
      (le_of_eq (by push_cast; field_simp))).trans (Real.exp_le_half_pow t le_rfl)
  have ht2 : (8 * (t : ℝ) + 24) / (2 : ℝ) ^ (t + Nat.clog 2 (8 * t + 24) + 1) ≤
      (1 / 2 : ℝ) ^ (t + 1) := by
    rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : 2 ^ (t + Nat.clog 2 (8 * t + 24) + 1) =
        2 ^ Nat.clog 2 (8 * t + 24) * 2 ^ (t + 1) := by
      rw [← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    have hnatR : ((8 * t + 24) * 2 ^ (t + 1) : ℕ) ≤
        ((2 ^ (t + Nat.clog 2 (8 * t + 24) + 1) : ℕ) : ℝ) := by
      exact_mod_cast
        (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) (8 * t + 24))).trans hpow.symm.le
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hnatR
  have ht3 : (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ (t + 1) :=
    by
    have hrat : (1 + ε) / (1 - ε) ≤ 3 :=
      (div_le_iff₀ (by linarith only [hε])).mpr (by linarith only [hε])
    have ht_sq : ((t + 4 : ℕ) : ℝ) ≤ 3 * ((t : ℝ) * (t : ℝ)) := by
      have h1 : 2 * t ≤ t * t := Nat.mul_le_mul_right t ht
      exact_mod_cast (by omega : t + 4 ≤ 3 * (t * t))
    have hpi : ((t + 4 : ℕ) : ℝ) ≤ Real.pi * (t : ℝ) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (t : ℝ))
      rw [sq] at h2 ⊢
      linarith only [ht_sq, h2]
    have hexp : Real.exp (-Real.pi * (t : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ (t + 4) :=
      Real.exp_le_half_pow _ (by linarith only [hpi])
    calc _ ≤ 3 * (2 * (1 / 2 : ℝ) ^ (t + 4)) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ (t + 1) := by
            rw [show t + 4 = (t + 1) + 3 by omega, pow_add]
            linarith only [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (t + 1)]
  refine (add_le_add (add_le_add ht1 ht2) ht3).trans_eq ?_
  rw [pow_succ]
  ring

private theorem sampleDOneDimErr_ofPrecision_le (n κ : ℕ) :
    let c := Nat.clog 2 (n + 1)
    let t := κ + c + 2
    let prec := t + Nat.clog 2 (8 * t + 24) + 1
    let mt := 16 * (2 * t + 6) * t
    (n : ℝ) * sampleDOneDimErr t prec mt ((1 / 2 : ℝ) ^ (κ + c + 3)) +
      (1 - ((1 - (1 / 2 : ℝ) ^ (κ + c + 3)) / (1 + (1 / 2 : ℝ) ^ (κ + c + 3))) ^ n) ≤
      (1 / 2 : ℝ) ^ κ := by
  intro c t prec mt
  set ε : ℝ := (1 / 2 : ℝ) ^ (κ + c + 3)
  have hε0 : 0 < ε := by positivity
  have hε : ε ≤ 1 / 2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega : 1 ≤ κ + c + 3)).trans_eq (pow_one _)
  have hcl_n : (n + 1 : ℝ) ≤ (2 : ℝ) ^ c := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  have hcan : (2 : ℝ) ^ c * (1 / 2 : ℝ) ^ c = 1 := by
    rw [← mul_pow]
    norm_num
  have h1d : (n : ℝ) * sampleDOneDimErr t prec mt ε ≤ (1 / 2 : ℝ) ^ (κ + 1) := calc
    _ ≤ (2 : ℝ) ^ c * (2 * (1 / 2 : ℝ) ^ t) :=
          mul_le_mul (by linarith only [hcl_n])
            (sampleDOneDimErr_le_two_mul_half_pow (by omega) hε)
            (sampleDOneDimErr_nonneg _ _ _ hε0.le hε) (by positivity)
    _ = (1 / 2 : ℝ) ^ (κ + 1) := by
          rw [show t = c + (κ + 1) + 1 by omega, pow_add, pow_add, pow_one]
          linear_combination (1 / 2 : ℝ) ^ (κ + 1) * hcan
  have hbern : 1 - (n : ℝ) * (2 * ε) ≤ ((1 - ε) / (1 + ε)) ^ n := by
    have h1 := one_add_mul_le_pow (a := -(2 * ε)) (by linarith only [hε]) n
    have h2 : 1 - 2 * ε ≤ (1 - ε) / (1 + ε) :=
      (le_div_iff₀ (by linarith only [hε0])).mpr (by nlinarith only [sq_nonneg ε])
    exact (by linarith only [h1] : 1 - (n : ℝ) * (2 * ε) ≤ (1 + -(2 * ε)) ^ n).trans
      (pow_le_pow_left₀ (by linarith only [hε]) (by linarith only [h2]) n)
  have h2e : (n : ℝ) * (2 * ε) ≤ (1 / 2 : ℝ) ^ (κ + 1) := calc
    _ ≤ (2 : ℝ) ^ c * (2 * (1 / 2 : ℝ) ^ (κ + c + 3)) := by
          gcongr
          linarith only [hcl_n]
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (κ + 1) := by
          rw [show κ + c + 3 = c + (κ + 1) + 2 by omega, pow_add, pow_add]
          linear_combination ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (κ + 1)) * hcan
    _ ≤ (1 / 2 : ℝ) ^ (κ + 1) := by linarith only [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (κ + 1)]
  rw [pow_succ] at h1d h2e
  linarith only [h1d, h2e, hbern]

private theorem closeTo_eval_sampleDComp_ofPrecision_bounds (n κ : ℕ) :
    let c := Nat.clog 2 (n + 1)
    let t := κ + c + 2
    let prec := t + Nat.clog 2 (8 * t + 24) + 1
    let maxTrials := 16 * (2 * t + 6) * t
    let ε : ℝ := (1 / 2 : ℝ) ^ (κ + c + 3)
    0 < ε ∧ ε ≤ 1 / 2 ∧
      (1 : ℝ) ≤ Real.sqrt ((κ + c + 5 : ℕ) : ℝ) ∧
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
        Real.sqrt ((κ + c + 5 : ℕ) : ℝ) ∧
      8 * (2 * t + 6) ≤ 2 ^ prec ∧
      (n : ℝ) * sampleDOneDimErr t prec maxTrials ε +
        (1 - ((1 - ε) / (1 + ε)) ^ n) ≤ (1 / 2 : ℝ) ^ κ := by
  set c := Nat.clog 2 (n + 1)
  set t := κ + c + 2
  set prec := t + Nat.clog 2 (8 * t + 24) + 1
  set ε : ℝ := (1 / 2 : ℝ) ^ (κ + c + 3)
  have hε0 : 0 < ε := by positivity
  have hε : ε ≤ 1 / 2 := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega : 1 ≤ κ + c + 3)).trans_eq (pow_one _)
  have hη_le : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      Real.sqrt ((κ + c + 5 : ℕ) : ℝ) :=
    (Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le (κ + c + 3)).trans_eq
      (congrArg Real.sqrt (by push_cast; ring))
  have h1_le : (1 : ℝ) ≤ Real.sqrt ((κ + c + 5 : ℕ) : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ κ + c + 5))
  have hprec : 8 * (2 * t + 6) ≤ 2 ^ prec := by
    have hcl := Nat.le_pow_clog (by decide : 1 < 2) (8 * t + 24)
    have hprod := Nat.mul_le_mul (Nat.one_le_two_pow (n := t)) hcl
    have hmul2 := Nat.mul_le_mul_right 2
      (by omega : 8 * t + 24 ≤ 2 ^ t * 2 ^ Nat.clog 2 (8 * t + 24))
    have hpow : 2 ^ prec = 2 ^ t * 2 ^ Nat.clog 2 (8 * t + 24) * 2 := by
      dsimp only [prec]; rw [pow_add, pow_add, pow_one]
    omega
  exact ⟨hε0, hε, h1_le, hη_le, hprec, sampleDOneDimErr_ofPrecision_le n κ⟩

/-- Explicit `(1 / 2) ^ κ` total-variation certificate for `SampleDInput.ofPrecision` whenever
`√(κ + Nat.clog 2 (n + 1) + 5) ≤ √sSq / ‖b̃ⱼ‖` for every column `j`. -/
theorem closeTo_eval_sampleDComp_ofPrecision (basis : IntTable) (center : List ℚ) (sSq : ℚ)
    (κ : ℕ) {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (hrows : basis.numRows = m) (hcols : basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), basis.entry r.val c.val = B r c)
    (hli : LinearIndependent ℝ fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    [DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin n => WithLp.toLp 2 fun r : Fin m => (B r j : ℝ)))]
    (hsSq : 0 < sSq)
    (hs : ∀ j : Fin n, Real.sqrt ((κ + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
      Real.sqrt (sSq : ℝ) /
        ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖) :
    let cols : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 fun r => (B r j : ℝ)
    let cVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r => (center.getD r.val 0 : ℝ)
    CloseTo
      ((ProbComp.eval (sampleDComp (SampleDInput.ofPrecision basis center sSq κ))).map fun z =>
        (⟨∑ j : Fin n, z.getD j.val 0 • cols j,
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :
          Submodule.span ℤ (Set.range cols)))
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range cols))
        (Real.sqrt (sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) cVec)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ κ)) := by
  obtain ⟨hε0, hε, h1_le, hη_le, hprec, herr⟩ := closeTo_eval_sampleDComp_ofPrecision_bounds n κ
  have hbase := closeTo_eval_sampleDComp_discreteGaussian
    (SampleDInput.ofPrecision basis center sSq κ) B hrows hcols hmat hli hsSq
    (fun j => h1_le.trans (hs j))
    hε0 hε (fun j => hη_le.trans (hs j))
    (by simpa [SampleDInput.ofPrecision, hcols] using hprec)
  refine hbase.mono (ENNReal.ofReal_le_ofReal ?_)
  simpa only [SampleDInput.ofPrecision, hcols] using herr

/-- Explicit `(1 / 2) ^ κ` total-variation certificate for `SampleDInput.ofPrecision` directly in
`List ℤ` basis coordinates of an arbitrary lattice `L` with `ℤ`-basis `b`. -/
theorem closeTo_eval_sampleDComp_ofPrecision_basis_coords (basis : IntTable) (center : List ℚ)
    (sSq : ℚ) (κ : ℕ) {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L]
    (b : Module.Basis (Fin n) ℤ L)
    (hb : ∀ j : Fin n,
      (b j : EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 fun r : Fin m => (B r j : ℝ))
    (hrows : basis.numRows = m) (hcols : basis.numCols = n)
    (hmat : ∀ (r : Fin m) (c : Fin n), basis.entry r.val c.val = B r c)
    (hsSq : 0 < sSq)
    (hs : ∀ j : Fin n, Real.sqrt ((κ + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
      Real.sqrt (sSq : ℝ) /
        ‖gramSchmidt ℝ (fun c : Fin n => WithLp.toLp 2 fun r : Fin m => (B r c : ℝ)) j‖) :
    let cVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun r => (center.getD r.val 0 : ℝ)
    CloseTo
      (ProbComp.eval (sampleDComp (SampleDInput.ofPrecision basis center sSq κ)))
      ((ZLattice.discreteGaussian L
        (Real.sqrt (sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)) cVec).map
        fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ κ)) := by
  let inp := SampleDInput.ofPrecision basis center sSq κ
  obtain ⟨hε0, hε, h1_le, hη_le, hprec, herr⟩ := closeTo_eval_sampleDComp_ofPrecision_bounds n κ
  have hbase := closeTo_eval_sampleDComp_basis inp B L b hb hrows hcols hmat hsSq
    (fun j => h1_le.trans (hs j)) hε0 hε (fun j => hη_le.trans (hs j))
    (by simpa [inp, SampleDInput.ofPrecision, hcols] using hprec)
  have hmap := (hbase.mono (ENNReal.ofReal_le_ofReal (by
    simpa only [inp, SampleDInput.ofPrecision, hcols] using herr))).map
    fun v : L => List.ofFn fun j => b.repr v j
  rw [PMF.map_comp] at hmap
  have hid : (ProbComp.eval (sampleDComp inp)).map
      ((fun v : L => List.ofFn fun j => b.repr v j) ∘
        fun z => ∑ j : Fin n, z.getD j.val 0 • b j) =
      ProbComp.eval (sampleDComp inp) := by
    refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun z hz => ?_).trans
      (PMF.map_id _)
    have hlen : z.length = n := hcols ▸ length_eq_of_mem_support_sampleDComp inp hz
    refine List.ext_getElem (by simp [hlen]) fun j _ hj => ?_
    simp only [Function.comp_apply, id_eq, List.getElem_ofFn, Module.Basis.repr_sum_self,
      List.getD_eq_getElem z 0 hj]
  rwa [hid] at hmap

end Closeness

end Cslib.Crypto
