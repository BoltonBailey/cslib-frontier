/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strict-PPT Finite-Precision Rounded Regev Sampler (Step toward `#1213`)

Finite-parameter classical intermediate step toward Regev's worst-case to average-case LWE
reduction (`#1213`, `ROADMAP.md` line 45, after `[Regev2009]` and
`[GentryPeikertVaikuntanathan2008]`): replaces the idealized continuous 1-D Gaussian
`gaussianReal` in `ProbabilityTheory.roundedGaussian` and `ZLattice.regevSampleRounded` with a
strict probabilistic polynomial-time (`IsPPTOn`) finite-precision sampler built on
`Cslib.Probability.sampleZ`, while still taking a caller-supplied approximate `D_{L, r}`
integer-coordinate sampler `dgs : ProbComp (List ℤ)`.

**Scope:** This module does **not** construct the `D_{L, r}` lattice discrete Gaussian sampler,
BDD coordinate lifting, quantum discrete-Gaussian sampling, iterative DGS bootstrapping, or the
asymptotic worst-case `GapSVP`/`SIVP` reduction; those remain separate work toward `#1213`.

The construction proceeds in two layers, building on the 1-D Gaussian discretization and
interface lemmas in `CslibFrontier.Foundations.Probability.Gaussian.RegevSample`
(`Cslib.ForMathlib.ZLattice.closeTo_map_roundMod_discreteGaussianInt`,
`Cslib.ForMathlib.ProbabilityTheory.roundedGaussian_eq_toPMF`,
`Cslib.ForMathlib.ZLattice.regevSampleRounded_eq_bind`) and the 1-D dual-mass bound
`Cslib.ForMathlib.ZLattice.gaussianMass_dual_intLatticeReal_sub_one_le_half` in
`CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter`:

1. **Strict-PPT shifted and centered rounded Gaussian samplers:** `sampleShiftedRoundedGaussian`
   and `sampleRoundedGaussian` accept a rational squared width `alphaSq : ℚ` (directly handling
   irrational widths such as `α' = α / √2` via `alphaSq = α ^ 2 / 2`), binary modulus `q`,
   rational scaled shift `qMu = q * μ`, and unary precision parameters `(gridBits, tail, prec,
   maxTrials)`. `RoundedGaussianInput.ofPrecision` picks polynomial-size unary parameters
   achieving total half-L¹ noise error at most `(1 / 2) ^ κ`.
2. **Strict-PPT rounded Regev sample generator:** given an integer basis table `T : IntTable`,
   a caller-supplied `dgs : ProbComp (List ℤ)` approximating `(discreteGaussian L r hr 0).map
   (fun v => List.ofFn fun j => b.repr v j)`, and a rational target `t : List ℚ`,
   `sampleRegevRounded` draws `z ← dgs`, computes `a = z.map (fun zi => (zi % q).toNat)` and the
   exact rational inner product `qMu = ⟨B z, t⟩`, samples `b ← sampleShiftedRoundedGaussian ...`,
   and returns `(a, b)`. It ships with unconditional `@[program_certificate]` strict-PPT
   certificates and `CloseTo` bounds against `ZLattice.regevSampleRounded` and
   `ProbabilityTheory.discreteLWESample` (including the `α' = α / √2` specialization).

## Main definitions

* `Cslib.Crypto.RoundedGaussianInput`, `Cslib.Crypto.RoundedGaussianInput.enc`,
  `Cslib.Crypto.RoundedGaussianInput.ofPrecision`: input record, framing encoding, and
  polynomial-size parameter schedule for `sampleShiftedRoundedGaussian`.
* `Cslib.Crypto.roundShiftedGrid`: exact rational rounding and modulo-`q` reduction on the
  `2 ^ gridBits` grid.
* `Cslib.Crypto.sampleShiftedRoundedGaussian`, `Cslib.Crypto.sampleRoundedGaussian`: strict-PPT
  finite-precision samplers for shifted and centered rounded Gaussians.
* `Cslib.Crypto.roundedGaussianNoiseErr`: explicit five-term half-L¹ statistical error bound for
  `sampleShiftedRoundedGaussian`.
* `Cslib.Crypto.RegevSamplerInput`, `Cslib.Crypto.RegevSamplerInput.enc`,
  `Cslib.Crypto.RegevSamplerInput.ofPrecision`: input record, framing encoding, and
  polynomial-size noise-parameter schedule for `sampleRegevRounded`.
* `Cslib.Crypto.sampleRegevRounded`: strict-PPT single-sample rounded Regev generator
  parameterized by a caller-supplied approximate `D_{L, r}` coordinate sampler.

## Main results

* `Cslib.Crypto.isPPTOn_sampleShiftedRoundedGaussian`,
  `Cslib.Crypto.isPPTOn_sampleRoundedGaussian`,
  `Cslib.Crypto.computableInPolyTime_roundedGaussianInput_ofPrecision`,
  `Cslib.Crypto.roundedGaussianNoiseErr_ofPrecision_le`: unconditional strict-PPT certificates and
  polynomial-size `≤ (1 / 2) ^ κ` parameter schedule for `sampleShiftedRoundedGaussian` and
  `sampleRoundedGaussian`.
* `Cslib.Crypto.closeTo_eval_sampleShiftedRoundedGaussian`,
  `Cslib.Crypto.closeTo_eval_sampleShiftedRoundedGaussian_ofPrecision`,
  `Cslib.Crypto.closeTo_eval_sampleRoundedGaussian`,
  `Cslib.Crypto.closeTo_eval_sampleRoundedGaussian_ofPrecision`: `CloseTo` guarantees for
  `sampleShiftedRoundedGaussian` and `sampleRoundedGaussian`.
* `Cslib.Crypto.isPPTOn_sampleRegevRounded_input`, `Cslib.Crypto.isPPTOn_sampleRegevRounded`,
  `Cslib.Crypto.computableInPolyTime_regevSamplerInput_ofPrecision`: unconditional strict-PPT
  certificates for `sampleRegevRounded` (in both `RegevSamplerInput` and context-parametric
  forms) and its parameter schedule.
* `Cslib.Crypto.closeTo_eval_sampleRegevRounded`,
  `Cslib.Crypto.closeTo_eval_sampleRegevRounded_ofPrecision`,
  `Cslib.Crypto.closeTo_eval_sampleRegevRounded_discreteLWESample`,
  `Cslib.Crypto.closeTo_eval_sampleRegevRounded_discreteLWESample_ofPrecision`,
  `Cslib.Crypto.closeTo_eval_sampleRegevRounded_discreteLWESample_div_sqrt_two`: `CloseTo`
  guarantees connecting `sampleRegevRounded` to `ZLattice.regevSampleRounded` and
  `ProbabilityTheory.discreteLWESample`, including the `α' = α / √2` specialization.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (full
  version of August 25, 2008, pp. 14–15, for the 1-D discrete Gaussian sampler `sampleZ`).
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  JACM 56(6) (2009), Article 34 (background for rounded LWE sample generation from `D_{L, r}`,
  building on `ZLattice.regevSampleRounded` and `ZLattice.closeTo_regevSampleRounded`; internal
  source locators omitted).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp Mathlib.Tactic.Matrix
open Cslib.ForMathlib.ProbabilityTheory (roundedGaussian_eq_toPMF)
open Cslib.ForMathlib.ZLattice (closeTo_map_roundMod_discreteGaussianInt
  gaussianMass_dual_intLatticeReal_sub_one_le_half regevSampleRounded_eq_bind)
open MeasureTheory Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix

/-! ### 1. Strict-PPT shifted and centered rounded Gaussian samplers -/

section ShiftedRoundedGaussian

/-- Input specification for the finite-precision shifted rounded Gaussian sampler
`sampleShiftedRoundedGaussian`. The rational shift `qMu` represents `q * μ` directly (avoiding
division by `q`), and `alphaSq` is the rational squared noise width `α'²`. -/
structure RoundedGaussianInput where
  /-- Modulus `q` (encoded in binary via `encNat`). -/
  q : ℕ
  /-- Rational squared scalar noise width `α'²` (encoded in binary via `encRat`). -/
  alphaSq : ℚ
  /-- Rational scaled shift `q * μ` (encoded in binary via `encRat`). -/
  qMu : ℚ
  /-- Unary discretization bit-depth `gridBits` (`M = q * 2 ^ gridBits`). -/
  gridBits : ℕ
  /-- Unary tail-cutoff multiplier `tail` passed to `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic acceptance precision `prec` passed to `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials` passed to `sampleZ`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace RoundedGaussianInput

/-- Framing encoding of `RoundedGaussianInput`: binary modulus `q`, binary rationals `alphaSq`
and `qMu`, and unary precision/tail/trial parameters `gridBits`, `tail`, `prec`, `maxTrials`. -/
enc_structure enc : RoundedGaussianInput where
  q : encNat,
  alphaSq : encRat,
  qMu : encRat,
  gridBits : encUnary,
  tail : encUnary,
  prec : encUnary,
  maxTrials : encUnary

/-- Polynomial-size parameter schedule for `sampleShiftedRoundedGaussian` achieving total half-L¹
statistical noise error at most `(1 / 2) ^ κ` for any `q ≥ 1` and `alphaSq > 0`. -/
@[expose] def ofPrecision (κ q : ℕ) (alphaSq qMu : ℚ) : RoundedGaussianInput where
  q := q
  alphaSq := alphaSq
  qMu := qMu
  gridBits := κ + Nat.clog 2 alphaSq.den + 4
  tail := κ + 2
  prec := 2 * κ + 8
  maxTrials := 16 * (2 * (κ + 2) + 6) * (κ + 2)

end RoundedGaussianInput

open scoped SampleZInput RoundedGaussianInput
attribute [local irreducible] SampleZInput.enc RoundedGaussianInput.enc
  encRat encIntBin encNat encUnary

/-- Polynomial-time certificate for constructing `RoundedGaussianInput.ofPrecision` from a unary
precision parameter `κ`, binary modulus `q`, and binary rationals `alphaSq`, `qMu`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_roundedGaussianInput_ofPrecision {α : Type} {encIn : α ↪ List Bool}
    {κ q : α → ℕ} {alphaSq qMu : α → ℚ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (halphaSq : ComputableInPolyTime alphaSq encIn encRat)
    (hqMu : ComputableInPolyTime qMu encIn encRat) :
    ComputableInPolyTime (fun a => RoundedGaussianInput.ofPrecision (κ a) (q a) (alphaSq a) (qMu a))
      encIn RoundedGaussianInput.enc := by
  have hclog : ComputableInPolyTime (fun a => Nat.clog 2 (alphaSq a).den) encIn encUnary :=
    binary_clog_two.comp (rat_den.comp halphaSq)
  realize_ppt [RoundedGaussianInput.ofPrecision]

private def roundedGaussianSampleZInput (inp : RoundedGaussianInput) : SampleZInput :=
  ⟨(((inp.q * 2 ^ inp.gridBits : ℕ) : ℚ) ^ 2) * inp.alphaSq, 0,
    inp.tail, inp.prec, inp.maxTrials⟩

/-- Exact rational postprocessing of a discrete Gaussian integer `y` to a canonical residue in
`{0, ..., q - 1}`: rounds `qMu + y / 2 ^ gridBits` to the nearest integer and reduces modulo `q`.
At `q = 0`, returns `(round ...).toNat`. -/
@[expose] def roundShiftedGrid (q gridBits : ℕ) (qMu : ℚ) (y : ℤ) : ℕ :=
  (round (qMu + (y : ℚ) / ((2 ^ gridBits : ℕ) : ℚ)) % (q : ℤ)).toNat

/-- Strict-PPT finite-precision sampler for the shifted rounded Gaussian
`roundMod q (qMu / q + e)` with `e ~ N(0, alphaSq / (2π))` (outputting canonical residues in
`{0, ..., q - 1}` via `ZMod.val`). -/
noncomputable def sampleShiftedRoundedGaussian (inp : RoundedGaussianInput) : ProbComp ℕ :=
  roundShiftedGrid inp.q inp.gridBits inp.qMu <$> sampleZ (roundedGaussianSampleZInput inp)

/-- Centered (`qMu = 0`) specialization of `sampleShiftedRoundedGaussian`, approximating
`(roundedGaussian q √alphaSq).map ZMod.val`. -/
@[expose] noncomputable def sampleRoundedGaussian (q : ℕ) (alphaSq : ℚ)
    (gridBits tail prec maxTrials : ℕ) : ProbComp ℕ :=
  sampleShiftedRoundedGaussian ⟨q, alphaSq, 0, gridBits, tail, prec, maxTrials⟩

/-- Explicit five-term half-L¹ statistical error bound for `sampleShiftedRoundedGaussian`,
combining the three `sampleZ` error terms (at dual-mass bound `ε = 1 / 2`) with the 1-D
grid-discretization error `1 / 2 ^ gridBits + 4 / ((q * 2 ^ gridBits) * √alphaSq)`. -/
@[expose] noncomputable def roundedGaussianNoiseErr (q : ℕ) (alphaSq : ℚ)
    (gridBits tail prec maxTrials : ℕ) : ℝ :=
  (1 - 1 / (16 * (2 * (tail : ℝ) + 6))) ^ maxTrials
    + (8 * (tail : ℝ) + 24) / (2 : ℝ) ^ prec
    + 6 * Real.exp (-Real.pi * (tail : ℝ) ^ 2)
    + 1 / (2 : ℝ) ^ gridBits
    + 4 / (((q * 2 ^ gridBits : ℕ) : ℝ) * Real.sqrt (alphaSq : ℝ))

private theorem roundedGaussianNoiseErr_nonneg (q : ℕ) (alphaSq : ℚ)
    (gridBits tail prec maxTrials : ℕ) :
    0 ≤ roundedGaussianNoiseErr q alphaSq gridBits tail prec maxTrials := by
  have h1 := sampleZ_rejectBase_nonneg tail
  unfold roundedGaussianNoiseErr
  positivity

/-- Unconditional strict-PPT certificate for `sampleShiftedRoundedGaussian` (including degenerate
inputs such as `q = 0` or `alphaSq ≤ 0`). -/
@[program_certificate]
theorem isPPTOn_sampleShiftedRoundedGaussian :
    IsPPTOn RoundedGaussianInput.enc encNat sampleShiftedRoundedGaussian := by
  have hpow2 : ComputableInPolyTime (fun inp : RoundedGaussianInput => 2 ^ inp.gridBits)
      RoundedGaussianInput.enc encNat :=
    binary_two_pow.comp (RoundedGaussianInput.enc_gridBits_polyTime id')
  have hsSq : ComputableInPolyTime
      (fun inp : RoundedGaussianInput => (((inp.q * 2 ^ inp.gridBits : ℕ) : ℚ) ^ 2) * inp.alphaSq)
      RoundedGaussianInput.enc encRat :=
    rat_mul' (rat_pow' (rat_natCast.comp (by realize_ppt)) (const 2)) (by realize_ppt)
  have hpost : ComputableInPolyTime
      (fun p : RoundedGaussianInput × ℤ => roundShiftedGrid p.1.q p.1.gridBits p.1.qMu p.2)
      (encProd RoundedGaussianInput.enc encIntBin) encNat := by
    have hpow2' : ComputableInPolyTime
        (fun p : RoundedGaussianInput × ℤ => ((2 ^ p.1.gridBits : ℕ) : ℚ))
        (encProd RoundedGaussianInput.enc encIntBin) encRat :=
      rat_natCast.comp (hpow2.comp (by realize_ppt))
    have hround : ComputableInPolyTime
        (fun p : RoundedGaussianInput × ℤ =>
          round (p.1.qMu + (p.2 : ℚ) / ((2 ^ p.1.gridBits : ℕ) : ℚ)))
        (encProd RoundedGaussianInput.enc encIntBin) encIntBin :=
      rat_round' (rat_add' (by realize_ppt) (rat_div' (rat_intCast.comp (by realize_ppt)) hpow2'))
    exact intBin_emodNat' hround (by realize_ppt)
  have hsz : IsPPTOn RoundedGaussianInput.enc encIntBin
      (fun inp => sampleZ (roundedGaussianSampleZInput inp)) := by
    have hprep : ComputableInPolyTime roundedGaussianSampleZInput
        RoundedGaussianInput.enc SampleZInput.enc := by
      realize_ppt [roundedGaussianSampleZInput]
    exact isPPTOn_sampleZ.preprocess hprep
  exact hsz.map_with hpost

/-- Unconditional strict-PPT certificate for `sampleRoundedGaussian` (including degenerate inputs
such as `q = 0` or `alphaSq ≤ 0`). -/
@[program_certificate]
theorem isPPTOn_sampleRoundedGaussian {α : Type} {encIn : α ↪ List Bool}
    {q : α → ℕ} {alphaSq : α → ℚ} {gridBits tail prec maxTrials : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (halphaSq : ComputableInPolyTime alphaSq encIn encRat)
    (hgridBits : ComputableInPolyTime gridBits encIn encUnary)
    (htail : ComputableInPolyTime tail encIn encUnary)
    (hprec : ComputableInPolyTime prec encIn encUnary)
    (hmaxTrials : ComputableInPolyTime maxTrials encIn encUnary) :
    IsPPTOn encIn encNat
      (fun a => sampleRoundedGaussian (q a) (alphaSq a)
        (gridBits a) (tail a) (prec a) (maxTrials a)) := by
  have hprep : ComputableInPolyTime
      (fun a => ({ q := q a, alphaSq := alphaSq a, qMu := 0, gridBits := gridBits a,
                   tail := tail a, prec := prec a, maxTrials := maxTrials a } :
        RoundedGaussianInput))
      encIn RoundedGaussianInput.enc := by
    realize_ppt
  exact isPPTOn_sampleShiftedRoundedGaussian.preprocess hprep

private theorem roundShiftedGrid_eq_val_roundMod (q : ℕ) [NeZero q] (gridBits : ℕ) (qMu : ℚ)
    (y : ℤ) :
    roundShiftedGrid q gridBits qMu y =
      (roundMod q ((qMu : ℝ) / (q : ℝ) + (y : ℝ) / ((q * 2 ^ gridBits : ℕ) : ℝ))).val := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpow : ((2 ^ gridBits : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : (q : ℝ) * ((qMu : ℝ) / (q : ℝ) + (y : ℝ) / ((q * 2 ^ gridBits : ℕ) : ℝ)) =
      ((qMu + (y : ℚ) / ((2 ^ gridBits : ℕ) : ℚ) : ℚ) : ℝ) := by
    push_cast
    field_simp [hq, hpow]
  rw [roundShiftedGrid, roundMod, harg,
    ← Rat.coe_castHom (α := ℝ), Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono,
    ZMod.toNat_emod_eq_val]

/-- Finite-parameter `CloseTo` certificate for `sampleShiftedRoundedGaussian` against the
continuous shifted rounded Gaussian `roundMod q (qMu / q + e)` (mapped by `ZMod.val`). -/
theorem closeTo_eval_sampleShiftedRoundedGaussian (inp : RoundedGaussianInput) [NeZero inp.q]
    (halphaSq : 0 < inp.alphaSq) (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleShiftedRoundedGaussian inp))
      ((((gaussianReal 0 (((inp.alphaSq : ℝ) / (2 * Real.pi)).toNNReal)).map
        fun e : ℝ => roundMod inp.q ((inp.qMu : ℝ) / (inp.q : ℝ) + e)).toPMF).map ZMod.val)
      (ENNReal.ofReal (roundedGaussianNoiseErr inp.q inp.alphaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials)) := by
  set M : ℕ := inp.q * 2 ^ inp.gridBits
  set α' : ℝ := Real.sqrt (inp.alphaSq : ℝ)
  set s : ℝ := (M : ℝ) * α'
  have hα' : 0 < α' := Real.sqrt_pos.mpr (by exact_mod_cast halphaSq)
  have hs : 0 < s := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos inp.q) (by positivity))) hα'
  have hbase := sampleZ_rejectBase_nonneg inp.tail
  by_cases hok : 1 ≤ s ∧ 1 ≤ inp.tail
  swap
  · refine CloseTo.of_one_sub_mul_le fun _ => ?_
    rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr ?_), zero_mul]
    · exact zero_le
    · unfold roundedGaussianNoiseErr
      have h12 : 0 ≤ (1 - 1 / (16 * (2 * (inp.tail : ℝ) + 6))) ^ inp.maxTrials +
          (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec := by positivity
      rcases not_and_or.mp hok with hs1 | ht
      · have h4 : 1 ≤ 4 / s := (le_div_iff₀ hs).mpr (by linarith only [hs, hs1])
        linarith only [h4, h12, show (0 : ℝ) ≤ 6 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2) +
          1 / (2 : ℝ) ^ inp.gridBits by positivity]
      · have h6 : 1 ≤ 6 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2) := by
          norm_num [show inp.tail = 0 by omega]
        linarith only [h6, h12, show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ inp.gridBits + 4 / s by positivity]
  obtain ⟨hs1, ht⟩ := hok
  have hsSq : 0 < (roundedGaussianSampleZInput inp).sSq :=
    mul_pos (sq_pos_of_pos (by exact_mod_cast Nat.mul_pos (NeZero.pos inp.q) (by positivity)))
      halphaSq
  have hsqrt : Real.sqrt (((roundedGaussianSampleZInput inp).sSq : ℚ) : ℝ) = s := by
    dsimp only [roundedGaussianSampleZInput, s, M, α']
    push_cast
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsampleZ := closeTo_eval_sampleZ_discreteGaussian (roundedGaussianSampleZInput inp) hsSq
    (by rwa [hsqrt]) ht (ε := 1 / 2) (by norm_num) le_rfl
    (by rw [hsqrt]; exact gaussianMass_dual_intLatticeReal_sub_one_le_half hs1) hprec
  have hdg_eq : discreteGaussianInt (Real.sqrt (((roundedGaussianSampleZInput inp).sSq : ℚ) : ℝ))
      (by positivity) ((roundedGaussianSampleZInput inp).center : ℝ) =
      discreteGaussianInt s hs 0 := by
    have hc : ((roundedGaussianSampleZInput inp).center : ℝ) = 0 := by
      simp [roundedGaussianSampleZInput]
    congr 1
  rw [hdg_eq] at hsampleZ
  have hpost : roundShiftedGrid inp.q inp.gridBits inp.qMu =
      ZMod.val ∘ fun y : ℤ => roundMod inp.q ((inp.qMu : ℝ) / (inp.q : ℝ) + (y : ℝ) / (M : ℝ)) :=
    funext fun y => roundShiftedGrid_eq_val_roundMod inp.q inp.gridBits inp.qMu y
  have hdisc := (closeTo_map_roundMod_discreteGaussianInt inp.q inp.gridBits α' hα'
    ((inp.qMu : ℝ) / (inp.q : ℝ))).map ZMod.val
  rw [show α' ^ 2 = (inp.alphaSq : ℝ) from Real.sq_sqrt (by exact_mod_cast halphaSq.le)] at hdisc
  have hcomb := (hsampleZ.map (roundShiftedGrid inp.q inp.gridBits inp.qMu)).trans (by
    simpa only [hpost, ← PMF.map_comp] using hdisc)
  rw [sampleShiftedRoundedGaussian, ProbComp.eval_map]
  have h1_nn : 0 ≤ (1 - 1 / (16 * (2 * (inp.tail : ℝ) + 6))) ^ inp.maxTrials
      + (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec
      + (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) := by
    positivity
  dsimp only [roundedGaussianSampleZInput] at hcomb
  rw [← ENNReal.ofReal_add h1_nn (by positivity)] at hcomb
  refine hcomb.mono (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [roundedGaussianNoiseErr, s, M, α']
  linarith

private theorem one_div_two_pow_clog_den_le_sqrt {alphaSq : ℚ} (halphaSq : 0 < alphaSq) :
    1 / (2 : ℝ) ^ Nat.clog 2 alphaSq.den ≤ Real.sqrt (alphaSq : ℝ) := by
  have hnum : (1 : ℝ) ≤ (alphaSq.num : ℝ) := by
    have : (0 : ℤ) < alphaSq.num := Rat.num_pos.mpr halphaSq
    exact_mod_cast (by omega : (1 : ℤ) ≤ alphaSq.num)
  have hden : (alphaSq.den : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 alphaSq.den := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) alphaSq.den
  have hden_pos : (0 : ℝ) < (alphaSq.den : ℝ) := Nat.cast_pos.mpr alphaSq.den_pos
  have hle1 : 1 / (2 : ℝ) ^ Nat.clog 2 alphaSq.den ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
  have hsq : (1 / (2 : ℝ) ^ Nat.clog 2 alphaSq.den) ^ 2 ≤ (alphaSq : ℝ) := calc
    (1 / (2 : ℝ) ^ Nat.clog 2 alphaSq.den) ^ 2
      ≤ 1 / (2 : ℝ) ^ Nat.clog 2 alphaSq.den := by
        nlinarith only [hle1, show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ Nat.clog 2 alphaSq.den by positivity]
    _ ≤ 1 / (alphaSq.den : ℝ) := div_le_div_of_nonneg_left zero_le_one hden_pos hden
    _ ≤ (alphaSq.num : ℝ) / (alphaSq.den : ℝ) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ = (alphaSq : ℝ) := (Rat.cast_def alphaSq).symm
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private theorem ofPrecision_width_ge (κ q : ℕ) [NeZero q] {alphaSq : ℚ}
    (halphaSq : 0 < alphaSq) :
    16 * (2 : ℝ) ^ κ ≤
      ((q * 2 ^ (κ + Nat.clog 2 alphaSq.den + 4) : ℕ) : ℝ) * Real.sqrt (alphaSq : ℝ) := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hsqrt := one_div_two_pow_clog_den_le_sqrt halphaSq
  have hpow : ((2 ^ (κ + Nat.clog 2 alphaSq.den + 4) : ℕ) : ℝ) =
      16 * (2 : ℝ) ^ κ * (2 : ℝ) ^ Nat.clog 2 alphaSq.den := by
    push_cast [pow_add]
    ring
  calc
    16 * (2 : ℝ) ^ κ = 1 * (16 * (2 : ℝ) ^ κ * (2 : ℝ) ^ Nat.clog 2 alphaSq.den) *
        (1 / (2 : ℝ) ^ Nat.clog 2 alphaSq.den) := by
      field_simp
    _ ≤ (q : ℝ) * ((2 ^ (κ + Nat.clog 2 alphaSq.den + 4) : ℕ) : ℝ) * Real.sqrt (alphaSq : ℝ) := by
      rw [hpow]
      gcongr
    _ = ((q * 2 ^ (κ + Nat.clog 2 alphaSq.den + 4) : ℕ) : ℝ) * Real.sqrt (alphaSq : ℝ) := by
      push_cast; rfl

private theorem ofPrecision_hprec_ok (κ : ℕ) :
    8 * (2 * (κ + 2) + 6) ≤ 2 ^ (2 * κ + 8) := by
  have hκ : κ + 1 ≤ 2 ^ κ := Nat.lt_two_pow_self (n := κ)
  have h2κ : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  rw [pow_add, show 2 * κ = κ + κ by omega, pow_add, show 2 ^ 8 = 256 by decide]
  nlinarith only [hκ, h2κ]

/-- The polynomial-size parameter schedule `RoundedGaussianInput.ofPrecision` achieves total
half-L¹ noise error at most `(1 / 2) ^ κ` for every `κ : ℕ`, `q ≥ 1`, `alphaSq > 0`, and shift
`qMu : ℚ`. -/
theorem roundedGaussianNoiseErr_ofPrecision_le (κ q : ℕ) [NeZero q] {alphaSq : ℚ}
    (halphaSq : 0 < alphaSq) (qMu : ℚ) :
    let inp := RoundedGaussianInput.ofPrecision κ q alphaSq qMu
    roundedGaussianNoiseErr inp.q inp.alphaSq inp.gridBits inp.tail inp.prec inp.maxTrials ≤
      (1 / 2 : ℝ) ^ κ := by
  intro inp
  have hκ_pow : (κ : ℝ) + 1 ≤ (2 : ℝ) ^ κ := by exact_mod_cast Nat.lt_two_pow_self (n := κ)
  have ht1 : (1 - 1 / (16 * (2 * ((κ + 2 : ℕ) : ℝ) + 6))) ^ (16 * (2 * (κ + 2) + 6) * (κ + 2)) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ κ := by
    have hbase : 1 / (16 * (2 * ((κ + 2 : ℕ) : ℝ) + 6)) ≤ 1 :=
      sub_nonneg.mp (sampleZ_rejectBase_nonneg (κ + 2))
    have h1 := (Real.one_sub_pow_le_exp (R := 16 * (2 * (κ + 2) + 6) * (κ + 2)) hbase
      (c := ((κ + 2 : ℕ) : ℝ)) (le_of_eq <| by
        push_cast
        field_simp)).trans (Real.exp_le_half_pow (κ + 2) le_rfl)
    refine h1.trans_eq ?_
    rw [pow_add]
    ring
  have ht2 : (8 * ((κ + 2 : ℕ) : ℝ) + 24) / (2 : ℝ) ^ (2 * κ + 8) ≤
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ κ := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (2 * κ + 8) = 256 * (2 : ℝ) ^ κ * (2 : ℝ) ^ κ := by
      rw [pow_add, show 2 * κ = κ + κ by omega, pow_add]
      ring
    rw [hpow]
    cast_nlinarith only [hκ_pow, pow_pos (by norm_num : (0 : ℝ) < 2) κ]
  have ht3 : 6 * Real.exp (-Real.pi * ((κ + 2 : ℕ) : ℝ) ^ 2) ≤ (3 / 16 : ℝ) * (1 / 2 : ℝ) ^ κ := by
    have hexp : Real.exp (-Real.pi * ((κ + 2 : ℕ) : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ (κ + 5) :=
      Real.exp_le_half_pow (κ + 5) (by
        have hpi := Real.pi_gt_three
        cast_nlinarith only [hpi, Nat.cast_nonneg (α := ℝ) κ])
    calc
      6 * Real.exp (-Real.pi * ((κ + 2 : ℕ) : ℝ) ^ 2) ≤ 6 * (1 / 2 : ℝ) ^ (κ + 5) := by gcongr
      _ = (3 / 16 : ℝ) * (1 / 2 : ℝ) ^ κ := by
        rw [pow_add]
        ring
  have ht4 : 1 / (2 : ℝ) ^ (κ + Nat.clog 2 alphaSq.den + 4) ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ κ := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      pow_add, pow_add]
    have hclog : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 alphaSq.den := by
      exact_mod_cast Nat.one_le_two_pow
    nlinarith only [hclog, pow_pos (by norm_num : (0 : ℝ) < 2) κ]
  have ht5 : 4 / (((q * 2 ^ (κ + Nat.clog 2 alphaSq.den + 4) : ℕ) : ℝ) *
        Real.sqrt (alphaSq : ℝ)) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ κ :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (ofPrecision_width_ge κ q halphaSq)).trans_eq (by
        rw [one_div_pow]
        field_simp
        ring)
  dsimp only [inp, RoundedGaussianInput.ofPrecision, roundedGaussianNoiseErr]
  linarith only [ht1, ht2, ht3, ht4, ht5]

/-- `CloseTo` guarantee for `sampleShiftedRoundedGaussian` under the polynomial-size schedule
`RoundedGaussianInput.ofPrecision`, achieving total half-L¹ error at most `(1 / 2) ^ κ`. -/
theorem closeTo_eval_sampleShiftedRoundedGaussian_ofPrecision (κ q : ℕ) [NeZero q]
    (alphaSq qMu : ℚ) (halphaSq : 0 < alphaSq) :
    CloseTo (ProbComp.eval (sampleShiftedRoundedGaussian
        (RoundedGaussianInput.ofPrecision κ q alphaSq qMu)))
      ((((gaussianReal 0 (((alphaSq : ℝ) / (2 * Real.pi)).toNNReal)).map
        fun e : ℝ => roundMod q ((qMu : ℝ) / (q : ℝ) + e)).toPMF).map ZMod.val)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ κ)) := by
  let _ : NeZero (RoundedGaussianInput.ofPrecision κ q alphaSq qMu).q := ‹NeZero q›
  exact (closeTo_eval_sampleShiftedRoundedGaussian
    (RoundedGaussianInput.ofPrecision κ q alphaSq qMu) halphaSq (ofPrecision_hprec_ok κ)).mono
    (ENNReal.ofReal_le_ofReal (roundedGaussianNoiseErr_ofPrecision_le κ q halphaSq qMu))

/-- Centered (`qMu = 0`) finite-parameter `CloseTo` guarantee connecting `sampleRoundedGaussian`
directly to `(roundedGaussian q (Real.sqrt alphaSq)).map ZMod.val`. -/
theorem closeTo_eval_sampleRoundedGaussian (q : ℕ) [NeZero q] (alphaSq : ℚ)
    (gridBits tail prec maxTrials : ℕ) (halphaSq : 0 < alphaSq)
    (hprec : 8 * (2 * tail + 6) ≤ 2 ^ prec) :
    CloseTo (ProbComp.eval (sampleRoundedGaussian q alphaSq gridBits tail prec maxTrials))
      ((roundedGaussian q (Real.sqrt (alphaSq : ℝ))).map ZMod.val)
      (ENNReal.ofReal (roundedGaussianNoiseErr q alphaSq gridBits tail prec maxTrials)) := by
  have h := closeTo_eval_sampleShiftedRoundedGaussian
    ⟨q, alphaSq, 0, gridBits, tail, prec, maxTrials⟩ halphaSq hprec
  rw [roundedGaussian_eq_toPMF, Real.sq_sqrt (by exact_mod_cast halphaSq.le)]
  simpa only [sampleRoundedGaussian, Rat.cast_zero, zero_div, zero_add] using h

/-- Centered (`qMu = 0`) `CloseTo` guarantee under the polynomial-size schedule
`RoundedGaussianInput.ofPrecision`, achieving half-L¹ error at most `(1 / 2) ^ κ` against
`(roundedGaussian q (Real.sqrt alphaSq)).map ZMod.val`. -/
theorem closeTo_eval_sampleRoundedGaussian_ofPrecision (κ q : ℕ) [NeZero q] (alphaSq : ℚ)
    (halphaSq : 0 < alphaSq) :
    let inp := RoundedGaussianInput.ofPrecision κ q alphaSq 0
    CloseTo (ProbComp.eval (sampleRoundedGaussian q alphaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials))
      ((roundedGaussian q (Real.sqrt (alphaSq : ℝ))).map ZMod.val)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ κ)) := by
  intro inp
  have h := closeTo_eval_sampleShiftedRoundedGaussian_ofPrecision κ q alphaSq 0 halphaSq
  rw [roundedGaussian_eq_toPMF, Real.sq_sqrt (by exact_mod_cast halphaSq.le)]
  dsimp only [inp, sampleRoundedGaussian, RoundedGaussianInput.ofPrecision]
  simpa only [RoundedGaussianInput.ofPrecision, Rat.cast_zero, zero_div, zero_add] using h

end ShiftedRoundedGaussian

/-! ### 2. Strict-PPT rounded Regev sample generator (`sampleRegevRounded`) -/

section RegevRoundedSampler

open scoped IntTable RoundedGaussianInput
attribute [local irreducible] IntTable.enc RoundedGaussianInput.enc
  encRat encIntBin encNat encUnary

/-- Exact rational inner product `⟨T *ᵥ z, t⟩` computed from an integer basis table `T`, integer
lattice coordinate vector `z`, and rational target `t`. -/
private def basisVecDotRat (T : IntTable) (z : List ℤ) (t : List ℚ) : ℚ :=
  ((List.range T.numRows).map fun i =>
    ((ListMatrix.dotProduct T.numCols (T.rows.getD i []) z : ℤ) : ℚ) * t.getD i 0).sum

/-- Input record for the finite-precision rounded Regev sample generator `sampleRegevRounded`
(intermediate classical step toward `#1213`). -/
structure RegevSamplerInput where
  /-- Row-major integer basis table `T` whose columns generate the lattice `L`. -/
  basis : IntTable
  /-- LWE modulus `q` (encoded in binary via `encNat`). -/
  q : ℕ
  /-- Rational squared scalar noise width `α'²` (encoded in binary via `encRat`). -/
  alphaSq : ℚ
  /-- Unary discretization bit-depth `gridBits` (`M = q * 2 ^ gridBits`). -/
  gridBits : ℕ
  /-- Unary tail-cutoff multiplier `tail` passed to `sampleZ`. -/
  tail : ℕ
  /-- Unary dyadic acceptance precision `prec` passed to `sampleZ`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials` passed to `sampleZ`. -/
  maxTrials : ℕ
  /-- Rational target vector `t ∈ ℚ^n`. -/
  target : List ℚ
  deriving DecidableEq, Repr

namespace RegevSamplerInput

/-- Framing encoding of `RegevSamplerInput`: row-major integer basis `IntTable.enc`, binary
modulus `q`, binary rational squared width `alphaSq`, unary `sampleZ`/grid parameters `gridBits`,
`tail`, `prec`, `maxTrials`, and framed rational target list `encList encRat`. -/
enc_structure enc : RegevSamplerInput where
  basis : IntTable.enc,
  q : encNat,
  alphaSq : encRat,
  gridBits : encUnary,
  tail : encUnary,
  prec : encUnary,
  maxTrials : encUnary,
  target : (encList encRat)

/-- Polynomial-size noise-parameter schedule for `sampleRegevRounded` achieving total scalar-noise
half-L¹ error at most `(1 / 2) ^ κ` for any `q ≥ 1` and `alphaSq > 0`. -/
@[expose] def ofPrecision (basis : IntTable) (q : ℕ) (alphaSq : ℚ) (κ : ℕ)
    (target : List ℚ) : RegevSamplerInput where
  basis := basis
  q := q
  alphaSq := alphaSq
  gridBits := κ + Nat.clog 2 alphaSq.den + 4
  tail := κ + 2
  prec := 2 * κ + 8
  maxTrials := 16 * (2 * (κ + 2) + 6) * (κ + 2)
  target := target

end RegevSamplerInput

open scoped RegevSamplerInput
attribute [local irreducible] RegevSamplerInput.enc

/-- Polynomial-time certificate for constructing `RegevSamplerInput.ofPrecision` from a basis
table, binary modulus `q`, binary rational `alphaSq`, unary precision `κ`, and rational target
list `target`. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_regevSamplerInput_ofPrecision {α : Type} {encIn : α ↪ List Bool}
    {basis : α → IntTable} {q κ : α → ℕ} {alphaSq : α → ℚ} {target : α → List ℚ}
    (hbasis : ComputableInPolyTime basis encIn IntTable.enc)
    (hq : ComputableInPolyTime q encIn encNat)
    (halphaSq : ComputableInPolyTime alphaSq encIn encRat)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (htarget : ComputableInPolyTime target encIn (encList encRat)) :
    ComputableInPolyTime
      (fun a => RegevSamplerInput.ofPrecision (basis a) (q a) (alphaSq a) (κ a) (target a))
      encIn RegevSamplerInput.enc := by
  have hclog : ComputableInPolyTime (fun a => Nat.clog 2 (alphaSq a).den) encIn encUnary :=
    binary_clog_two.comp (rat_den.comp halphaSq)
  realize_ppt [RegevSamplerInput.ofPrecision]

/-- Finite-precision strict-PPT single-sample rounded Regev generator (intermediate classical step
toward `#1213`, after `[Regev2009]` and `[GentryPeikertVaikuntanathan2008]`): given a
caller-supplied approximate `D_{L, r}` integer-coordinate sampler `dgs : ProbComp (List ℤ)`,
draws `z ← dgs`, computes `a = z.map (fun zi => (zi % inp.q).toNat)` and the exact rational inner
product `qMu = ⟨B z, t⟩`, draws `b ← sampleShiftedRoundedGaussian ...`, and returns `(a, b)`.

**Scope:** This eliminates the continuous 1-D Gaussian `gaussianReal` in
`ZLattice.regevSampleRounded` via `sampleZ` while still taking `dgs` as an external input; it does
not formalize `D_{L, r}` sampling, BDD lifting, quantum sampling, or the worst-case reduction. -/
noncomputable def sampleRegevRounded (dgs : ProbComp (List ℤ)) (inp : RegevSamplerInput) :
    ProbComp (List ℕ × ℕ) := do
  let z ← dgs
  let a := z.map fun zi => (zi % (inp.q : ℤ)).toNat
  let qMu := basisVecDotRat inp.basis z inp.target
  let b ← sampleShiftedRoundedGaussian
    ⟨inp.q, inp.alphaSq, qMu, inp.gridBits, inp.tail, inp.prec, inp.maxTrials⟩
  pure (a, b)

/-- `sampleRegevRounded` draws from `dgs` once and passes the resulting coordinate list to
`sampleRegevRounded (pure ·) inp`. -/
theorem sampleRegevRounded_eq_bind (dgs : ProbComp (List ℤ)) (inp : RegevSamplerInput) :
    sampleRegevRounded dgs inp = dgs >>= fun z => sampleRegevRounded (pure z) inp := by
  simp only [sampleRegevRounded, pure_bind]

private theorem computableInPolyTime_basisVecDotRat :
    ComputableInPolyTime (fun p : (IntTable × List ℤ) × List ℚ => basisVecDotRat p.1.1 p.1.2 p.2)
      (encProd (encProd IntTable.enc (encList encIntBin)) (encList encRat)) encRat := by
  let encP := encProd (encProd IntTable.enc (encList encIntBin)) (encList encRat)
  have hargs : ComputableInPolyTime
      (fun p : ((IntTable × List ℤ) × List ℚ) × ℕ =>
        (p.1.1.1.numCols, (p.1.1.1.rows.getD p.2 [], p.1.1.2)))
      (encProd encP encUnary)
      (encProd encUnary (encProd (encList encIntBin) (encList encIntBin))) := by
    realize_ppt
  have hdot := listDotProduct.comp hargs
  have hterm : ComputableInPolyTime
      (fun p : ((IntTable × List ℤ) × List ℚ) × ℕ =>
        ((ListMatrix.dotProduct p.1.1.1.numCols (p.1.1.1.rows.getD p.2 []) p.1.1.2 : ℤ) : ℚ) *
          p.1.2.getD p.2 0)
      (encProd encP encUnary) encRat :=
    rat_mul' (rat_intCast.comp hdot) (by realize_ppt)
  exact rat_sum.comp (mapWithInput (by realize_ppt) hterm)

/-- Unconditional strict-PPT certificate for `sampleRegevRounded` in `RegevSamplerInput` form:
whenever `dgs : α → ProbComp (List ℤ)` is strict PPT uniformly in ambient context `α`,
`fun p => sampleRegevRounded (dgs p.1) p.2` is unconditionally strict PPT (including degenerate
`q = 0` or `alphaSq ≤ 0`). -/
@[program_certificate]
theorem isPPTOn_sampleRegevRounded_input {α : Type} {encCtx : α ↪ List Bool}
    {dgs : α → ProbComp (List ℤ)}
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs) :
    IsPPTOn (encProd encCtx RegevSamplerInput.enc) (encProd (encList encNat) encNat)
      (fun p => sampleRegevRounded (dgs p.1) p.2) := by
  have hargs : ComputableInPolyTime
      (fun p : (α × RegevSamplerInput) × List ℤ => ((p.1.2.basis, p.2), p.1.2.target))
      (encProd (encProd encCtx RegevSamplerInput.enc) (encList encIntBin))
      (encProd (encProd IntTable.enc (encList encIntBin)) (encList encRat)) := by
    realize_ppt
  have hqMu := computableInPolyTime_basisVecDotRat.comp hargs
  have ha : ComputableInPolyTime
      (fun p : ((α × RegevSamplerInput) × List ℤ) × ℕ =>
        p.1.2.map fun zi => (zi % (p.1.1.2.q : ℤ)).toNat)
      (encProd (encProd (encProd encCtx RegevSamplerInput.enc) (encList encIntBin)) encNat)
      (encList encNat) :=
    mapWithInput (by realize_ppt) (intBin_emodNat' (by realize_ppt) (by realize_ppt))
  have _ := isPPTOn_sampleShiftedRoundedGaussian
  realize_ppt [sampleRegevRounded]

/-- Unconditional context-parametric strict-PPT certificate for `sampleRegevRounded`: given
polynomial-time parameter projections from ambient context `α` and a strict-PPT `dgs`,
`sampleRegevRounded` is strict PPT as a function of `(ctx, target)`. -/
@[program_certificate]
theorem isPPTOn_sampleRegevRounded {α : Type} {encCtx : α ↪ List Bool}
    {basis : α → IntTable} {q : α → ℕ} {alphaSq : α → ℚ}
    {gridBits tail prec maxTrials : α → ℕ}
    {dgs : α → ProbComp (List ℤ)}
    (hbasis : ComputableInPolyTime basis encCtx IntTable.enc)
    (hq : ComputableInPolyTime q encCtx encNat)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hgridBits : ComputableInPolyTime gridBits encCtx encUnary)
    (htail : ComputableInPolyTime tail encCtx encUnary)
    (hprec : ComputableInPolyTime prec encCtx encUnary)
    (hmaxTrials : ComputableInPolyTime maxTrials encCtx encUnary)
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs) :
    IsPPTOn (encProd encCtx (encList encRat)) (encProd (encList encNat) encNat)
      (fun p => sampleRegevRounded (dgs p.1)
        ⟨basis p.1, q p.1, alphaSq p.1, gridBits p.1, tail p.1, prec p.1, maxTrials p.1, p.2⟩) := by
  have hprep : ComputableInPolyTime
      (fun p : α × List ℚ =>
        (p.1, ({ basis := basis p.1, q := q p.1, alphaSq := alphaSq p.1,
                 gridBits := gridBits p.1, tail := tail p.1, prec := prec p.1,
                 maxTrials := maxTrials p.1, target := p.2 } : RegevSamplerInput)))
      (encProd encCtx (encList encRat)) (encProd encCtx RegevSamplerInput.enc) := by
    realize_ppt
  exact (isPPTOn_sampleRegevRounded_input hdgs).preprocess hprep

private theorem basisVecDotRat_cast_eq_inner {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (b : Module.Basis (Fin n) ℤ L)
    (T : IntTable) (B : Matrix (Fin n) (Fin n) ℤ)
    (hrows : T.numRows = n) (hcols : T.numCols = n)
    (hmat : ∀ (i j : Fin n), T.entry i.val j.val = B i j)
    (hb : ∀ j : Fin n, (b j : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 (fun i => (B i j : ℝ)))
    (v : L) (target : List ℚ) :
    ((basisVecDotRat T (List.ofFn fun j => b.repr v j) target : ℚ) : ℝ) =
      ⟪(v : EuclideanSpace ℝ (Fin n)),
        WithLp.toLp 2 (fun i : Fin n => (target.getD i.val 0 : ℝ))⟫ := by
  have hv_coord (i : Fin n) :
      (v : EuclideanSpace ℝ (Fin n)) i = ∑ j : Fin n, (B i j : ℝ) * (b.repr v j : ℝ) := by
    have hsum : (v : EuclideanSpace ℝ (Fin n)) =
        ∑ j : Fin n, (b.repr v j : ℤ) • (b j : EuclideanSpace ℝ (Fin n)) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr v).symm
    rw [hsum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, hb]
    exact Finset.sum_congr rfl fun j _ => by
      change (b.repr v j : ℤ) • (B i j : ℝ) = (B i j : ℝ) * (b.repr v j : ℝ)
      rw [zsmul_eq_mul, mul_comm]
  rw [basisVecDotRat, hrows, hcols, List.sum_map_range, Rat.cast_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rat.cast_mul, Rat.cast_intCast, ListMatrix.dotProduct_eq, RCLike.inner_apply,
    conj_trivial, mul_comm _ ((v : EuclideanSpace ℝ (Fin n)) i), hv_coord i]
  congr 1
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ofList_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hentry : (T.rows.getD i.val []).getD j.val 0 = B i j := hmat i j
  rw [hentry, List.getD_ofFn_eq_dite, dite_eq_left j.isLt]

private theorem map_emod_listOfFn_repr {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (b : Module.Basis (Fin n) ℤ L)
    (q : ℕ) [NeZero q] (v : L) :
    (List.ofFn fun j => b.repr v j).map (fun zi => (zi % (q : ℤ)).toNat) =
      List.ofFn fun j => (coefficientMod L b q v j).val := by
  rw [List.map_ofFn]
  congr 1
  funext j
  change ((b.repr v j) % (q : ℤ)).toNat = ((b.equivFun v j : ℤ) : ZMod q).val
  rw [Module.Basis.equivFun_apply, ZMod.toNat_emod_eq_val]

section RegevCloseTo

variable {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
variable (b : Module.Basis (Fin n) ℤ L) (B : Matrix (Fin n) (Fin n) ℤ)
variable (hb : ∀ j : Fin n,
  (b j : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 (fun i => (B i j : ℝ)))
include hb

/-- Finite-parameter `CloseTo` certificate connecting the strict-PPT finite-precision sampler
`sampleRegevRounded` directly to `ZLattice.regevSampleRounded` (mapped to `List ℕ × ℕ` via
`fun p => (List.ofFn fun j => (p.1 j).val, p.2.val)`), given an approximate `D_{L, r}`
integer-coordinate sampler `dgs` within `δ_dgs` of `(discreteGaussian L r hr 0).map
(fun v => List.ofFn fun j => b.repr v j)`. -/
theorem closeTo_eval_sampleRegevRounded
    (dgs : ProbComp (List ℤ)) (inp : RegevSamplerInput) [NeZero inp.q]
    (hrows : inp.basis.numRows = n) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (i j : Fin n), inp.basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < inp.alphaSq) (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleRegevRounded dgs inp))
      ((regevSampleRounded L b inp.q r (Real.sqrt (inp.alphaSq : ℝ)) hr
          (WithLp.toLp 2 fun i : Fin n => (inp.target.getD i.val 0 : ℝ))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (δ_dgs + roundedGaussianNoiseErr inp.q inp.alphaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials)) := by
  set tVec : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n => (inp.target.getD i.val 0 : ℝ)
  set step : List ℤ → PMF (List ℕ × ℕ) := fun z =>
    (ProbComp.eval (sampleShiftedRoundedGaussian
      ⟨inp.q, inp.alphaSq, basisVecDotRat inp.basis z inp.target,
        inp.gridBits, inp.tail, inp.prec, inp.maxTrials⟩)).map
      fun y => (z.map fun zi => (zi % (inp.q : ℤ)).toNat, y)
  set idealStep : List ℤ → PMF (List ℕ × ℕ) := fun z =>
    ((((gaussianReal 0 (((inp.alphaSq : ℝ) / (2 * Real.pi)).toNNReal)).map
      fun e : ℝ => roundMod inp.q
        ((basisVecDotRat inp.basis z inp.target : ℝ) / (inp.q : ℝ) + e)).toPMF).map ZMod.val).map
      fun y => (z.map fun zi => (zi % (inp.q : ℤ)).toNat, y)
  have htarget_eq :
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j).bind idealStep =
        (regevSampleRounded L b inp.q r (Real.sqrt (inp.alphaSq : ℝ)) hr tVec).map
          fun p => (List.ofFn fun j => (p.1 j).val, p.2.val) := by
    rw [regevSampleRounded_eq_bind, Real.sq_sqrt (by exact_mod_cast halphaSq.le),
      PMF.map_bind, PMF.bind_map]
    congr 1
    funext v
    simp only [Function.comp_apply, idealStep, PMF.map_comp,
      basisVecDotRat_cast_eq_inner L b inp.basis B hrows hcols hmat hb v inp.target,
      map_emod_listOfFn_repr L b inp.q v]
    rfl
  rw [show ProbComp.eval (sampleRegevRounded dgs inp) = (ProbComp.eval dgs).bind step by
      simp only [sampleRegevRounded, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map, step],
    ← htarget_eq, ENNReal.ofReal_add hδ_dgs (roundedGaussianNoiseErr_nonneg _ _ _ _ _ _)]
  exact hdgs.bind fun z _ => (closeTo_eval_sampleShiftedRoundedGaussian
    ⟨inp.q, inp.alphaSq, basisVecDotRat inp.basis z inp.target,
      inp.gridBits, inp.tail, inp.prec, inp.maxTrials⟩ halphaSq hprec).map _

/-- Parameter-schedule `CloseTo` guarantee connecting `sampleRegevRounded` with
`RegevSamplerInput.ofPrecision` to `ZLattice.regevSampleRounded` with total error
`δ_dgs + (1 / 2) ^ κ`. -/
theorem closeTo_eval_sampleRegevRounded_ofPrecision
    (dgs : ProbComp (List ℤ)) (basis : IntTable) (q : ℕ) [NeZero q] (alphaSq : ℚ) (κ : ℕ)
    (target : List ℚ)
    (hrows : basis.numRows = n) (hcols : basis.numCols = n)
    (hmat : ∀ (i j : Fin n), basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < alphaSq) :
    CloseTo (ProbComp.eval (sampleRegevRounded dgs
        (RegevSamplerInput.ofPrecision basis q alphaSq κ target)))
      ((regevSampleRounded L b q r (Real.sqrt (alphaSq : ℝ)) hr
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ κ)) := by
  let _ : NeZero (RegevSamplerInput.ofPrecision basis q alphaSq κ target).q := ‹NeZero q›
  exact (closeTo_eval_sampleRegevRounded L b B hb dgs
    (RegevSamplerInput.ofPrecision basis q alphaSq κ target) hrows hcols hmat r hr δ_dgs hδ_dgs
    hdgs halphaSq (ofPrecision_hprec_ok κ)).mono
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (roundedGaussianNoiseErr_ofPrecision_le κ q halphaSq 0)))

variable [IsZLattice ℝ L]

/-- Finite-parameter `CloseTo` step toward `#1213` (composing `closeTo_eval_sampleRegevRounded`
with `ZLattice.closeTo_regevSampleRounded`): when `target` represents `(x₀ : E) + e` for a dual
lattice vector `x₀ ∈ L*` and error `e` under Regev's smoothing premise, `sampleRegevRounded` is
within half-L¹ statistical distance `δ_dgs + roundedGaussianNoiseErr + 3 * ε` of
`discreteLWESample` (mapped to `List ℕ × ℕ`). -/
theorem closeTo_eval_sampleRegevRounded_discreteLWESample
    (dgs : ProbComp (List ℤ)) (inp : RegevSamplerInput) [NeZero inp.q]
    (hrows : inp.basis.numRows = n) (hcols : inp.basis.numCols = n)
    (hmat : ∀ (i j : Fin n), inp.basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < inp.alphaSq) (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L)
    (e : EuclideanSpace ℝ (Fin n))
    (htarget : WithLp.toLp 2 (fun i : Fin n => (inp.target.getD i.val 0 : ℝ)) = (x₀ : _) + e)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (inp.q : ℝ) * smoothingParameter L ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (inp.q * Real.sqrt (inp.alphaSq : ℝ))) ^ 2)) :
    CloseTo (ProbComp.eval (sampleRegevRounded dgs inp))
      ((discreteLWESample inp.q (dualSecret L b inp.q x₀)
          (roundedGaussian inp.q (Real.sqrt ((r * ‖e‖ / inp.q) ^ 2 + (inp.alphaSq : ℝ))))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (δ_dgs + roundedGaussianNoiseErr inp.q inp.alphaSq
        inp.gridBits inp.tail inp.prec inp.maxTrials + 3 * ε)) := by
  have h1 := closeTo_eval_sampleRegevRounded L b B hb dgs inp hrows hcols hmat r hr δ_dgs hδ_dgs
    hdgs halphaSq hprec
  rw [htarget] at h1
  have h2 := (closeTo_regevSampleRounded L b inp.q r (Real.sqrt (inp.alphaSq : ℝ)) hr
    (Real.sqrt_pos.mpr (by exact_mod_cast halphaSq)) x₀ e ε hε0 hη).map
    fun p => (List.ofFn fun j => (p.1 j).val, p.2.val)
  rw [Real.sq_sqrt (by exact_mod_cast halphaSq.le)] at h2
  have hcomb := h1.trans h2
  rwa [← ENNReal.ofReal_add (add_nonneg hδ_dgs (roundedGaussianNoiseErr_nonneg _ _ _ _ _ _))
    (by positivity)] at hcomb

/-- Parameter-schedule `CloseTo` step toward `#1213` directly against `discreteLWESample` with
total half-L¹ error `δ_dgs + (1 / 2) ^ κ + 3 * ε`. -/
theorem closeTo_eval_sampleRegevRounded_discreteLWESample_ofPrecision
    (dgs : ProbComp (List ℤ)) (basis : IntTable) (q : ℕ) [NeZero q] (alphaSq : ℚ) (κ : ℕ)
    (target : List ℚ)
    (hrows : basis.numRows = n) (hcols : basis.numCols = n)
    (hmat : ∀ (i j : Fin n), basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (halphaSq : 0 < alphaSq)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L)
    (e : EuclideanSpace ℝ (Fin n))
    (htarget : WithLp.toLp 2 (fun i : Fin n => (target.getD i.val 0 : ℝ)) = (x₀ : _) + e)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * Real.sqrt (alphaSq : ℝ))) ^ 2)) :
    CloseTo (ProbComp.eval (sampleRegevRounded dgs
        (RegevSamplerInput.ofPrecision basis q alphaSq κ target)))
      ((discreteLWESample q (dualSecret L b q x₀)
          (roundedGaussian q (Real.sqrt ((r * ‖e‖ / q) ^ 2 + (alphaSq : ℝ))))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ κ + 3 * ε)) := by
  have h1 := closeTo_eval_sampleRegevRounded_ofPrecision L b B hb dgs basis q alphaSq κ target
    hrows hcols hmat r hr δ_dgs hδ_dgs hdgs halphaSq
  rw [htarget] at h1
  have h2 := (closeTo_regevSampleRounded L b q r (Real.sqrt (alphaSq : ℝ)) hr
    (Real.sqrt_pos.mpr (by exact_mod_cast halphaSq)) x₀ e ε hε0 hη).map
    fun p => (List.ofFn fun j => (p.1 j).val, p.2.val)
  rw [Real.sq_sqrt (by exact_mod_cast halphaSq.le)] at h2
  have hcomb := h1.trans h2
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb

/-- Irrational-width `α' = α / √2` (`alphaSq = α ^ 2 / 2`) specialization of
`closeTo_eval_sampleRegevRounded_discreteLWESample_ofPrecision` under the simplified smoothing
premises `√2 * q * η_ε(L) ≤ r` and `r * ‖e‖ ≤ q * (α / √2)`. -/
theorem closeTo_eval_sampleRegevRounded_discreteLWESample_div_sqrt_two
    (dgs : ProbComp (List ℤ)) (basis : IntTable) (q : ℕ) [NeZero q] (α : ℚ) (κ : ℕ)
    (target : List ℚ)
    (hrows : basis.numRows = n) (hcols : basis.numCols = n)
    (hmat : ∀ (i j : Fin n), basis.entry i.val j.val = B i j)
    (r : ℝ) (hr : 0 < r) (δ_dgs : ℝ) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian L r hr 0).map fun v => List.ofFn fun j => b.repr v j)
      (ENNReal.ofReal δ_dgs))
    (hα : 0 < α)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L)
    (e : EuclideanSpace ℝ (Fin n))
    (htarget : WithLp.toLp 2 (fun i : Fin n => (target.getD i.val 0 : ℝ)) = (x₀ : _) + e)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter L ε ≤ r)
    (hre : r * ‖e‖ ≤ (q : ℝ) * ((α : ℝ) / Real.sqrt 2)) :
    CloseTo (ProbComp.eval (sampleRegevRounded dgs
        (RegevSamplerInput.ofPrecision basis q (α ^ 2 / 2) κ target)))
      ((discreteLWESample q (dualSecret L b q x₀)
          (roundedGaussian q (Real.sqrt ((r * ‖e‖ / q) ^ 2 + (α : ℝ) ^ 2 / 2)))).map
        fun p => (List.ofFn fun j => (p.1 j).val, p.2.val))
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ κ + 3 * ε)) := by
  have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hαSq : (0 : ℚ) < α ^ 2 / 2 := by positivity
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsqrt : Real.sqrt (((α ^ 2 / 2 : ℚ) : ℝ)) = (α : ℝ) / Real.sqrt 2 := by
    push_cast
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hαR.le]
  have hα' : 0 < Real.sqrt (((α ^ 2 / 2 : ℚ) : ℝ)) := by rw [hsqrt]; positivity
  have hη' : (q : ℝ) * smoothingParameter L ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * Real.sqrt (((α ^ 2 / 2 : ℚ) : ℝ)))) ^ 2) := by
    have h0 : (q : ℝ) * smoothingParameter L ε ≤ r / Real.sqrt 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hη])
    refine h0.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, ← le_div_iff₀ hr,
      Real.sqrt_le_left (by positivity), div_pow (Real.sqrt 2), Real.sq_sqrt two_pos.le]
    have h1 : (‖e‖ / ((q : ℝ) * Real.sqrt (((α ^ 2 / 2 : ℚ) : ℝ)))) ^ 2 ≤ (1 / r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ (mul_pos hq hα') hr).mpr (by
        rw [hsqrt]; linarith only [hre])) 2
    linarith only [h1, show (1 / r) ^ 2 = 1 / r ^ 2 by ring,
      show (2 : ℝ) / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 by ring]
  have h := closeTo_eval_sampleRegevRounded_discreteLWESample_ofPrecision L b B hb dgs basis q
    (α ^ 2 / 2) κ target hrows hcols hmat r hr δ_dgs hδ_dgs hdgs hαSq x₀ e htarget ε hε0 hη'
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h

end RegevCloseTo

end RegevRoundedSampler

end Cslib.Crypto
