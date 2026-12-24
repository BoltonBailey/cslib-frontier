/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPFromBDD
public import CslibFrontier.Crypto.Computational.Lattice.RegevSampler
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime
import CslibFrontier.Foundations.Probability.Gaussian.SmoothingFiltrationClosure
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Strict-PPT Classical Dual-Lattice `BDD` from Rounded Search-LWE

Independent finite-parameter composition of
`CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE`,
`CslibFrontier.Crypto.Computational.Lattice.RegevSampler`, and
`CslibFrontier.Crypto.Computational.Lattice.SampleDPolyTime`, advancing Regev's worst-case to
average-case LWE reduction (`ROADMAP.md`, `roadmap/cryptography.md`). This module is not registered
in `CslibFrontierResults/` and makes no new primary-source theorem claim.

## Scope and parameter conventions

The module proceeds in two layers:

1. **General `DGS`-to-`BDD` composition (`bddFromDGSAndLWE`):** discharges the abstract
   `regevSampleRounded`-close sampler premise of `bddFromLWE` using `sampleRegevRounded` and
   `RegevSamplerInput.ofPrecision`, leaving only a caller-supplied approximate centered discrete
   Gaussian coordinate sampler `dgs : ProbComp (List ℤ)` (within half-`L¹` distance `δ_dgs` of
   `D_{intLattice B, r}` in `intLatticeBasis B hB` coordinates) and a rounded search-LWE solver
   `W`. The parameter `alphaSq : ℚ` encodes the **squared upper noise width** `α²` (so
   `α = √alphaSq`, and `alphaSq / 2` is passed to `RegevSamplerInput.ofPrecision` to realize the
   fresh noise width `α' = α / √2`). Each sample incurs total discrepancy
   `δ_dgs + (1 / 2) ^ noiseBits`.
2. **End-to-end `SampleD`-backed dual-lattice `BDD` (`classicalBDDFromLWE`):** plugs centered
   `sampleDComp` (at `List.replicate inp.basisB.numRows 0`, squared width `rSq : ℚ` so `r = √rSq`,
   unary precision `precBits`) into `bddFromDGSAndLWE`, lifting
   `closeTo_eval_sampleDComp_ofPrecision` internally from `intLattice B` vectors to exact
   `intLatticeBasis B hB` coordinate lists with no extra error and eliminating every external
   sampler premise. It provides an unconditional strict-PPT certificate
   `isPPTOn_classicalBDDFromLWE` (given only a strict-PPT search-LWE solver `W` and polytime
   parameter projections), a finite-parameter all-secret recovery bound
   `classicalBDDFromLWE_succProb_ge`, and a single-inequality Gram–Schmidt-width corollary
   `classicalBDDFromLWE_succProb_ge_of_gramSchmidt` instantiating
   `Cslib.ForMathlib.ZLattice.smoothingParameter_halfPow_le_of_gramSchmidt` at `k = precBits + 2`
   to discharge both the `SampleD` width and `smoothingParameter` premises.

Both `bddFromDGSAndLWE` and `classicalBDDFromLWE` are `noncomputable` (matching `ProbComp`); their
`IsPPTOn` certificates witness single uniform finite-control fair-coin multi-tape Turing machines.
Callers with a uniform-secret or prime-modulus `PrimeLWE.searchGame` solver can compose the
all-secret recovery bounds directly with `succProb_rerandomizeLWESolver_ge` (wrapping `W` in
`rerandomizeLWESolver`) and `succProb_wordSolverToListSolver_ge_primeSearchGame` (wrapping `W` in
`wordSolverToListSolver`), and callers wanting a `BDD.IsSolution` event on `(intLattice B)*` can
combine them with `existsUnique_dualLatticeVec_of_mem_dual` and
`Cslib.Probability.PMF.toOuterMeasure_toReal_mono`.

**Remaining gaps:** Like `bddFromLWE`, `classicalBDDFromLWE` solves **dual-lattice** `BDD` on
`(intLattice B)*` and returns integer dual-basis coordinates `List ℤ` encoding
`dualLatticeVec B c₀`; composing with `gapSVPOfBDD` (which expects a primal `intLattice B` solver
returning `ℤⁿ` vectors) requires a separate scaled-dual-lattice bridge and is intentionally left
out here. Likewise, `sampleDComp` only reaches widths above the input basis's Gram–Schmidt norms
(the classical initial-width regime); LLL preprocessing, the quantum discrete-Gaussian sampling
step, iterative `DGS` width reduction, and the asymptotic `GapSVP` / `SIVP` reduction remain
outside this module.

## Main definitions

* `Cslib.Crypto.bddFromDGSAndLWE`: dual-lattice `BDD` reduction composing `bddFromLWE` with
  `sampleRegevRounded` and `RegevSamplerInput.ofPrecision` for an external `dgs` sampler.
* `Cslib.Crypto.classicalBDDFromLWE`: concrete strict-PPT dual-lattice `BDD` reduction combining
  `bddFromDGSAndLWE` with centered `sampleDComp` at squared width `rSq` and unary precision
  `precBits`.

## Main results

* `Cslib.Crypto.isPPTOn_bddFromDGSAndLWE`: unconditional strict-PPT certificate for
  `bddFromDGSAndLWE`.
* `Cslib.Crypto.bddFromDGSAndLWE_succProb_ge`: finite-parameter dual-lattice `BDD` recovery bound
  from an approximate `DGS` coordinate sampler and an all-secret rounded search-LWE solver.
* `Cslib.Crypto.isPPTOn_classicalBDDFromLWE`: unconditional strict-PPT certificate for
  `classicalBDDFromLWE`.
* `Cslib.Crypto.classicalBDDFromLWE_succProb_ge`: finite-parameter dual-lattice `BDD` recovery bound
  for `classicalBDDFromLWE` with separate `SampleD` width and `smoothingParameter` premises.
* `Cslib.Crypto.classicalBDDFromLWE_succProb_ge_of_gramSchmidt`: single-inequality Gram–Schmidt
  recovery bound for `classicalBDDFromLWE` at `ε = (1 / 2) ^ (precBits + 2)`.

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009], *Journal of the ACM* 56(6) (2009), 34:1–34:40 (background for the
  classical dual-lattice `BDD`-from-LWE reduction and rounded LWE sample generation; internal
  locators omitted).
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], *Proceedings of the 40th Annual
  ACM Symposium on Theory of Computing* (2008), pp. 197–206 (background for the discrete Gaussian
  lattice sampler `SampleD` composed here via `SampleDPolyTime`; internal locators omitted).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.ZLattice (smoothingParameter_halfPow_le_of_gramSchmidt)
open InnerProductSpace Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal _root_.Matrix RealInnerProductSpace
open scoped BDDInput IntTable RegevSamplerInput SampleDInput

/-! ### 1. Discharging `BDDFromLWE`'s Sampler Premise via `RegevSampler` -/

/-- Dual-lattice `BDD` reduction composing `bddFromLWE` with the finite-precision rounded Regev
sampler `sampleRegevRounded` (under `RegevSamplerInput.ofPrecision`). Here `alphaSq` is the
rational squared upper noise width `α²` (so `alphaSq / 2` gives fresh noise width `α / √2`),
`noiseBits` is the unary scalar-noise precision parameter, `dgs` is a caller-supplied approximate
centered discrete Gaussian coordinate sampler for the columns of `inp.basisB`, and `W` is a
rounded search-LWE solver. -/
noncomputable def bddFromDGSAndLWE (q m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (dgs : ProbComp (List ℤ)) (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (inp : BDDInput) : ProbComp (List ℤ) :=
  bddFromLWE q m
    (fun t => sampleRegevRounded dgs
      (RegevSamplerInput.ofPrecision inp.basisB q (alphaSq / 2) noiseBits t))
    W inp

/-- Unfolding equation for `bddFromDGSAndLWE` in terms of `bddFromLWE` and `sampleRegevRounded`. -/
theorem bddFromDGSAndLWE_eq (q m : ℕ) (alphaSq : ℚ) (noiseBits : ℕ)
    (dgs : ProbComp (List ℤ)) (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (inp : BDDInput) :
    bddFromDGSAndLWE q m alphaSq noiseBits dgs W inp =
      bddFromLWE q m
        (fun t => sampleRegevRounded dgs
          (RegevSamplerInput.ofPrecision inp.basisB q (alphaSq / 2) noiseBits t))
        W inp := by
  rw [bddFromDGSAndLWE]

/-- Discharges the per-target `CloseTo` sampler premise of `bddFromLWE` on `intLattice B`: given an
approximate `D_{intLattice B, r}` sampler `dgs` in `intLatticeBasis B hB` coordinates with error
`δ_dgs`, `sampleRegevRounded` with `RegevSamplerInput.ofPrecision` at `alphaSq / 2` is within
`δ_dgs + (1 / 2) ^ noiseBits` of `regevSampleRounded` at fresh noise width `√alphaSq / √2` (mapped
by `lweSampleToList`). -/
private theorem closeTo_eval_sampleRegevRounded_intLattice {n q : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (dgs : ProbComp (List ℤ)) (alphaSq : ℚ) (halphaSq : 0 < alphaSq) (noiseBits : ℕ)
    {r δ_dgs : ℝ} (hr : 0 < r) (hδ_dgs : 0 ≤ δ_dgs)
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal δ_dgs))
    (t' : Fin n → ℚ) :
    CloseTo
      (ProbComp.eval (sampleRegevRounded dgs
        (RegevSamplerInput.ofPrecision (RowTable.ofMatrix B) q (alphaSq / 2) noiseBits
          (List.ofFn t'))))
      ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r
        (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) hr
        (WithLp.toLp 2 fun i => (t' i : ℝ))).map lweSampleToList)
      (ENNReal.ofReal (δ_dgs + (1 / 2 : ℝ) ^ noiseBits)) := by
  have h := closeTo_eval_sampleRegevRounded_ofPrecision (intLattice B) (intLatticeBasis B hB) B
    (fun j => coe_intLatticeBasis_apply B hB j) dgs (RowTable.ofMatrix B) q (alphaSq / 2)
    noiseBits (List.ofFn t') rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt)
    r hr δ_dgs hδ_dgs hdgs (half_pos halphaSq)
  have hsqrt : Real.sqrt (((alphaSq / 2 : ℚ) : ℝ)) = Real.sqrt (alphaSq : ℝ) / Real.sqrt 2 := by
    rw [Rat.cast_div, Rat.cast_ofNat, Real.sqrt_div (Rat.cast_nonneg.mpr halphaSq.le)]
  have ht : (WithLp.toLp 2 fun i : Fin n => ((List.ofFn t').getD i.val 0 : ℝ)) =
      WithLp.toLp 2 fun i : Fin n => (t' i : ℝ) := by
    ext i
    simp
  rwa [hsqrt, ht] at h

/-- Context-parametric strict-PPT certificate for `sampleRegevRounded` paired with
`RegevSamplerInput.ofPrecision`, given polytime projections for `basis`, binary `q` and `alphaSq`,
and unary `noiseBits`, plus a strict-PPT sampler `dgs` (`hdgs`). Unlike `bddFromDGSAndLWE`,
`alphaSq` is passed directly to `RegevSamplerInput.ofPrecision` rather than halved. -/
private theorem isPPTOn_sampleRegevRounded_ofPrecision {α : Type} {encCtx : α ↪ List Bool}
    {basis : α → IntTable} {q noiseBits : α → ℕ} {alphaSq : α → ℚ}
    {dgs : α → ProbComp (List ℤ)}
    (hbasis : ComputableInPolyTime basis encCtx IntTable.enc)
    (hq : ComputableInPolyTime q encCtx encNat)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs) :
    IsPPTOn (encProd encCtx (encList encRat)) encLWESample
      (fun p => sampleRegevRounded (dgs p.1)
        (RegevSamplerInput.ofPrecision (basis p.1) (q p.1) (alphaSq p.1) (noiseBits p.1) p.2)) := by
  have hprep : ComputableInPolyTime
      (fun p : α × List ℚ => (p.1,
        RegevSamplerInput.ofPrecision (basis p.1) (q p.1) (alphaSq p.1) (noiseBits p.1) p.2))
      (encProd encCtx (encList encRat)) (encProd encCtx RegevSamplerInput.enc) := by
    realize_ppt
  exact (isPPTOn_sampleRegevRounded_input hdgs).preprocess hprep

/-- Unconditional strict-PPT certificate for `bddFromDGSAndLWE`: given binary polytime `q` and
`alphaSq`, unary polytime `m` and `noiseBits`, polytime `inp : BDDInput`, and strict-PPT `dgs` and
`W`, `bddFromDGSAndLWE` is unconditionally strict PPT (including degenerate inputs). -/
@[program_certificate]
theorem isPPTOn_bddFromDGSAndLWE {α : Type} {encCtx : α ↪ List Bool}
    {q m noiseBits : α → ℕ} {alphaSq : α → ℚ} {inp : α → BDDInput}
    {dgs : α → ProbComp (List ℤ)}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hnoiseBits : ComputableInPolyTime noiseBits encCtx encUnary)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hdgs : IsPPTOn encCtx (encList encIntBin) dgs)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => bddFromDGSAndLWE (q a) (m a) (alphaSq a) (noiseBits a) (dgs a) (W a) (inp a)) := by
  have hhalf : ComputableInPolyTime (fun a => alphaSq a / 2) encCtx encRat :=
    rat_div' halphaSq (ComputableInPolyTime.const (2 : ℚ))
  have hsamp := isPPTOn_sampleRegevRounded_ofPrecision
    (BDDInput.enc_basisB_polyTime hinp) hq hhalf hnoiseBits hdgs
  exact isPPTOn_bddFromLWE hq hm hinp hsamp hW

/-- Finite-parameter dual-lattice `BDD` recovery bound for `bddFromDGSAndLWE` from an approximate
centered `D_{intLattice B, r}` coordinate sampler `dgs` (error `δ_dgs`) and an all-secret rounded
search-LWE solver `W` (`hW`: failure probability `≤ δ_lwe` for every secret `s` and every
`β ∈ [√alphaSq / √2, √alphaSq]`). Recovers the exact dual-basis coordinate list `List.ofFn c₀`
with probability at least `1 - K * (δ_lwe + m * (3 * ε + (δ_dgs + (1 / 2) ^ noiseBits)))`, where
`K = dualLiftRounds (RowTable.ofMatrix B) dSq`. Compose with `succProb_rerandomizeLWESolver_ge` for
uniform-secret solvers, or `existsUnique_dualLatticeVec_of_mem_dual` for `BDD.IsSolution` events.
-/
theorem bddFromDGSAndLWE_succProb_ge {n q m noiseBits secParam : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq : ℚ) (halphaSq : 0 < alphaSq)
    {r ε δ_dgs δ_lwe : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ_dgs : 0 ≤ δ_dgs)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * r))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (dgs : ProbComp (List ℤ))
    (hdgs : CloseTo (ProbComp.eval dgs)
      ((discreteGaussian (intLattice B) r hr 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal δ_dgs))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + (δ_dgs + (1 / 2 : ℝ) ^ noiseBits))) ≤
      ((ProbComp.eval (bddFromDGSAndLWE q m alphaSq noiseBits dgs W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal :=
  bddFromLWE_succProb_ge (κ := secParam) hq B hB t₀ c₀
    (fun i => (t₀ i : ℝ) - dualLatticeVec B c₀ i) dSq hr
    (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)) hε (by positivity) hη hdist hsq
    (fun i => by simp) _
    (fun t' _ => closeTo_eval_sampleRegevRounded_intLattice B hB dgs alphaSq halphaSq noiseBits
      hr hδ_dgs hdgs t')
    W hW

/-! ### 2. Concrete End-to-End `SampleD`-Backed Classical Dual-Lattice `BDD` -/

/-- Centered coordinate-list `CloseTo` certificate for `sampleDComp` under
`SampleDInput.ofPrecision` on a nonsingular square integer basis `B`: lifts
`closeTo_eval_sampleDComp_ofPrecision` at center `List.replicate n 0` from `intLattice B` vectors
to exact `intLatticeBasis B hB` coordinate lists with no extra error. -/
private theorem closeTo_eval_sampleDComp_zero_coords {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (rSq : ℚ) (hrSq : 0 < rSq) (precBits : ℕ)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖) :
    CloseTo
      (ProbComp.eval (sampleDComp
        (SampleDInput.ofPrecision (RowTable.ofMatrix B) (List.replicate n 0) rSq precBits)))
      ((discreteGaussian (intLattice B) (Real.sqrt (rSq : ℝ))
          (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) 0).map
        fun v => List.ofFn fun j => (intLatticeBasis B hB).repr v j)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ precBits)) := by
  let inp := SampleDInput.ofPrecision (RowTable.ofMatrix B) (List.replicate n 0) rSq precBits
  let b := intLatticeBasis B hB
  have : DiscreteTopology (Submodule.span ℤ (Set.range
      fun j : Fin n => WithLp.toLp 2 fun i : Fin n => (B i j : ℝ))) :=
    inferInstanceAs (DiscreteTopology (intLattice B))
  have hbase := closeTo_eval_sampleDComp_ofPrecision (RowTable.ofMatrix B) (List.replicate n 0)
    rSq precBits B rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt)
    ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB) hrSq hs
  have hc0 : (WithLp.toLp 2 fun i : Fin n => ((List.replicate n (0 : ℚ)).getD i.val 0 : ℝ)) = 0 :=
    by
    ext i
    simp [List.getD_eq_getElem?_getD]
  rw [hc0] at hbase
  let toLat : List ℤ → intLattice B := fun z =>
    ⟨∑ j : Fin n, z.getD j.val 0 • intCol B j,
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  let toCoords : intLattice B → List ℤ := fun v => List.ofFn fun j => b.repr v j
  have hbase' : CloseTo ((ProbComp.eval (sampleDComp inp)).map toLat)
      (discreteGaussian (intLattice B) (Real.sqrt (rSq : ℝ))
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) 0)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ precBits)) := hbase
  have hmap := hbase'.map toCoords
  rw [PMF.map_comp] at hmap
  have hlhs : (ProbComp.eval (sampleDComp inp)).map (toCoords ∘ toLat) =
      ProbComp.eval (sampleDComp inp) := by
    refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun z hz => ?_).trans (PMF.map_id _)
    have hlen : z.length = n := length_eq_of_mem_support_sampleDComp inp hz
    have hsum : toLat z = ∑ j : Fin n, z.getD j.val 0 • b j := by
      apply Subtype.ext
      simp [toLat, b]
    refine List.ext_getElem (by simp [toCoords, hlen]) fun k _ hk₂ => ?_
    have hkz : k < z.length := hk₂
    simp [toCoords, hsum, Finsupp.single_apply, hkz]
  rwa [hlhs] at hmap

private theorem isPPTOn_sampleDComp_zero {α : Type} {encCtx : α ↪ List Bool}
    {basis : α → IntTable} {rSq : α → ℚ} {precBits : α → ℕ}
    (hbasis : ComputableInPolyTime basis encCtx IntTable.enc)
    (hrSq : ComputableInPolyTime rSq encCtx encRat)
    (hprecBits : ComputableInPolyTime precBits encCtx encUnary) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => sampleDComp
        (SampleDInput.ofPrecision (basis a) (List.replicate (basis a).numRows 0)
          (rSq a) (precBits a))) := by
  have hcenter : ComputableInPolyTime (fun a => List.replicate (basis a).numRows (0 : ℚ))
      encCtx (encList encRat) := by
    realize_ppt
  exact isPPTOn_sampleDComp.preprocess
    (SampleDInput.computableInPolyTime_ofPrecision hbasis hcenter hrSq hprecBits)

/-- Concrete finite-parameter strict-PPT classical dual-lattice `BDD` reduction from a rounded
search-LWE solver `W`, instantiating `bddFromDGSAndLWE` with the centered Klein–GPV sampler
`sampleDComp` at rational squared width `rSq` (`r = √rSq`), rational squared upper noise width
`alphaSq` (`α = √alphaSq`, fresh noise `α / √2`), and unary sampling precision `precBits`. -/
noncomputable def classicalBDDFromLWE (q m : ℕ) (alphaSq rSq : ℚ) (precBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (inp : BDDInput) : ProbComp (List ℤ) :=
  bddFromDGSAndLWE q m alphaSq precBits
    (sampleDComp
      (SampleDInput.ofPrecision inp.basisB (List.replicate inp.basisB.numRows 0) rSq precBits))
    W inp

/-- Unconditional strict-PPT certificate for `classicalBDDFromLWE`: given binary polytime `q`,
`alphaSq`, `rSq`, unary polytime `m`, `precBits`, polytime `inp : BDDInput`, and a strict-PPT
search-LWE solver `W`, `classicalBDDFromLWE` is unconditionally strict PPT (no external sampler
premise, and valid on degenerate inputs). -/
@[program_certificate]
theorem isPPTOn_classicalBDDFromLWE {α : Type} {encCtx : α ↪ List Bool}
    {q m precBits : α → ℕ} {alphaSq rSq : α → ℚ} {inp : α → BDDInput}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hrSq : ComputableInPolyTime rSq encCtx encRat)
    (hprecBits : ComputableInPolyTime precBits encCtx encUnary)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => classicalBDDFromLWE (q a) (m a) (alphaSq a) (rSq a) (precBits a) (W a) (inp a)) :=
  isPPTOn_bddFromDGSAndLWE hq hm halphaSq hprecBits hinp
    (isPPTOn_sampleDComp_zero (BDDInput.enc_basisB_polyTime hinp) hrSq hprecBits) hW

/-- Concrete finite-parameter dual-lattice `BDD` recovery bound for `classicalBDDFromLWE` from an
all-secret rounded search-LWE solver `W` (`hW`: failure probability `≤ δ_lwe` for every secret `s`
and every `β ∈ [√alphaSq / √2, √alphaSq]`), with explicit smoothing parameter `ε` and `SampleD`
Gram–Schmidt width condition. Recovers `List.ofFn c₀` with probability at least
`1 - K * (δ_lwe + m * (3 * ε + 2 * (1 / 2) ^ precBits))`, where
`K = dualLiftRounds (RowTable.ofMatrix B) dSq`. Compose with `succProb_rerandomizeLWESolver_ge`
(and `succProb_wordSolverToListSolver_ge_primeSearchGame` for `PrimeLWE.searchGame`) for
uniform-secret solvers, or `existsUnique_dualLatticeVec_of_mem_dual` for `BDD.IsSolution` events.
-/
theorem classicalBDDFromLWE_succProb_ge {n q m precBits secParam : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq rSq : ℚ)
    (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq)
    {ε δ_lwe : ℝ} (hε : 0 < ε)
    (hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ Real.sqrt (rSq : ℝ))
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + 2 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  have h := bddFromDGSAndLWE_succProb_ge (noiseBits := precBits) (secParam := secParam) hq B hB
    t₀ c₀ dSq alphaSq halphaSq (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)) hε (by positivity)
    hη hdist hsq _ (closeTo_eval_sampleDComp_zero_coords B hB rSq hrSq precBits hs) W hW
  simpa only [classicalBDDFromLWE, RowTable.numRows_ofMatrix, two_mul] using h

/-- Single-width Gram–Schmidt corollary of `classicalBDDFromLWE_succProb_ge`: when
`√2 * q * √(precBits + Nat.clog 2 (n + 1) + 5) * ‖b̃ⱼ‖ ≤ √rSq` for every column `j`, both the
`SampleD` width condition and the `smoothingParameter` condition (at `ε = (1 / 2) ^ (precBits + 2)`,
via `smoothingParameter_halfPow_le_of_gramSchmidt`) hold automatically. Given an all-secret solver
`W` with failure probability `≤ δ_lwe` for every secret `s` and every
`β ∈ [√alphaSq / √2, √alphaSq]`, this yields recovery probability at least
`1 - K * (δ_lwe + m * (3 * (1 / 2) ^ precBits))`. Note that `q` cancels between `hgs` and `hdist`,
so the decoding radius satisfies
`‖t₀ - dualLatticeVec B c₀‖ ≤ √alphaSq / (2 * √(precBits + Nat.clog 2 (n + 1) + 5) * ‖b̃ⱼ‖)` for
every `j : Fin n`. -/
theorem classicalBDDFromLWE_succProb_ge_of_gramSchmidt {n q m precBits secParam : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (dSq alphaSq rSq : ℚ)
    (halphaSq : 0 < alphaSq) (hrSq : 0 < rSq) {δ_lwe : ℝ}
    (hgs : ∀ j : Fin n,
      Real.sqrt 2 * (q : ℝ) * Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) *
        ‖gramSchmidt ℝ (intCol B) j‖ ≤ Real.sqrt (rSq : ℝ))
    (hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)))
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤ (dSq : ℝ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits W
        ⟨secParam, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {List.ofFn c₀}).toReal := by
  have hli : LinearIndependent ℝ (intCol B) := (linearIndependent_intCol_iff_det_ne_zero B).mpr hB
  have hr : 0 < Real.sqrt (rSq : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hrSq)
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hfac_ge : (1 : ℝ) ≤ Real.sqrt 2 * (q : ℝ) := by nlinarith
  have hfac_pos : (0 : ℝ) < Real.sqrt 2 * (q : ℝ) := by linarith
  have hs : ∀ j : Fin n,
      Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol B) j‖ := fun j => by
    have hgn : 0 < ‖gramSchmidt ℝ (intCol B) j‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)
    rw [le_div_iff₀ hgn]
    have hle := hgs j
    nlinarith [mul_nonneg (Real.sqrt_nonneg ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ)) hgn.le]
  have hη : Real.sqrt 2 * (q : ℝ) *
      smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ (precBits + 2)) ≤ Real.sqrt (rSq : ℝ) := by
    have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    have hidx : precBits + 2 + Nat.clog 2 (n + 1) + 3 = precBits + Nat.clog 2 (n + 1) + 5 := by
      omega
    have hsm := smoothingParameter_halfPow_le_of_gramSchmidt hli (L := intLattice B) rfl
      (precBits + 2) (div_nonneg hr.le hfac_pos.le) fun j => by
        rw [hidx, le_div_iff₀ hfac_pos]
        linarith [hgs j]
    have := (le_div_iff₀ hfac_pos).mp hsm
    linarith
  have hprob := classicalBDDFromLWE_succProb_ge (secParam := secParam) hq B hB t₀ c₀ dSq alphaSq
    rSq halphaSq hrSq (by positivity) hs hη hdist hsq W hW
  have herr : 3 * (1 / 2 : ℝ) ^ (precBits + 2) + 2 * (1 / 2 : ℝ) ^ precBits ≤
      3 * (1 / 2 : ℝ) ^ precBits := by
    rw [pow_add]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) precBits]
  have hK : (0 : ℝ) ≤ (dualLiftRounds (RowTable.ofMatrix B) dSq : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  refine le_trans ?_ hprob
  nlinarith [mul_le_mul_of_nonneg_left herr hm]

end Cslib.Crypto

end

/-! ### 3. Unconditional Non-Vacuity Witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.ZLattice (smoothingParameter_halfPow_le_of_gramSchmidt)
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM ZLattice
open scoped ENNReal _root_.Matrix

private lemma twoZ_gs_norm :
    ∀ j : Fin 1, ‖gramSchmidt ℝ (intCol !![(2 : ℤ)]) j‖ = 2 := by
  intro j
  rw [Fin.eq_zero j, show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl,
    Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mk_zero ℝ _ Nat.zero_lt_one,
    EuclideanSpace.norm_eq]
  simp [intCol]

private lemma twoZ_gs_width_ok :
    ∀ j : Fin 1,
      Real.sqrt 2 * ((2 : ℕ) : ℝ) *
        Real.sqrt ((10 + Nat.clog 2 (1 + 1) + 5 : ℕ) : ℝ) *
        ‖gramSchmidt ℝ (intCol !![(2 : ℤ)]) j‖ ≤ Real.sqrt ((576 : ℚ) : ℝ) := by
  intro j
  have hclog : Nat.clog 2 2 = 1 := by decide
  have h16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h576 : Real.sqrt ((576 : ℚ) : ℝ) = 24 := by
    rw [show ((576 : ℚ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [twoZ_gs_norm j, show 1 + 1 = 2 from rfl, hclog, show 10 + 1 + 5 = 16 from rfl, h16, h576]
  cast_linarith

-- Unconditional composed `sampleRegevRounded` + `sampleDComp` closeness (`≤ 1 / 512 < 1`) and
-- Gram–Schmidt smoothing witness on `2ℤ` (`B = !![2]`, `q = 2`, `r = 24`, `α = 1 / 16`).
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
    ∃ hB : B.det ≠ 0,
      CloseTo
        (ProbComp.eval (sampleRegevRounded
          (sampleDComp (SampleDInput.ofPrecision (RowTable.ofMatrix B) [0] 576 10))
          (RegevSamplerInput.ofPrecision (RowTable.ofMatrix B) 2 ((1 / 256 : ℚ) / 2) 10
            [-(599 / 400)])))
        ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) 2 24
          ((1 / 16 : ℝ) / Real.sqrt 2) (by norm_num)
          (WithLp.toLp 2 fun _ : Fin 1 => (-(599 / 400 : ℚ) : ℝ))).map lweSampleToList)
        (ENNReal.ofReal (1 / 512)) ∧
      Real.sqrt 2 * 2 * smoothingParameter (intLattice B) ((1 / 2 : ℝ) ^ 12) ≤ 24 := by
  intro B
  have hB : B.det ≠ 0 := by decide
  have hclog : Nat.clog 2 2 = 1 := by decide
  have h576 : Real.sqrt ((576 : ℚ) : ℝ) = 24 := by
    rw [show ((576 : ℚ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h256 : Real.sqrt ((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
    rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hB, ?_, ?_⟩
  · have hdgs := closeTo_eval_sampleDComp_zero_coords B hB 576 (by norm_num) 10 fun j => by
      rw [twoZ_gs_norm j, show 1 + 1 = 2 from rfl, hclog, show 10 + 1 + 5 = 16 from rfl, h16, h576]
      norm_num
    have hc := closeTo_eval_sampleRegevRounded_intLattice (q := 2) B hB _ (1 / 256) (by norm_num)
      10 (Real.sqrt_pos.mpr (by norm_num)) (by positivity) hdgs (fun _ => -(599 / 400))
    have herr : (1 / 2 : ℝ) ^ 10 + (1 / 2 : ℝ) ^ 10 = 1 / 512 := by norm_num
    simpa only [List.replicate_one, List.ofFn_succ, List.ofFn_zero, h576, h256, herr,
      Rat.cast_neg] using hc
  · have hfac : (0 : ℝ) < Real.sqrt 2 * 2 := by positivity
    have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    have hsm := smoothingParameter_halfPow_le_of_gramSchmidt
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB) (L := intLattice B) rfl 12
      (s := 24 / (Real.sqrt 2 * 2)) (by positivity) fun j => by
        rw [show 12 + Nat.clog 2 (1 + 1) + 3 = 10 + Nat.clog 2 (1 + 1) + 5 by omega,
          le_div_iff₀ hfac]
        have hw := twoZ_gs_width_ok j
        rw [h576, Nat.cast_ofNat] at hw
        linarith
    have := (le_div_iff₀ hfac).mp hsm
    linarith

-- Unconditional strict-PPT witness for `classicalBDDFromLWE` composed with `rerandomizeLWESolver`
-- and a concrete constant solver `W _ = pure [0]` (plus an input-reading `wordSolverToListSolver`).
private example :
    IsPPTOn BDDInput.enc (encList encIntBin)
      (fun inp => classicalBDDFromLWE 2 1 (1 / 256) 576 10
        (rerandomizeLWESolver 1 2 8 (fun _ => pure [0])) inp) ∧
    IsPPTOn BDDInput.enc (encList encIntBin)
      (fun inp => classicalBDDFromLWE 5 3 (1 / 256) 576 10
        (rerandomizeLWESolver 1 5 4 (wordSolverToListSolver 5 (fun w => pure (w.take 4)))) inp) :=
    by
  constructor
  · have hW : IsPPTOn (encProd BDDInput.enc encLWESamples) (encList encIntBin)
        (fun _ => pure [0]) := (ComputableInPolyTime.const ([0] : List ℤ)).isPPTOn
    have hrerand := isPPTOn_rerandomizeLWESolver (W := fun _ _ => pure [0])
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 8)
      hW
    exact isPPTOn_classicalBDDFromLWE (W := fun _ => rerandomizeLWESolver 1 2 8 (fun _ => pure [0]))
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const (1 / 256 : ℚ)) (ComputableInPolyTime.const (576 : ℚ))
      (ComputableInPolyTime.const 10) (ComputableInPolyTime.id' (encIn := BDDInput.enc)) hrerand
  · have hword : IsPPTOn (encProd BDDInput.enc encBits) encBits
        (fun p => pure (p.2.take 4)) :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : BDDInput × List Bool => p.2.take 4)
        (encProd BDDInput.enc encBits) encBits).isPPTOn
    have hlist := isPPTOn_wordSolverToListSolver (W := fun _ w => pure (w.take 4))
      (ComputableInPolyTime.const 5) hword
    have hrerand := isPPTOn_rerandomizeLWESolver
      (W := fun _ => wordSolverToListSolver 5 (fun w => pure (w.take 4)))
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 4)
      hlist
    exact isPPTOn_classicalBDDFromLWE
      (W := fun _ => rerandomizeLWESolver 1 5 4
        (wordSolverToListSolver 5 (fun w => pure (w.take 4))))
      (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.const (1 / 256 : ℚ)) (ComputableInPolyTime.const (576 : ℚ))
      (ComputableInPolyTime.const 10) (ComputableInPolyTime.id' (encIn := BDDInput.enc)) hrerand

-- Unconditional strictly-positive recovery-bound witness for `classicalBDDFromLWE` on `B = !![2]`,
-- `q = 2`, `m = 1`, `c₀ = ![-3]`, `t₀ = ![-(599 / 400)]` using the constant solver `W _ = pure [0]`
-- (`δ_lwe = 1 / 2` on a uniform secret), demonstrating joint satisfiability of all hypotheses.
private example :
    (2 / 5 : ℝ) ≤
      ((ProbComp.eval (classicalBDDFromLWE 2 1 (1 / 256) 576 10
        (rerandomizeLWESolver 1 2 8 (fun _ => pure [0]))
        ⟨0, RowTable.ofMatrix !![(2 : ℤ)], [-(599 / 400)], 1 / 160000⟩)).toOuterMeasure
        {[-3]}).toReal := by
  let W : List (List ℕ × ℕ) → ProbComp (List ℤ) := fun _ => pure [0]
  let B : Matrix (Fin 1) (Fin 1) ℤ := !![2]
  let t₀ : Fin 1 → ℚ := ![-(599 / 400)]
  let c₀ : Fin 1 → ℤ := ![-3]
  have hB : B.det ≠ 0 := by decide
  have h576 : Real.sqrt ((576 : ℚ) : ℝ) = 24 := by
    rw [show ((576 : ℚ) : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h256 : Real.sqrt ((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
    rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnorm : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ = 1 / 400 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, dualLatticeVec, B, t₀, c₀, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, matR, Matrix.map_apply, Matrix.inv_def,
      Matrix.adjugate_fin_one, Matrix.det_fin_one]
    norm_num
    rw [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hdist : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ≤
      Real.sqrt ((1 / 256 : ℚ) : ℝ) * ((2 : ℕ) : ℝ) /
        (Real.sqrt 2 * Real.sqrt ((576 : ℚ) : ℝ)) := by
    rw [hnorm, h256, h576, le_div_iff₀ (by positivity)]
    cast_linarith
  have hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - dualLatticeVec B c₀‖ ^ 2 ≤
      ((1 / 160000 : ℚ) : ℝ) := by
    rw [hnorm]
    norm_num
  have hW_succ : ∀ β : ℝ,
      1 - (1 / 2 : ℝ) ≤ (((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
        (PMF.pi fun _ : Fin 1 => discreteLWESample 2 s' (roundedGaussian 2 β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true).toReal := by
    intro β
    have hge : PMF.uniformOfFintype (Fin 1 → ZMod 2) 0 ≤
        ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
          (PMF.pi fun _ : Fin 1 => discreteLWESample 2 s' (roundedGaussian 2 β)).bind fun X =>
            (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
              decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true := by
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum _ (0 : Fin 1 → ZMod 2))
      simp [W, PMF.bind_const]
    have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
    have hu : (PMF.uniformOfFintype (Fin 1 → ZMod 2) 0).toReal = 1 / 2 := by
      simp [PMF.uniformOfFintype_apply]
    linarith
  have hK : dualLiftRounds (RowTable.ofMatrix B) (1 / 160000) = 1 := by
    have hfrob : intTableFrobSq (RowTable.ofMatrix B) = 4 := by decide
    rw [dualLiftRounds, hfrob]
    norm_num
  have hprob := classicalBDDFromLWE_succProb_ge_of_gramSchmidt (q := 2) (m := 1)
    (precBits := 10) (secParam := 0) le_rfl B hB t₀ c₀ (1 / 160000) (1 / 256) 576
    (by norm_num) (by norm_num) twoZ_gs_width_ok hdist hsq (rerandomizeLWESolver 1 2 8 W)
    fun s β _ => succProb_rerandomizeLWESolver_ge s (roundedGaussian 2 β) W (hW_succ β)
  rw [show List.ofFn t₀ = [-(599 / 400)] by simp [t₀, List.ofFn_succ],
    show List.ofFn c₀ = [-3] by simp [c₀, List.ofFn_succ], hK] at hprob
  norm_num at hprob ⊢
  linarith

end Witnesses
