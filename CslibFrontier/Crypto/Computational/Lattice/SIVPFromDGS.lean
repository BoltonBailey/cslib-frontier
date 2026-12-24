/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.HybridQPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Crypto.Computational.Lattice.GIVP
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Crypto.Computational.SIS.MR07Reduction
public import CslibFrontier.Crypto.Computational.SIS.MR07Reduction.Shorten
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair -- shake: keep
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.Lattice.BasisExtract
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.DistanceAndSubspace
import CslibFrontier.Foundations.Probability.Gaussian.SuccessiveMinimum
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# Strict-PPT `SIVP` and `GIVP` from `DGS` (Finite-Parameter Step toward `#1213`)

This module defines the irrational-free structured multi-tape Turing-machine input `DGSInput` for
discrete Gaussian sampling (`DGS`) on full-rank integer lattices `intLattice B` and provides an
independent finite-parameter strict probabilistic polynomial-time (`IsPPTOn`) and hybrid
quantum-classical polynomial-time (`Cslib.Quantum.IsHybridQPTOn`) formulation toward
`ROADMAP.md` line 45 / `#1213` (not a registered asymptotic cited endpoint): extracting `GIVP` and
`SIVP` solutions from an approximate `DGS` sampler `S : DGSInput → PMF (List ℤ)` (with the
`ProbComp` formulations `basisOfDGS` and `sivpGridOfDGS` recovered as exact specializations via
`eval_basisOfDGS` and `eval_sivpGridOfDGS`).

## Construction

1. **Single-width extraction (`Cslib.Crypto.basisOfDGS`):** on input `⟨κ, basisB, widthSq⟩` with
   `n = basisB.numRows` and block count `m : ℕ`, draws `m * n` independent samples via
   `OracleComp.replicate` and runs `Cslib.Crypto.Lattice.extractBasisTable n`. Combining the
   proper-subspace spanning bound `ZLattice.discreteGaussian_pi_not_span_le`
   (`CslibFrontier/Foundations/Probability/Gaussian/DistanceAndSubspace.lean`), the centered tail
   bound `ZLattice.discreteGaussian_zero_norm_gt_sqrt_lt`
   (`CslibFrontier/Foundations/Probability/Gaussian/CenteredTail.lean`), and the `(m * n)`-fold
   `CloseTo.iid` hybrid bound yields `GIVP^φ_{√widthSq · √n / φ(L)}` and
   `SIVP_{√widthSq · √n / λ_n(L)}` solutions with explicit failure probability
   `n · ((1 + ε) · η_ε(L) / √widthSq)^m + (m * n) · (1 / 4)^n + (m * n) · δ`.
2. **Unknown-threshold dyadic grid search (`Cslib.Crypto.sivpGridOfDGS`):** on input
   `⟨κ, basisB⟩ : GIVPInput` (reusing `Cslib.Crypto.SIS.MR07.GIVPInput`), starting rational
   squared width `loSq > 0`, unary grid length `gridLen`, and block count `m`, calls `basisOfDGS`
   at each dyadic squared width `loSq · 2^j` (`j < gridLen`, stepping widths `r` by `√2`), checks
   each candidate's `n × n` well-formedness, nonzero determinant (via
   `Cslib.Circuits.Rational.detRows`), and column membership in `intLattice B` (via exact
   Bareiss–Jordan solving `Cslib.LinearAlgebra.ratSolve`), and returns the verified candidate
   minimizing `intTableMaxColSqNorm` (starting from `basisB`). Because the single bracketed index
   `j` with `r* ≤ √(loSq · 2^j) < √2 · r*` suffices and every other index can only retain a
   strictly shorter verified full-rank sublattice basis, the success bound suffers no union-bound
   loss over `gridLen` and requires no guarantee on `S` outside `[r*, √2 · r*)`.
3. **Unknown-`λ_n` instantiation (`Cslib.Crypto.sivpGridLen` and
   `sivpGridOfDGS_isSolution_sivp_prob_ge`):** combining `1 ≤ λ_n(L) ≤ √(intTableMaxColSqNorm B)`
   for integer lattices with `ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum`
   ([MicciancioRegev2007], Lemma 3.3, pp. 11–12), a `DGS` sampler valid above `√scaleSq · η_ε(L)`
   (for `2 ≤ scaleSq`, `1 / invEps ≤ ε ≤ 1 / 10`) solves
   `SIVP_{√2 · √n · √scaleSq · √(ln(2 n (1 + 1 / ε)) / π)}` using the unary schedule
   `sivpGridLen scaleSq invEps basisB` starting at `loSq = 1` (with both `scaleSq` and `invEps`
   encoded in binary `encNat`, supporting both constant `ε = 1 / 10` and exponentially small `ε`).
   Note that when `n ≥ 1`, `2 ≤ scaleSq`, and `ε ≤ 1 / 10`, the spanning base satisfies
   `(1 + ε) / √scaleSq ≤ 4 / 5`.

## Scope and deviations

* **Finite-parameter step (not an asymptotic endpoint):** all bounds are stated for fixed
  full-rank integer bases `B : Matrix (Fin n) (Fin n) ℤ`, leaving the full asymptotic quantum
  reduction of `#1213` open.
* **Squared rational widths:** `DGSInput` stores `widthSq = r² : ℚ` in binary `encRat` (matching
  `GapSVPInput` and `BDDInput`), and `sivpGridOfDGS` steps `widthSq` by powers of `2` (so `r`
  steps by `√2`), incurring at most a `√2` width overhead over the threshold `r*`.
* **Non-triviality regime:** at fixed `n`, the union-bound tail term `(m * n) · (1 / 4)^n` grows
  linearly in `m` and decays exponentially in `n`; for `n = 2, m = 2`, `(m * n) · (1 / 4)^n = 1/4`,
  allowing success probability strictly above `2 / 3` at `widthSq = 1024` (or `scaleSq = 256` on
  the grid search) with `δ = 3 / 200`, as demonstrated by the unconditional concrete examples at
  the end of this file.

## Main definitions

* `Cslib.Crypto.DGSInput`, `Cslib.Crypto.DGSInput.enc`: structured input and encoding for `DGS`
  (plus the field/constructor polytime projections generated by `enc_structure`).
* `Cslib.Crypto.intLatticeCoords`: canonical length-`n` integer coordinate list of a point in
  `intLattice B`.
* `Cslib.Crypto.basisOfDGS`, `Cslib.Crypto.basisPMFOfDGS`: single-width `m * n`-sample
  `DGS`-to-basis extraction via `Cslib.Crypto.Lattice.extractBasisTable` (for `ProbComp` and
  general `PMF` samplers).
* `Cslib.Crypto.sivpGridLen`: explicit polytime unary dyadic grid length covering `λ_n(L)` and the
  Micciancio–Regev smoothing-parameter factor from `basisB` alone.
* `Cslib.Crypto.sivpGridOfDGS`, `Cslib.Crypto.sivpGridPMFOfDGS`: unknown-threshold dyadic
  squared-width grid search returning the shortest verified full-rank sublattice basis of
  `intLattice B` (for `ProbComp` and general `PMF` samplers).

## Main results

* `Cslib.Crypto.eval_basisOfDGS`, `Cslib.Crypto.eval_sivpGridOfDGS`: `ProbComp.eval` agrees with
  `basisPMFOfDGS` and `sivpGridPMFOfDGS` applied to `fun d => ProbComp.eval (S d)`.
* `Cslib.Crypto.isPPTOn_basisOfDGS`, `Cslib.Crypto.isHybridQPTOn_basisPMFOfDGS`: strict-PPT and
  hybrid-QPT certificates for single-width extraction given a certified `DGS` sampler `S` and
  polytime unary block-count schedule `m`.
* `Cslib.Crypto.basisPMFOfDGS_isSolution_givp_prob_ge`,
  `Cslib.Crypto.basisOfDGS_isSolution_givp_prob_ge`: single-width `GIVP` success-probability lower
  bounds from a `δ`-approximate `DGS` sampler.
* `Cslib.Crypto.basisPMFOfDGS_isSolution_sivp_prob_ge`,
  `Cslib.Crypto.basisOfDGS_isSolution_sivp_prob_ge`: single-width `SIVP` specializations.
* `Cslib.Crypto.computableInPolyTime_sivpGridLen`: strict polynomial-time unary certificate for
  `sivpGridLen` from binary `scaleSq`, binary `invEps`, and `basisB`.
* `Cslib.Crypto.isPPTOn_sivpGridOfDGS`, `Cslib.Crypto.isHybridQPTOn_sivpGridPMFOfDGS`: strict-PPT
  and hybrid-QPT certificates for the dyadic grid search given a certified `DGS` sampler `S` and
  polytime schedules `loSq`, `gridLen`, and `m`.
* `Cslib.Crypto.sivpGridPMFOfDGS_isSolution_givp_prob_ge`,
  `Cslib.Crypto.sivpGridOfDGS_isSolution_givp_prob_ge`: unknown-threshold dyadic-grid `GIVP`
  success-probability lower bounds (no union-bound loss in `gridLen`, no oracle assumption outside
  `[r*, √2 · r*)`).
* `Cslib.Crypto.sivpGridPMFOfDGS_isSolution_sivp_prob_ge`,
  `Cslib.Crypto.sivpGridOfDGS_isSolution_sivp_prob_ge`: unknown-`λ_n` `SIVP` success-probability
  lower bounds instantiating `ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]: Definition 2.1 (half-`L¹` statistical distance, pp. 5–6),
  Definition 2.6 (`GIVP^φ_γ`, §2, p. 7), Definition 3.1 (smoothing parameter, p. 10), and Lemma 3.3
  (`η_ε(Λ) ≤ √(ln(2 n (1 + 1 / ε)) / π) · λ_n(Λ)`, pp. 11–12), per `manual/sources.md`.
* The single-width extraction and dyadic squared-width grid search (`basisOfDGS`, `sivpGridLen`,
  `sivpGridOfDGS`) are presented as an independent finite-parameter formulation on full-rank
  integer lattices building on the cited Micciancio–Regev definitions/Lemma 3.3 and existing
  library modules (`BasisExtract.lean`, `DistanceAndSubspace.lean`, `CenteredTail.lean`).
-/

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.Quantum (IsHybridQPTOn)
open Module ProbabilityTheory Turing.MultiTapeTM ComputableInPolyTime ZLattice
open Mathlib.Tactic.Matrix (ofList)
open scoped GIVPInput IntTable
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix

/-! ### 1. Structured `DGS` Input & Coordinate Encoding -/

public section

/-- Irrational-free structured input for discrete Gaussian sampling (`DGS`): unary security
parameter, row-major integer basis matrix (`IntTable`), and exact rational squared width
`widthSq = r²`. -/
structure DGSInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix whose columns generate the lattice `L(B)`. -/
  basisB : IntTable
  /-- Exact rational squared Gaussian width `r²`. -/
  widthSq : ℚ
  deriving DecidableEq, Repr

namespace DGSInput

/-- Length-framed `enc_structure` bit-string layout for `DGSInput`: encodes
`(secParam, basisB, widthSq)` using `encUnary`, `IntTable.enc`, and `encRat` in order. -/
enc_structure enc : DGSInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  widthSq : encRat

end DGSInput

end

open scoped DGSInput

attribute [local irreducible] DGSInput.enc GIVPInput.enc IntTable.enc
  encRat encIntBin encNat encUnary

public section

/-- Canonical length-`n` integer coordinate list of a lattice vector `v ∈ intLattice B`. -/
@[expose] noncomputable def intLatticeCoords {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (v : intLattice B) : List ℤ :=
  List.ofFn fun i : Fin n => Int.floor ((v : EuclideanSpace ℝ (Fin n)) i)

private theorem toVecℤ_ofList_intLatticeCoords {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (v : intLattice B) :
    toVecℤ (ofList n (intLatticeCoords v)) = (v : EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨k, hk⟩ := (mem_intLattice_iff B v.val).mp v.property
  ext i
  have hi : i.val < (intLatticeCoords v).length := by simp [intLatticeCoords]
  have hvi : (v : EuclideanSpace ℝ (Fin n)) i = ((B *ᵥ k) i : ℝ) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) hk
  simp [intLatticeCoords, hvi]

/-! ### 2. Single-Width `DGS` Basis Extraction -/

/-- Single-width `DGS`-to-basis extraction: draws `m * inp.basisB.numRows` independent samples from
`S inp` and extracts an `n × n` `IntTable` via `Cslib.Crypto.Lattice.extractBasisTable`. -/
noncomputable def basisOfDGS (S : DGSInput → ProbComp (List ℤ)) (m : ℕ)
    (inp : DGSInput) : ProbComp IntTable :=
  Lattice.extractBasisTable inp.basisB.numRows <$>
    OracleComp.replicate (m * inp.basisB.numRows) (S inp)

/-- Single-width `DGS`-to-basis extraction for an arbitrary `PMF`-valued sampler: draws
`m * inp.basisB.numRows` independent samples from `S inp` via `Cslib.Probability.PMF.iid` and
extracts an `n × n` `IntTable` via `Cslib.Crypto.Lattice.extractBasisTable`. -/
noncomputable def basisPMFOfDGS (S : DGSInput → PMF (List ℤ)) (m : ℕ)
    (inp : DGSInput) : PMF IntTable :=
  (Cslib.Probability.PMF.iid (S inp) (m * inp.basisB.numRows)).map
    (Lattice.extractBasisTable inp.basisB.numRows ∘ List.ofFn)

/-- Evaluating `basisOfDGS` agrees with `basisPMFOfDGS` on the evaluated sampler law. -/
theorem eval_basisOfDGS (S : DGSInput → ProbComp (List ℤ)) (m : ℕ) (inp : DGSInput) :
    ProbComp.eval (basisOfDGS S m inp) =
      basisPMFOfDGS (fun d => ProbComp.eval (S d)) m inp := by
  rw [basisOfDGS, basisPMFOfDGS, ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.map_comp]

/-- Strict-PPT certificate for `basisOfDGS` from any strict-PPT `DGS` sampler `S` and
polytime unary block-count schedule `m`. -/
theorem isPPTOn_basisOfDGS {S : DGSInput → ProbComp (List ℤ)}
    (hS : IsPPTOn DGSInput.enc (encList encIntBin) S)
    {m : DGSInput → ℕ} (hm : ComputableInPolyTime m DGSInput.enc encUnary) :
    IsPPTOn DGSInput.enc IntTable.enc (fun inp => basisOfDGS S (m inp) inp) := by
  have _ := Lattice.computableInPolyTime_extractBasisTable
  realize_ppt [basisOfDGS]

/-- Hybrid-QPT certificate for `basisPMFOfDGS` from any `IsHybridQPTOn` `DGS` sampler `S` and
polytime unary block-count schedule `m`. -/
theorem isHybridQPTOn_basisPMFOfDGS {S : DGSInput → PMF (List ℤ)}
    (hS : IsHybridQPTOn DGSInput.enc (encList encIntBin) S)
    {m : DGSInput → ℕ} (hm : ComputableInPolyTime m DGSInput.enc encUnary) :
    IsHybridQPTOn DGSInput.enc IntTable.enc (fun inp => basisPMFOfDGS S (m inp) inp) := by
  have hcount : ComputableInPolyTime (fun inp : DGSInput => m inp * inp.basisB.numRows)
      DGSInput.enc encUnary := by
    polytime
  have hpost : ComputableInPolyTime
      (fun p : DGSInput × List (List ℤ) => Lattice.extractBasisTable p.1.basisB.numRows p.2)
      (encProd DGSInput.enc (encList (encList encIntBin))) IntTable.enc := by
    have _ := Lattice.computableInPolyTime_extractBasisTable
    polytime
  exact ((hS.iid_ofFn hcount).map_with
    (f := fun inp xs => Lattice.extractBasisTable inp.basisB.numRows xs) hpost).congr fun inp => by
      simp only [basisPMFOfDGS, PMF.map_comp]

private theorem basisPMFOfDGS_closeTo_ideal (S : DGSInput → PMF (List ℤ))
    {n : ℕ} (m κ : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {r : ℝ} (hr : 0 < r) (widthSq : ℚ) (δ : ℝ≥0)
    (hS : CloseTo (S ⟨κ, RowTable.ofMatrix B, widthSq⟩)
      ((ZLattice.discreteGaussian (intLattice B) r hr 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    CloseTo (basisPMFOfDGS S m ⟨κ, RowTable.ofMatrix B, widthSq⟩)
      ((Cslib.Probability.PMF.iid (ZLattice.discreteGaussian (intLattice B) r hr 0) (m * n)).map
        fun xs => Lattice.extractBasisTable n (List.ofFn fun i => intLatticeCoords (xs i)))
      (((m * n : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞)) := by
  have _ : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hclose := (hS.iid (m * n)).map (Lattice.extractBasisTable n ∘ List.ofFn)
  rw [Cslib.Probability.PMF.iid_map, PMF.map_comp] at hclose
  rw [basisPMFOfDGS, RowTable.numRows_ofMatrix]
  exact hclose

private theorem iid_discreteGaussian_bad_toReal_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : B.det ≠ 0) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    let μ := ZLattice.discreteGaussian (intLattice B) r hr 0
    let Bad : Set (Fin (m * n) → intLattice B) :=
      {xs | Submodule.span ℝ (Set.range fun i => (xs i : EuclideanSpace ℝ (Fin n))) ≠ ⊤} ∪
      {xs | ∃ i : Fin (m * n), r * Real.sqrt n < ‖(xs i : EuclideanSpace ℝ (Fin n))‖}
    ((Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure Bad).toReal ≤
      (n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε / r) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n := by
  intro μ Bad
  have _ : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let E₁ : Set (Fin (m * n) → intLattice B) :=
    {xs | Submodule.span ℝ (Set.range fun i => (xs i : EuclideanSpace ℝ (Fin n))) ≠ ⊤}
  let E₂ : Set (Fin (m * n) → intLattice B) :=
    {xs | ∃ i : Fin (m * n), r * Real.sqrt n < ‖(xs i : EuclideanSpace ℝ (Fin n))‖}
  have h1 : ((Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure E₁).toReal ≤
      (n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε / r) ^ m := by
    have htr : ∀ d : ℕ, d = n →
        ((Cslib.Probability.PMF.iid μ (m * d)).toOuterMeasure
          {xs : Fin (m * d) → intLattice B |
            Submodule.span ℝ (Set.range fun i => (xs i : EuclideanSpace ℝ (Fin n))) ≠ ⊤}).toReal ≤
          (d : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε / r) ^ m →
        ((Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure E₁).toReal ≤
          (n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε / r) ^ m := by
      rintro _ rfl h
      exact h
    exact htr _ finrank_euclideanSpace_fin
      (ZLattice.discreteGaussian_pi_not_span_le (intLattice B) r hr ε hε m)
  have h2 : ((Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure E₂).toReal ≤
      ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n := by
    dsimp only [E₂]
    rw [← Cslib.Probability.PMF.piFin_const]
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_piFin_exists_le
      (fun _ : Fin (m * n) => μ)
      (fun _ => {z | r * Real.sqrt n < ‖(z : EuclideanSpace ℝ (Fin n))‖})).trans ?_
    have htail : (μ.toOuterMeasure
        {z : intLattice B | r * Real.sqrt n < ‖(z : EuclideanSpace ℝ (Fin n))‖}).toReal ≤
        (1 / 4 : ℝ) ^ n := by
      have hlt := ZLattice.discreteGaussian_zero_norm_gt_sqrt_lt (intLattice B) r hr
      rw [finrank_euclideanSpace_fin] at hlt
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlt.le
    calc
      ∑ _i : Fin (m * n), (μ.toOuterMeasure
          {z : intLattice B | r * Real.sqrt n < ‖(z : EuclideanSpace ℝ (Fin n))‖}).toReal
          ≤ ∑ _i : Fin (m * n), (1 / 4 : ℝ) ^ n := Finset.sum_le_sum fun _ _ => htail
      _ = ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n := by simp
  have hunion : ((Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure (E₁ ∪ E₂)).toReal ≤
      ((Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure E₁).toReal +
        ((Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure E₂).toReal := by
    ennreal_to_real using MeasureTheory.measure_union_le
      (μ := (Cslib.Probability.PMF.iid μ (m * n)).toOuterMeasure) E₁ E₂
  exact hunion.trans (add_le_add h1 h2)

/-- Finite-parameter step toward `#1213`: single-width `GIVP` success-probability lower bound for
`basisPMFOfDGS` given any `δ`-approximate `PMF`-valued `DGS` sampler `S` at width
`r = √widthSq`. -/
theorem basisPMFOfDGS_isSolution_givp_prob_ge
    (S : DGSInput → PMF (List ℤ)) {n : ℕ} (m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {widthSq : ℚ} (hwidthSq : 0 < widthSq) {ε : ℝ} (hε : 0 < ε) (δ : ℝ≥0)
    (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ) (hφ : φ (intLattice B) ≠ 0)
    (hS : CloseTo (S ⟨κ, RowTable.ofMatrix B, widthSq⟩)
      ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (widthSq : ℝ))
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwidthSq)) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε /
          Real.sqrt (widthSq : ℝ)) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((basisPMFOfDGS S m ⟨κ, RowTable.ofMatrix B, widthSq⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          GIVP.IsSolution φ (Real.sqrt (widthSq : ℝ) * Real.sqrt n / φ (intLattice B))
            (intLattice B) (intColCast B U hB)}).toReal := by
  set r : ℝ := Real.sqrt (widthSq : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwidthSq)
  set μ := ZLattice.discreteGaussian (intLattice B) r hr 0
  set f : (Fin (m * n) → intLattice B) → IntTable :=
    fun xs => Lattice.extractBasisTable n (List.ofFn fun i => intLatticeCoords (xs i))
  set Good : Set IntTable := {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
    GIVP.IsSolution φ (r * Real.sqrt n / φ (intLattice B)) (intLattice B) (intColCast B U hB)}
  have hclose := basisPMFOfDGS_closeTo_ideal S m κ B hB hr widthSq δ hS
  have herr_eq : (((m * n : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞)) =
      ENNReal.ofReal (((m * n : ℕ) : ℝ) * (δ : ℝ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  rw [herr_eq] at hclose
  have hdiff := (abs_le.mp (hclose.abs_toReal_sub_le (by positivity) Good)).1
  have hbad_sub : (f ⁻¹' Good)ᶜ ⊆
      {xs : Fin (m * n) → intLattice B |
        Submodule.span ℝ (Set.range fun i => (xs i : EuclideanSpace ℝ (Fin n))) ≠ ⊤} ∪
      {xs | ∃ i : Fin (m * n), r * Real.sqrt n < ‖(xs i : EuclideanSpace ℝ (Fin n))‖} := by
    intro xs hxs
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_lt] at hnot
    obtain ⟨hspan0, hnorm0⟩ := hnot
    set vecs := List.ofFn fun i : Fin (m * n) => intLatticeCoords (xs i)
    have hlen : ∀ v ∈ vecs, v.length = n := fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [intLatticeCoords]
    have hrng : (Set.range fun i : Fin vecs.length => toVecℤ (ofList n vecs[i])) =
        Set.range fun i : Fin (m * n) => (xs i : EuclideanSpace ℝ (Fin n)) := by
      ext y
      refine ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, by simpa [vecs] using i.isLt⟩, ?_⟩,
        fun ⟨i, hi⟩ => ⟨⟨i.val, by simp [vecs]⟩, ?_⟩⟩
      · simpa only [vecs, Fin.getElem_fin, List.getElem_ofFn,
          toVecℤ_ofList_intLatticeCoords] using hi
      · simpa only [vecs, Fin.getElem_fin, List.getElem_ofFn,
          toVecℤ_ofList_intLatticeCoords] using hi
    have hspan : Submodule.span ℝ (Set.range fun i : Fin vecs.length =>
        toVecℤ (ofList n vecs[i])) = ⊤ := hrng ▸ hspan0
    have hmem : ∀ v ∈ vecs, toVecℤ (ofList n v) ∈ intLattice B := fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact toVecℤ_ofList_intLatticeCoords (xs i) ▸ (xs i).property
    have hnorm : ∀ v ∈ vecs, ‖toVecℤ (ofList n v)‖ ≤ r * Real.sqrt n := fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact toVecℤ_ofList_intLatticeCoords (xs i) ▸ hnorm0 i
    exact hxs ⟨(f xs).toMatrix, (Lattice.extractBasisTable_spec hlen hspan).2.1.symm,
      Lattice.extractBasisTable_isSolution_givp hB hlen hspan φ hφ hmem hnorm⟩
  have hbad := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono
    (Cslib.Probability.PMF.iid μ (m * n)) hbad_sub).trans
    (iid_discreteGaussian_bad_toReal_le B hB hr hε m)
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid μ (m * n)) (f ⁻¹' Good)
  rw [← PMF.toOuterMeasure_map_apply] at hcompl
  linarith

/-- Finite-parameter step toward `#1213`: single-width `GIVP` success-probability lower bound for
`basisOfDGS` given a `δ`-approximate `DGS` sampler `S` at width `r = √widthSq`. -/
theorem basisOfDGS_isSolution_givp_prob_ge
    (S : DGSInput → ProbComp (List ℤ)) {n : ℕ} (m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {widthSq : ℚ} (hwidthSq : 0 < widthSq) {ε : ℝ} (hε : 0 < ε) (δ : ℝ≥0)
    (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ) (hφ : φ (intLattice B) ≠ 0)
    (hS : CloseTo (ProbComp.eval (S ⟨κ, RowTable.ofMatrix B, widthSq⟩))
      ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (widthSq : ℝ))
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwidthSq)) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε /
          Real.sqrt (widthSq : ℝ)) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((ProbComp.eval (basisOfDGS S m ⟨κ, RowTable.ofMatrix B, widthSq⟩)).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          GIVP.IsSolution φ (Real.sqrt (widthSq : ℝ) * Real.sqrt n / φ (intLattice B))
            (intLattice B) (intColCast B U hB)}).toReal := by
  rw [eval_basisOfDGS]
  exact basisPMFOfDGS_isSolution_givp_prob_ge (fun d => ProbComp.eval (S d))
    m κ B hB hwidthSq hε δ φ hφ hS

private theorem one_le_successiveMinimum_intLattice {n : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    1 ≤ ZLattice.successiveMinimum (intLattice B) n := by
  have _ : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hLne : intLattice B ≠ ⊥ := ZLattice.ne_bot (intLattice B)
  have hmin : 1 ≤ ZLattice.minimum (intLattice B) := by
    refine (ZLattice.le_minimum_iff hLne).mpr fun v hv hv0 => ?_
    obtain ⟨k, rfl⟩ := (mem_intLattice_iff B v).mp hv
    have hne : ∃ i : Fin n, (B *ᵥ k) i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      ext i
      simp [hall i]
    obtain ⟨i, hi⟩ := hne
    have hsq : (1 : ℝ) ≤ ((B *ᵥ k) i : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (B *ᵥ k) i ^ 2 := by nlinarith [Int.one_le_abs hi, sq_abs ((B *ᵥ k) i)]
      exact_mod_cast this
    have hnorm_sq : (1 : ℝ) ≤ ‖toVecℤ (B *ᵥ k)‖ ^ 2 := by
      rw [← norm_sq_toVecℤ]
      exact hsq.trans (Finset.single_le_sum (f := fun j : Fin n => ((B *ᵥ k) j : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact le_of_sq_le_sq (by simpa only [one_pow] using hnorm_sq) (norm_nonneg _)
  exact hmin.trans (ZLattice.minimum_le_successiveMinimum (intLattice B) hLne hn
    (le_of_eq (finrank_euclideanSpace_fin (n := n)).symm))

private theorem isSolution_givp_of_fin_zero (B U : Matrix (Fin 0) (Fin 0) ℤ) (hB : B.det ≠ 0)
    (φ : Submodule ℤ (EuclideanSpace ℝ (Fin 0)) → ℝ) (γ : ℝ) :
    GIVP.IsSolution φ γ (intLattice B) (intColCast B U hB) :=
  ⟨by
      have : IsEmpty (Fin (Module.finrank ℤ (intLattice B))) :=
        ⟨fun i => (Fin.cast (finrank_intLattice hB) i).elim0⟩
      exact linearIndependent_empty_type,
    fun i => (Fin.cast (finrank_intLattice hB) i).elim0,
    fun i => (Fin.cast (finrank_intLattice hB) i).elim0⟩

/-- Finite-parameter step toward `#1213`: single-width `SIVP` specialization of
`basisPMFOfDGS_isSolution_givp_prob_ge` for any `PMF`-valued `DGS` sampler (also holds at
`n = 0`). -/
theorem basisPMFOfDGS_isSolution_sivp_prob_ge
    (S : DGSInput → PMF (List ℤ)) {n : ℕ} (m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {widthSq : ℚ} (hwidthSq : 0 < widthSq) {ε : ℝ} (hε : 0 < ε) (δ : ℝ≥0)
    (hS : CloseTo (S ⟨κ, RowTable.ofMatrix B, widthSq⟩)
      ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (widthSq : ℝ))
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwidthSq)) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε /
          Real.sqrt (widthSq : ℝ)) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((basisPMFOfDGS S m ⟨κ, RowTable.ofMatrix B, widthSq⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (Real.sqrt (widthSq : ℝ) * Real.sqrt n / ZLattice.successiveMinimum (intLattice B) n)
            (intLattice B) (intColCast B U hB)}).toReal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [basisPMFOfDGS, RowTable.numRows_ofMatrix, mul_zero, Cslib.Probability.PMF.iid, PMF.pure_map]
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Function.comp_apply, List.ofFn_zero,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    have hmem : ∃ U : Matrix (Fin 0) (Fin 0) ℤ,
        Lattice.extractBasisTable 0 [] = RowTable.ofMatrix U ∧
        SIVP.IsSolution (Real.sqrt (widthSq : ℝ) * Real.sqrt 0 /
          ZLattice.successiveMinimum (intLattice B) 0) (intLattice B) (intColCast B U hB) :=
      ⟨(Lattice.extractBasisTable 0 []).toMatrix,
        (RowTable.ofMatrix_toMatrix (Lattice.extractBasisTable_wellFormed 0 [])).symm,
        isSolution_givp_of_fin_zero B _ hB _ _⟩
    simp only [hmem, ↓reduceIte, ENNReal.toReal_one, le_refl]
  · have hrank : Module.finrank ℤ (intLattice B) = n := finrank_intLattice hB
    have hlam :
        0 < ZLattice.successiveMinimum (intLattice B) (Module.finrank ℤ (intLattice B)) := by
      rw [hrank]
      exact zero_lt_one.trans_le (one_le_successiveMinimum_intLattice hn B hB)
    simpa only [hrank] using
      basisPMFOfDGS_isSolution_givp_prob_ge S m κ B hB hwidthSq hε δ
        (fun L => ZLattice.successiveMinimum L (Module.finrank ℤ L)) hlam.ne' hS

/-- Finite-parameter step toward `#1213`: single-width `SIVP` specialization of
`basisOfDGS_isSolution_givp_prob_ge` (also holds at `n = 0`). -/
theorem basisOfDGS_isSolution_sivp_prob_ge
    (S : DGSInput → ProbComp (List ℤ)) {n : ℕ} (m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {widthSq : ℚ} (hwidthSq : 0 < widthSq) {ε : ℝ} (hε : 0 < ε) (δ : ℝ≥0)
    (hS : CloseTo (ProbComp.eval (S ⟨κ, RowTable.ofMatrix B, widthSq⟩))
      ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (widthSq : ℝ))
        (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hwidthSq)) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε /
          Real.sqrt (widthSq : ℝ)) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((ProbComp.eval (basisOfDGS S m ⟨κ, RowTable.ofMatrix B, widthSq⟩)).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (Real.sqrt (widthSq : ℝ) * Real.sqrt n / ZLattice.successiveMinimum (intLattice B) n)
            (intLattice B) (intColCast B U hB)}).toReal := by
  rw [eval_basisOfDGS]
  exact basisPMFOfDGS_isSolution_sivp_prob_ge (fun d => ProbComp.eval (S d))
    m κ B hB hwidthSq hε δ hS

end

/-! ### 3. Unknown-Threshold Dyadic Grid Search & Candidate Verification -/

/-- Exact membership check for `v ∈ intLattice basisB` via `Cslib.LinearAlgebra.ratSolve`: checks
that `basisB * x = v` admits a canonical rational solution of length `basisB.numCols` with all
denominators equal to `1`. -/
private def isMemIntLatticeTable (basisB : IntTable) (v : List ℤ) : Bool :=
  (ratSolve ⟨basisB.map (Int.cast : ℤ → ℚ), v.map Int.cast⟩).solution.elim false fun x =>
    decide (x.length = basisB.numCols) && x.all fun q => decide (q.den = 1)

/-- Exact check that `cand` is a well-formed `n × n` `IntTable` (with `n = basisB.numRows`) whose
columns are linearly independent (`det ≠ 0`) and each lie in `intLattice basisB`. -/
private def isValidBasisCandidate (basisB cand : IntTable) : Bool :=
  let n := basisB.numRows
  intTableIsSquareWF n cand &&
  !decide (Cslib.Circuits.Rational.detRows cand.rows = 0) &&
  (List.range n).all fun j => isMemIntLatticeTable basisB (intTableCol cand j)

/-- Deterministic selection of the verified candidate in `cands` with minimum
`intTableMaxColSqNorm`, initialized with `basisB`. -/
private def pickBestBasis (basisB : IntTable) (cands : List IntTable) : IntTable :=
  cands.foldl (fun best cand =>
    if isValidBasisCandidate basisB cand &&
        decide (intTableMaxColSqNorm cand < intTableMaxColSqNorm best) then
      cand
    else
      best) basisB

public section

/-- Explicit polytime unary dyadic grid length covering all squared widths from `1` up to
`scaleSq * (ln(2 n (1 + 1 / ε)) / π) * λ_n(L)²` for any `1 / invEps ≤ ε` and full-rank `basisB`. -/
@[expose] def sivpGridLen (scaleSq invEps : ℕ) (basisB : IntTable) : ℕ :=
  Nat.clog 2 (scaleSq * (2 * basisB.numRows * (1 + invEps)) * intTableMaxColSqNorm basisB) + 1

/-- Unknown-threshold dyadic squared-width grid search: runs `basisOfDGS S m` at squared widths
`loSq · 2^j` (`j < gridLen`), validates full rank and membership in `intLattice inp.basisB`, and
returns the shortest verified basis (starting from `inp.basisB`). -/
noncomputable def sivpGridOfDGS (S : DGSInput → ProbComp (List ℤ))
    (loSq : ℚ) (gridLen m : ℕ) (inp : GIVPInput) : ProbComp IntTable := do
  let cands ← (List.range gridLen).mapM fun j =>
    basisOfDGS S m ⟨inp.secParam, inp.basisB, loSq * ((2 ^ j : ℕ) : ℚ)⟩
  pure (pickBestBasis inp.basisB cands)

/-- Unknown-threshold dyadic squared-width grid search for an arbitrary `PMF`-valued `DGS` sampler:
draws `basisPMFOfDGS S m` independently at squared widths `loSq · 2^j` (`j < gridLen`), validates
full rank and membership in `intLattice inp.basisB`, and returns the shortest verified basis
(starting from `inp.basisB`). -/
noncomputable def sivpGridPMFOfDGS (S : DGSInput → PMF (List ℤ))
    (loSq : ℚ) (gridLen m : ℕ) (inp : GIVPInput) : PMF IntTable :=
  (Cslib.Probability.PMF.piFin fun j : Fin gridLen =>
    basisPMFOfDGS S m ⟨inp.secParam, inp.basisB, loSq * ((2 ^ j.val : ℕ) : ℚ)⟩).map
    (pickBestBasis inp.basisB ∘ List.ofFn)

/-- Evaluating `sivpGridOfDGS` agrees with `sivpGridPMFOfDGS` on the evaluated sampler law. -/
theorem eval_sivpGridOfDGS (S : DGSInput → ProbComp (List ℤ))
    (loSq : ℚ) (gridLen m : ℕ) (inp : GIVPInput) :
    ProbComp.eval (sivpGridOfDGS S loSq gridLen m inp) =
      sivpGridPMFOfDGS (fun d => ProbComp.eval (S d)) loSq gridLen m inp := by
  simp only [sivpGridOfDGS, sivpGridPMFOfDGS, ← map_eq_pure_bind, ProbComp.eval_map,
    ProbComp.eval_mapM_range, PMF.map_comp, eval_basisOfDGS]

end

private theorem isMemIntLatticeTable_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {v : List ℤ} :
    isMemIntLatticeTable (RowTable.ofMatrix B) v = true ↔
      toVecℤ (ofList n v) ∈ intLattice B := by
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
  have hBQ_det : BQ.det ≠ 0 := by
    rw [show BQ.det = (B.det : ℚ) from ((Int.castRingHom ℚ).map_det B).symm]
    exact Int.cast_ne_zero.mpr hB
  have hmap_eq : (RowTable.ofMatrix B).map (Int.cast : ℤ → ℚ) = RowTable.ofMatrix BQ :=
    RowTable.map_ofMatrix _ B
  have hrhs : ∀ i : Fin n,
      (v.map (Int.cast : ℤ → ℚ)).getD i.val 0 = ((ofList n v i : ℤ) : ℚ) := fun i => by
    simp only [Mathlib.Tactic.Matrix.ofList_apply]
    by_cases hi : i.val < v.length
    · have him : i.val < (v.map (Int.cast : ℤ → ℚ)).length := by simp [hi]
      rw [List.getD_eq_getElem _ _ him, List.getElem_map, List.getD_eq_getElem _ _ hi]
    · have him : (v.map (Int.cast : ℤ → ℚ)).length ≤ i.val := by
        rw [List.length_map]
        omega
      rw [List.getD_eq_default _ _ him, List.getD_eq_default _ _ (Nat.le_of_not_lt hi),
        Int.cast_zero]
  have hsol := ratSolve_ofMatrix_eq_inv_mulVec BQ hBQ_det (v.map (Int.cast : ℤ → ℚ))
  unfold isMemIntLatticeTable
  rw [hmap_eq, hsol, Option.elim_some]
  simp only [RowTable.numCols_ofMatrix, List.length_ofFn, decide_true, Bool.true_and,
    List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    decide_eq_true_eq, mem_intLattice_iff]
  constructor
  · intro hden
    set rhs : Fin n → ℚ := fun r => (v.map (Int.cast : ℤ → ℚ)).getD r.val 0
    refine ⟨fun j => (BQ⁻¹ *ᵥ rhs) j |>.num, ?_⟩
    have hcast : ∀ j : Fin n, (((BQ⁻¹ *ᵥ rhs) j).num : ℚ) = (BQ⁻¹ *ᵥ rhs) j := fun j => by
      have h := Rat.num_div_den ((BQ⁻¹ *ᵥ rhs) j)
      rw [hden j, Nat.cast_one, div_one] at h
      exact h
    ext i
    have hmul : (BQ *ᵥ (BQ⁻¹ *ᵥ rhs)) i = ((ofList n v i : ℤ) : ℚ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv BQ (isUnit_iff_ne_zero.mpr hBQ_det),
        Matrix.one_mulVec]
      exact hrhs i
    have hiQ : ((B *ᵥ fun j => ((BQ⁻¹ *ᵥ rhs) j).num) i : ℚ) = ((ofList n v i : ℤ) : ℚ) := by
      have hcast_vec : (fun j => (((BQ⁻¹ *ᵥ rhs) j).num : ℚ)) = BQ⁻¹ *ᵥ rhs := funext hcast
      calc
        ((B *ᵥ fun j => ((BQ⁻¹ *ᵥ rhs) j).num) i : ℚ) =
            (BQ *ᵥ fun j => (((BQ⁻¹ *ᵥ rhs) j).num : ℚ)) i := by
          simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, BQ,
            Matrix.map_apply, eq_intCast]
        _ = ((ofList n v i : ℤ) : ℚ) := by rw [hcast_vec, hmul]
    have hiZ : ofList n v i = (B *ᵥ fun j => ((BQ⁻¹ *ᵥ rhs) j).num) i :=
      Int.cast_injective hiQ.symm
    exact congrArg (Int.cast : ℤ → ℝ) hiZ
  · rintro ⟨k, hk⟩ j
    have hvec : (fun r : Fin n => (v.map (Int.cast : ℤ → ℚ)).getD r.val 0) =
        BQ *ᵥ fun l : Fin n => (k l : ℚ) := by
      funext r
      rw [hrhs r]
      have hrZ : ofList n v r = (B *ᵥ k) r :=
        Int.cast_injective (α := ℝ) (congrArg (fun x : EuclideanSpace ℝ (Fin n) => x r) hk)
      simp only [hrZ, BQ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
        eq_intCast]
    rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul BQ (isUnit_iff_ne_zero.mpr hBQ_det),
      Matrix.one_mulVec, Rat.den_intCast]

private theorem intTableColSqNorm_ofMatrix_cast {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) :
    ((intTableColSqNorm (RowTable.ofMatrix U) j.val : ℕ) : ℝ) = ‖intCol U j‖ ^ 2 := by
  rw [intTableColSqNorm_cast_eq_norm_sq (RowTable.ofMatrix U) rfl j]
  congr 1
  congr 1
  ext i
  exact congrArg (Int.cast : ℤ → ℝ) (RowTable.entry_ofMatrix_of_lt U i.isLt j.isLt)

private theorem intCol_eq_toVecℤ_ofList_intTableCol {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) :
    intCol U j = toVecℤ (ofList n (intTableCol (RowTable.ofMatrix U) j.val)) := by
  ext i
  simp only [intCol, WithLp.ofLp_toLp, Mathlib.Tactic.Matrix.ofList_apply]
  rw [intTableCol_getD (RowTable.ofMatrix U) j.val (by simp),
    RowTable.entry_ofMatrix_of_lt U i.isLt j.isLt]

private theorem isValidBasisCandidate_of_ofMatrix {n : ℕ} {B U : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hU : U.det ≠ 0) (hmem : ∀ j : Fin n, intCol U j ∈ intLattice B) :
    isValidBasisCandidate (RowTable.ofMatrix B) (RowTable.ofMatrix U) = true := by
  have hwf := RowTable.wellFormed_ofMatrix U
  have hdet : Cslib.Circuits.Rational.detRows (RowTable.ofMatrix U).rows = U.det :=
    Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry U hwf.1 fun i j =>
      RowTable.entry_ofMatrix_of_lt U i.isLt j.isLt
  unfold isValidBasisCandidate
  simp only [RowTable.numRows_ofMatrix, Bool.and_eq_true, intTableIsSquareWF_eq_true_iff,
    RowTable.numCols_ofMatrix, hwf, and_self, true_and, Bool.not_eq_true',
    decide_eq_false_iff_not, hdet, hU, not_false_eq_true, List.all_eq_true, List.mem_range]
  exact fun j hj => (isMemIntLatticeTable_iff hB).mpr <| by
    simpa only [← intCol_eq_toVecℤ_ofList_intTableCol U ⟨j, hj⟩] using hmem ⟨j, hj⟩

private theorem of_isValidBasisCandidate {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {cand : IntTable}
    (hval : isValidBasisCandidate (RowTable.ofMatrix B) cand = true) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,
      cand = RowTable.ofMatrix U ∧ U.det ≠ 0 ∧ ∀ j : Fin n, intCol U j ∈ intLattice B := by
  unfold isValidBasisCandidate at hval
  simp only [RowTable.numRows_ofMatrix, Bool.and_eq_true, intTableIsSquareWF_eq_true_iff,
    Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, List.mem_range] at hval
  obtain ⟨⟨⟨hr, hc, hwf⟩, hdet⟩, hmem⟩ := hval
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j : Fin n => cand.entry i.val j.val
  have heq : cand = RowTable.ofMatrix U := intTable_eq_ofMatrix_of_wellFormed cand hr hc hwf
  have hUdet : U.det ≠ 0 := by
    have h := Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry U (hwf.1.trans hr) fun _ _ => rfl
    exact h ▸ hdet
  refine ⟨U, heq, hUdet, fun j => ?_⟩
  rw [intCol_eq_toVecℤ_ofList_intTableCol U j, ← heq]
  exact (isMemIntLatticeTable_iff hB).mp (hmem j.val j.isLt)

private theorem pickBestBasis_spec_step {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (cands : List IntTable) (best : IntTable)
    (hbest : ∃ U : Matrix (Fin n) (Fin n) ℤ,
      best = RowTable.ofMatrix U ∧ U.det ≠ 0 ∧ ∀ j : Fin n, intCol U j ∈ intLattice B) :
    let step := fun b c =>
      if isValidBasisCandidate (RowTable.ofMatrix B) c &&
          decide (intTableMaxColSqNorm c < intTableMaxColSqNorm b) then c else b
    let out := cands.foldl step best
    (∃ U : Matrix (Fin n) (Fin n) ℤ,
      out = RowTable.ofMatrix U ∧ U.det ≠ 0 ∧ ∀ j : Fin n, intCol U j ∈ intLattice B) ∧
    intTableMaxColSqNorm out ≤ intTableMaxColSqNorm best ∧
    (∀ c ∈ cands, isValidBasisCandidate (RowTable.ofMatrix B) c = true →
      intTableMaxColSqNorm out ≤ intTableMaxColSqNorm c) := by
  induction cands generalizing best with
  | nil => exact ⟨hbest, le_rfl, fun _ hc => (List.not_mem_nil hc).elim⟩
  | cons a as ih =>
    dsimp only [List.foldl_cons]
    set next := if isValidBasisCandidate (RowTable.ofMatrix B) a &&
        decide (intTableMaxColSqNorm a < intTableMaxColSqNorm best) then a else best
    have hnext_val : ∃ U : Matrix (Fin n) (Fin n) ℤ,
        next = RowTable.ofMatrix U ∧ U.det ≠ 0 ∧ ∀ j : Fin n, intCol U j ∈ intLattice B := by
      dsimp only [next]
      split_ifs with h
      · exact of_isValidBasisCandidate hB (Bool.and_eq_true _ _ |>.mp h).1
      · exact hbest
    have hnext_le : intTableMaxColSqNorm next ≤ intTableMaxColSqNorm best := by
      dsimp only [next]
      split_ifs with h
      · exact le_of_lt (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)
      · exact le_rfl
    obtain ⟨hout_val, hout_le, hout_mem⟩ := ih next hnext_val
    refine ⟨hout_val, hout_le.trans hnext_le, fun c hc hcval => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hcas
    · refine hout_le.trans ?_
      dsimp only [next]
      split_ifs with h
      · exact le_rfl
      · simp only [hcval, Bool.true_and, decide_eq_true_eq, not_lt] at h
        exact h
    · exact hout_mem c hcas hcval

private theorem pickBestBasis_preserves_givp {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ} {γ : ℝ}
    {cands : List IntTable} {U₀ : Matrix (Fin n) (Fin n) ℤ}
    (hmem₀ : RowTable.ofMatrix U₀ ∈ cands)
    (hsol₀ : GIVP.IsSolution φ γ (intLattice B) (intColCast B U₀ hB)) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,
      pickBestBasis (RowTable.ofMatrix B) cands = RowTable.ofMatrix U ∧
      GIVP.IsSolution φ γ (intLattice B) (intColCast B U hB) := by
  have hinit : ∃ U : Matrix (Fin n) (Fin n) ℤ,
      RowTable.ofMatrix B = RowTable.ofMatrix U ∧ U.det ≠ 0 ∧
      ∀ j : Fin n, intCol U j ∈ intLattice B :=
    ⟨B, rfl, hB, fun j => Submodule.subset_span ⟨j, rfl⟩⟩
  obtain ⟨⟨U, hUeq, hUdet, hUmem⟩, _, hle⟩ := pickBestBasis_spec_step hB cands _ hinit
  have hU₀_det : U₀.det ≠ 0 := by
    refine (linearIndependent_intCol_iff_det_ne_zero U₀).mp ?_
    have hfun : intCol U₀ = intColCast B U₀ hB ∘ Fin.cast (finrank_intLattice hB).symm := by
      funext j
      simp [intColCast]
    rw [hfun]
    exact hsol₀.linearIndependent.comp _ (Fin.cast_injective _)
  have hU₀_mem : ∀ j : Fin n, intCol U₀ j ∈ intLattice B := fun j => by
    simpa [intColCast] using hsol₀.mem (Fin.cast (finrank_intLattice hB).symm j)
  have hmax_le := hle _ hmem₀ (isValidBasisCandidate_of_ofMatrix hB hU₀_det hU₀_mem)
  refine ⟨U, hUeq, ((linearIndependent_intCol_iff_det_ne_zero U).mpr hUdet).comp _
    (Fin.cast_injective _), fun i => hUmem _, fun i => ?_⟩
  set j : Fin n := Fin.cast (finrank_intLattice hB) i
  have hbound_nonneg : 0 ≤ γ * φ (intLattice B) := (norm_nonneg _).trans (hsol₀.norm_le i)
  have hU₀_sq : ((intTableMaxColSqNorm (RowTable.ofMatrix U₀) : ℕ) : ℝ) ≤
      (γ * φ (intLattice B)) ^ 2 := by
    have hnat : ∀ k < (RowTable.ofMatrix U₀).numCols,
        ((intTableColSqNorm (RowTable.ofMatrix U₀) k : ℕ) : ℝ) ≤ (γ * φ (intLattice B)) ^ 2 := by
      intro k hk
      rw [intTableColSqNorm_ofMatrix_cast U₀ ⟨k, hk⟩]
      have hnle : ‖intCol U₀ ⟨k, hk⟩‖ ≤ γ * φ (intLattice B) := by
        simpa [intColCast] using hsol₀.norm_le (Fin.cast (finrank_intLattice hB).symm ⟨k, hk⟩)
      exact pow_le_pow_left₀ (norm_nonneg _) hnle 2
    have hle' := intTableMaxColSqNorm_le (RowTable.ofMatrix U₀)
      (B := Nat.floor ((γ * φ (intLattice B)) ^ 2)) fun k hk => Nat.le_floor (hnat k hk)
    exact (Nat.cast_le.mpr hle').trans (Nat.floor_le (sq_nonneg _))
  have hUj_sq : ‖intCol U j‖ ^ 2 ≤ (γ * φ (intLattice B)) ^ 2 := by
    rw [← intTableColSqNorm_ofMatrix_cast U j]
    have hpb : pickBestBasis (RowTable.ofMatrix B) cands = RowTable.ofMatrix U := hUeq
    rw [← hpb]
    have hjlt : j.val < (pickBestBasis (RowTable.ofMatrix B) cands).numCols := by
      rw [hpb, RowTable.numCols_ofMatrix]
      exact j.isLt
    exact (Nat.cast_le.mpr ((intTableColSqNorm_le_max _ hjlt).trans hmax_le)).trans hU₀_sq
  exact le_of_sq_le_sq hUj_sq hbound_nonneg

/-! ### 4. Strict-PPT Certificates for `sivpGridLen` and `sivpGridOfDGS` -/

public section

/-- Strict polynomial-time unary certificate for `sivpGridLen` from binary `scaleSq`, binary
`invEps`, and `basisB`. -/
theorem computableInPolyTime_sivpGridLen {α : Type} {encIn : α ↪ List Bool}
    {scaleSq invEps : α → ℕ} {basisB : α → IntTable}
    (hscale : ComputableInPolyTime scaleSq encIn encNat)
    (hinv : ComputableInPolyTime invEps encIn encNat)
    (hB : ComputableInPolyTime basisB encIn IntTable.enc) :
    ComputableInPolyTime (fun a => sivpGridLen (scaleSq a) (invEps a) (basisB a))
      encIn encUnary := by
  have _ := computableInPolyTime_intTableMaxColSqNorm
  have _ := binary_clog_two
  polytime [sivpGridLen]

end

section

open scoped RatTable LinearSystemInput LinearSolveResult

attribute [local irreducible] RatTable.enc LinearSystemInput.enc LinearSolveResult.enc

@[local fun_prop]
private theorem computableInPolyTime_isMemIntLatticeTable :
    ComputableInPolyTime (fun p : IntTable × List ℤ => isMemIntLatticeTable p.1 p.2)
      (encProd IntTable.enc (encList encIntBin)) encBool := by
  have _ := computableInPolyTime_intTableToRatTable
  have _ := rat_intCast
  have _ := rat_den
  have _ := ratSolve_computableInPolyTime
  polytime [isMemIntLatticeTable]

@[local fun_prop]
private theorem computableInPolyTime_isValidBasisCandidate :
    ComputableInPolyTime (fun p : IntTable × IntTable => isValidBasisCandidate p.1 p.2)
      (encProd IntTable.enc IntTable.enc) encBool := by
  have _ := computableInPolyTime_intTableIsSquareWF
  have _ := computableInPolyTime_intTableCol
  have _ := Cslib.Circuits.Rational.detRows_polytime
  polytime [isValidBasisCandidate]

private theorem computableInPolyTime_pickBestBasis :
    ComputableInPolyTime (fun p : IntTable × List IntTable => pickBestBasis p.1 p.2)
      (encProd IntTable.enc (encList IntTable.enc)) IntTable.enc := by
  have _ := computableInPolyTime_intTableMaxColSqNorm
  let step : IntTable → IntTable → IntTable → IntTable := fun basisB best cand =>
    if isValidBasisCandidate basisB cand &&
        decide (intTableMaxColSqNorm cand < intTableMaxColSqNorm best) then cand else best
  refine ComputableInPolyTime.foldlWith (encA := IntTable.enc) (encB := IntTable.enc)
    (encL := encList IntTable.enc) (encP := IntTable.enc)
    (par := Prod.fst) (list := Prod.snd) (init := Prod.fst) (step := step)
    (B := fun p => (encProd IntTable.enc (encList IntTable.enc) p).length)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (by polytime [step])
    (PolyBounded.of_forall_le 1 1 fun p => by
      simp only [pow_one, one_mul]
      omega)
    fun p i _ => ?_
  have hmem : ((p.2.take i).foldl (step p.1) p.1) = p.1 ∨
      ((p.2.take i).foldl (step p.1) p.1) ∈ p.2 :=
    List.foldlRecOn (motive := fun acc => acc = p.1 ∨ acc ∈ p.2) _ _ (Or.inl rfl)
      fun acc hacc c hc => by
        dsimp only [step]
        split_ifs
        · exact Or.inr (List.mem_of_mem_take hc)
        · exact hacc
  rcases hmem with heq | hmc
  · rw [heq]
    enc_len
  · have hle := length_le_encList_of_mem IntTable.enc hmc
    enc_len

end

private theorem computableInPolyTime_sivpGridPrep {loSq : GIVPInput → ℚ}
    (hlo : ComputableInPolyTime loSq GIVPInput.enc encRat) :
    ComputableInPolyTime
      (fun p : GIVPInput × ℕ =>
        (⟨p.1.secParam, p.1.basisB, loSq p.1 * ((2 ^ p.2 : ℕ) : ℚ)⟩ : DGSInput))
      (encProd GIVPInput.enc encUnary) DGSInput.enc := by
  have _ := rat_natCast
  have _ := binary_two_pow
  realize_ppt

private theorem computableInPolyTime_sivpGridPost :
    ComputableInPolyTime
      (fun p : GIVPInput × List IntTable => pickBestBasis p.1.basisB p.2)
      (encProd GIVPInput.enc (encList IntTable.enc)) IntTable.enc := by
  have _ := computableInPolyTime_pickBestBasis
  polytime

public section

/-- Finite-parameter step toward `#1213`: strict-PPT certificate for `sivpGridOfDGS` from any
strict-PPT `DGS` sampler `S`, binary rational starting width `loSq`, unary grid length `gridLen`,
and unary block count `m`. -/
theorem isPPTOn_sivpGridOfDGS {S : DGSInput → ProbComp (List ℤ)}
    (hS : IsPPTOn DGSInput.enc (encList encIntBin) S)
    {loSq : GIVPInput → ℚ} (hlo : ComputableInPolyTime loSq GIVPInput.enc encRat)
    {gridLen : GIVPInput → ℕ} (hgrid : ComputableInPolyTime gridLen GIVPInput.enc encUnary)
    {m : GIVPInput → ℕ} (hm : ComputableInPolyTime m GIVPInput.enc encUnary) :
    IsPPTOn GIVPInput.enc IntTable.enc
      (fun inp => sivpGridOfDGS S (loSq inp) (gridLen inp) (m inp) inp) := by
  have hm' : ComputableInPolyTime (fun d : DGSInput => m ⟨d.secParam, d.basisB⟩)
      DGSInput.enc encUnary := by
    realize_ppt
  have hstep : IsPPTOn (encProd GIVPInput.enc encUnary) IntTable.enc
      (fun p : GIVPInput × ℕ =>
        basisOfDGS S (m p.1) ⟨p.1.secParam, p.1.basisB, loSq p.1 * ((2 ^ p.2 : ℕ) : ℚ)⟩) :=
    (isPPTOn_basisOfDGS hS hm').preprocess (computableInPolyTime_sivpGridPrep hlo)
  have hmap := hstep.mapMWith
    (program := fun inp j =>
      basisOfDGS S (m inp) ⟨inp.secParam, inp.basisB, loSq inp * ((2 ^ j : ℕ) : ℚ)⟩)
    (unary_range' hgrid)
  exact (hmap.map_with (f := fun inp cands => pickBestBasis inp.basisB cands)
    computableInPolyTime_sivpGridPost).congr fun inp => by
      dsimp only [sivpGridOfDGS]
      rw [← map_eq_pure_bind]

/-- Finite-parameter step toward `#1213`: hybrid-QPT certificate for `sivpGridPMFOfDGS` from any
`IsHybridQPTOn` `DGS` sampler `S`, binary rational starting width `loSq`, unary grid length
`gridLen`, and unary block count `m`. -/
theorem isHybridQPTOn_sivpGridPMFOfDGS {S : DGSInput → PMF (List ℤ)}
    (hS : IsHybridQPTOn DGSInput.enc (encList encIntBin) S)
    {loSq : GIVPInput → ℚ} (hlo : ComputableInPolyTime loSq GIVPInput.enc encRat)
    {gridLen : GIVPInput → ℕ} (hgrid : ComputableInPolyTime gridLen GIVPInput.enc encUnary)
    {m : GIVPInput → ℕ} (hm : ComputableInPolyTime m GIVPInput.enc encUnary) :
    IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp => sivpGridPMFOfDGS S (loSq inp) (gridLen inp) (m inp) inp) := by
  exact ((IsHybridQPTOn.piFin_ofFn
    (law := fun inp j =>
      basisPMFOfDGS S (m inp) ⟨inp.secParam, inp.basisB, loSq inp * ((2 ^ j : ℕ) : ℚ)⟩)
    hgrid ((isHybridQPTOn_basisPMFOfDGS hS
      (m := fun d : DGSInput => m ⟨d.secParam, d.basisB⟩) (by polytime)).preprocess
        (computableInPolyTime_sivpGridPrep hlo))).map_with
    (f := fun inp cands => pickBestBasis inp.basisB cands)
    computableInPolyTime_sivpGridPost).congr fun inp => by
      simp only [sivpGridPMFOfDGS, PMF.map_comp]

end

/-! ### 5. Unknown-Threshold & Unknown-`λ_n` Success Bounds -/

private theorem exists_dyadic_sq_bracket {loSq : ℚ} (hlo : 0 < loSq) {gridLen : ℕ}
    (hgrid : 1 ≤ gridLen) {rStar : ℝ} (hr_pos : 0 < rStar) (hr_lo : (loSq : ℝ) ≤ rStar ^ 2)
    (hr_hi : rStar ^ 2 ≤ (loSq : ℝ) * (2 : ℝ) ^ (gridLen - 1)) :
    ∃ j : ℕ, j < gridLen ∧
      rStar ≤ Real.sqrt ((loSq * ((2 ^ j : ℕ) : ℚ) : ℚ) : ℝ) ∧
      Real.sqrt ((loSq * ((2 ^ j : ℕ) : ℚ) : ℚ) : ℝ) < Real.sqrt 2 * rStar := by
  classical
  have hex : ∃ j : ℕ, rStar ^ 2 ≤ (loSq : ℝ) * (2 : ℝ) ^ j := ⟨gridLen - 1, hr_hi⟩
  let j := Nat.find hex
  have hj_spec : rStar ^ 2 ≤ (loSq : ℝ) * (2 : ℝ) ^ j := Nat.find_spec hex
  have hj_lt : j < gridLen := lt_of_le_of_lt (Nat.find_min' hex hr_hi) (by omega)
  have hloR : (0 : ℝ) < (loSq : ℝ) := Rat.cast_pos.mpr hlo
  have hstrict : (loSq : ℝ) * (2 : ℝ) ^ j < 2 * rStar ^ 2 := by
    cases hj0 : j with
    | zero =>
      rw [hj0, pow_zero, mul_one] at hj_spec
      rw [pow_zero, mul_one]
      linarith
    | succ k =>
      have hk := not_le.mp (Nat.find_min hex (show k < j by omega))
      rw [pow_succ']
      linarith
  have hcast : ((loSq * ((2 ^ j : ℕ) : ℚ) : ℚ) : ℝ) = (loSq : ℝ) * (2 : ℝ) ^ j := by
    push_cast
    rfl
  refine ⟨j, hj_lt, ?_, ?_⟩
  · rw [hcast]
    exact (Real.le_sqrt hr_pos.le (by positivity)).mpr hj_spec
  · rw [hcast]
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact hstrict

public section

/-- Finite-parameter step toward `#1213`: unknown-threshold dyadic-grid `GIVP` success-probability
lower bound for `sivpGridPMFOfDGS` given any `PMF`-valued `DGS` sampler `S`. Only requires `S` to
be `δ`-approximate on the single bracket `[r*, √2 · r*)` and incurs no union-bound loss in
`gridLen`. -/
theorem sivpGridPMFOfDGS_isSolution_givp_prob_ge
    (S : DGSInput → PMF (List ℤ)) {n : ℕ} (gridLen m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {loSq : ℚ} (hlo : 0 < loSq) (hgrid : 1 ≤ gridLen)
    {rStar : ℝ} (hrStar_pos : 0 < rStar) (hrStar_lo : (loSq : ℝ) ≤ rStar ^ 2)
    (hrStar_hi : rStar ^ 2 ≤ (loSq : ℝ) * (2 : ℝ) ^ (gridLen - 1))
    {ε : ℝ} (hε : 0 < ε) (δ : ℝ≥0)
    (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ) (hφ : φ (intLattice B) ≠ 0)
    (hS : ∀ (w : ℚ) (hw_lo : rStar ≤ Real.sqrt (w : ℝ)),
      Real.sqrt (w : ℝ) < Real.sqrt 2 * rStar →
      CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
        ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (w : ℝ))
          (lt_of_lt_of_le hrStar_pos hw_lo) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε / rStar) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((sivpGridPMFOfDGS S loSq gridLen m ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          GIVP.IsSolution φ (Real.sqrt 2 * rStar * Real.sqrt n / φ (intLattice B))
            (intLattice B) (intColCast B U hB)}).toReal := by
  obtain ⟨j, hj, hj_lo, hj_hi⟩ :=
    exists_dyadic_sq_bracket hlo hgrid hrStar_pos hrStar_lo hrStar_hi
  set w : ℚ := loSq * ((2 ^ j : ℕ) : ℚ)
  have hw_pos : 0 < w := mul_pos hlo (by positivity)
  have hsingle := basisPMFOfDGS_isSolution_givp_prob_ge S m κ B hB hw_pos hε δ φ hφ
    (hS w hj_lo hj_hi)
  have hnum_nn : 0 ≤ (1 + ε) * ZLattice.smoothingParameter (intLattice B) ε :=
    mul_nonneg (by linarith) (ZLattice.smoothingParameter_nonneg _ _)
  have hpow := pow_le_pow_left₀ (div_nonneg hnum_nn (Real.sqrt_nonneg _))
    (div_le_div_of_nonneg_left hnum_nn hrStar_pos hj_lo) m
  set f : ℕ → PMF IntTable := fun k =>
    basisPMFOfDGS S m ⟨κ, RowTable.ofMatrix B, loSq * ((2 ^ k : ℕ) : ℚ)⟩
  set GoodW : Set IntTable := {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
    GIVP.IsSolution φ (Real.sqrt (w : ℝ) * Real.sqrt n / φ (intLattice B))
      (intLattice B) (intColCast B U hB)}
  set Good : Set IntTable := {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
    GIVP.IsSolution φ (Real.sqrt 2 * rStar * Real.sqrt n / φ (intLattice B))
      (intLattice B) (intColCast B U hB)}
  have hcoord : ((f j).toOuterMeasure GoodW).toReal =
      ((Cslib.Probability.PMF.piFin fun i : Fin gridLen => f i.val).toOuterMeasure
        ((fun cs => cs ⟨j, hj⟩) ⁻¹' GoodW)).toReal := by
    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.piFin_map_eval]
  have hsub : (fun cs : Fin gridLen → IntTable => cs ⟨j, hj⟩) ⁻¹' GoodW ⊆
      (pickBestBasis (RowTable.ofMatrix B) ∘ List.ofFn) ⁻¹' Good := by
    intro cs ⟨U₀, hU₀_eq, hU₀_sol⟩
    refine pickBestBasis_preserves_givp hB (U₀ := U₀) (List.mem_ofFn.mpr ⟨⟨j, hj⟩, hU₀_eq⟩)
      ⟨hU₀_sol.linearIndependent, hU₀_sol.mem, fun i => (hU₀_sol.norm_le i).trans ?_⟩
    rw [div_mul_cancel₀ _ hφ, div_mul_cancel₀ _ hφ]
    exact mul_le_mul_of_nonneg_right hj_hi.le (Real.sqrt_nonneg _)
  refine le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (hsingle.trans ?_)
  change ((f j).toOuterMeasure GoodW).toReal ≤ _
  rw [sivpGridPMFOfDGS, PMF.toOuterMeasure_map_apply, hcoord]
  exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub

/-- Finite-parameter step toward `#1213`: unknown-threshold dyadic-grid `GIVP` success-probability
lower bound for `sivpGridOfDGS`. Only requires `S` to be `δ`-approximate on the single bracket
`[r*, √2 · r*)` and incurs no union-bound loss in `gridLen`. -/
theorem sivpGridOfDGS_isSolution_givp_prob_ge
    (S : DGSInput → ProbComp (List ℤ)) {n : ℕ} (gridLen m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {loSq : ℚ} (hlo : 0 < loSq) (hgrid : 1 ≤ gridLen)
    {rStar : ℝ} (hrStar_pos : 0 < rStar) (hrStar_lo : (loSq : ℝ) ≤ rStar ^ 2)
    (hrStar_hi : rStar ^ 2 ≤ (loSq : ℝ) * (2 : ℝ) ^ (gridLen - 1))
    {ε : ℝ} (hε : 0 < ε) (δ : ℝ≥0)
    (φ : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ) (hφ : φ (intLattice B) ≠ 0)
    (hS : ∀ (w : ℚ) (hw_lo : rStar ≤ Real.sqrt (w : ℝ)),
      Real.sqrt (w : ℝ) < Real.sqrt 2 * rStar →
      CloseTo (ProbComp.eval (S ⟨κ, RowTable.ofMatrix B, w⟩))
        ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (w : ℝ))
          (lt_of_lt_of_le hrStar_pos hw_lo) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) * ZLattice.smoothingParameter (intLattice B) ε / rStar) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((ProbComp.eval (sivpGridOfDGS S loSq gridLen m ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          GIVP.IsSolution φ (Real.sqrt 2 * rStar * Real.sqrt n / φ (intLattice B))
            (intLattice B) (intColCast B U hB)}).toReal := by
  rw [eval_sivpGridOfDGS]
  exact sivpGridPMFOfDGS_isSolution_givp_prob_ge (fun d => ProbComp.eval (S d))
    gridLen m κ B hB hlo hgrid hrStar_pos hrStar_lo hrStar_hi hε δ φ hφ hS

end

private theorem successiveMinimum_sq_le_maxColSqNorm {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    ZLattice.successiveMinimum (intLattice B) n ^ 2 ≤
      (intTableMaxColSqNorm (RowTable.ofMatrix B) : ℝ) := by
  set M := intTableMaxColSqNorm (RowTable.ofMatrix B)
  have hBnorm : ∀ j : Fin n, ‖intCol B j‖ ≤ Real.sqrt (M : ℝ) := fun j => by
    refine (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).mpr ?_
    rw [← intTableColSqNorm_ofMatrix_cast B j]
    exact Nat.cast_le.mpr (intTableColSqNorm_le_max _ j.isLt)
  have hle := ZLattice.successiveMinimum_le_of_linearIndependent (L := intLattice B)
    ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB)
    (fun j => Submodule.subset_span ⟨j, rfl⟩) (Real.sqrt_nonneg _) hBnorm
  exact (pow_le_pow_left₀ (ZLattice.successiveMinimum_nonneg _ _) hle 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

private theorem rStar_smoothing_bounds {n scaleSq invEps : ℕ} (hn : 0 < n) (hscale : 2 ≤ scaleSq)
    {ε : ℝ} (hε : 0 < ε) (hinv : 1 ≤ (invEps : ℝ) * ε) (hε_le : ε ≤ 1 / 10)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    let c := Real.sqrt (scaleSq : ℝ) *
      Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi)
    let lam := ZLattice.successiveMinimum (intLattice B) n
    let rStar := max 1 (Real.sqrt (scaleSq : ℝ) * ZLattice.smoothingParameter (intLattice B) ε)
    rStar ≤ c * lam ∧
    rStar ^ 2 ≤ ((1 : ℚ) : ℝ) *
      (2 : ℝ) ^ (sivpGridLen scaleSq invEps (RowTable.ofMatrix B) - 1) := by
  intro c lam rStar
  have _ : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have _ : NeZero n := ⟨hn.ne'⟩
  have h10 : (10 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ 2 * (n : ℝ) * (1 + 1 / ε) := by nlinarith
  have hlog_ge : 4 * Real.log 2 ≤ Real.log (2 * (n : ℝ) * (1 + 1 / ε)) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h16
  have hsc : (2 : ℝ) ≤ (scaleSq : ℝ) := Nat.ofNat_le_cast.mpr hscale
  have hprod : (1 : ℝ) ≤ (scaleSq : ℝ) * (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) := by
    rw [mul_div_assoc', one_le_div Real.pi_pos]
    nlinarith [Real.log_two_gt_d9, Real.pi_lt_four]
  have hlog_nn0 : 0 ≤ Real.log (2 * (n : ℝ) * (1 + 1 / ε)) := by
    linarith [hlog_ge, Real.log_two_gt_d9]
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi :=
    div_nonneg hlog_nn0 Real.pi_pos.le
  have hc_ge : 1 ≤ c := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hlog_nn]
    exact hprod
  have hlam1 : 1 ≤ lam := one_le_successiveMinimum_intLattice hn B hB
  have hlem33 : ZLattice.smoothingParameter (intLattice B) ε ≤
      Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) * lam := by
    simpa only [lam, finrank_euclideanSpace_fin] using
      ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum (intLattice B) ε hε
  have hrStar_le : rStar ≤ c * lam := max_le (by nlinarith) <| by
    rw [show c * lam = Real.sqrt (scaleSq : ℝ) *
      (Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) * lam) by ring]
    exact mul_le_mul_of_nonneg_left hlem33 (Real.sqrt_nonneg _)
  have hinv' : 1 / ε ≤ (invEps : ℝ) := (div_le_iff₀ hε).mpr (by linarith)
  have hlog_le : Real.log (2 * (n : ℝ) * (1 + 1 / ε)) ≤ 2 * (n : ℝ) * (1 + (invEps : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * (n : ℝ) * (1 + 1 / ε) by positivity)
    have h2 : 2 * (n : ℝ) * (1 + 1 / ε) ≤ 2 * (n : ℝ) * (1 + (invEps : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hc_sq : c ^ 2 ≤ (scaleSq : ℝ) * (2 * (n : ℝ) * (1 + (invEps : ℝ))) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hlog_nn]
    exact mul_le_mul_of_nonneg_left
      ((div_le_self hlog_nn0 (by linarith [Real.pi_gt_three])).trans hlog_le) (Nat.cast_nonneg _)
  refine ⟨hrStar_le, ?_⟩
  set M := intTableMaxColSqNorm (RowTable.ofMatrix B)
  rw [Rat.cast_one, one_mul, sivpGridLen, Nat.add_sub_cancel, RowTable.numRows_ofMatrix]
  have hclog : (scaleSq * (2 * n * (1 + invEps)) * M : ℝ) ≤
      (2 : ℝ) ^ Nat.clog 2 (scaleSq * (2 * n * (1 + invEps)) * M) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _
  have hrStar_nn : 0 ≤ rStar := zero_le_one.trans (le_max_left _ _)
  calc
    rStar ^ 2 ≤ (c * lam) ^ 2 := pow_le_pow_left₀ hrStar_nn hrStar_le 2
    _ = c ^ 2 * lam ^ 2 := mul_pow c lam 2
    _ ≤ ((scaleSq : ℝ) * (2 * (n : ℝ) * (1 + (invEps : ℝ)))) * (M : ℝ) :=
        mul_le_mul hc_sq (successiveMinimum_sq_le_maxColSqNorm B hB) (sq_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ Nat.clog 2 (scaleSq * (2 * n * (1 + invEps)) * M) := hclog

public section

/-- Finite-parameter step toward `#1213`: unknown-`λ_n` `SIVP` reduction for any `PMF`-valued `DGS`
sampler, instantiating `ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum`
([MicciancioRegev2007], Lemma 3.3, pp. 11–12) and the polytime unary grid length `sivpGridLen`.
Works for arbitrary `n : ℕ` (including `n = 0`), binary `scaleSq ≥ 2`, and
`1 / invEps ≤ ε ≤ 1 / 10`. -/
theorem sivpGridPMFOfDGS_isSolution_sivp_prob_ge
    (S : DGSInput → PMF (List ℤ)) {n : ℕ} (scaleSq invEps m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hscale : 2 ≤ scaleSq) {ε : ℝ} (hinv : 1 ≤ (invEps : ℝ) * ε) (hε_le : ε ≤ 1 / 10)
    (δ : ℝ≥0)
    (hS : ∀ (w : ℚ) (hw1 : (1 : ℝ) ≤ Real.sqrt (w : ℝ)),
      Real.sqrt (scaleSq : ℝ) * ZLattice.smoothingParameter (intLattice B) ε ≤
        Real.sqrt (w : ℝ) →
      Real.sqrt (w : ℝ) < Real.sqrt 2 * Real.sqrt (scaleSq : ℝ) *
        Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) *
        ZLattice.successiveMinimum (intLattice B) n →
      CloseTo (S ⟨κ, RowTable.ofMatrix B, w⟩)
        ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (w : ℝ))
          (lt_of_lt_of_le zero_lt_one hw1) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) / Real.sqrt (scaleSq : ℝ)) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((sivpGridPMFOfDGS S 1 (sivpGridLen scaleSq invEps (RowTable.ofMatrix B)) m
          ⟨κ, RowTable.ofMatrix B⟩).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (Real.sqrt 2 * Real.sqrt n * Real.sqrt (scaleSq : ℝ) *
              Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi))
            (intLattice B) (intColCast B U hB)}).toReal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero, sivpGridPMFOfDGS,
      PMF.toOuterMeasure_map_apply]
    set γ₀ : ℝ := Real.sqrt 2 * Real.sqrt 0 * Real.sqrt (scaleSq : ℝ) *
      Real.sqrt (Real.log 0 / Real.pi)
    have huniv (k : ℕ) : (pickBestBasis (RowTable.ofMatrix B) ∘ List.ofFn (n := k)) ⁻¹'
        {T | ∃ U : Matrix (Fin 0) (Fin 0) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution γ₀ (intLattice B) (intColCast B U hB)} = Set.univ :=
      Set.eq_univ_of_forall fun cs => by
        obtain ⟨⟨U, hUeq, _, _⟩, _, _⟩ :=
          pickBestBasis_spec_step hB (List.ofFn cs) _ ⟨B, rfl, hB, fun j => j.elim0⟩
        exact ⟨U, hUeq, isSolution_givp_of_fin_zero B U hB _ γ₀⟩
    rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  · have hε : 0 < ε := by nlinarith [Nat.cast_nonneg (α := ℝ) invEps]
    have _ : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    have _ : NeZero n := ⟨hn.ne'⟩
    have hrank : Module.finrank ℤ (intLattice B) = n := finrank_intLattice hB
    set lam := ZLattice.successiveMinimum (intLattice B) n
    set η := ZLattice.smoothingParameter (intLattice B) ε
    set rStar := max 1 (Real.sqrt (scaleSq : ℝ) * η)
    have hlam_pos : 0 < lam := zero_lt_one.trans_le (one_le_successiveMinimum_intLattice hn B hB)
    have hlam_ne : ZLattice.successiveMinimum (intLattice B)
        (Module.finrank ℤ (intLattice B)) ≠ 0 := by simpa only [hrank, lam] using hlam_pos.ne'
    obtain ⟨hrStar_le, hrStar_hi⟩ := rStar_smoothing_bounds hn hscale hε hinv hε_le B hB
    have hbase := sivpGridPMFOfDGS_isSolution_givp_prob_ge S
      (sivpGridLen scaleSq invEps (RowTable.ofMatrix B)) m κ B hB one_pos (Nat.succ_pos _)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (by simpa only [Rat.cast_one] using one_le_pow₀ (le_max_left 1 _))
      hrStar_hi hε δ (fun L => ZLattice.successiveMinimum L (Module.finrank ℤ L))
      hlam_ne fun w hw_lo hw_hi =>
        hS w ((le_max_left _ _).trans hw_lo) ((le_max_right _ _).trans hw_lo)
          ((hw_hi.trans_le (mul_le_mul_of_nonneg_left hrStar_le (Real.sqrt_nonneg _))).trans_eq
            (by ring))
    have hsc_pos : 0 < Real.sqrt (scaleSq : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hη_pos : 0 < η := ZLattice.smoothingParameter_pos _ hε
    have hrat : (1 + ε) * η / rStar ≤ (1 + ε) / Real.sqrt (scaleSq : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hsc_pos hη_pos)
        (le_max_right _ _)).trans_eq (by field_simp [hη_pos.ne'])
    have hpow := pow_le_pow_left₀ (div_nonneg (by positivity)
      (zero_le_one.trans (le_max_left 1 _))) hrat m
    refine le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      (hbase.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_))
    rintro T ⟨U, hUeq, hUsol⟩
    refine ⟨U, hUeq, SIVP.IsSolution.mono hUsol ?_⟩
    rw [hrank, div_le_iff₀ hlam_pos]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrStar_le (Real.sqrt_nonneg 2))
      (Real.sqrt_nonneg (n : ℝ))).trans_eq (by ring)

/-- Finite-parameter step toward `#1213`: unknown-`λ_n` `SIVP` reduction instantiating
`ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum` ([MicciancioRegev2007],
Lemma 3.3, pp. 11–12) and the polytime unary grid length `sivpGridLen`. Works for arbitrary
`n : ℕ` (including `n = 0`), binary `scaleSq ≥ 2`, and `1 / invEps ≤ ε ≤ 1 / 10`. -/
theorem sivpGridOfDGS_isSolution_sivp_prob_ge
    (S : DGSInput → ProbComp (List ℤ)) {n : ℕ} (scaleSq invEps m κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (hscale : 2 ≤ scaleSq) {ε : ℝ} (hinv : 1 ≤ (invEps : ℝ) * ε) (hε_le : ε ≤ 1 / 10)
    (δ : ℝ≥0)
    (hS : ∀ (w : ℚ) (hw1 : (1 : ℝ) ≤ Real.sqrt (w : ℝ)),
      Real.sqrt (scaleSq : ℝ) * ZLattice.smoothingParameter (intLattice B) ε ≤
        Real.sqrt (w : ℝ) →
      Real.sqrt (w : ℝ) < Real.sqrt 2 * Real.sqrt (scaleSq : ℝ) *
        Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi) *
        ZLattice.successiveMinimum (intLattice B) n →
      CloseTo (ProbComp.eval (S ⟨κ, RowTable.ofMatrix B, w⟩))
        ((ZLattice.discreteGaussian (intLattice B) (Real.sqrt (w : ℝ))
          (lt_of_lt_of_le zero_lt_one hw1) 0).map intLatticeCoords) (δ : ℝ≥0∞)) :
    1 - ((n : ℝ) * ((1 + ε) / Real.sqrt (scaleSq : ℝ)) ^ m
        + ((m * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ n
        + ((m * n : ℕ) : ℝ) * (δ : ℝ)) ≤
      ((ProbComp.eval (sivpGridOfDGS S 1 (sivpGridLen scaleSq invEps (RowTable.ofMatrix B)) m
          ⟨κ, RowTable.ofMatrix B⟩)).toOuterMeasure
        {T | ∃ U : Matrix (Fin n) (Fin n) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (Real.sqrt 2 * Real.sqrt n * Real.sqrt (scaleSq : ℝ) *
              Real.sqrt (Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi))
            (intLattice B) (intColCast B U hB)}).toReal := by
  rw [eval_sivpGridOfDGS]
  exact sivpGridPMFOfDGS_isSolution_sivp_prob_ge (fun d => ProbComp.eval (S d))
    scaleSq invEps m κ B hB hscale hinv hε_le δ hS

end

/-! ### 6. Unconditional Concrete Witnesses (`n = 2`, `B = I₂`) -/

section

attribute [local irreducible] GridSampleInput.enc

private noncomputable def witnessSamplerZ2 (inp : DGSInput) : ProbComp (List ℤ) :=
  let t := Nat.clog 2 (100 + 1) + 2
  let prec := Nat.clog 2 (100 * (8 * t + 24) + 1) + 4
  let maxTrials := 16 * (2 * t + 6) * t
  Prod.snd <$>
    sampleGridGaussian
      ⟨inp.basisB.numRows, 1, inp.basisB, inp.widthSq,
        List.replicate inp.basisB.numRows 0, t, prec, maxTrials⟩

private theorem isPPTOn_witnessSamplerZ2 :
    IsPPTOn DGSInput.enc (encList encIntBin) witnessSamplerZ2 := by
  have hB := DGSInput.enc_basisB_polyTime (id' (encIn := DGSInput.enc))
  have hn := IntTable.enc_numRows_polyTime hB
  have hprep : ComputableInPolyTime (fun inp : DGSInput =>
      let t := Nat.clog 2 (100 + 1) + 2
      let prec := Nat.clog 2 (100 * (8 * t + 24) + 1) + 4
      let maxTrials := 16 * (2 * t + 6) * t
      (⟨inp.basisB.numRows, 1, inp.basisB, inp.widthSq,
        List.replicate inp.basisB.numRows 0, t, prec, maxTrials⟩ : GridSampleInput))
      DGSInput.enc GridSampleInput.enc :=
    GridSampleInput.enc_mk_polyTime hn (const 1) hB
      (DGSInput.enc_widthSq_polyTime (id' (encIn := DGSInput.enc)))
      (ComputableInPolyTime.replicate hn (const 0)) (const _) (const _) (const _)
  exact (isPPTOn_sampleGridGaussian.preprocess hprep).map (snd _ _)

private theorem gridLattice_two_one_eq_intLattice_one :
    gridLattice 2 1 = intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext x
  simp only [mem_gridLattice_iff, mem_intLattice_iff, Nat.cast_one, inv_one, one_smul,
    Matrix.one_mulVec]

private theorem map_snd_idealGridSample_one_two {s : ℝ} (hs : 0 < s)
    (hB : (1 : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0) :
    ((idealGridSample (1 : Matrix (Fin 2) (Fin 2) ℤ) hB 1 one_pos s hs 0).map
        gridPairToLists).map Prod.snd =
      (ZLattice.discreteGaussian (intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ)) s hs 0).map
        intLatticeCoords := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := 1
  rw [map_gridPairToLists_idealGridSample_eq B hB 1 one_pos s hs 0, PMF.map_comp]
  have hB1 : B = 1 := rfl
  let e : gridLattice 2 1 ≃ intLattice B :=
    Equiv.subtypeEquivRight fun x => by
      rw [hB1, gridLattice_two_one_eq_intLattice_one]
  have hsplit : ∀ r : gridLattice 2 1,
      (gridPairToLists (gridSplit B hB 1 one_pos r)).2 = intLatticeCoords (e r) := fun r => by
    have hrmem : r.val ∈ intLattice B := (e r).property
    have hmod : (gridSplit B hB 1 one_pos r).1.toVec = 0 := by
      rw [gridSplit_fst_toVec]
      simpa only [zero_add, modParallelepiped_zero] using
        modParallelepiped_add_mem hB (x := 0) (Submodule.neg_mem _ hrmem)
    have hy : ((gridSplit B hB 1 one_pos r).2 : EuclideanSpace ℝ (Fin 2)) = r.val := by
      rw [gridSplit_snd_val, hmod, add_zero]
    rw [gridPairToLists_snd, intLatticeCoords, hy]
    rfl
  ext l
  rw [show (Prod.snd ∘ gridPairToLists ∘ gridSplit B hB 1 one_pos) =
    intLatticeCoords ∘ e from funext hsplit]
  simp only [PMF.map_apply, Function.comp_apply]
  rw [← e.tsum_eq]
  refine tsum_congr fun r => ?_
  have hμ : ZLattice.discreteGaussian (gridLattice 2 1) s hs 0 r =
      ZLattice.discreteGaussian (intLattice B) s hs 0 (e r) := by
    simp only [ZLattice.discreteGaussian_apply, ZLattice.gaussianMass, sub_zero, e,
      Equiv.subtypeEquivRight_apply_coe]
    congr 2
    exact e.tsum_eq fun y : intLattice B =>
      ProbabilityTheory.gaussianWeight s (y : EuclideanSpace ℝ (Fin 2))
  simp only [B] at hμ ⊢
  by_cases hl : l = intLatticeCoords (e r)
  · simp only [hl, ↓reduceIte, hμ]
  · simp only [hl, ↓reduceIte]

private theorem witnessSamplerZ2_closeTo (κ : ℕ) {w : ℚ} (hw : 8 ≤ Real.sqrt (w : ℝ)) :
    CloseTo
      (ProbComp.eval (witnessSamplerZ2 ⟨κ, RowTable.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ), w⟩))
      ((ZLattice.discreteGaussian (intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ))
        (Real.sqrt (w : ℝ)) (by linarith) 0).map intLatticeCoords)
      (((3 / 200 : ℝ≥0) : ℝ≥0∞)) := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := 1
  have hB : B.det ≠ 0 := by simp [B]
  set s : ℝ := Real.sqrt (w : ℝ)
  have hs : 0 < s := by linarith
  have hw_pos : 0 < w := lt_of_not_ge fun h => by
    linarith [Real.sqrt_eq_zero_of_nonpos (Rat.cast_nonpos.mpr h)]
  let gsInp : GridSampleInput :=
    let t := Nat.clog 2 (100 + 1) + 2
    ⟨2, 1, RowTable.ofMatrix B, w, List.replicate 2 0,
      t, Nat.clog 2 (100 * (8 * t + 24) + 1) + 4, 16 * (2 * t + 6) * t⟩
  have ht1 : 1 ≤ gsInp.tail := by
    dsimp only [gsInp]
    omega
  have hs1 : 1 ≤ (gsInp.modulus : ℝ) * Real.sqrt (gsInp.sSq : ℝ) := by
    simpa only [gsInp, Nat.cast_one, one_mul] using (show (1 : ℝ) ≤ 8 by norm_num).trans hw
  have hη : ZLattice.smoothingParameter intLatticeReal ((1 / 2 : ℝ) ^ (9 : ℕ)) ≤
      (gsInp.modulus : ℝ) * Real.sqrt (gsInp.sSq : ℝ) := by
    dsimp only [gsInp]
    rw [Nat.cast_one, one_mul]
    exact (ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 9).trans
      ((Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans hw)
  have hgs := closeTo_eval_sampleGridGaussian_lists_of_smoothingParameter_le
    gsInp B rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) hB hw_pos one_pos
    hs1 ht1 (by positivity) (by norm_num : (1 / 2 : ℝ) ^ (9 : ℕ) ≤ 1 / 2)
    hη (sampleGridGaussian_hprec_ok (W := 100) (by decide))
  have ht0 :
      (WithLp.toLp 2 fun i : Fin 2 => ((List.replicate 2 (0 : ℚ)).getD i.val 0 : ℝ)) = 0 := by
    ext i
    fin_cases i <;> simp
  have h3 := sampleGridGaussian_threeTermErr_le (W := 100) (by decide)
    (ε := (1 / 2 : ℝ) ^ (9 : ℕ)) (by norm_num)
  have hmap := (hgs.mono (δ := ((3 / 200 : ℝ≥0) : ℝ≥0∞)) (by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [gsInp]
      cast_linarith)).map Prod.snd
  dsimp only [B, gsInp] at hmap
  rw [witnessSamplerZ2, RowTable.numRows_ofMatrix, ProbComp.eval_map]
  rw [ht0, map_snd_idealGridSample_one_two (s := Real.sqrt (w : ℝ)) hs hB] at hmap
  exact hmap

private theorem one_le_two_mul_smoothing_Z2 :
    (1 / 2 : ℝ) ≤
      ZLattice.smoothingParameter (intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ)) (1 / 10) ^ 2 := by
  set L := intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ)
  have _ : IsZLattice ℝ L := isZLattice_intLattice (by simp)
  set D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) L
  have _ : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule L
  have _ : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule L
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀_mem : e₀ ∈ D := fun v hv => by
    obtain ⟨k, rfl⟩ := (mem_intLattice_iff _ v).mp hv
    exact Submodule.mem_one.mpr ⟨k 0, by
      simp [e₀, innerₗ_apply_apply, PiLp.inner_apply, EuclideanSpace.basisFun_apply]⟩
  have hmin_le : ZLattice.minimum D ≤ 1 :=
    (ZLattice.minimum_le_norm he₀_mem
      ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0)).trans_eq
      ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0)
  have hmin_pos : 0 < ZLattice.minimum D := ZLattice.minimum_pos (ZLattice.ne_bot D)
  have hlog : 4 * Real.log 2 ≤ Real.log (2 / (1 / 10 : ℝ)) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity) (show (2 : ℝ) ^ (4 : ℕ) ≤ 2 / (1 / 10 : ℝ) by norm_num)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log (2 / (1 / 10 : ℝ)) / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    nlinarith [hlog, Real.log_two_gt_d9, Real.pi_lt_four]
  have hη := ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter (L := L)
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hle : Real.sqrt (Real.log (2 / (1 / 10 : ℝ)) / Real.pi) ≤
      ZLattice.smoothingParameter L (1 / 10) :=
    ((le_div_iff₀ hmin_pos).mpr
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hmin_le)).trans hη
  exact hhalf.trans <| (Real.sq_sqrt (by linarith)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)

/-- Unconditional strict-PPT witness for both `basisOfDGS` and `sivpGridOfDGS`. -/
private example :
    IsPPTOn DGSInput.enc IntTable.enc (fun inp => basisOfDGS witnessSamplerZ2 2 inp) ∧
    IsPPTOn GIVPInput.enc IntTable.enc
      (fun inp => sivpGridOfDGS witnessSamplerZ2 1 (sivpGridLen 256 10 inp.basisB) 2 inp) :=
  ⟨isPPTOn_basisOfDGS isPPTOn_witnessSamplerZ2 (const 2),
   isPPTOn_sivpGridOfDGS isPPTOn_witnessSamplerZ2 (const 1)
     (computableInPolyTime_sivpGridLen (const 256) (const 10)
       (GIVPInput.enc_basisB_polyTime (id' (encIn := GIVPInput.enc))))
     (const 2)⟩

/-- Unconditional hybrid-QPT witness composing a 1-qubit Hadamard `GateCode` measurement step (whose
outcome is discarded) with `witnessSamplerZ2` inside both `basisPMFOfDGS` and `sivpGridPMFOfDGS`. -/
private example :
    let had : PMF (List Bool) :=
      Cslib.Quantum.measureOut
        (Cslib.Quantum.Circuit.run (Cslib.Quantum.Circuit.ofCodes 1 [⟨true, 0, []⟩])
          (Cslib.Quantum.inputState 1 []))
        (Cslib.Quantum.Circuit.norm_run _ _) List.ofFn
    let sQ : DGSInput → PMF (List ℤ) := fun inp =>
      had.bind fun _ => ProbComp.eval (witnessSamplerZ2 inp)
    IsHybridQPTOn DGSInput.enc IntTable.enc (fun inp => basisPMFOfDGS sQ 2 inp) ∧
    IsHybridQPTOn GIVPInput.enc IntTable.enc
      (fun inp => sivpGridPMFOfDGS sQ 1 (sivpGridLen 256 10 inp.basisB) 2 inp) ∧
    ∀ inp, sivpGridPMFOfDGS sQ 1 (sivpGridLen 256 10 inp.basisB) 2 inp =
      ProbComp.eval (sivpGridOfDGS witnessSamplerZ2 1 (sivpGridLen 256 10 inp.basisB) 2 inp) := by
  intro had sQ
  have hhad : IsHybridQPTOn DGSInput.enc encBits (fun _ => had) :=
    IsHybridQPTOn.measureCircuit (width := fun _ => 1)
      (gates := fun _ => [⟨true, 0, []⟩]) (init := fun _ => [])
      (const 1) (const [Cslib.Quantum.GateCode.mk true 0 []]) (const [])
      (fun _ => Nat.zero_le 1)
      (fun _ g hg => List.mem_singleton.mp hg ▸ ⟨Nat.zero_lt_one, rfl⟩)
  have hsQ : IsHybridQPTOn DGSInput.enc (encList encIntBin) sQ :=
    hhad.bind_with (second := fun inp _ => ProbComp.eval (witnessSamplerZ2 inp))
      (isPPTOn_witnessSamplerZ2.isHybridQPTOn.preprocess (fst DGSInput.enc encBits))
  refine ⟨isHybridQPTOn_basisPMFOfDGS hsQ (const 2),
    isHybridQPTOn_sivpGridPMFOfDGS hsQ (const 1)
      (computableInPolyTime_sivpGridLen (const 256) (const 10)
        (GIVPInput.enc_basisB_polyTime (id' (encIn := GIVPInput.enc))))
      (const 2),
    fun inp => ?_⟩
  rw [eval_sivpGridOfDGS]
  simp only [sQ, PMF.bind_const]

/-- Unconditional non-vacuous witness (`P > 2 / 3`) for single-width `basisOfDGS` on `ℤ²`. -/
private example :
    (2 / 3 : ℝ) <
      ((ProbComp.eval (basisOfDGS witnessSamplerZ2 2
          ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ), 1024⟩)).toOuterMeasure
        {T | ∃ U : Matrix (Fin 2) (Fin 2) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (Real.sqrt ((1024 : ℚ) : ℝ) * Real.sqrt 2 /
              ZLattice.successiveMinimum (intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ)) 2)
            (intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (intColCast (1 : Matrix (Fin 2) (Fin 2) ℤ) U (by simp))}).toReal := by
  set B : Matrix (Fin 2) (Fin 2) ℤ := 1
  have hB : B.det ≠ 0 := by simp [B]
  have hsq32 : Real.sqrt ((1024 : ℚ) : ℝ) = 32 := by
    rw [show ((1024 : ℚ) : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase := basisOfDGS_isSolution_sivp_prob_ge witnessSamplerZ2 2 0 B hB
    (by norm_num : (0 : ℚ) < 1024) (by norm_num : (0 : ℝ) < 1 / 10) (3 / 200 : ℝ≥0)
    (witnessSamplerZ2_closeTo 0 (by linarith [hsq32]))
  have _ : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hlam : ZLattice.successiveMinimum (intLattice B) 2 ≤ 1 := by
    refine ZLattice.successiveMinimum_le_of_linearIndependent (L := intLattice B)
      ((linearIndependent_intCol_iff_det_ne_zero B).mpr hB)
      (fun j => Submodule.subset_span ⟨j, rfl⟩) zero_le_one fun j => ?_
    have hsq : ‖intCol B j‖ ^ 2 = 1 := by
      fin_cases j <;> simp [B, intCol, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (intCol B j)]
  have hη : ZLattice.smoothingParameter (intLattice B) (1 / 10) ≤ 2 := by
    have h := ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum (intLattice B)
      (1 / 10) (by norm_num)
    rw [finrank_euclideanSpace_fin] at h
    have hlog : Real.log (2 * ((2 : ℕ) : ℝ) * (1 + 1 / (1 / 10 : ℝ))) ≤ 6 * Real.log 2 := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by norm_num)
        (show 2 * ((2 : ℕ) : ℝ) * (1 + 1 / (1 / 10 : ℝ)) ≤ 2 ^ (6 : ℕ) by norm_num)
    have hdiv : Real.log (2 * ((2 : ℕ) : ℝ) * (1 + 1 / (1 / 10 : ℝ))) / Real.pi ≤ 2 ^ 2 :=
      (div_le_iff₀ Real.pi_pos).mpr (by nlinarith [Real.log_two_lt_d9, Real.pi_gt_three])
    have hsr := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith [Real.sqrt_nonneg (Real.log (2 * ((2 : ℕ) : ℝ) * (1 + 1 / (1 / 10 : ℝ))) / Real.pi)]
  have hpow : ((1 + (1 / 10 : ℝ)) * ZLattice.smoothingParameter (intLattice B) (1 / 10) / 32) ^ 2 ≤
      (11 / 160 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity [ZLattice.smoothingParameter_nonneg (intLattice B) (1 / 10)])
      (by linarith) 2
  rw [hsq32] at hbase ⊢
  push_cast at hbase
  nlinarith

/-- Unconditional non-vacuous witness (`P > 2 / 3`) for `sivpGridOfDGS` on `ℤ²` using the same
strict-PPT sampler `witnessSamplerZ2` certified above (only requiring `CloseTo` for `√w ≥ 8`). -/
private example :
    (2 / 3 : ℝ) <
      ((ProbComp.eval (sivpGridOfDGS witnessSamplerZ2 1
          (sivpGridLen 256 10 (RowTable.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ))) 2
          ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ)⟩)).toOuterMeasure
        {T | ∃ U : Matrix (Fin 2) (Fin 2) ℤ, T = RowTable.ofMatrix U ∧
          SIVP.IsSolution
            (Real.sqrt 2 * Real.sqrt ((2 : ℕ) : ℝ) * Real.sqrt ((256 : ℕ) : ℝ) *
              Real.sqrt (Real.log (2 * ((2 : ℕ) : ℝ) * (1 + 1 / (1 / 10 : ℝ))) / Real.pi))
            (intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (intColCast (1 : Matrix (Fin 2) (Fin 2) ℤ) U (by simp))}).toReal := by
  have hsq16 : Real.sqrt ((256 : ℕ) : ℝ) = 16 := by
    rw [show ((256 : ℕ) : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbase := sivpGridOfDGS_isSolution_sivp_prob_ge witnessSamplerZ2 256 10 2 0
    (1 : Matrix (Fin 2) (Fin 2) ℤ) (by simp) (by decide)
    (ε := 1 / 10) (by norm_num) le_rfl (3 / 200 : ℝ≥0) fun w _ hw_lo _ => by
      have hw8 : 8 ≤ Real.sqrt (w : ℝ) := by
        have hsq : (8 : ℝ) ^ 2 ≤ (Real.sqrt ((256 : ℕ) : ℝ) *
            ZLattice.smoothingParameter
              (intLattice (1 : Matrix (Fin 2) (Fin 2) ℤ)) (1 / 10)) ^ 2 := by
          rw [mul_pow, hsq16]
          nlinarith [one_le_two_mul_smoothing_Z2]
        exact (le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _)
          (ZLattice.smoothingParameter_nonneg _ _))).trans hw_lo
      exact witnessSamplerZ2_closeTo 0 hw8
  rw [hsq16] at hbase ⊢
  push_cast at hbase
  norm_num at hbase ⊢
  linarith

end

end Cslib.Crypto
