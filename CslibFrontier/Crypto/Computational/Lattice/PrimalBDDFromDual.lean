/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.LLLPolyTime
public import CslibFrontier.Crypto.Computational.Lattice.ScaledDualLattice

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
import CslibFrontier.Foundations.Probability.Gaussian.Transference
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Shared LLL-Reduced Scaled-Dual Bridge for Primal-Lattice `BDD`

Shared orientation, polynomial-time preprocessing/pull-back, and LLL-transference helpers mapping
a primal-lattice `BDD` instance `(κ, B, t, d'²)` on `L = intLattice B` to a dual-lattice `BDD`
instance on `(intLattice D')* = (det B)⁻¹ • L`, where `D' = lllColsMatrix (scaledDualBasis B)` is
the `3/4`-LLL column reduction of `B.adjugateᵀ`. Used by both the classical exponential-modulus
reduction (`CslibFrontier.Crypto.Computational.Lattice.ClassicalGapSVPFromLWE`) and the hybrid-QPT
Regev reduction (`CslibFrontier.Crypto.Computational.Lattice.RegevReduction`), as an intermediate
step toward `#1213` (not registered in `CslibFrontierResults/`).

## Main definitions

* `Cslib.Crypto.primalToScaledDualBDDInput`: maps `(κ, B, t, d'²)` to
  `(κ, LLL(B.adjugateᵀ), t / det B, d'² / (det B)²)`.
* `Cslib.Crypto.primalDualPullback`: maps dual-basis coordinates `c` of `D' = LLL(B.adjugateᵀ)`
  back to ambient integer coordinates `(det B / det D') · (D'.adjugateᵀ *ᵥ c)`.
* `Cslib.Crypto.primalBDDWidthSq`: radius-matched rational squared Gaussian width
  `(det B)² · alphaSq · q² / (2 · d'²)`.

## Main results

* `Cslib.Crypto.one_le_of_minimum_intLattice_pos`: positive first minimum forces `1 ≤ n`.
* `Cslib.Crypto.norm_intCol_lllColsMatrix_le_div_minimum_dual`: every column of `lllColsMatrix M`
  has norm at most `(√2)^{n - 1} · n / λ₁((intLattice M)*)`.
* `Cslib.Crypto.dualLiftRounds_lllColsMatrix_le`, `Cslib.Crypto.dualLiftRounds_lllScaledDual_le`:
  basis-independent bound `dualLiftRounds ≤ 2 * n - 1` inside the unique-decoding radius.
* `Cslib.Crypto.lweFailProb_nonneg_of_succProb_ge`: nonnegativity of `δ_lwe` from an interval-noise
  all-secret search-LWE success lower bound.
* `Cslib.Crypto.computableInPolyTime_primalToScaledDualBDDInput`,
  `Cslib.Crypto.computableInPolyTime_primalDualPullback`,
  `Cslib.Crypto.computableInPolyTime_primalBDDWidthSq`: polynomial-time certificates.
* `Cslib.Crypto.primalDualPullback_of_numRows_eq_zero`: empty-basis boundary equation.
* `Cslib.Crypto.sqrt_primalBDDWidthSq_ofMatrix`, `Cslib.Crypto.primalBDD_dual_dist_bounds`,
  `Cslib.Crypto.smoothing_lllScaledDual_le_sqrt_primalBDDWidthSq`: width, decoding-radius, and
  smoothing-parameter bounds for `primalBDDWidthSq`.
* `Cslib.Crypto.primalBDD_isSolution_prob_ge_of_dual`: `PMF`-general transport of a dual-lattice
  coordinate-recovery bound on `D'` to `BDD.IsSolution` on `intLattice B`.
* `Cslib.Crypto.gapSVP_no_primalBDD_bounds`: unpacks a `GapSVP.IsNo` instance into the primal `BDD`
  radius and smoothing inequalities at `d'² = 64 * n * dSq`.

## References

Cited only as general background (internal section and theorem locators are omitted):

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
open Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.ZLattice (minimum_mul_successiveMinimum_dual_le)
open Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal _root_.Matrix RealInnerProductSpace
open scoped BDDInput IntTable

/-! ### 1. LLL Column-Norm and `dualLiftRounds` Bounds -/

/-- A full-rank integer lattice with strictly positive first minimum has dimension at least `1`. -/
theorem one_le_of_minimum_intLattice_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hmin : 0 < minimum (intLattice B)) : 1 ≤ n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  rw [show intLattice B = ⊥ from Submodule.eq_bot_of_subsingleton, minimum_bot] at hmin
  exact lt_irrefl 0 hmin

/-- Every column of `lllColsMatrix M` has norm at most `(√2)^{n - 1} · n / λ₁((intLattice M)*)` for
any nonsingular `M ∈ ℤ^{n × n}`, combining `3/4`-LLL with dual transference. -/
theorem norm_intCol_lllColsMatrix_le_div_minimum_dual {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) (j : Fin n) :
    ‖intCol (lllColsMatrix M) j‖ ≤
      Real.sqrt 2 ^ (n - 1) * (n : ℝ) /
        minimum (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice M)) := by
  let L := intLattice M
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L
  have : IsZLattice ℝ L := isZLattice_intLattice hM
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa only [finrank_euclideanSpace_fin] using j.pos)
  have hmin_pos : 0 < minimum D := minimum_pos (ne_bot D)
  have htr := minimum_mul_successiveMinimum_dual_le D
  rw [ZLattice.dualSubmodule_dualSubmodule L, finrank_euclideanSpace_fin] at htr
  have hlam : successiveMinimum L n ≤ (n : ℝ) / minimum D :=
    (le_div_iff₀ hmin_pos).mpr (by linarith only [htr])
  exact ((norm_gramSchmidt_le_norm_intCol_lllColsMatrix_le hM j).2.trans
    (mul_le_mul_of_nonneg_left hlam (by positivity))).trans_eq (by ring)

private theorem frobSq_lllColsMatrix_le {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) :
    (intTableFrobSq (RowTable.ofMatrix (lllColsMatrix M)) : ℝ) ≤
      (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) /
        minimum (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice M)) ^ 2 := by
  rw [intTableFrobSq_ofMatrix_eq_sum_norm_sq]
  have h2 : (Real.sqrt 2 ^ (n - 1)) ^ 2 = (2 : ℝ) ^ (n - 1) := by
    rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  refine (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_intCol_lllColsMatrix_le_div_minimum_dual hM j) 2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow, h2]
  ring

/-- Basis-independent bound on `dualLiftRounds` after `3/4`-LLL preprocessing: whenever `M.det ≠ 0`
and `2 * √dSq < λ₁((intLattice M)*)`, `dualLiftRounds (RowTable.ofMatrix (lllColsMatrix M)) dSq` is
at most `2 * n - 1`, independently of `‖M‖`, `|det M|`, and `dSq` (including `dSq ≤ 0`). -/
theorem dualLiftRounds_lllColsMatrix_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0)
    {dSq : ℚ}
    (hmin : 2 * Real.sqrt (dSq : ℝ) <
      minimum (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice M))) :
    dualLiftRounds (RowTable.ofMatrix (lllColsMatrix M)) dSq ≤ 2 * n - 1 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice M)
  have hmin_pos : 0 < minimum D := lt_of_le_of_lt (by positivity) hmin
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [show D = ⊥ from Submodule.eq_bot_of_subsingleton, minimum_bot] at hmin_pos
      exact (lt_irrefl 0 hmin_pos).elim
    · exact hpos
  let M' := lllColsMatrix M
  by_cases hd : dSq ≤ 0
  · have hnum : dSq.num.toNat = 0 := Int.toNat_of_nonpos (Rat.num_nonpos.mpr hd)
    change Nat.log 2 (4 * intTableFrobSq (RowTable.ofMatrix M') * dSq.num.toNat / dSq.den + 1) / 2
      + 1 ≤ 2 * n - 1
    simp only [hnum, mul_zero, Nat.zero_div, zero_add, Nat.log_one_right]
    omega
  push Not at hd
  have h4d_lt : 4 * (dSq : ℝ) < minimum D ^ 2 := by
    nlinarith [Real.sq_sqrt (Rat.cast_nonneg.mpr hd.le), Real.sqrt_nonneg (dSq : ℝ)]
  have hprod_lt : 4 * (intTableFrobSq (RowTable.ofMatrix M') : ℝ) * (dSq : ℝ) <
      (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) := by
    have hle := mul_le_mul_of_nonneg_right (frobSq_lllColsMatrix_le hM)
      (show (0 : ℝ) ≤ 4 * (dSq : ℝ) by positivity)
    have hrat := mul_lt_mul_of_pos_left ((div_lt_one (sq_pos_of_pos hmin_pos)).mpr h4d_lt)
      (by positivity : (0 : ℝ) < (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1))
    have hrew : (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) / minimum D ^ 2 * (4 * (dSq : ℝ)) =
        (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) * (4 * (dSq : ℝ) / minimum D ^ 2) := by ring
    linarith [hle, hrat, hrew]
  have hq_le : ((4 * intTableFrobSq (RowTable.ofMatrix M') * dSq.num.toNat / dSq.den : ℕ) : ℝ) ≤
      4 * (intTableFrobSq (RowTable.ofMatrix M') : ℝ) * (dSq : ℝ) := by
    have hnum0 : (dSq.num.toNat : ℝ) = (dSq.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd.le)
    rw [Rat.cast_def, ← hnum0, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr dSq.den_pos)]
    exact_mod_cast Nat.div_mul_le_self _ dSq.den
  have hn_le : n ≤ 2 ^ (n - 1) := by
    have := Nat.lt_two_pow_self (n := n - 1)
    omega
  have hN_le : 4 * intTableFrobSq (RowTable.ofMatrix M') * dSq.num.toNat / dSq.den + 1 ≤
      2 ^ (4 * (n - 1)) :=
    calc 4 * intTableFrobSq (RowTable.ofMatrix M') * dSq.num.toNat / dSq.den + 1
        ≤ n ^ 3 * 2 ^ (n - 1) := by exact_mod_cast hq_le.trans_lt hprod_lt
      _ ≤ (2 ^ (n - 1)) ^ 3 * 2 ^ (n - 1) := by gcongr
      _ = 2 ^ (4 * (n - 1)) := by
          rw [← pow_mul, ← pow_add, show (n - 1) * 3 + (n - 1) = 4 * (n - 1) by ring]
  have hlog := (Nat.log_mono_right hN_le).trans_eq (Nat.log_pow Nat.one_lt_two (4 * (n - 1)))
  change Nat.log 2 (4 * intTableFrobSq (RowTable.ofMatrix M') * dSq.num.toNat / dSq.den + 1) / 2
    + 1 ≤ 2 * n - 1
  omega

/-- Scaled-dual specialization of `dualLiftRounds_lllColsMatrix_le`: whenever `B.det ≠ 0` and
`2 * √distSq < λ₁(intLattice B)`, the LLL-reduced scaled dual basis needs at most `2 * n - 1`
lifting rounds at squared radius `distSq / (B.det)²`. -/
theorem dualLiftRounds_lllScaledDual_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {distSq : ℚ} (hmin : 2 * Real.sqrt (distSq : ℝ) < minimum (intLattice B)) :
    dualLiftRounds (RowTable.ofMatrix (lllColsMatrix (scaledDualBasis B)))
        (distSq / (B.det : ℚ) ^ 2) ≤ 2 * n - 1 := by
  refine dualLiftRounds_lllColsMatrix_le (det_scaledDualBasis_ne_zero hB) ?_
  have hd_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  rw [minimum_dual_intLattice_scaledDualBasis hB, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, ← mul_div_assoc, inv_mul_eq_div]
  exact div_lt_div_of_pos_right hmin hd_pos

/-- Any failure-probability bound `δ_lwe` in an interval-noise all-secret rounded search-LWE
success hypothesis is automatically nonnegative (evaluated at `s = 0`, `β = √alphaSq`). -/
theorem lweFailProb_nonneg_of_succProb_ge {n q m : ℕ} [NeZero q] (alphaSq : ℚ)
    {δ_lwe : ℝ} (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    0 ≤ δ_lwe := by
  have hmem : Real.sqrt (alphaSq : ℝ) ∈
      Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) :=
    ⟨div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by norm_num)), le_rfl⟩
  have h1 := hW 0 (Real.sqrt (alphaSq : ℝ)) hmem
  have hle1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one
    ((PMF.pi fun _ : Fin m =>
      discreteLWESample q (0 : Fin n → ZMod q)
        (roundedGaussian q (Real.sqrt (alphaSq : ℝ)))).bind fun X =>
      ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i))))
    {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (0 : Fin n → ZMod q) j}
  linarith

/-! ### 2. Primal-to-Scaled-Dual `BDD` Preprocessing, Width, and Pull-Back -/

/-- Transform a primal `BDDInput` `(κ, B, t, d'²)` into the dual-lattice `BDDInput`
`(κ, LLL(B.adjugateᵀ), t / det B, d'² / (det B)²)`. -/
@[expose] def primalToScaledDualBDDInput (inp : BDDInput) : BDDInput :=
  let d := detIntTable inp.basisB
  ⟨inp.secParam, lllIntTableCols (scaledDualIntTable inp.basisB),
    inp.target.map fun x => x / (d : ℚ), inp.distSq / (d : ℚ) ^ 2⟩

/-- Pull dual-basis coordinates `c` of `D' = LLL(B.adjugateᵀ)` back to ambient integer coordinates
`(det B / det D') · (D'.adjugateᵀ *ᵥ c)` (taking the numerator of the exact rational quotient,
which is an integer whenever `dualLatticeVec D' c ∈ (det B)⁻¹ • intLattice B`). -/
def primalDualPullback (basisB : IntTable) (c : List ℤ) : List ℤ :=
  let d := detIntTable basisB
  let dualReduced := lllIntTableCols (scaledDualIntTable basisB)
  let dDual := detIntTable dualReduced
  let w := intTableMulVec (scaledDualIntTable dualReduced) c
  (List.range basisB.numRows).map fun r => (Rat.divInt (d * w.getD r 0) dDual).num

/-- Radius-matched exact rational squared Gaussian width `(det B)² · alphaSq · q² / (2 · distSq)`
for solving primal `BDD` at squared radius `distSq` via the scaled dual lattice. -/
@[expose] def primalBDDWidthSq (basisB : IntTable) (q : ℕ) (alphaSq distSq : ℚ) : ℚ :=
  (detIntTable basisB : ℚ) ^ 2 * alphaSq * (q : ℚ) ^ 2 / (2 * distSq)

/-- On a zero-row basis table, `primalDualPullback` returns the empty coordinate list `[]`. -/
@[simp] theorem primalDualPullback_of_numRows_eq_zero {basisB : IntTable}
    (h0 : basisB.numRows = 0) (c : List ℤ) : primalDualPullback basisB c = [] := by
  simp [primalDualPullback, h0]

/-- `primalToScaledDualBDDInput` is computable in deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_primalToScaledDualBDDInput {α : Type} {encCtx : α ↪ List Bool}
    {inp : α → BDDInput} (hinp : ComputableInPolyTime inp encCtx BDDInput.enc) :
    ComputableInPolyTime (fun a => primalToScaledDualBDDInput (inp a)) encCtx BDDInput.enc := by
  have _ := computableInPolyTime_lllIntTableCols
  realize_ppt [primalToScaledDualBDDInput]

/-- `primalDualPullback` is computable in deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_primalDualPullback {α : Type} {encCtx : α ↪ List Bool}
    {basisB : α → IntTable} {c : α → List ℤ}
    (hbasisB : ComputableInPolyTime basisB encCtx IntTable.enc)
    (hc : ComputableInPolyTime c encCtx (encList encIntBin)) :
    ComputableInPolyTime (fun a => primalDualPullback (basisB a) (c a))
      encCtx (encList encIntBin) := by
  have _ := computableInPolyTime_lllIntTableCols
  have _ := computableInPolyTime_intTableMulVec
  realize_ppt [primalDualPullback]

/-- `primalBDDWidthSq` is computable in deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_primalBDDWidthSq {α : Type} {encCtx : α ↪ List Bool}
    {basisB : α → IntTable} {q : α → ℕ} {alphaSq distSq : α → ℚ}
    (hbasisB : ComputableInPolyTime basisB encCtx IntTable.enc)
    (hq : ComputableInPolyTime q encCtx encNat)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hdistSq : ComputableInPolyTime distSq encCtx encRat) :
    ComputableInPolyTime (fun a => primalBDDWidthSq (basisB a) (q a) (alphaSq a) (distSq a))
      encCtx encRat := by
  realize_ppt [primalBDDWidthSq]

/-- Closed form for `√(primalBDDWidthSq (RowTable.ofMatrix B) q alphaSq distSq)` when
`0 ≤ alphaSq`. -/
theorem sqrt_primalBDDWidthSq_ofMatrix {n q : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    {alphaSq distSq : ℚ} (halphaSq : 0 ≤ alphaSq) :
    Real.sqrt ((primalBDDWidthSq (RowTable.ofMatrix B) q alphaSq distSq : ℚ) : ℝ) =
      |(B.det : ℝ)| * Real.sqrt (alphaSq : ℝ) * (q : ℝ) /
        (Real.sqrt 2 * Real.sqrt (distSq : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ (alphaSq : ℝ) := Rat.cast_nonneg.mpr halphaSq
  simp only [primalBDDWidthSq, detIntTable_ofMatrix, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_mul two_pos.le, Real.sqrt_sq_eq_abs, Real.sqrt_sq (Nat.cast_nonneg q)]

/-- Positivity of `primalBDDWidthSq` and conversion of a scaled dual-lattice distance bound
`x ≤ √distSq / |det B|` into the exact radius and squared-radius premises of `BDDFromLWE` /
`PoolBDDFromLWE`. -/
theorem primalBDD_dual_dist_bounds {n q : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (hq : 0 < q) {alphaSq distSq : ℚ} (halphaSq : 0 < alphaSq) (hdistSq : 0 < distSq)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.sqrt (distSq : ℝ) / |(B.det : ℝ)|) :
    let rSq := primalBDDWidthSq (RowTable.ofMatrix B) q alphaSq distSq
    0 < rSq ∧
      x ≤ Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)) ∧
      x ^ 2 ≤ ((distSq / (B.det : ℚ) ^ 2 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [primalBDDWidthSq, detIntTable_ofMatrix]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hB)) halphaSq)
      (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hq.ne'))) (by positivity)
  · refine hx.trans_eq ?_
    rw [sqrt_primalBDDWidthSq_ofMatrix B halphaSq.le]
    field_simp [abs_ne_zero.mpr (Int.cast_ne_zero.mpr hB),
      (Nat.cast_ne_zero.mpr hq.ne' : (q : ℝ) ≠ 0),
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)).ne',
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hdistSq)).ne', (Real.sqrt_pos.mpr two_pos).ne']
  · have h1 := pow_le_pow_left₀ hx0 hx 2
    rw [div_pow, Real.sq_sqrt (Rat.cast_nonneg.mpr hdistSq.le), sq_abs] at h1
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using h1

/-- Smoothing condition on the LLL-reduced scaled dual lattice at `ε = (1 / 2) ^ smoothBits`
(`n ≤ smoothBits`): `2 * √distSq * √smoothBits ≤ √alphaSq * λ₁(intLattice B)` implies
`√2 * q * η_ε(intLattice (lllColsMatrix (scaledDualBasis B))) ≤ √(primalBDDWidthSq ...)`. -/
theorem smoothing_lllScaledDual_le_sqrt_primalBDDWidthSq {n smoothBits q : ℕ}
    (hsm : n ≤ smoothBits) {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {alphaSq distSq : ℚ} (hdistSq : 0 < distSq)
    (hsmooth : 2 * Real.sqrt (distSq : ℝ) * Real.sqrt smoothBits ≤
      Real.sqrt (alphaSq : ℝ) * minimum (intLattice B)) :
    Real.sqrt 2 * (q : ℝ) *
        smoothingParameter (intLattice (lllColsMatrix (scaledDualBasis B)))
          ((1 / 2 : ℝ) ^ smoothBits) ≤
      Real.sqrt ((primalBDDWidthSq (RowTable.ofMatrix B) q alphaSq distSq : ℚ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ZLattice.smoothingParameter_eq_zero_of_subsingleton _ (by positivity), mul_zero]
    exact Real.sqrt_nonneg _
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin])
  have hmin_pos : 0 < minimum (intLattice B) := minimum_pos (ne_bot _)
  have hsm_pos : (0 : ℝ) < Real.sqrt smoothBits :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn.trans_le hsm))
  have hα_pos : (0 : ℝ) < Real.sqrt (alphaSq : ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hsmooth) hmin_pos.le
  have halphaSq : 0 ≤ alphaSq := (Rat.cast_pos.mp (Real.sqrt_pos.mp hα_pos)).le
  have hd_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  have hden_pos : 0 < Real.sqrt 2 * Real.sqrt (distSq : ℝ) := by positivity
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
  have hspan := (lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).2.2.1
  have hη := Cslib.ForMathlib.ZLattice.smoothingParameter_halfPow_le_sqrt_div_minimum_dual D
    (by simpa only [finrank_euclideanSpace_fin] using hsm)
  rw [ZLattice.dualSubmodule_dualSubmodule (intLattice B)] at hη
  rw [hspan, smoothingParameter_intLattice_scaledDualBasis hB (by positivity),
    sqrt_primalBDDWidthSq_ofMatrix B halphaSq, le_div_iff₀ hden_pos]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hd_pos.le)
    (by positivity : 0 ≤ Real.sqrt 2 * (q : ℝ))
  refine (mul_le_mul_of_nonneg_right h1 hden_pos.le).trans ?_
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hmin_pos]
  have hscale := mul_le_mul_of_nonneg_right hsmooth (by positivity : 0 ≤ |(B.det : ℝ)| * (q : ℝ))
  rw [← hsq2] at hscale
  linarith only [hscale]

/-! ### 3. `PMF`-General Primal `BDD` Transport and `GapSVP` NO-Instance Unpacking -/

private theorem primalDualPullback_ofMatrix_eq_toVecℤ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (c₀ v₀ : Fin n → ℤ)
    (hdual : dualLatticeVec (lllColsMatrix (scaledDualBasis B)) c₀ =
      (B.det : ℝ)⁻¹ • toVecℤ v₀) :
    (WithLp.toLp 2 fun i : Fin n =>
      ((primalDualPullback (RowTable.ofMatrix B) (List.ofFn c₀)).getD i.val 0 : ℝ)) =
      toVecℤ v₀ := by
  let D' := lllColsMatrix (scaledDualBasis B)
  obtain ⟨hD'_tbl, hD'_abs, -, -, -⟩ := lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)
  have hD' : D'.det ≠ 0 :=
    abs_ne_zero.mp (hD'_abs ▸ abs_ne_zero.mpr (det_scaledDualBasis_ne_zero hB))
  have hvec : (B.det : ℝ) • toVecℤ (scaledDualBasis D' *ᵥ c₀) = (D'.det : ℝ) • toVecℤ v₀ := by
    rw [toVecℤ_scaledDualBasis_mulVec hD' c₀]
    change (B.det : ℝ) • ((D'.det : ℝ) • dualLatticeVec D' c₀) = _
    rw [hdual, smul_comm (B.det : ℝ) (D'.det : ℝ), smul_inv_smul₀ (Int.cast_ne_zero.mpr hB)]
  set w := intTableMulVec (RowTable.ofMatrix (scaledDualBasis D')) (List.ofFn c₀)
  ext i
  have hwi : w.getD i.val 0 = (scaledDualBasis D' *ᵥ c₀) i := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte,
      Option.getD_some] using intTableMulVec_getD (RowTable.ofMatrix (scaledDualBasis D'))
      (scaledDualBasis D') rfl rfl (fun r c => RowTable.entry_ofMatrix_of_lt _ r.isLt c.isLt)
      (List.ofFn c₀) i
  have hq : Rat.divInt (B.det * w.getD i.val 0) D'.det = (v₀ i : ℚ) := by
    have hmul : (B.det : ℚ) * ((scaledDualBasis D' *ᵥ c₀) i : ℚ) = (D'.det : ℚ) * (v₀ i : ℚ) := by
      have hiR := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) hvec
      simp only [PiLp.smul_apply, smul_eq_mul, toVecℤ] at hiR
      exact_mod_cast hiR
    rw [Rat.divInt_eq_div, hwi, Int.cast_mul, hmul,
      mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hD')]
  change (((primalDualPullback (RowTable.ofMatrix B) (List.ofFn c₀)).getD i.val 0 : ℤ) : ℝ) =
    (v₀ i : ℝ)
  simp only [primalDualPullback, detIntTable_ofMatrix, scaledDualIntTable_ofMatrix, ← hD'_tbl,
    RowTable.numRows_ofMatrix]
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
  change ((Rat.divInt (B.det * w.getD i.val 0) D'.det).num : ℝ) = (v₀ i : ℝ)
  rw [hq]
  simp

/-- Transport a dual-lattice coordinate-recovery probability bound on
`D' = lllColsMatrix (scaledDualBasis B)` to a primal `BDD.IsSolution` bound on `intLattice B` for
any `PMF`-valued dual-lattice `BDD` law `A`. -/
theorem primalBDD_isSolution_prob_ge_of_dual {n secParam : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {target : List ℚ} (hlen : target.length = n) {distSq : ℚ} {p : ℝ}
    (hval : BDD.IsValidInstance (intLattice B) (Real.sqrt (distSq : ℝ))
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)))
    (A : BDDInput → PMF (List ℤ))
    (hA : ∀ (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ),
      let D' := lllColsMatrix (scaledDualBasis B)
      ‖(WithLp.toLp 2 fun i : Fin n => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ≤
          Real.sqrt (distSq : ℝ) / |(B.det : ℝ)| →
      p ≤ ((A ⟨secParam, RowTable.ofMatrix D', List.ofFn t₀,
        distSq / (B.det : ℚ) ^ 2⟩).toOuterMeasure {List.ofFn c₀}).toReal) :
    p ≤ (((A (primalToScaledDualBDDInput ⟨secParam, RowTable.ofMatrix B, target, distSq⟩)).map
        (primalDualPullback (RowTable.ofMatrix B))).toOuterMeasure
      {x : List ℤ | BDD.IsSolution (intLattice B) (Real.sqrt (distSq : ℝ))
        (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
        (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal := by
  let D' := lllColsMatrix (scaledDualBasis B)
  have hD := det_scaledDualBasis_ne_zero hB
  obtain ⟨hD'_tbl, hD'_abs, hspan, -, -⟩ := lllColsMatrix_spec hD
  have hD' : D'.det ≠ 0 := abs_ne_zero.mp (hD'_abs ▸ abs_ne_zero.mpr hD)
  obtain ⟨x₀, hx₀_mem, hx₀_dist⟩ := hval
  obtain ⟨u₀, rfl⟩ := (mem_intLattice_iff B x₀).mp hx₀_mem
  have hx₀_dual : (B.det : ℝ)⁻¹ • toVecℤ (B *ᵥ u₀) ∈
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice D') := by
    rw [hspan, dual_intLattice_scaledDualBasis_eq hB, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨toVecℤ (B *ᵥ u₀), hx₀_mem, rfl⟩
  obtain ⟨c₀, hc₀, -⟩ := existsUnique_dualLatticeVec_of_mem_dual hD' hx₀_dual
  let t₀ : Fin n → ℚ := fun i => target.getD i.val 0 / (B.det : ℚ)
  have ht₀_list : target.map (fun x => x / (B.det : ℚ)) = List.ofFn t₀ :=
    List.ext_getElem (by simp [hlen]) fun i hi _ => by
      simp [t₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  have hnorm_le : ‖(WithLp.toLp 2 fun i : Fin n => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ≤
      Real.sqrt (distSq : ℝ) / |(B.det : ℝ)| := by
    have hdiff : (WithLp.toLp 2 fun i : Fin n => (t₀ i : ℝ)) - dualLatticeVec D' c₀ =
        (B.det : ℝ)⁻¹ • ((WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)) -
          toVecℤ (B *ᵥ u₀)) := by
      rw [← hc₀]
      ext i
      simp [t₀, div_eq_inv_mul, mul_sub]
    rw [hdiff, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hx₀_dist (abs_nonneg _)
  have hinp : primalToScaledDualBDDInput ⟨secParam, RowTable.ofMatrix B, target, distSq⟩ =
      ⟨secParam, RowTable.ofMatrix D', List.ofFn t₀, distSq / (B.det : ℚ) ^ 2⟩ := by
    simp only [primalToScaledDualBDDInput, detIntTable_ofMatrix, scaledDualIntTable_ofMatrix,
      ← hD'_tbl, ht₀_list, D']
  rw [hinp, PMF.toOuterMeasure_map_apply]
  refine (hA t₀ c₀ hnorm_le).trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  rintro c rfl
  exact show BDD.IsSolution _ _ _ _ from
    primalDualPullback_ofMatrix_eq_toVecℤ hB c₀ (B *ᵥ u₀) hc₀.symm ▸ ⟨hx₀_mem, hx₀_dist⟩

/-- Unpack a `GapSVP.IsNo` instance into positivity, square-root formula, unique-decoding clearance,
and smoothing inequality for the primal `BDD` squared radius `d'Sq = 64 * n * dSq` queried by
`gapSVPOfBDDPMF`. -/
theorem gapSVP_no_primalBDD_bounds {n smoothBits : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {dSq alphaSq : ℚ} (hdSq : 0 < dSq) {γ : ℝ}
    (hγ : 16 * Real.sqrt n ≤ γ)
    (hγ_smooth : 16 * Real.sqrt n * Real.sqrt smoothBits ≤ Real.sqrt (alphaSq : ℝ) * γ)
    (hno : GapSVP.IsNo γ (intLattice B) (Real.sqrt (dSq : ℝ))) :
    let d'Sq : ℚ := 64 * (n : ℚ) * dSq
    0 < d'Sq ∧
      Real.sqrt (d'Sq : ℝ) = 8 * Real.sqrt n * Real.sqrt (dSq : ℝ) ∧
      2 * Real.sqrt (d'Sq : ℝ) < minimum (intLattice B) ∧
      2 * Real.sqrt (d'Sq : ℝ) * Real.sqrt smoothBits ≤
        Real.sqrt (alphaSq : ℝ) * minimum (intLattice B) := by
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hd_pos : 0 < Real.sqrt (dSq : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hdSq)
  have hno' : γ * Real.sqrt (dSq : ℝ) < minimum (intLattice B) := hno
  have hn : 1 ≤ n := one_le_of_minimum_intLattice_pos (lt_of_le_of_lt (by positivity) hno')
  have hd'_sqrt : Real.sqrt (((64 * (n : ℚ) * dSq : ℚ) : ℝ)) =
      8 * Real.sqrt n * Real.sqrt (dSq : ℝ) := by
    simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  refine ⟨by positivity, hd'_sqrt, ?_, ?_⟩
  · rw [hd'_sqrt]
    nlinarith [mul_le_mul_of_nonneg_right hγ hd_pos.le]
  · rw [hd'_sqrt]
    have h1 := mul_le_mul_of_nonneg_right hγ_smooth hd_pos.le
    have h2 := mul_le_mul_of_nonneg_left hno'.le (Real.sqrt_nonneg (alphaSq : ℝ))
    linarith only [h1, h2]

end Cslib.Crypto

end
