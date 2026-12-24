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
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.Lattice.BDD
public import CslibFrontier.Crypto.Computational.Lattice.BDDFromLWE
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPFromBDD
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.ClassicalBDDFromLWE
import CslibFrontier.Crypto.Computational.Lattice.LLLPolyTime
import CslibFrontier.Crypto.Computational.Lattice.ScaledDualLattice
import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
import CslibFrontier.Foundations.Probability.Gaussian.Transference
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Classical Worst-Case `GapSVP` to Average-Case Rounded Search-LWE Reduction

Independent, unregistered intermediate step toward `#1213` (`ROADMAP.md`, `roadmap/cryptography.md`;
this module is not registered in `CslibFrontierResults/` and makes no primary-source theorem-level
claim). It composes the primal fine-grid distance test `gapSVPOfBDD` (`GapSVPFromBDD`), the exact
integer scaled-dual basis bridge (`ScaledDualLattice`), polynomial-time `3/4`-LLL preprocessing
(`LLLPolyTime`), and the `SampleD`-backed dual-lattice `BDD` solver `classicalBDDFromLWE`
(`ClassicalBDDFromLWE`) into a strict-PPT classical worst-case `GapSVP_γ` to rounded search-LWE
reduction in the exponential-modulus Peikert regime.

## Lattice orientation and parameter alignment

`gapSVPOfBDD` takes a **primal** integer basis `B ∈ ℤ^{n × n}` generating `L = intLattice B` and
queries a primal `BDD` solver returning integer vectors in `L`, whereas `classicalBDDFromLWE` takes
an integer basis `D'` and solves **dual-lattice** `BDD` on `(intLattice D')*`, returning integer
dual-basis coordinates encoding `dualLatticeVec D' c₀`.

Given a primal `BDDInput` `(κ, B, t, d'²)` (`d' = √d'²`):

1. Compute `d = det B` and `D = scaledDualBasis B = B.adjugateᵀ`, so `intLattice D = d • L*` and
   `(intLattice D)* = d⁻¹ • L`.
2. Apply `3/4`-LLL column reduction `D' = lllIntTableCols D`, preserving `intLattice D' = d • L*`
   and `(intLattice D')* = d⁻¹ • L`, while bounding every column and Gram–Schmidt vector of `D'` by
   `(√2)^{n - 1} · |d| · λₙ(L*) ≤ (√2)^{n - 1} · n · |d| / λ₁(L)` (via Banaszczyk's transference
   bound `minimum_mul_successiveMinimum_dual_le`).
3. Scale the query to `(κ, D', t / d, d'² / d²)` and pick the optimal `SampleD` squared width
   `r² = d² · α² · q² / (2 · d'²)`, matching `classicalBDDFromLWE`'s decoding-radius bound
   `α · q / (√2 · r) = d' / |d|` identically.
4. Run `classicalBDDFromLWE` to recover `c₀` with `dualLatticeVec D' c₀ = d⁻¹ • x₀`, and pull back
   to the exact integer vector `x₀ = (d / det D') · (scaledDualBasis D' *ᵥ c₀) ∈ L`.

Crucially, `classicalBDDFromLWE_succProb_ge` keeps the `SampleD` Gram–Schmidt condition
(`√P · ‖d̃'ⱼ‖ ≤ r`, with `P = precBits + Nat.clog 2 (n + 1) + 5`) separate from the smoothing
condition (`√2 · q · η_ε(d • L*) ≤ r`). On a `GapSVP_γ` NO instance (`γ · √dSq < λ₁(L)`,
`d' = 8 √n √dSq`), the smoothing condition (via `η_{2^{-s}}(L*) ≤ √s / λ₁(L)` for `s ≥ n`) yields
the polynomial approximation factor `γ ≥ 16 √n √s / α` (so `γ = O(n / α)` at `s = n`), while the
LLL exponential factor `(√2)ⁿ` is absorbed strictly into the modulus lower bound
`q ≥ Ω(n^{1/2} · √P · (√2)ⁿ)` (polynomial bit-length in `n`, so binary `encNat` stays strict PPT).
Likewise, `dualLiftRounds` on `(D', d'² / d²)` is bounded by `2 n - 1` whenever `2 d' < λ₁(L)`,
independently of `‖B‖`, `|det B|`, and `dSq`.

## Scope and remaining gaps

* **Classical exponential-modulus regime (distinct from Regev's quantum reduction):** This reduction
  is purely classical and requires an exponential modulus `q ≥ Ω(n · (√2)ⁿ)` (polynomial in unary
  bit-length), in the style of Peikert's STOC 2009 classical `GapSVP`-to-LWE reduction, rather than
  Regev's quantum polynomial-modulus `GapSVP` / `SIVP` reduction.
* **High-success interval-noise search-LWE solver:** Like `BDDFromLWE` and `ClassicalBDDFromLWE`,
  the reduction requires a rounded search-LWE solver succeeding across every noise width
  `β ∈ [α / √2, α]` with failure probability `δ_lwe` small (specifically `≤ 1 / (64 n)` in the
  asymptotic `k = 4` corollaries). Amplifying inverse-polynomial search-LWE solvers to high success
  probability, removing the `β` interval, reducing search to decision over general/exponential
  moduli, and iterative quantum `DGS` bootstrapping remain outside this module.
* **Finite-parameter non-triviality:** At `k = 4` trials, YES-instance soundness gives
  `≥ 1 - (2 / 3) ^ 4 = 65 / 81 > 3 / 4` for all `n ≥ 1`, while the NO-instance lower bound is
  negative at `n = 1` (due to the `(1 / 4) ^ n` Gaussian tail term in `gapSVPOfBDD`), strictly
  positive for `n ≥ 2` at small `δ_lwe` (or `n = 1, k = 1`), and exceeds `2 / 3` for `n ≥ 4` when
  `(2 n - 1) · (δ_lwe + m · (3 · 2^{-s} + 2 · 2^{-precBits})) ≤ 1 / 16`.
* **Machine semantics:** Both `classicalPrimalBDDFromLWE` and `classicalGapSVPFromLWE` are
  `noncomputable` (matching `ProbComp`); their `IsPPTOn` certificates witness single uniform
  finite-control fair-coin multi-tape Turing machines over the declared encodings.

## Main definitions

* `Cslib.Crypto.classicalPrimalBDDFromLWE`: strict-PPT classical primal-lattice `BDD` reduction
  from rounded search-LWE via scaled-dual LLL preprocessing and `classicalBDDFromLWE`.
* `Cslib.Crypto.classicalGapSVPFromLWE`: strict-PPT classical `GapSVP` reduction composing
  `gapSVPOfBDD` with `classicalPrimalBDDFromLWE`.

## Main results

* `Cslib.Crypto.isPPTOn_classicalPrimalBDDFromLWE`: unconditional strict-PPT certificate for
  `classicalPrimalBDDFromLWE`.
* `Cslib.Crypto.classicalPrimalBDDFromLWE_isSolution_prob_ge`: concrete finite-parameter primal
  `BDD.IsSolution` recovery bound on `intLattice B` with uniform round bound `2 n - 1`.
* `Cslib.Crypto.isPPTOn_classicalGapSVPFromLWE`: unconditional strict-PPT certificate for
  `classicalGapSVPFromLWE`.
* `Cslib.Crypto.classicalGapSVPFromLWE_yes_prob_ge`: unconditional YES-instance soundness
  (`≥ 1 - (2 / 3) ^ k`) against arbitrary search-LWE solvers.
* `Cslib.Crypto.classicalGapSVPFromLWE_no_prob_ge`: concrete NO-instance completeness from an
  all-secret rounded search-LWE solver across `β ∈ [√alphaSq / √2, √alphaSq]`.
* `Cslib.Crypto.classicalGapSVPFromLWE_no_prob_ge_avgLWE`: concrete NO-instance completeness from a
  uniform-secret (average-case) rounded search-LWE solver via `rerandomizeLWESolver`.
* `Cslib.Crypto.not_frequently_avgSearchLWE_of_gapSVP_worstCaseHard`: asymptotic corollary ruling
  out frequent high-success (`≥ 1 - 1 / (64 n)`) strict-PPT uniform-secret rounded search-LWE
  solvers under `GapSVP.WorstCaseHard n γ` in the exponential-modulus regime.
* `Cslib.Crypto.not_frequently_primeSearchLWE_of_gapSVP_worstCaseHard`: specialization to
  word-level `PrimeLWE.searchGame` solvers (`IsPPT encBits`).

## References

Cited only as general background (internal source locators were not separately audited against the
primary PDFs; this module is an independent finite-parameter and asymptotic composition):

* C. Peikert, *Public-Key Cryptosystems from the Worst-Case Shortest Vector Problem*, STOC 2009,
  pp. 333–342 (classical exponential-modulus `GapSVP`-to-LWE reduction architecture).
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009], *Journal of the ACM* 56(6) (2009), 34:1–34:40.
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007], *SIAM Journal on Computing* 37(1) (2007), 267–302.
* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982], *Mathematische Annalen* 261(4) (1982), 515–534.
* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], STOC 2008, pp. 197–206.
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016], *Foundations and Trends in
  Theoretical Computer Science* 10(4) (2016), 283–424.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LLL Cslib.Crypto.SIS.MR07
open Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.ForMathlib.ZLattice (minimum_mul_successiveMinimum_dual_le)
open Filter InnerProductSpace Module ProbabilityTheory ZLattice
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal _root_.Matrix RealInnerProductSpace
open scoped BDDInput GapSVPInput IntTable

/-! ### 1. Dual Smoothing, LLL-Reduced Dual Norm, and Coordinate Pull-Back Helpers -/

private theorem minimum_intLattice_pos {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    0 < minimum (intLattice B) := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin])
  exact minimum_pos (ne_bot _)

private theorem one_le_of_minimum_intLattice_pos {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hmin : 0 < minimum (intLattice B)) : 1 ≤ n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  have hbot : intLattice B = ⊥ := Submodule.eq_bot_of_subsingleton
  rw [hbot, minimum_bot] at hmin
  exact lt_irrefl 0 hmin

private theorem norm_intCol_lllScaledDual_le {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (j : Fin n) :
    ‖intCol (lllColsMatrix (scaledDualBasis B)) j‖ ≤
      Real.sqrt 2 ^ (n - 1) * |(B.det : ℝ)| * (n : ℝ) / minimum (intLattice B) := by
  let L := intLattice B
  have : IsZLattice ℝ L := isZLattice_intLattice hB
  have hmin_pos : 0 < minimum L := minimum_intLattice_pos hn hB
  have hD : (scaledDualBasis B).det ≠ 0 := det_scaledDualBasis_ne_zero hB
  have hcol := (norm_gramSchmidt_le_norm_intCol_lllColsMatrix_le hD j).2
  rw [intLattice_scaledDualBasis_eq hB,
    successiveMinimum_smul _ (Int.cast_ne_zero.mpr hB) n] at hcol
  have htr := minimum_mul_successiveMinimum_dual_le L
  rw [finrank_euclideanSpace_fin] at htr
  have hlam : successiveMinimum
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L) n ≤
      (n : ℝ) / minimum L := by
    rw [le_div_iff₀ hmin_pos]
    linarith only [htr]
  calc ‖intCol (lllColsMatrix (scaledDualBasis B)) j‖
      ≤ Real.sqrt 2 ^ (n - 1) * (|(B.det : ℝ)| * successiveMinimum
          (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) L) n) := hcol
    _ ≤ Real.sqrt 2 ^ (n - 1) * (|(B.det : ℝ)| * ((n : ℝ) / minimum L)) := by gcongr
    _ = Real.sqrt 2 ^ (n - 1) * |(B.det : ℝ)| * (n : ℝ) / minimum L := by ring

private theorem frobSq_lllScaledDual_le {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (intTableFrobSq (RowTable.ofMatrix (lllColsMatrix (scaledDualBasis B))) : ℝ) ≤
      (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) * |(B.det : ℝ)| ^ 2 / minimum (intLattice B) ^ 2 := by
  rw [intTableFrobSq_ofMatrix_eq_sum_norm_sq]
  have h2 : (Real.sqrt 2 ^ (n - 1)) ^ 2 = (2 : ℝ) ^ (n - 1) := by
    rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  calc ∑ j : Fin n, ‖intCol (lllColsMatrix (scaledDualBasis B)) j‖ ^ 2
      ≤ ∑ _j : Fin n, (Real.sqrt 2 ^ (n - 1) * |(B.det : ℝ)| * (n : ℝ) /
          minimum (intLattice B)) ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_intCol_lllScaledDual_le hn hB j) 2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow, mul_pow, h2]
        ring

private theorem dualLiftRounds_lllScaledDual_le {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {distSq : ℚ} (hdistSq : 0 < distSq)
    (hmin : 2 * Real.sqrt (distSq : ℝ) < minimum (intLattice B)) :
    dualLiftRounds (RowTable.ofMatrix (lllColsMatrix (scaledDualBasis B)))
        (distSq / (B.det : ℚ) ^ 2) ≤ 2 * n - 1 := by
  let D' := lllColsMatrix (scaledDualBasis B)
  let s : ℚ := distSq / (B.det : ℚ) ^ 2
  have hd_ne : |(B.det : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hB)
  have hmin_pos : 0 < minimum (intLattice B) := lt_of_le_of_lt (by positivity) hmin
  have h4d_lt : 4 * (distSq : ℝ) < minimum (intLattice B) ^ 2 := by
    nlinarith [Real.sq_sqrt (Rat.cast_nonneg.mpr hdistSq.le), Real.sqrt_nonneg (distSq : ℝ)]
  have hprod_lt : 4 * (intTableFrobSq (RowTable.ofMatrix D') : ℝ) * (s : ℝ) <
      (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) := by
    have hs_eq : (s : ℝ) = (distSq : ℝ) / |(B.det : ℝ)| ^ 2 := by simp [s, sq_abs]
    have hle := mul_le_mul_of_nonneg_right (frobSq_lllScaledDual_le hn hB)
      (show (0 : ℝ) ≤ 4 * (s : ℝ) by positivity)
    rw [hs_eq] at hle
    have hrat := mul_lt_mul_of_pos_left ((div_lt_one (sq_pos_of_pos hmin_pos)).mpr h4d_lt)
      (by positivity : (0 : ℝ) < (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1))
    have hsimp : (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) * |(B.det : ℝ)| ^ 2 /
        minimum (intLattice B) ^ 2 * (4 * ((distSq : ℝ) / |(B.det : ℝ)| ^ 2)) =
        (n : ℝ) ^ 3 * (2 : ℝ) ^ (n - 1) * (4 * (distSq : ℝ) / minimum (intLattice B) ^ 2) := by
      field_simp [hd_ne, hmin_pos.ne']
    have hcomm : 4 * (intTableFrobSq (RowTable.ofMatrix D') : ℝ) * (s : ℝ) =
        (intTableFrobSq (RowTable.ofMatrix D') : ℝ) *
          (4 * ((distSq : ℝ) / |(B.det : ℝ)| ^ 2)) := by
      rw [← hs_eq]
      ring
    linarith [hle, hrat, hsimp, hcomm]
  have hq_le : ((4 * intTableFrobSq (RowTable.ofMatrix D') * s.num.toNat / s.den : ℕ) : ℝ) ≤
      4 * (intTableFrobSq (RowTable.ofMatrix D') : ℝ) * (s : ℝ) := by
    have hnum0 : (s.num.toNat : ℝ) = (s.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (div_nonneg hdistSq.le (sq_nonneg _)))
    rw [Rat.cast_def, ← hnum0, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr s.den_pos)]
    exact_mod_cast Nat.div_mul_le_self _ s.den
  have hn_le : n ≤ 2 ^ (n - 1) := by
    have := Nat.lt_two_pow_self (n := n - 1)
    omega
  have hN_le : 4 * intTableFrobSq (RowTable.ofMatrix D') * s.num.toNat / s.den + 1 ≤
      2 ^ (4 * (n - 1)) := by
    calc 4 * intTableFrobSq (RowTable.ofMatrix D') * s.num.toNat / s.den + 1
        ≤ n ^ 3 * 2 ^ (n - 1) := by exact_mod_cast hq_le.trans_lt hprod_lt
      _ ≤ (2 ^ (n - 1)) ^ 3 * 2 ^ (n - 1) := by gcongr
      _ = 2 ^ (4 * (n - 1)) := by
          rw [← pow_mul, ← pow_add, show (n - 1) * 3 + (n - 1) = 4 * (n - 1) by ring]
  have hlog := (Nat.log_mono_right hN_le).trans_eq (Nat.log_pow Nat.one_lt_two (4 * (n - 1)))
  change Nat.log 2 (4 * intTableFrobSq (RowTable.ofMatrix D') * s.num.toNat / s.den + 1) / 2 + 1 ≤
    2 * n - 1
  omega

private theorem pullback_dualCoord_eq_intVec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (c₀ v₀ : Fin n → ℤ) :
    let D' := lllColsMatrix (scaledDualBasis B)
    dualLatticeVec D' c₀ = (B.det : ℝ)⁻¹ • toVecℤ v₀ →
      (WithLp.toLp 2 fun i : Fin n =>
        ((((List.range n).map fun r => (Rat.divInt (B.det *
          (intTableMulVec (RowTable.ofMatrix (scaledDualBasis D')) (List.ofFn c₀)).getD r 0)
          D'.det).num).getD i.val 0 : ℤ) : ℝ)) = toVecℤ v₀ := by
  intro D' hdual
  have hD' : D'.det ≠ 0 :=
    abs_ne_zero.mp ((lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).2.1 ▸
      abs_ne_zero.mpr (det_scaledDualBasis_ne_zero hB))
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
  change ((((List.range n).map fun r =>
    (Rat.divInt (B.det * w.getD r 0) D'.det).num).getD i.val 0 : ℤ) : ℝ) = (v₀ i : ℝ)
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range, hq]
  simp

private theorem delta_lwe_nonneg_of_solver {n q m : ℕ} [NeZero q] (alphaSq : ℚ)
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

/-! ### 2. Classical Primal-Lattice `BDD` from Rounded Search-LWE -/

/-- Concrete finite-parameter strict-PPT classical **primal-lattice** `BDD` reduction from a
rounded search-LWE solver `W`. Given `inp = ⟨secParam, B, t, d'²⟩` targeting `intLattice B`, it
computes `d = det B`, forms the `3/4`-LLL-reduced scaled dual basis `D' = LLL(B.adjugateᵀ)`,
scales the target and squared radius to `(t / d, d'² / d²)`, runs `classicalBDDFromLWE` at the
radius-matched `SampleD` squared width `r² = d² · alphaSq · q² / (2 · d'²)`, and pulls the
recovered dual-basis coordinates back to `ℤⁿ` via `(d / det D') · D'.adjugateᵀ`. -/
noncomputable def classicalPrimalBDDFromLWE (q m : ℕ) (alphaSq : ℚ) (precBits : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (inp : BDDInput) : ProbComp (List ℤ) := do
  let d := detIntTable inp.basisB
  let dualReduced := lllIntTableCols (scaledDualIntTable inp.basisB)
  let dDual := detIntTable dualReduced
  let targetScaled : List ℚ := inp.target.map fun x => x / (d : ℚ)
  let distSqScaled : ℚ := inp.distSq / (d : ℚ) ^ 2
  let rSq : ℚ := (d : ℚ) ^ 2 * alphaSq * (q : ℚ) ^ 2 / (2 * inp.distSq)
  let c ← classicalBDDFromLWE q m alphaSq rSq precBits W
    ⟨inp.secParam, dualReduced, targetScaled, distSqScaled⟩
  let w := intTableMulVec (scaledDualIntTable dualReduced) c
  pure ((List.range inp.basisB.numRows).map fun r => (Rat.divInt (d * w.getD r 0) dDual).num)

private theorem computableInPolyTime_primalDualPullback :
    ComputableInPolyTime
      (fun p : BDDInput × List ℤ =>
        let inp := p.1
        let d := detIntTable inp.basisB
        let dualReduced := lllIntTableCols (scaledDualIntTable inp.basisB)
        let dDual := detIntTable dualReduced
        let w := intTableMulVec (scaledDualIntTable dualReduced) p.2
        (List.range inp.basisB.numRows).map fun r => (Rat.divInt (d * w.getD r 0) dDual).num)
      (encProd BDDInput.enc (encList encIntBin)) (encList encIntBin) := by
  have _ := computableInPolyTime_lllIntTableCols
  have _ := computableInPolyTime_intTableMulVec
  realize_ppt

/-- Unconditional strict-PPT certificate for `classicalPrimalBDDFromLWE`: given binary polytime
`q` and `alphaSq`, unary polytime `m` and `precBits`, polytime `inp : BDDInput`, and a strict-PPT
search-LWE solver `W`, `classicalPrimalBDDFromLWE` is unconditionally strict PPT (including
degenerate inputs such as singular `basisB`, `distSq = 0`, or `q = 0`). -/
@[program_certificate]
theorem isPPTOn_classicalPrimalBDDFromLWE {α : Type} {encCtx : α ↪ List Bool}
    {q m precBits : α → ℕ} {alphaSq : α → ℚ} {inp : α → BDDInput}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encCtx encRat)
    (hprecBits : ComputableInPolyTime precBits encCtx encUnary)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => classicalPrimalBDDFromLWE (q a) (m a) (alphaSq a) (precBits a) (W a) (inp a)) := by
  have _ := computableInPolyTime_lllIntTableCols
  have _ := computableInPolyTime_primalDualPullback
  have hrSq : ComputableInPolyTime
      (fun a => (detIntTable (inp a).basisB : ℚ) ^ 2 * alphaSq a * (q a : ℚ) ^ 2 /
        (2 * (inp a).distSq)) encCtx encRat := by
    realize_ppt
  have hinp' : ComputableInPolyTime
      (fun a => (⟨(inp a).secParam, lllIntTableCols (scaledDualIntTable (inp a).basisB),
        (inp a).target.map fun x => x / (detIntTable (inp a).basisB : ℚ),
        (inp a).distSq / (detIntTable (inp a).basisB : ℚ) ^ 2⟩ : BDDInput))
      encCtx BDDInput.enc := by
    realize_ppt
  have hbdd := isPPTOn_classicalBDDFromLWE hq hm halphaSq hrSq hprecBits hinp' hW
  have hpost : ComputableInPolyTime
      (fun p : α × List ℤ => (inp p.1, p.2))
      (encProd encCtx (encList encIntBin)) (encProd BDDInput.enc (encList encIntBin)) := by
    realize_ppt
  exact hbdd.bind_with (computableInPolyTime_primalDualPullback.comp hpost).isPPTOn

private theorem sqrt_primalBDD_rSq {d : ℤ} {q : ℕ} {alphaSq distSq : ℚ}
    (halphaSq : 0 < alphaSq) :
    Real.sqrt (((d : ℚ) ^ 2 * alphaSq * (q : ℚ) ^ 2 / (2 * distSq) : ℚ) : ℝ) =
      |(d : ℝ)| * Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (distSq : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ (alphaSq : ℝ) := Rat.cast_nonneg.mpr halphaSq.le
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast,
    Rat.cast_ofNat]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_mul two_pos.le, Real.sqrt_sq_eq_abs, Real.sqrt_sq (Nat.cast_nonneg q)]

private theorem primalBDD_width_and_smooth_ok {n smoothBits q precBits : ℕ}
    (hn : 1 ≤ n) (hsm : n ≤ smoothBits)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {distSq alphaSq : ℚ} (hdistSq : 0 < distSq) (halphaSq : 0 < alphaSq)
    (hsmooth : 2 * Real.sqrt (distSq : ℝ) * Real.sqrt smoothBits ≤
      Real.sqrt (alphaSq : ℝ) * minimum (intLattice B))
    (hgs_q : (n : ℝ) * Real.sqrt 2 ^ n *
        Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) * Real.sqrt (distSq : ℝ) ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) * minimum (intLattice B)) :
    let D' := lllColsMatrix (scaledDualBasis B)
    let rSq : ℚ := (B.det : ℚ) ^ 2 * alphaSq * (q : ℚ) ^ 2 / (2 * distSq)
    (∀ j : Fin n, Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (rSq : ℝ) / ‖gramSchmidt ℝ (intCol D') j‖) ∧
      Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice D') ((1 / 2 : ℝ) ^ smoothBits) ≤
        Real.sqrt (rSq : ℝ) := by
  intro D' rSq
  obtain ⟨-, -, hspan, -, hli⟩ := lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)
  have hd_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
  have hden_pos : 0 < Real.sqrt 2 * Real.sqrt (distSq : ℝ) := by positivity
  have hmin_pos : 0 < minimum (intLattice B) := minimum_intLattice_pos hn hB
  have hr_eq := sqrt_primalBDD_rSq (d := B.det) (q := q) (distSq := distSq) halphaSq
  constructor
  · intro j
    have hgn_pos : 0 < ‖gramSchmidt ℝ (intCol D') j‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero j hli)
    have hgn_le :=
      (norm_gramSchmidt_le ℝ (intCol D') j).trans (norm_intCol_lllScaledDual_le hn hB j)
    rw [hr_eq, le_div_iff₀ hgn_pos, le_div_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hgn_le
      (Real.sqrt_nonneg ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ))
    refine (mul_le_mul_of_nonneg_right h1 hden_pos.le).trans ?_
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hmin_pos]
    have hpow : Real.sqrt 2 ^ (n - 1) * Real.sqrt 2 = Real.sqrt 2 ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hscale := mul_le_mul_of_nonneg_right hgs_q hd_pos.le
    rw [← hpow] at hscale
    linarith only [hscale]
  · let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
    have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
    have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin])
    have hη := Cslib.ForMathlib.ZLattice.smoothingParameter_halfPow_le_sqrt_div_minimum_dual D
      (by simpa only [finrank_euclideanSpace_fin] using hsm)
    rw [ZLattice.dualSubmodule_dualSubmodule (intLattice B)] at hη
    rw [hspan, smoothingParameter_intLattice_scaledDualBasis hB (by positivity), hr_eq,
      le_div_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hd_pos.le)
      (by positivity : 0 ≤ Real.sqrt 2 * (q : ℝ))
    refine (mul_le_mul_of_nonneg_right h1 hden_pos.le).trans ?_
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hmin_pos]
    have hscale := mul_le_mul_of_nonneg_right hsmooth (by positivity : 0 ≤ |(B.det : ℝ)| * (q : ℝ))
    rw [← hsq2] at hscale
    linarith only [hscale]

private theorem eval_classicalPrimalBDDFromLWE_ofMatrix {n q m precBits secParam : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (target : List ℚ) (distSq alphaSq : ℚ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    let D' := lllColsMatrix (scaledDualBasis B)
    let rSq : ℚ := (B.det : ℚ) ^ 2 * alphaSq * (q : ℚ) ^ 2 / (2 * distSq)
    ProbComp.eval (classicalPrimalBDDFromLWE q m alphaSq precBits W
        ⟨secParam, RowTable.ofMatrix B, target, distSq⟩) =
      (ProbComp.eval (classicalBDDFromLWE q m alphaSq rSq precBits W
        ⟨secParam, RowTable.ofMatrix D', target.map fun x => x / (B.det : ℚ),
          distSq / (B.det : ℚ) ^ 2⟩)).map fun c =>
        (List.range n).map fun r => (Rat.divInt (B.det *
          (intTableMulVec (RowTable.ofMatrix (scaledDualBasis D')) c).getD r 0) D'.det).num := by
  intro D' rSq
  have hD'_tbl : lllIntTableCols (RowTable.ofMatrix (scaledDualBasis B)) = RowTable.ofMatrix D' :=
    (lllColsMatrix_spec (det_scaledDualBasis_ne_zero hB)).1.symm
  unfold classicalPrimalBDDFromLWE
  simp only [detIntTable_ofMatrix, scaledDualIntTable_ofMatrix, hD'_tbl, RowTable.numRows_ofMatrix,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- Concrete finite-parameter primal-lattice `BDD.IsSolution` recovery bound for
`classicalPrimalBDDFromLWE` on `intLattice B`: for `n ≤ smoothBits`, `q ≥ 2`, nonsingular
`B ∈ ℤ^{n × n}`, `0 < distSq` with `2 √distSq < λ₁(intLattice B)`, `0 < alphaSq`, smoothing
condition `2 √distSq √smoothBits ≤ √alphaSq · λ₁(intLattice B)`, LLL-`SampleD` modulus condition
`n · (√2)ⁿ · √(precBits + Nat.clog 2 (n + 1) + 5) · √distSq ≤ √alphaSq · q · λ₁(intLattice B)`,
and an all-secret rounded search-LWE solver `W` failing with probability at most `δ_lwe` across
`β ∈ [√alphaSq / √2, √alphaSq]`, every valid length-`n` `BDD` instance is solved with probability
at least `1 - (2 n - 1) · (δ_lwe + m · (3 · (1 / 2) ^ smoothBits + 2 · (1 / 2) ^ precBits))`. -/
theorem classicalPrimalBDDFromLWE_isSolution_prob_ge
    {n smoothBits q m precBits secParam : ℕ} [NeZero q] (hsm : n ≤ smoothBits)
    (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (target : List ℚ) (hlen : target.length = n) (distSq alphaSq : ℚ)
    (hdistSq : 0 < distSq) (halphaSq : 0 < alphaSq) {δ_lwe : ℝ}
    (hmin : 2 * Real.sqrt (distSq : ℝ) < minimum (intLattice B))
    (hsmooth : 2 * Real.sqrt (distSq : ℝ) * Real.sqrt smoothBits ≤
      Real.sqrt (alphaSq : ℝ) * minimum (intLattice B))
    (hgs_q : (n : ℝ) * Real.sqrt 2 ^ n *
        Real.sqrt ((precBits + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) * Real.sqrt (distSq : ℝ) ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) * minimum (intLattice B))
    (hval : BDD.IsValidInstance (intLattice B) (Real.sqrt (distSq : ℝ))
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    1 - ((2 * n - 1 : ℕ) : ℝ) *
        (δ_lwe + (m : ℝ) * (3 * (1 / 2 : ℝ) ^ smoothBits + 2 * (1 / 2 : ℝ) ^ precBits)) ≤
      ((ProbComp.eval (classicalPrimalBDDFromLWE q m alphaSq precBits W
        ⟨secParam, RowTable.ofMatrix B, target, distSq⟩)).toOuterMeasure
        {x : List ℤ | BDD.IsSolution (intLattice B) (Real.sqrt (distSq : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
          (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal := by
  have hn : 1 ≤ n := one_le_of_minimum_intLattice_pos (lt_of_le_of_lt (by positivity) hmin)
  let D' := lllColsMatrix (scaledDualBasis B)
  have hD := det_scaledDualBasis_ne_zero hB
  obtain ⟨-, hD'_abs, hspan, -, -⟩ := lllColsMatrix_spec hD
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
  let rSq : ℚ := (B.det : ℚ) ^ 2 * alphaSq * (q : ℚ) ^ 2 / (2 * distSq)
  have hrSq : 0 < rSq := div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hB))
    halphaSq) (sq_pos_of_ne_zero (by exact_mod_cast (by omega : q ≠ 0)))) (by positivity)
  obtain ⟨hgs_ok, hη_ok⟩ :=
    primalBDD_width_and_smooth_ok hn hsm hB hdistSq halphaSq hsmooth hgs_q
  have hdist_ok : ‖(WithLp.toLp 2 fun i : Fin n => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ≤
      Real.sqrt (alphaSq : ℝ) * (q : ℝ) / (Real.sqrt 2 * Real.sqrt (rSq : ℝ)) := by
    refine hnorm_le.trans_eq ?_
    rw [sqrt_primalBDD_rSq halphaSq]
    field_simp [abs_ne_zero.mpr (Int.cast_ne_zero.mpr hB),
      (by exact_mod_cast (by omega : q ≠ 0) : (q : ℝ) ≠ 0),
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr halphaSq)).ne',
      (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hdistSq)).ne', (Real.sqrt_pos.mpr two_pos).ne']
  have hsq_ok : ‖(WithLp.toLp 2 fun i : Fin n => (t₀ i : ℝ)) - dualLatticeVec D' c₀‖ ^ 2 ≤
      ((distSq / (B.det : ℚ) ^ 2 : ℚ) : ℝ) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [div_pow, Real.sq_sqrt (Rat.cast_nonneg.mpr hdistSq.le), sq_abs] at h1
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using h1
  have hbdd := classicalBDDFromLWE_succProb_ge (secParam := secParam) hq D' hD' t₀ c₀
    (distSq / (B.det : ℚ) ^ 2) alphaSq rSq halphaSq hrSq (ε := (1 / 2 : ℝ) ^ smoothBits)
    (by positivity) hgs_ok hη_ok hdist_ok hsq_ok W hW
  have hK_le : (dualLiftRounds (RowTable.ofMatrix D') (distSq / (B.det : ℚ) ^ 2) : ℝ) ≤
      ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (dualLiftRounds_lllScaledDual_le hn hB hdistSq hmin)
  have hδ0 : 0 ≤ δ_lwe + (m : ℝ) * (3 * (1 / 2 : ℝ) ^ smoothBits + 2 * (1 / 2 : ℝ) ^ precBits) :=
    add_nonneg (delta_lwe_nonneg_of_solver alphaSq W hW) (by positivity)
  rw [eval_classicalPrimalBDDFromLWE_ofMatrix B hB target distSq alphaSq W, ht₀_list,
    PMF.toOuterMeasure_map_apply]
  refine (le_trans (by nlinarith) hbdd).trans
    (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  rintro c rfl
  exact show BDD.IsSolution _ _ _ _ from
    pullback_dualCoord_eq_intVec hB c₀ (B *ᵥ u₀) hc₀.symm ▸ ⟨hx₀_mem, hx₀_dist⟩

/-! ### 3. Classical `GapSVP` from Rounded Search-LWE -/

/-- Concrete finite-parameter strict-PPT classical `GapSVP` reduction composing `gapSVPOfBDD` with
`classicalPrimalBDDFromLWE` (intermediate step toward `#1213`, not registered in
`CslibFrontierResults/`). The LWE modulus `q`, per-round sample count `m`, rational squared upper
noise width `alphaSq`, sampling precision `precBits`, and rounded search-LWE solver `W` are indexed
by the input's unary security parameter `inp.secParam`; `k` is the number of independent fine-grid
Gaussian distance trials. Outputs `true` (`YES`) or `false` (`NO`). -/
noncomputable def classicalGapSVPFromLWE (q m : ℕ → ℕ) (alphaSq : ℕ → ℚ) (precBits : ℕ → ℕ)
    (k : ℕ) (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)) (inp : GapSVPInput) :
    ProbComp Bool :=
  gapSVPOfBDD
    (fun b => classicalPrimalBDDFromLWE (q b.secParam) (m b.secParam)
      (alphaSq b.secParam) (precBits b.secParam) (W b.secParam) b)
    k inp

/-- Unconditional strict-PPT certificate for `classicalGapSVPFromLWE`: given binary polytime `q`
and `alphaSq`, unary polytime `m`, `precBits`, and trial schedule `k`, and a strict-PPT solver `W`,
`classicalGapSVPFromLWE` is unconditionally strict PPT on `GapSVPInput.enc` (including degenerate
inputs such as `n = 0`, singular bases, `dSq ≤ 0`, or `q = 0`). -/
@[program_certificate]
theorem isPPTOn_classicalGapSVPFromLWE
    {q m precBits : ℕ → ℕ} {alphaSq : ℕ → ℚ} {k : GapSVPInput → ℕ}
    {W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (halphaSq : ComputableInPolyTime alphaSq encUnary encRat)
    (hprecBits : ComputableInPolyTime precBits encUnary encUnary)
    (hk : ComputableInPolyTime k GapSVPInput.enc encUnary)
    (hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn GapSVPInput.enc encBool
      (fun inp => classicalGapSVPFromLWE q m alphaSq precBits (k inp) W inp) := by
  have hW' : IsPPTOn (encProd BDDInput.enc encLWESamples) (encList encIntBin)
      (fun p => W p.1.secParam p.2) :=
    hW.preprocess (prepare := fun p : BDDInput × List (List ℕ × ℕ) => (p.1.secParam, p.2))
      (by realize_ppt)
  have hA := isPPTOn_classicalPrimalBDDFromLWE
    (q := fun b => q b.secParam) (m := fun b => m b.secParam)
    (alphaSq := fun b => alphaSq b.secParam) (precBits := fun b => precBits b.secParam)
    (inp := id) (W := fun b => W b.secParam)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hW'
  exact isPPTOn_gapSVPOfBDD hA hk

/-- Unconditional YES-instance soundness for `classicalGapSVPFromLWE` (intermediate step toward
`#1213`): for *any* parameters `q, m, alphaSq, precBits` and *any* solver `W` (with no correctness
or efficiency hypothesis), whenever `1 ≤ n`, `B.det ≠ 0`, `0 < dSq`, and
`GapSVP.IsYes (intLattice B) √dSq`, `classicalGapSVPFromLWE` outputs `true` (`YES`) with
probability at least `1 - (2 / 3) ^ k` (at least `65 / 81 > 3 / 4` when `k = 4`). -/
theorem classicalGapSVPFromLWE_yes_prob_ge
    (q m : ℕ → ℕ) (alphaSq : ℕ → ℚ) (precBits : ℕ → ℕ) (k κ : ℕ)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq)
    (hyes : GapSVP.IsYes (intLattice B) (Real.sqrt (dSq : ℝ))) :
    1 - (2 / 3 : ℝ) ^ k ≤
      (ProbComp.eval
        (classicalGapSVPFromLWE q m alphaSq precBits k W ⟨κ, RowTable.ofMatrix B, dSq⟩)
        true).toReal :=
  gapSVPOfBDD_yes_prob_ge _ hn k κ B hB hdSq hyes

/-- Concrete finite-parameter NO-instance completeness for `classicalGapSVPFromLWE` (intermediate
step toward `#1213`) from an all-secret rounded search-LWE solver `W κ` failing with probability at
most `δ_lwe` for every `β ∈ [√(alphaSq κ) / √2, √(alphaSq κ)]`. Under `n ≤ smoothBits`,
`16 √n ≤ γ`, `16 √n √smoothBits ≤ √(alphaSq κ) · γ` (yielding `γ = O(n / α)` at `smoothBits = n`),
and the exponential-modulus LLL condition
`8 n √n (√2)ⁿ √(precBits κ + Nat.clog 2 (n + 1) + 5) ≤ √(alphaSq κ) · q κ · γ`, every NO instance
`GapSVP.IsNo γ (intLattice B) √dSq` is rejected (`false`) with probability at least
`1 - k · (δ_BDD + (1 / 4) ^ n + 1 / (64 · (k + 1)))`, where
`δ_BDD = (2 n - 1) · (δ_lwe + m κ · (3 · (1 / 2) ^ smoothBits + 2 · (1 / 2) ^ precBits κ))`.
At `k = 4`, this bound is negative at `n = 1` (from `(1 / 4) ^ n`), strictly positive for `n ≥ 2`
at small `δ_lwe`, and exceeds `2 / 3` for `n ≥ 4` when `δ_BDD ≤ 1 / 16`. -/
theorem classicalGapSVPFromLWE_no_prob_ge
    (q m : ℕ → ℕ) (alphaSq : ℕ → ℚ) (precBits : ℕ → ℕ) (k κ : ℕ) [NeZero (q κ)]
    {n smoothBits : ℕ} (hsm : n ≤ smoothBits) (hq : 2 ≤ q κ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) (halphaSq : 0 < alphaSq κ) {γ δ_lwe : ℝ}
    (hγ : 16 * Real.sqrt n ≤ γ)
    (hγ_smooth : 16 * Real.sqrt n * Real.sqrt smoothBits ≤ Real.sqrt (alphaSq κ : ℝ) * γ)
    (hγ_q : 8 * (n : ℝ) * Real.sqrt n * Real.sqrt 2 ^ n *
        Real.sqrt ((precBits κ + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) ≤
      Real.sqrt (alphaSq κ : ℝ) * (q κ : ℝ) * γ)
    (hno : GapSVP.IsNo γ (intLattice B) (Real.sqrt (dSq : ℝ)))
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod (q κ)) (β : ℝ),
      β ∈ Set.Icc (Real.sqrt (alphaSq κ : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq κ : ℝ)) →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin (m κ) =>
        discreteLWESample (q κ) s (roundedGaussian (q κ) β)).bind fun X =>
        ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod (q κ)) = s j}).toReal) :
    1 - (k : ℝ) * (((2 * n - 1 : ℕ) : ℝ) *
          (δ_lwe + (m κ : ℝ) *
            (3 * (1 / 2 : ℝ) ^ smoothBits + 2 * (1 / 2 : ℝ) ^ precBits κ)) +
          (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))) ≤
      (ProbComp.eval
        (classicalGapSVPFromLWE q m alphaSq precBits k W ⟨κ, RowTable.ofMatrix B, dSq⟩)
        false).toReal := by
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hd_pos : 0 < Real.sqrt (dSq : ℝ) := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hdSq)
  have hno' : γ * Real.sqrt (dSq : ℝ) < minimum (intLattice B) := hno
  have hn : 1 ≤ n := one_le_of_minimum_intLattice_pos (lt_of_le_of_lt (by positivity) hno')
  let d'Sq : ℚ := 64 * (n : ℚ) * dSq
  have hd'_pos : 0 < d'Sq := by
    have : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
    positivity
  have hd'_sqrt : Real.sqrt (d'Sq : ℝ) = 8 * Real.sqrt n * Real.sqrt (dSq : ℝ) := by
    simp only [d'Sq, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmin : 2 * Real.sqrt (d'Sq : ℝ) < minimum (intLattice B) := by
    rw [hd'_sqrt]
    nlinarith [mul_le_mul_of_nonneg_right hγ hd_pos.le]
  have hsmooth : 2 * Real.sqrt (d'Sq : ℝ) * Real.sqrt smoothBits ≤
      Real.sqrt (alphaSq κ : ℝ) * minimum (intLattice B) := by
    rw [hd'_sqrt]
    have h1 := mul_le_mul_of_nonneg_right hγ_smooth hd_pos.le
    have h2 := mul_le_mul_of_nonneg_left hno'.le (Real.sqrt_nonneg (alphaSq κ : ℝ))
    linarith only [h1, h2]
  have hgs_q : (n : ℝ) * Real.sqrt 2 ^ n *
      Real.sqrt ((precBits κ + Nat.clog 2 (n + 1) + 5 : ℕ) : ℝ) * Real.sqrt (d'Sq : ℝ) ≤
      Real.sqrt (alphaSq κ : ℝ) * (q κ : ℝ) * minimum (intLattice B) := by
    rw [hd'_sqrt]
    have h1 := mul_le_mul_of_nonneg_right hγ_q hd_pos.le
    have h2 := mul_le_mul_of_nonneg_left hno'.le (by positivity :
      0 ≤ Real.sqrt (alphaSq κ : ℝ) * (q κ : ℝ))
    linarith only [h1, h2]
  refine gapSVPOfBDD_no_prob_ge _ k κ B hB hdSq hγ hno fun target hlen hval => ?_
  have hprob := classicalPrimalBDDFromLWE_isSolution_prob_ge (secParam := κ) hsm hq B hB
    target hlen d'Sq (alphaSq κ) hd'_pos halphaSq hmin hsmooth hgs_q (hd'_sqrt.symm ▸ hval)
    (W κ) hW
  simpa only [hd'_sqrt, d'Sq] using hprob

/-- Average-case (uniform-secret) concrete NO-instance completeness for `classicalGapSVPFromLWE`
(intermediate step toward `#1213`): wrapping `W j` in `rerandomizeLWESolver (n j) (q j) (width j)`
removes the all-secret hypothesis at the cost of an additive `n κ · q κ / 2 ^ width κ`
rerandomization error per lifting round. -/
theorem classicalGapSVPFromLWE_no_prob_ge_avgLWE
    (n q m width precBits : ℕ → ℕ) (alphaSq : ℕ → ℚ) (k κ : ℕ) [NeZero (q κ)]
    {smoothBits : ℕ} (hsm : n κ ≤ smoothBits) (hq : 2 ≤ q κ)
    (B : Matrix (Fin (n κ)) (Fin (n κ)) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) (halphaSq : 0 < alphaSq κ) {γ δ_lwe : ℝ}
    (hγ : 16 * Real.sqrt (n κ) ≤ γ)
    (hγ_smooth : 16 * Real.sqrt (n κ) * Real.sqrt smoothBits ≤ Real.sqrt (alphaSq κ : ℝ) * γ)
    (hγ_q : 8 * (n κ : ℝ) * Real.sqrt (n κ) * Real.sqrt 2 ^ n κ *
        Real.sqrt ((precBits κ + Nat.clog 2 (n κ + 1) + 5 : ℕ) : ℝ) ≤
      Real.sqrt (alphaSq κ : ℝ) * (q κ : ℝ) * γ)
    (hno : GapSVP.IsNo γ (intLattice B) (Real.sqrt (dSq : ℝ)))
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ β ∈ Set.Icc (Real.sqrt (alphaSq κ : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq κ : ℝ)),
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
        (PMF.pi fun _ : Fin (m κ) =>
          discreteLWESample (q κ) s' (roundedGaussian (q κ) β)).bind fun X =>
          (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal) :
    1 - (k : ℝ) * (((2 * n κ - 1 : ℕ) : ℝ) *
          (δ_lwe + (n κ : ℝ) * (q κ : ℝ) / (2 : ℝ) ^ width κ + (m κ : ℝ) *
            (3 * (1 / 2 : ℝ) ^ smoothBits + 2 * (1 / 2 : ℝ) ^ precBits κ)) +
          (1 / 4 : ℝ) ^ n κ + 1 / (64 * ((k : ℝ) + 1))) ≤
      (ProbComp.eval (classicalGapSVPFromLWE q m alphaSq precBits k
        (fun j => rerandomizeLWESolver (n j) (q j) (width j) (W j))
        ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal :=
  classicalGapSVPFromLWE_no_prob_ge q m alphaSq precBits k κ hsm hq B hB hdSq halphaSq
    hγ hγ_smooth hγ_q hno (fun j => rerandomizeLWESolver (n j) (q j) (width j) (W j))
    fun s β hβ => succProb_rerandomizeLWESolver_ge s (roundedGaussian (q κ) β) (W κ) (hW β hβ)

/-! ### 4. Asymptotic Classical Hardness Corollaries under `GapSVP.WorstCaseHard` -/

private theorem two_thirds_correct_of_yes_no {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {γ d : ℝ}
    {μ : PMF Bool} (hγ : 1 ≤ γ)
    (hyes : GapSVP.IsYes (intLattice B) d → (2 / 3 : ℝ) ≤ (μ true).toReal)
    (hno : GapSVP.IsNo γ (intLattice B) d → (2 / 3 : ℝ) ≤ (μ false).toReal) :
    (2 / 3 : ℝ) ≤ (μ.toOuterMeasure {b | GapSVP.IsCorrect γ (intLattice B) d b}).toReal := by
  by_cases hy : GapSVP.IsYes (intLattice B) d
  · refine (hyes hy).trans (PMF.toOuterMeasure_apply_singleton μ true ▸
      Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ fun b hb =>
        ⟨fun _ => hb, fun hn => (GapSVP.not_isYes_and_isNo hγ _ d ⟨hy, hn⟩).elim⟩)
  · by_cases hn : GapSVP.IsNo γ (intLattice B) d
    · refine (hno hn).trans (PMF.toOuterMeasure_apply_singleton μ false ▸
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ fun b hb =>
          ⟨fun h => (hy h).elim, fun _ => hb⟩)
    · have huniv : {b | GapSVP.IsCorrect γ (intLattice B) d b} = Set.univ := by
        ext b
        simp [GapSVP.IsCorrect, hy, hn]
      rw [huniv, (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
      norm_num

private theorem four_trial_no_bound_ge_two_thirds {n q m precBits : ℕ}
    (hn4 : 4 ≤ n)
    (hbud : 64 * (n : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ precBits +
      (m : ℝ) * (3 * (1 / 2 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ precBits)) ≤ 1) :
    (2 / 3 : ℝ) ≤ 1 - ((4 : ℕ) : ℝ) * (((2 * n - 1 : ℕ) : ℝ) *
      (1 / (64 * (n : ℝ)) + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1 + precBits) +
        (m : ℝ) * (3 * (1 / 2 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ precBits)) +
      (1 / 4 : ℝ) ^ n + 1 / (64 * (((4 : ℕ) : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_div : (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr
      (by exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two q).le)
  have hrerand : (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1 + precBits) ≤
      (n : ℝ) * (1 / 2 : ℝ) ^ precBits := by
    have heq : (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1 + precBits) =
        ((q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1)) * ((n : ℝ) * (1 / 2 : ℝ) ^ precBits) := by
      rw [pow_add, one_div_pow]
      ring
    exact heq ▸ mul_le_of_le_one_left (by positivity) hq_div
  have hK_le : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.sub_le (2 * n) 1
  have h2 : ((2 * n - 1 : ℕ) : ℝ) *
      (1 / (64 * (n : ℝ)) + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 q + 1 + precBits) +
        (m : ℝ) * (3 * (1 / 2 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ precBits)) ≤ 1 / 16 := by
    calc _ ≤ (2 * (n : ℝ)) * (1 / (64 * (n : ℝ)) + (n : ℝ) * (1 / 2 : ℝ) ^ precBits +
          (m : ℝ) * (3 * (1 / 2 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ precBits)) := by gcongr
      _ = 1 / 32 + 1 / 32 * (64 * (n : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ precBits +
          (m : ℝ) * (3 * (1 / 2 : ℝ) ^ n + 2 * (1 / 2 : ℝ) ^ precBits))) := by
          field_simp [hn_pos.ne']
          ring
      _ ≤ 1 / 16 := by linarith [hbud]
  rw [Nat.cast_ofNat]
  linarith only [h2, (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn4).trans
    (by norm_num : (1 / 4 : ℝ) ^ 4 ≤ 1 / 256)]

private theorem lllGapSVPDecide_correct_small {n : ℕ} (hn3 : n ≤ 3)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (κ : ℕ) {dSq : ℚ} (hdSq : 0 < dSq)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : n ≠ 0 → 2 ≤ γ) :
    GapSVP.IsCorrect γ (intLattice B) (Real.sqrt (dSq : ℝ))
      (if n = 0 then true else LLL.lllGapSVPDecide ⟨κ, RowTable.ofMatrix B, dSq⟩) := by
  rcases n with _ | m
  · simp only [↓reduceIte]
    refine ⟨fun _ => rfl, fun hno => False.elim ?_⟩
    rw [show intLattice B = ⊥ from Submodule.eq_bot_of_subsingleton] at hno
    change γ * Real.sqrt (dSq : ℝ) < minimum (⊥ : Submodule ℤ _) at hno
    rw [minimum_bot] at hno
    linarith [mul_nonneg hγ0 (Real.sqrt_nonneg (dSq : ℝ))]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hpow : Real.sqrt 2 ^ m ≤ γ :=
      (pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) (by omega : m ≤ 2)).trans
        ((by rw [Real.sq_sqrt (by norm_num)] : Real.sqrt 2 ^ 2 ≤ 2).trans
          (hγ2 (Nat.succ_ne_zero m)))
    exact (LLL.isCorrect_lllGapSVPDecide hB κ hdSq.le).mono hpow (Real.sqrt_nonneg _)

private theorem eventually_four_le_of_worstCaseHard
    {n : ℕ → ℕ} {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hhard : GapSVP.WorstCaseHard n γ)
    (hα : ∀ᶠ κ in atTop, 0 < alphaSq κ ∧ alphaSq κ ≤ 1)
    (hγ_bound : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ Real.sqrt (alphaSq κ : ℝ) * γ κ) :
    ∀ᶠ κ in atTop, 4 ≤ n κ := by
  by_contra hnot4
  rw [Filter.not_eventually] at hnot4
  let A : GapSVPInput → ProbComp Bool := fun inp =>
    pure (if inp.basisB.numRows = 0 then true else LLL.lllGapSVPDecide inp)
  have hA_pt : IsPPTOn GapSVPInput.enc encBool A := by
    have _ := LLL.computableInPolyTime_lllGapSVPDecide
    realize_ppt [A]
  refine hhard.2 A hA_pt ((hnot4.and_eventually (hα.and (hγ_bound.and hhard.1))).mono ?_)
  rintro κ ⟨hn3, ⟨hα0, hα1⟩, hγb, hγ1⟩ B hB dSq hdSq
  have hsqrt_α : Real.sqrt (alphaSq κ : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast hα1)
  have hcorr := lllGapSVPDecide_correct_small (by omega : n κ ≤ 3) hB κ hdSq
    (zero_le_one.trans hγ1) fun hne => by
      have hn1 : (1 : ℝ) ≤ (n κ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)
      nlinarith [Real.sqrt_pos.mpr (Rat.cast_pos.mpr hα0)]
  have hmem : GapSVP.IsCorrect (γ κ) (intLattice B) (Real.sqrt (dSq : ℝ))
      (if (RowTable.ofMatrix B).numRows = 0 then true
       else LLL.lllGapSVPDecide ⟨κ, RowTable.ofMatrix B, dSq⟩) := by
    by_cases h0 : n κ = 0
    · simpa only [RowTable.numRows_ofMatrix, h0, ↓reduceIte] using hcorr
    · simpa only [RowTable.numRows_ofMatrix, h0, ↓reduceIte] using hcorr
  change (2 / 3 : ℝ) ≤ ((PMF.pure (if (RowTable.ofMatrix B).numRows = 0 then true
      else LLL.lllGapSVPDecide ⟨κ, RowTable.ofMatrix B, dSq⟩)).toOuterMeasure
        {b | GapSVP.IsCorrect (γ κ) (intLattice B) (Real.sqrt (dSq : ℝ)) b}).toReal
  rw [PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
  simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
  norm_num

/-- Asymptotic classical `GapSVP`-to-search-LWE corollary (intermediate step toward `#1213`; not
registered in `CslibFrontierResults/`). Assuming `GapSVP.WorstCaseHard n γ`, unary-polytime
`n, m, precBits`, binary-polytime `q` and `alphaSq`, and eventually `0 < alphaSq κ ≤ 1`,
`16 n κ ≤ √(alphaSq κ) · γ κ`, the exponential-modulus bound
`√(n κ) · (√2)^{n κ} · √(precBits κ + Nat.clog 2 (n κ + 1) + 5) ≤ 2 · q κ`, and the truncation
budget `64 n κ · (n κ · 2^{-precBits κ} + m κ · (3 · 2^{-n κ} + 2 · 2^{-precBits κ})) ≤ 1`
(from which `4 ≤ n κ` via `LLL.lllGapSVPDecide` and `2 ≤ q κ` follow), no strict-PPT solver `W`
recovers a uniform secret from `m κ` rounded-Gaussian search-LWE samples with probability at least
`1 - 1 / (64 n κ)` across all `β ∈ [√(alphaSq κ) / √2, √(alphaSq κ)]` for infinitely many `κ`. -/
theorem not_frequently_avgSearchLWE_of_gapSVP_worstCaseHard
    {n q m precBits : ℕ → ℕ} [∀ κ, NeZero (q κ)] {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hhard : GapSVP.WorstCaseHard n γ)
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (halphaSq_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hprecBits_pt : ComputableInPolyTime precBits encUnary encUnary)
    (hα : ∀ᶠ κ in atTop, 0 < alphaSq κ ∧ alphaSq κ ≤ 1)
    (hγ_bound : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ Real.sqrt (alphaSq κ : ℝ) * γ κ)
    (hq_bound : ∀ᶠ κ in atTop,
      Real.sqrt (n κ) * Real.sqrt 2 ^ n κ *
          Real.sqrt ((precBits κ + Nat.clog 2 (n κ + 1) + 5 : ℕ) : ℝ) ≤ 2 * (q κ : ℝ))
    (hbudget : ∀ᶠ κ in atTop,
      64 * (n κ : ℝ) * ((n κ : ℝ) * (1 / 2 : ℝ) ^ precBits κ +
        (m κ : ℝ) * (3 * (1 / 2 : ℝ) ^ n κ + 2 * (1 / 2 : ℝ) ^ precBits κ)) ≤ 1)
    (W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW_pt : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    ¬ ∃ᶠ κ in atTop,
      ∀ β ∈ Set.Icc (Real.sqrt (alphaSq κ : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq κ : ℝ)),
        1 - 1 / (64 * (n κ : ℝ)) ≤
          (((PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))).bind fun s' =>
            (PMF.pi fun _ : Fin (m κ) =>
              discreteLWESample (q κ) s' (roundedGaussian (q κ) β)).bind fun X =>
              (ProbComp.eval (W κ (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
                decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s' j)) true).toReal :=
  by
  let width : ℕ → ℕ := fun κ => Nat.log 2 (q κ) + 1 + precBits κ
  have hwidth_pt : ComputableInPolyTime width encUnary encUnary := by
    have _ := binary_log_two
    realize_ppt [width]
  let W' := fun j => rerandomizeLWESolver (n j) (q j) (width j) (W j)
  have hW'_pt := isPPTOn_rerandomizeLWESolver hn_pt hq_pt hwidth_pt hW_pt
  have hA_pt := isPPTOn_classicalGapSVPFromLWE hq_pt hm_pt halphaSq_pt hprecBits_pt (const 4)
    (W := W') hW'_pt
  intro hfreq
  refine hhard.2 _ hA_pt ((hfreq.and_eventually ((eventually_four_le_of_worstCaseHard hhard hα
    hγ_bound).and (hα.and (hγ_bound.and (hq_bound.and (hbudget.and hhard.1)))))).mono ?_)
  rintro κ ⟨hWκ, hnκ, ⟨hα0, hα1⟩, hγb, hqb, hbud, hγ1⟩ B hB dSq hdSq
  have hn1 : 1 ≤ n κ := by omega
  refine two_thirds_correct_of_yes_no hγ1 (fun hyes => ?_) (fun hno => ?_)
  · have hy := classicalGapSVPFromLWE_yes_prob_ge q m alphaSq precBits 4 κ W' hn1 B hB hdSq hyes
    linarith [show (2 / 3 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]
  · have hn_pos : (0 : ℝ) < (n κ : ℝ) := Nat.cast_pos.mpr hn1
    have hqκ : 2 ≤ q κ := by
      have hs2 : 2 ≤ Real.sqrt (n κ) := (Real.sqrt_sq (by norm_num)).symm.trans_le
        (Real.sqrt_le_sqrt (by exact_mod_cast hnκ))
      have hp4 : 4 ≤ Real.sqrt 2 ^ n κ := by
        have h4 : (4 : ℝ) = Real.sqrt 2 ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
          norm_num
        exact h4.symm ▸ pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num)) hnκ
      have hs1 : 1 ≤ Real.sqrt ((precBits κ + Nat.clog 2 (n κ + 1) + 5 : ℕ) : ℝ) :=
        Real.one_le_sqrt.mpr
          (by exact_mod_cast (by omega : 1 ≤ precBits κ + Nat.clog 2 (n κ + 1) + 5))
      exact_mod_cast (by
        nlinarith [mul_le_mul hs2 hp4 zero_le_four (by positivity), hqb] : (2 : ℝ) ≤ (q κ : ℝ))
    have hsqrt_n : Real.sqrt (n κ) ≤ (n κ : ℝ) := Real.sqrt_le_iff.mpr
      ⟨hn_pos.le, by nlinarith [show (1 : ℝ) ≤ n κ from by exact_mod_cast hn1]⟩
    have hsqrt_α_le : Real.sqrt (alphaSq κ : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast hα1)
    have hγ16 : 16 * Real.sqrt (n κ) ≤ γ κ := by
      nlinarith [zero_le_one.trans hγ1, Real.sqrt_nonneg (alphaSq κ)]
    have hγ_sm : 16 * Real.sqrt (n κ) * Real.sqrt (n κ) ≤ Real.sqrt (alphaSq κ : ℝ) * γ κ := by
      rwa [mul_assoc, Real.mul_self_sqrt hn_pos.le]
    have hγ_q : 8 * (n κ : ℝ) * Real.sqrt (n κ) * Real.sqrt 2 ^ n κ *
        Real.sqrt ((precBits κ + Nat.clog 2 (n κ + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt (alphaSq κ : ℝ) * (q κ : ℝ) * γ κ := by
      have h1 := mul_le_mul_of_nonneg_left hqb (by positivity : 0 ≤ 8 * (n κ : ℝ))
      have h2 := mul_le_mul_of_nonneg_right hγb (Nat.cast_nonneg (q κ))
      linarith only [h1, h2]
    exact (four_trial_no_bound_ge_two_thirds hnκ hbud).trans
      (classicalGapSVPFromLWE_no_prob_ge_avgLWE n q m width precBits alphaSq 4 κ
        le_rfl hqκ B hB hdSq hα0 hγ16 hγ_sm hγ_q hno W hWκ)

/-- Specialization of `not_frequently_avgSearchLWE_of_gapSVP_worstCaseHard` to word-level
prime-modulus `PrimeLWE.searchGame` solvers (`IsPPT encBits`), composing with
`wordSolverToListSolver` (intermediate step toward `#1213`). -/
theorem not_frequently_primeSearchLWE_of_gapSVP_worstCaseHard
    {n q m precBits : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (q κ))] {alphaSq : ℕ → ℚ} {γ : ℕ → ℝ}
    (hhard : GapSVP.WorstCaseHard n γ)
    (hn_pt : ComputableInPolyTime n encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (halphaSq_pt : ComputableInPolyTime alphaSq encUnary encRat)
    (hprecBits_pt : ComputableInPolyTime precBits encUnary encUnary)
    (hα : ∀ᶠ κ in atTop, 0 < alphaSq κ ∧ alphaSq κ ≤ 1)
    (hγ_bound : ∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ Real.sqrt (alphaSq κ : ℝ) * γ κ)
    (hq_bound : ∀ᶠ κ in atTop,
      Real.sqrt (n κ) * Real.sqrt 2 ^ n κ *
          Real.sqrt ((precBits κ + Nat.clog 2 (n κ + 1) + 5 : ℕ) : ℝ) ≤ 2 * (q κ : ℝ))
    (hbudget : ∀ᶠ κ in atTop,
      64 * (n κ : ℝ) * ((n κ : ℝ) * (1 / 2 : ℝ) ^ precBits κ +
        (m κ : ℝ) * (3 * (1 / 2 : ℝ) ^ n κ + 2 * (1 / 2 : ℝ) ^ precBits κ)) ≤ 1)
    (W : ℕ → List Bool → ProbComp (List Bool)) (hW_pt : IsPPT encBits W) :
    ¬ ∃ᶠ κ in atTop,
      ∀ β ∈ Set.Icc (Real.sqrt (alphaSq κ : ℝ) / Real.sqrt 2) (Real.sqrt (alphaSq κ : ℝ)),
        1 - 1 / (64 * (n κ : ℝ)) ≤
          (Game.succProbability
            (PrimeLWE.searchGame (n κ) (m κ) (q κ) (roundedGaussian (q κ) β) (W κ)) : ℝ) := by
  intro hfreq
  refine not_frequently_avgSearchLWE_of_gapSVP_worstCaseHard hhard hn_pt hq_pt hm_pt halphaSq_pt
    hprecBits_pt hα hγ_bound hq_bound hbudget (fun κ => wordSolverToListSolver (q κ) (W κ))
    (isPPTOn_wordSolverToListSolver hq_pt hW_pt.on) ?_
  exact hfreq.mono fun κ hκ β hβ =>
    (hκ β hβ).trans (succProb_wordSolverToListSolver_ge_primeSearchGame (roundedGaussian (q κ) β)
      (W κ))

end Cslib.Crypto

end

/-! ### 5. Unconditional Non-Vacuity and Boundary Witnesses -/

section Witnesses

open Cslib Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.Probability Cslib.ProbComp
open Filter ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped _root_.Matrix

private lemma minimum_negTwoZ :
    ZLattice.minimum (intLattice !![(-2 : ℤ)]) = 2 := by
  set B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
  have hc_mem : intCol B 0 ∈ intLattice B := Submodule.subset_span ⟨0, rfl⟩
  have hc_norm : ‖intCol B 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [intCol, B]
  have hc_ne : intCol B 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc_norm
    norm_num at hc_norm
  have hL_ne : intLattice B ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_, hc_mem, hc_ne⟩
  refine le_antisymm (hc_norm ▸ minimum_le_norm hc_mem hc_ne) ((le_minimum_iff hL_ne).mpr ?_)
  intro v hv hv0
  obtain ⟨k, rfl⟩ := (mem_intLattice_iff B v).mp hv
  have hk : k 0 ≠ 0 := by
    intro h0
    apply hv0
    have hk0 : k = 0 := funext fun i => by rw [Fin.eq_zero i, h0, Pi.zero_apply]
    ext i
    simp [hk0]
  have hksq : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |k 0| := Int.one_le_abs hk
    exact_mod_cast (by nlinarith [sq_abs (k 0)] : (1 : ℤ) ≤ k 0 ^ 2)
  have hnsq : ‖toVecℤ (B *ᵥ k)‖ ^ 2 = 4 * (k 0 : ℝ) ^ 2 := by
    have h00 : B 0 0 = -2 := rfl
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, toVecℤ, Matrix.mulVec, dotProduct, h00,
      Real.norm_eq_abs, sq_abs, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring
  nlinarith [norm_nonneg (toVecℤ (B *ᵥ k))]

-- Unconditional strict-PPT witnesses for `classicalGapSVPFromLWE` (and transitively
-- `classicalPrimalBDDFromLWE`) with both a constant solver wrapped in `rerandomizeLWESolver` and
-- an input-reading `wordSolverToListSolver`.
private example :
    IsPPTOn GapSVPInput.enc encBool
      (classicalGapSVPFromLWE (fun _ => 2) (fun _ => 1) (fun _ => 1 / 256) (fun _ => 10) 4
        (fun _ => rerandomizeLWESolver 1 2 8 (fun _ => pure [0]))) ∧
    IsPPTOn GapSVPInput.enc encBool
      (classicalGapSVPFromLWE (fun _ => 5) (fun _ => 3) (fun _ => 1 / 256) (fun _ => 10) 4
        (fun _ => rerandomizeLWESolver 1 5 4
          (wordSolverToListSolver 5 (fun w => pure (w.take 4))))) := by
  constructor
  · have hW : IsPPTOn (encProd encUnary encLWESamples) (encList encIntBin) (fun _ => pure [0]) :=
      (const ([0] : List ℤ)).isPPTOn
    have hrerand := isPPTOn_rerandomizeLWESolver (W := fun _ _ => pure [0])
      (const 1) (const 2) (const 8) hW
    exact isPPTOn_classicalGapSVPFromLWE (k := fun _ => 4)
      (W := fun _ => rerandomizeLWESolver 1 2 8 (fun _ => pure [0]))
      (const 2) (const 1) (const (1 / 256 : ℚ)) (const 10) (const 4) hrerand
  · have hword : IsPPTOn (encProd encUnary encBits) encBits (fun p => pure (p.2.take 4)) :=
      (by realize_ppt : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take 4)
        (encProd encUnary encBits) encBits).isPPTOn
    have hlist := isPPTOn_wordSolverToListSolver (W := fun _ w => pure (w.take 4))
      (const 5) hword
    have hrerand := isPPTOn_rerandomizeLWESolver
      (W := fun _ => wordSolverToListSolver 5 (fun w => pure (w.take 4)))
      (const 1) (const 5) (const 4) hlist
    exact isPPTOn_classicalGapSVPFromLWE (k := fun _ => 4)
      (W := fun _ => rerandomizeLWESolver 1 5 4
        (wordSolverToListSolver 5 (fun w => pure (w.take 4))))
      (const 5) (const 3) (const (1 / 256 : ℚ)) (const 10) (const 4) hrerand

private lemma constZero_lwe_succProb (β : ℝ) :
    1 - (1 / 2 : ℝ) ≤ (((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
      (PMF.pi fun _ : Fin 1 => discreteLWESample 2 s' (roundedGaussian 2 β)).bind fun _ =>
        (ProbComp.eval (pure ([0] : List ℤ))).map fun raw =>
          decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true).toReal := by
  have hge : PMF.uniformOfFintype (Fin 1 → ZMod 2) 0 ≤
      ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun s' =>
        (PMF.pi fun _ : Fin 1 => discreteLWESample 2 s' (roundedGaussian 2 β)).bind fun _ =>
          (ProbComp.eval (pure ([0] : List ℤ))).map fun raw =>
            decide (∀ j : Fin 1, (raw.getD j.val 0 : ZMod 2) = s' j)) true := by
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : Fin 1 → ZMod 2))
    simp [PMF.bind_const]
  have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
  have hu : (PMF.uniformOfFintype (Fin 1 → ZMod 2) 0).toReal = 1 / 2 := by
    simp [PMF.uniformOfFintype_apply]
  linarith

-- Unconditional concrete YES (`≥ 3 / 4` at `k = 4`) and NO (`> 1 / 5` at `k = 1`) witness on the
-- negative-determinant lattice `(-2)ℤ` (`det B = -2`) using the concrete constant solver
-- `W _ = pure [0]` (`δ_lwe = 1 / 2` on a uniform secret), demonstrating joint satisfiability of
-- all hypotheses with zero assumed oracle.
private example :
    let W := fun _ => rerandomizeLWESolver 1 2 8 (fun _ => pure [0])
    (3 / 4 : ℝ) ≤ (ProbComp.eval (classicalGapSVPFromLWE (fun _ => 2) (fun _ => 1)
        (fun _ => 1 / 256) (fun _ => 10) 4 W ⟨0, RowTable.ofMatrix !![(-2 : ℤ)], 4⟩) true).toReal ∧
    (1 / 5 : ℝ) < (ProbComp.eval (classicalGapSVPFromLWE (fun _ => 2) (fun _ => 1)
        (fun _ => 1 / 256) (fun _ => 10) 1 W
        ⟨0, RowTable.ofMatrix !![(-2 : ℤ)], 1 / 100000000⟩) false).toReal := by
  let B : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
  let W : ℕ → List (List ℕ × ℕ) → ProbComp (List ℤ) :=
    fun _ => rerandomizeLWESolver 1 2 8 (fun _ => pure [0])
  have hB : B.det ≠ 0 := by decide
  constructor
  · have hyes : GapSVP.IsYes (intLattice B) (Real.sqrt ((4 : ℚ) : ℝ)) := by
      unfold GapSVP.IsYes
      rw [minimum_negTwoZ, show ((4 : ℚ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h := classicalGapSVPFromLWE_yes_prob_ge (fun _ => 2) (fun _ => 1) (fun _ => 1 / 256)
      (fun _ => 10) 4 0 W le_rfl B hB (by norm_num : (0 : ℚ) < 4) hyes
    linarith [show (3 / 4 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]
  · have hd : Real.sqrt ((1 / 100000000 : ℚ) : ℝ) = 1 / 10000 := by
      rw [show ((1 / 100000000 : ℚ) : ℝ) = (1 / 10000 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h256 : Real.sqrt ((1 / 256 : ℚ) : ℝ) = 1 / 16 := by
      rw [show ((1 / 256 : ℚ) : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hno : GapSVP.IsNo 10000 (intLattice B) (Real.sqrt ((1 / 100000000 : ℚ) : ℝ)) := by
      unfold GapSVP.IsNo
      rw [minimum_negTwoZ, hd]
      norm_num
    have hclog : Nat.clog 2 2 = 1 := by decide
    have h16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
      rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq10 : Real.sqrt 10 ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsm_ok : 16 * Real.sqrt ((1 : ℕ) : ℝ) * Real.sqrt ((10 : ℕ) : ℝ) ≤
        Real.sqrt ((1 / 256 : ℚ) : ℝ) * 10000 := by
      rw [h256]
      norm_num
      linarith
    have hq_ok : 8 * ((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ) * Real.sqrt 2 ^ (1 : ℕ) *
        Real.sqrt ((10 + Nat.clog 2 (1 + 1) + 5 : ℕ) : ℝ) ≤
        Real.sqrt ((1 / 256 : ℚ) : ℝ) * ((2 : ℕ) : ℝ) * 10000 := by
      rw [h256, show 1 + 1 = 2 from rfl, hclog, show 10 + 1 + 5 = 16 from rfl, h16]
      norm_num
      linarith
    have hprob := classicalGapSVPFromLWE_no_prob_ge_avgLWE (fun _ => 1) (fun _ => 2) (fun _ => 1)
      (fun _ => 8) (fun _ => 10) (fun _ => 1 / 256) 1 0 (smoothBits := 10) (by omega)
      le_rfl B hB (by norm_num) (by norm_num) (γ := 10000) (δ_lwe := 1 / 2)
      (by norm_num) hsm_ok hq_ok hno (fun _ _ => pure ([0] : List ℤ))
      (fun β _ => constZero_lwe_succProb β)
    norm_num at hprob ⊢
    linarith

-- Boundary `n = 0` witness: the empty `0 × 0` identity basis is nonsingular with `λ₁(⊥) = 0`, so
-- `GapSVP.IsYes` holds while `GapSVP.IsNo` fails, and `classicalPrimalBDDFromLWE` returns `[]`
-- almost surely (outside the `1 ≤ n` guard of `classicalGapSVPFromLWE_yes_prob_ge`).
private example :
    let B : Matrix (Fin 0) (Fin 0) ℤ := 1
    B.det = 1 ∧ GapSVP.IsYes (intLattice B) 1 ∧ ¬ GapSVP.IsNo 1 (intLattice B) 1 ∧
      ProbComp.eval (classicalPrimalBDDFromLWE 2 1 (1 / 256) 10 (fun _ => pure [])
        ⟨0, RowTable.ofMatrix B, [], 1⟩) [] = 1 := by
  let B : Matrix (Fin 0) (Fin 0) ℤ := 1
  have hbot : intLattice B = ⊥ := Submodule.eq_bot_of_subsingleton
  refine ⟨by simp, ?_, ?_, ?_⟩
  · unfold GapSVP.IsYes
    rw [hbot, minimum_bot]
    norm_num
  · unfold GapSVP.IsNo
    rw [hbot, minimum_bot]
    norm_num
  · unfold classicalPrimalBDDFromLWE
    simp

private lemma mul_sq_le_two_pow {c k₀ : ℕ} (hk₀ : 3 ≤ k₀) (hbase : c * k₀ ^ 2 ≤ 2 ^ k₀) :
    ∀ k : ℕ, k₀ ≤ k → c * k ^ 2 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
    have hstep : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    have hmul : c * (m + 1) ^ 2 ≤ 2 * (c * m ^ 2) := by
      calc c * (m + 1) ^ 2 ≤ c * (2 * m ^ 2) := Nat.mul_le_mul_left c hstep
        _ = 2 * (c * m ^ 2) := by ring
    rw [pow_succ' 2 m]
    exact hmul.trans (Nat.mul_le_mul_left 2 ih)

-- Simultaneous satisfiability of every asymptotic parameter hypothesis of
-- `not_frequently_avgSearchLWE_of_gapSVP_worstCaseHard` in the Peikert exponential-modulus regime
-- (`n κ = κ`, `m κ = κ`, `q κ = 2 ^ κ`, `α = 1 / κ`, `precBits κ = κ`, `γ κ = 16 * κ ^ 2`).
private example :
    let n : ℕ → ℕ := id
    let q : ℕ → ℕ := fun κ => 2 ^ κ
    let alphaSq : ℕ → ℚ := fun κ => 1 / (κ : ℚ) ^ 2
    let γ : ℕ → ℝ := fun κ => 16 * (κ : ℝ) ^ 2
    ComputableInPolyTime n encUnary encUnary ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime alphaSq encUnary encRat ∧
    (∀ᶠ κ in atTop, 0 < alphaSq κ ∧ alphaSq κ ≤ 1) ∧
    (∀ᶠ κ in atTop, 16 * (n κ : ℝ) ≤ Real.sqrt (alphaSq κ : ℝ) * γ κ) ∧
    (∀ᶠ κ in atTop, Real.sqrt (n κ) * Real.sqrt 2 ^ n κ *
      Real.sqrt ((n κ + Nat.clog 2 (n κ + 1) + 5 : ℕ) : ℝ) ≤ 2 * (q κ : ℝ)) ∧
    (∀ᶠ κ in atTop, 64 * (n κ : ℝ) * ((n κ : ℝ) * (1 / 2 : ℝ) ^ n κ +
      (n κ : ℝ) * (3 * (1 / 2 : ℝ) ^ n κ + 2 * (1 / 2 : ℝ) ^ n κ)) ≤ 1) := by
  refine ⟨id' (encIn := encUnary), binary_two_pow,
    rat_div' (const 1)
      (rat_pow' (rat_natCast.comp (unary_to_binary.comp (id' (encIn := encUnary)))) (const 2)),
    (eventually_ge_atTop 1).mono fun κ hκ => ?_,
    (eventually_ge_atTop 1).mono fun κ hκ => ?_,
    (eventually_ge_atTop 4).mono fun κ hκ => ?_,
    (eventually_ge_atTop 18).mono fun κ hκ => ?_⟩
  · have hk : (1 : ℚ) ≤ (κ : ℚ) := by exact_mod_cast hκ
    exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
  · have hk_ne : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_sq (Nat.cast_nonneg κ)]
    simp only [id_eq]
    field_simp [hk_ne]
    ring_nf
    exact le_rfl
  · have hclog : Nat.clog 2 (κ + 1) ≤ κ :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr Nat.lt_two_pow_self
    have h1 : κ + Nat.clog 2 (κ + 1) + 5 ≤ 4 * κ := by omega
    have h2 : κ ^ 2 ≤ 2 ^ κ := by
      simpa only [one_mul] using mul_sq_le_two_pow (c := 1) (k₀ := 4) (by omega) (by norm_num) κ hκ
    have hpow : (Real.sqrt 2 ^ κ) ^ 2 = (2 : ℝ) ^ κ := by
      rw [← pow_mul, mul_comm κ 2, pow_mul, Real.sq_sqrt (by norm_num)]
    apply le_of_sq_le_sq _ (by positivity)
    simp only [id_eq, mul_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.sq_sqrt (Nat.cast_nonneg κ), hpow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcast : (κ : ℝ) * ((κ + Nat.clog 2 (κ + 1) + 5 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ κ := by
      exact_mod_cast (by nlinarith : κ * (κ + Nat.clog 2 (κ + 1) + 5) ≤ 4 * 2 ^ κ)
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) κ]
  · have hcast : 384 * (κ : ℝ) ^ 2 ≤ (2 : ℝ) ^ κ := by
      exact_mod_cast mul_sq_le_two_pow (c := 384) (k₀ := 18) (by omega) (by norm_num) κ hκ
    simp only [id_eq, one_div_pow]
    rw [show 64 * (κ : ℝ) * ((κ : ℝ) * (1 / (2 : ℝ) ^ κ) +
        (κ : ℝ) * (3 * (1 / (2 : ℝ) ^ κ) + 2 * (1 / (2 : ℝ) ^ κ))) =
        (384 * (κ : ℝ) ^ 2) / (2 : ℝ) ^ κ by ring, div_le_one (by positivity)]
    exact hcast

end Witnesses
