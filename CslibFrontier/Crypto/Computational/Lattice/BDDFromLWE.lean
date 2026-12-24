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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.Lattice.BDD
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPFromBDD
public import CslibFrontier.Crypto.Computational.Lattice.QAdicLift
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.LWE.NormalForm
import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Finiteness
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Classical Dual-Lattice `BDD` from Rounded Search-LWE (Step toward `#1213`)

**Unregistered finite-parameter intermediate step toward `#1213`** (after `[Regev2009]`, composing
the rounded single-sample closeness step of `RegevSample.lean` with the finite-round strict-PPT
`q`-adic coordinate-lifting step `qAdicLiftProb` of `QAdicLift.lean`; `#1213` remains open and no
`CslibFrontierResults/` registration is claimed).

This module does **not** prove Regev's full worst-case to average-case reduction for `#1213`.
Specifically, it leaves open:

* constructing a concrete `ProbComp` sampler realizing `regevSampleRounded` (e.g., from a
  `ProbComp` lattice discrete-Gaussian sampler `D_{L, r}` and finite-precision 1-D Gaussian
  rounding); here `samp` is a caller-supplied `ProbComp` program together with an explicit
  per-sample half-`L¹` discrepancy `δ_samp` (accompanied by an idealized `PMF`-level corollary at
  `δ_samp = 0`);
* the quantum discrete-Gaussian sampling step, iterative `DGS` bootstrapping, and the asymptotic
  quantum `GapSVP` / `SIVP` reduction of `[Regev2009]`.

## Scope and compatibility

Given a nonsingular primal integer basis `B ∈ ℤ^{n × n}` generating `L = intLattice B`, the
reduction targets the inner-product dual lattice `L* = dualSubmodule (innerₗ _) L`, spanned by the
columns of `(B⁻¹)ᵀ` (`dualLatticeVec B`). It accepts `BDDInput` from `GapSVPFromBDD.lean` (storing
the primal basis `basisB`, rational target `target`, and exact rational squared distance bound
`distSq`), computes `(B⁻¹)ᵀ` internally via `BareissElimination.ratSolve` (`intTableDualBasis`),
and computes an explicit logarithmic round count `K = dualLiftRounds basisB distSq` automatically
from the squared Frobenius norm of `basisB` and `distSq`. Because dual lattice vectors lie in
`ℚⁿ` rather than `ℤⁿ`, `bddFromLWE` returns integer dual-basis coordinates `c₀ : List ℤ` encoding
`dualLatticeVec B c₀ ∈ L*` (whereas `GapSVPFromBDD` consumes a primal `BDD` solver returning
`ℤⁿ` vectors in `intLattice B`).

## Main definitions

* `Cslib.Crypto.intLatticeBasis`, `Cslib.Crypto.dualLatticeVec`: canonical `ℤ`-basis of
  `intLattice B` from the columns of `B`, and dual lattice vector `(B⁻¹)ᵀ *ᵥ c`.
* `Cslib.Crypto.encLWESample`, `Cslib.Crypto.encLWESamples`, `Cslib.Crypto.lweSampleToList`:
  framed binary encodings (`encProd (encList encNat) encNat` and its `encList`) and canonical
  least-nonnegative residue list conversion for typed discrete LWE samples.
* `Cslib.Crypto.regevModQOracle`: computable single-round `CVP^(q)` oracle drawing `m` independent
  samples from `samp t` and invoking a search-LWE solver `W`.
* `Cslib.Crypto.shiftLWESamples`, `Cslib.Crypto.rerandomizeLWESolver`: secret-rerandomization
  wrapper for arbitrary modulus `q` using `ProbComp.sampleModNat width q` (reduces arbitrary fixed
  secrets to a uniform secret).
* `Cslib.Crypto.wordSolverToListSolver`: adapter converting a word-level prime-modulus search-LWE
  solver (`PrimeLWE.searchGame`) to the `List (List ℕ × ℕ)` batch interface.
* `Cslib.Crypto.intTableDualBasis`, `Cslib.Crypto.intTableFrobSq`,
  `Cslib.Crypto.dualLiftRounds`: computable dual-basis inversion via `ratSolve`, squared Frobenius
  norm, and automatic logarithmic lifting round count `K`.
* `Cslib.Crypto.bddFromLWE`: computable `ProbComp (List ℤ)` finite-parameter dual-lattice `BDD`
  reduction composing `qAdicLiftProb`, `regevModQOracle`, `intTableDualBasis`, and
  `dualLiftRounds`.

## Main results

* `Cslib.Crypto.dualLatticeVec_mem_dual`, `Cslib.Crypto.dualLatticeVec_injective`,
  `Cslib.Crypto.existsUnique_dualLatticeVec_of_mem_dual`,
  `Cslib.Crypto.dualSecret_intLatticeBasis`: bijective bridge between `c : Fin n → ℤ` and
  `(intLattice B)*`, identifying `ZLattice.dualSecret` with `c mod q`.
* `Cslib.Crypto.smoothingParameter_regev_le`, `Cslib.Crypto.regevNoiseWidth_mem_Icc`: parameter
  conversion discharging `closeTo_regevSampleRounded_pi`'s smoothing inequality and placing the
  effective rounded-Gaussian noise width `β` in `[α / √2, α]` for `α' = α / √2`.
* `Cslib.Crypto.closeTo_eval_replicate_regevSampleRounded`,
  `Cslib.Crypto.idealRegevModQ_succProb_ge`, `Cslib.Crypto.regevModQOracle_succProb_ge`,
  `Cslib.Crypto.isPPTOn_regevModQOracle`: `m`-sample closeness (`m * (3 * ε + δ_samp)`), idealized
  `PMF` (`δ_samp = 0`) and `ProbComp` single-round success bounds, and strict-PPT certificate.
* `Cslib.Crypto.isPPTOn_rerandomizeLWESolver`, `Cslib.Crypto.succProb_rerandomizeLWESolver_ge`,
  `Cslib.Crypto.isPPTOn_wordSolverToListSolver`,
  `Cslib.Crypto.succProb_wordSolverToListSolver_ge_primeSearchGame`: strict-PPT secret
  rerandomization (error `n * q / 2 ^ width`, arbitrary `q ≥ 1`) and `PrimeLWE.searchGame` bridge.
* `Cslib.Crypto.intTableDualBasis_ofMatrix`, `Cslib.Crypto.abs_transpose_mulVec_le`,
  `Cslib.Crypto.intTableFrobSq_ofMatrix_eq_sum_norm_sq`, `Cslib.Crypto.dualLiftRounds_lt_half`:
  exact dual-basis inversion, Frobenius column-norm sum, and Cauchy–Schwarz discharge of
  `QAdicLift`'s final-rounding bound.
* `Cslib.Crypto.isPPTOn_bddFromLWE`, `Cslib.Crypto.bddFromLWE_succProb_ge`,
  `Cslib.Crypto.bddFromLWE_isSolution_prob_ge`, `Cslib.Crypto.bddFromLWE_avgLWE_succProb_ge`:
  unconditional strict-PPT certificate and finite-parameter `BDD` recovery bounds for both
  all-secret and uniform-secret rounded search-LWE solvers (covering `β ∈ [α / √2, α]`).

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009], JACM 56(6) (2009), Article 34 (background for the classical
  dual-lattice `BDD`-from-LWE reduction using `q`-adic lifting and the Lemma 3.11 / §4 rounded
  sample step in `RegevSample.lean`; internal page locators for the `BDD` assembly were not
  separately verified against the primary PDF).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Module ProbabilityTheory Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime ZLattice
open scoped BigOperators ENNReal NNReal _root_.Matrix RealInnerProductSpace
open scoped BDDInput IntTable RatTable LinearSystemInput LinearSolveResult

/-! ### 1. Primal `ℤ`-Basis of `intLattice B` and Dual-Lattice `dualSecret` Bridge -/

section LatticeBridge

variable {n : ℕ}

private theorem sum_intCol_eq_toVecℤ (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n → ℤ) :
    (∑ j : Fin n, k j • intCol B j) = toVecℤ (B *ᵥ k) := by
  ext i
  simp [intCol, Matrix.mulVec, dotProduct, mul_comm]

private theorem intCol_linearIndependent {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    LinearIndependent ℤ
      (fun j : Fin n => (⟨intCol B j, Submodule.subset_span ⟨j, rfl⟩⟩ : intLattice B)) := by
  rw [Fintype.linearIndependent_iff]
  intro k hk j
  have hval : toVecℤ (B *ᵥ k) = 0 := by
    rw [← sum_intCol_eq_toVecℤ]
    simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using
      congrArg Subtype.val hk
  have hmul : (matR B) *ᵥ (fun i => (k i : ℝ)) = 0 := by
    rw [← ofLp_toVecℤ_mulVec, hval]
    rfl
  have hk0 : (fun i => (k i : ℝ)) = 0 := by
    rw [← Matrix.one_mulVec (fun i => (k i : ℝ)), ← matR_inv_mul hB, ← Matrix.mulVec_mulVec,
      hmul, Matrix.mulVec_zero]
  exact Int.cast_eq_zero.mp (congrFun hk0 j)

private theorem intCol_span_top (B : Matrix (Fin n) (Fin n) ℤ) :
    ⊤ ≤ Submodule.span ℤ (Set.range fun j : Fin n =>
      (⟨intCol B j, Submodule.subset_span ⟨j, rfl⟩⟩ : intLattice B)) := by
  rintro ⟨x, hx⟩ _
  obtain ⟨k, rfl⟩ := (mem_intLattice_iff B x).mp hx
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨k, Subtype.ext ?_⟩
  simpa only [Submodule.coe_sum, SetLike.val_smul] using sum_intCol_eq_toVecℤ B k

/-- Canonical `ℤ`-basis of `intLattice B` formed by the columns of a nonsingular integer matrix
`B : Matrix (Fin n) (Fin n) ℤ`. -/
noncomputable def intLatticeBasis (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) :
    Module.Basis (Fin n) ℤ (intLattice B) :=
  Module.Basis.mk (intCol_linearIndependent hB) (intCol_span_top B)

/-- The `j`-th basis vector of `intLatticeBasis B hB` is column `j` of `B`. -/
@[simp] theorem coe_intLatticeBasis_apply (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (j : Fin n) :
    (intLatticeBasis B hB j : EuclideanSpace ℝ (Fin n)) = intCol B j := by
  simp [intLatticeBasis]

/-- Dual lattice vector `(matR B)⁻¹ᵀ *ᵥ c` in `EuclideanSpace ℝ (Fin n)` with integer dual-basis
coordinates `c : Fin n → ℤ`. -/
@[expose] noncomputable def dualLatticeVec (B : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ))

/-- For nonsingular `B`, `dualLatticeVec B c` belongs to the inner-product dual
`(intLattice B)*`. -/
theorem dualLatticeVec_mem_dual {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (c : Fin n → ℤ) :
    dualLatticeVec B c ∈
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) :=
  (mem_dual_intLattice_iff hB _).mpr ⟨c, rfl⟩

/-- Applying `(matR B)ᵀ` to `dualLatticeVec B c` recovers `c` in `ℝⁿ`. -/
private theorem transpose_matR_mulVec_dualLatticeVec {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (c : Fin n → ℤ) :
    (matR B)ᵀ *ᵥ WithLp.ofLp (dualLatticeVec B c) = fun j => (c j : ℝ) := by
  change (matR B)ᵀ *ᵥ ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ)) = _
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, matR_inv_mul hB, Matrix.transpose_one,
    Matrix.one_mulVec]

/-- Dual-basis coordinates `c : Fin n → ℤ` are uniquely determined when `B.det ≠ 0`. -/
theorem dualLatticeVec_injective {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    Function.Injective (dualLatticeVec B) := by
  intro c₁ c₂ h
  funext j
  have h1 := transpose_matR_mulVec_dualLatticeVec hB c₁
  have h2 := transpose_matR_mulVec_dualLatticeVec hB c₂
  rw [h] at h1
  exact Int.cast_injective (congrFun (h1.symm.trans h2) j)

/-- Every element of `(intLattice B)*` is `dualLatticeVec B c` for a unique `c : Fin n → ℤ`. -/
theorem existsUnique_dualLatticeVec_of_mem_dual {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :
    ∃! c : Fin n → ℤ, x = dualLatticeVec B c := by
  obtain ⟨c, hc⟩ := (mem_dual_intLattice_iff hB x).mp hx
  have hx' : x = dualLatticeVec B c := by
    ext i
    exact congrFun hc i
  exact ⟨c, hx', fun c' hc' => dualLatticeVec_injective hB (hc'.symm.trans hx')⟩

/-- With respect to the column `ℤ`-basis `intLatticeBasis B hB`, `ZLattice.dualSecret` maps
`dualLatticeVec B c` to the modulo-`q` coordinate vector `fun j => (c j : ZMod q)`. -/
theorem dualSecret_intLatticeBasis (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (q : ℕ)
    (c : Fin n → ℤ) :
    dualSecret (intLattice B) (intLatticeBasis B hB) q
      ⟨dualLatticeVec B c, dualLatticeVec_mem_dual hB c⟩ = fun j => (c j : ZMod q) := by
  funext j
  rw [dualSecret_apply]
  congr 1
  apply Int.cast_injective (α := ℝ)
  have hspec := LinearMap.BilinForm.dualSubmodulePairing_spec
    (innerₗ (EuclideanSpace ℝ (Fin n))) ⟨dualLatticeVec B c, dualLatticeVec_mem_dual hB c⟩
    (intLatticeBasis B hB j)
  rw [eq_intCast, innerₗ_apply_apply, coe_intLatticeBasis_apply] at hspec
  rw [hspec, PiLp.inner_apply]
  simpa only [RCLike.inner_apply, conj_trivial, intCol, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, matR, Matrix.map_apply] using
    congrFun (transpose_matR_mulVec_dualLatticeVec hB c) j

end LatticeBridge

/-! ### 2. Regev Smoothing-Parameter Conversion and Effective Noise Width -/

section RegevParameters

/-- Convert the simplified smoothing inequality `√2 * q * s ≤ r` and error bound
`r * eNorm ≤ q * α'` into the combined denominator form
`q * s ≤ 1 / √(1 / r² + (eNorm / (q * α'))²)` expected by `closeTo_regevSampleRounded_pi`. -/
theorem smoothingParameter_regev_le {q : ℕ} (hq : 0 < q) {r α' eNorm s : ℝ}
    (hr : 0 < r) (hα' : 0 < α') (he0 : 0 ≤ eNorm) (he : r * eNorm ≤ (q : ℝ) * α')
    (hs : Real.sqrt 2 * (q : ℝ) * s ≤ r) :
    (q : ℝ) * s ≤ 1 / Real.sqrt (1 / r ^ 2 + (eNorm / ((q : ℝ) * α')) ^ 2) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h0 : (q : ℝ) * s ≤ r / Real.sqrt 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine h0.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, ← le_div_iff₀ hr,
    Real.sqrt_le_left (by positivity), div_pow (Real.sqrt 2), Real.sq_sqrt two_pos.le]
  have h1 : (eNorm / ((q : ℝ) * α')) ^ 2 ≤ (1 / r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_div_iff₀ (mul_pos hqR hα') hr).mpr (by linarith)) 2
  linarith [show (1 / r) ^ 2 = 1 / r ^ 2 by ring,
    show (2 : ℝ) / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 by ring]

/-- For fresh noise parameter `α' = α / √2` and `0 ≤ eNorm ≤ α * q / (√2 * r)`, the effective
rounded-Gaussian noise width `β = √((r * eNorm / q)² + (α / √2)²)` lies in `[α / √2, α]`. -/
theorem regevNoiseWidth_mem_Icc {q : ℕ} (hq : 0 < q) {r α eNorm : ℝ}
    (hr : 0 < r) (hα : 0 < α) (he0 : 0 ≤ eNorm)
    (he : eNorm ≤ α * (q : ℝ) / (Real.sqrt 2 * r)) :
    Real.sqrt ((r * eNorm / (q : ℝ)) ^ 2 + (α / Real.sqrt 2) ^ 2) ∈
      Set.Icc (α / Real.sqrt 2) α := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hratio : r * eNorm / (q : ℝ) ≤ α / Real.sqrt 2 := by
    have hmul : Real.sqrt 2 * r * eNorm ≤ α * (q : ℝ) := by
      have := (le_div_iff₀ (by positivity)).mp he
      linarith
    rw [div_le_div_iff₀ hqR (by positivity)]
    linarith
  have hsq_half : (α / Real.sqrt 2) ^ 2 = α ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt two_pos.le]
  have hsq_le : (r * eNorm / (q : ℝ)) ^ 2 ≤ α ^ 2 / 2 :=
    (pow_le_pow_left₀ (by positivity) hratio 2).trans_eq hsq_half
  refine ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)),
    Real.sqrt_le_iff.mpr ⟨hα.le, by linarith⟩⟩

private theorem mul_norm_le_of_regevRadius {q : ℕ} {r α eNorm : ℝ}
    (hr : 0 < r) (he : eNorm ≤ α * (q : ℝ) / (Real.sqrt 2 * r)) :
    r * eNorm ≤ (q : ℝ) * (α / Real.sqrt 2) := by
  have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2 * r)).mp he
  rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)]
  linarith

end RegevParameters

/-! ### 3. Encodings, Single-Round `CVP^(q)` Oracle, and Rerandomization / `PrimeLWE` Bridges -/

/-- Framed binary encoding of one LWE sample `(a, b) : List ℕ × ℕ`: a framed list of binary
natural residues `a` followed by a binary natural residue `b`. -/
abbrev encLWESample : List ℕ × ℕ ↪ List Bool :=
  encProd (encList encNat) encNat

/-- Framed binary encoding of a list of LWE samples `List (List ℕ × ℕ)`. -/
abbrev encLWESamples : List (List ℕ × ℕ) ↪ List Bool :=
  encList encLWESample

/-- Convert a typed discrete LWE sample `(a, b) : (Fin n → ZMod q) × ZMod q` to canonical least
nonnegative residue lists `(List.ofFn (fun j => (a j).val), b.val)`. -/
@[expose] def lweSampleToList {n q : ℕ} (p : (Fin n → ZMod q) × ZMod q) : List ℕ × ℕ :=
  (List.ofFn fun j => (p.1 j).val, p.2.val)

/-- Computable single-round `CVP^(q)` (modulo-`q` dual-coordinate recovery) oracle: collects `m`
independent draws from `samp t` and feeds the batch to the search-LWE solver `W`. -/
@[expose] def regevModQOracle (m : ℕ) (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (t : List ℚ) : ProbComp (List ℤ) :=
  OracleComp.replicate m (samp t) >>= W

/-- Shift each sample `(a, b)` in `samples` to `(a, (b + ∑ j, a_j * u_j) % q)`. -/
@[expose] def shiftLWESamples (q : ℕ) (u : List ℕ) (samples : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  samples.map fun p =>
    let dot := ((List.range p.1.length).map fun j => p.1.getD j 0 * u.getD j 0).sum
    (p.1, (p.2 + dot) % q)

/-- Worst-case-to-average-case search-LWE wrapper for arbitrary modulus `q`: samples `n`
approximately uniform residues `u` via `ProbComp.sampleModNat width q`, runs `W` on
`shiftLWESamples q u samples`, and subtracts `u` coordinatewise from the returned vector. -/
noncomputable def rerandomizeLWESolver (n q width : ℕ)
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (samples : List (List ℕ × ℕ)) :
    ProbComp (List ℤ) := do
  let u ← OracleComp.replicate n (ProbComp.sampleModNat width q)
  let guess ← W (shiftLWESamples q u samples)
  return (List.range n).map fun j => guess.getD j 0 - (u.getD j 0 : ℤ)

/-- Adapt a word-level prime-modulus search-LWE solver (`PrimeLWE.searchGame`, reading
`PrimeLWE.encMatrix` rows `[b | a]` and writing `PrimeLWE.encZModVec`) to the
`List (List ℕ × ℕ)` batch interface. -/
def wordSolverToListSolver (q : ℕ) (W : List Bool → ProbComp (List Bool))
    (samples : List (List ℕ × ℕ)) : ProbComp (List ℤ) := do
  let w ← W (PrimeLWE.encodeNatRows (samples.map fun p => p.2 :: p.1))
  return (PrimeLWE.decodeZModVecRows q w).map Int.ofNat

section OracleCloseness

private theorem map_pi_ofFn_eq_map_iid {α β : Type} [Finite α] (μ : PMF α) (f : α → β) (m : ℕ) :
    (PMF.pi fun _ : Fin m => μ).map (fun X => List.ofFn fun i => f (X i)) =
      (PMF.iid (μ.map f) m).map List.ofFn := by
  rw [← PMF.iid_eq_pi, PMF.iid_map, PMF.map_comp]
  rfl

/-- `m`-sample closeness bound: if `samp t` is within `δ_samp` (half-`L¹`) of the canonical list
encoding of `regevSampleRounded` for `B` and `t = dualLatticeVec B c' + e`, then `m` independent
calls to `samp t` are within `m * (3 * ε + δ_samp)` of `m` independent encoded
`discreteLWESample` draws with secret `c' mod q` and width
`β = √((r * ‖e‖ / q)² + (α / √2)²)`. -/
theorem closeTo_eval_replicate_regevSampleRounded {n m q : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {r α ε δ_samp : ℝ} (hr : 0 < r) (hα : 0 < α) (hε : 0 < ε) (hδ_samp : 0 ≤ δ_samp)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (t : List ℚ) (c' : Fin n → ℤ) (e : EuclideanSpace ℝ (Fin n))
    (he : ‖e‖ ≤ α * (q : ℝ) / (Real.sqrt 2 * r))
    (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (hsamp : CloseTo (ProbComp.eval (samp t))
      ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r (α / Real.sqrt 2) hr
        (dualLatticeVec B c' + e)).map lweSampleToList)
      (ENNReal.ofReal δ_samp)) :
    CloseTo (ProbComp.eval (OracleComp.replicate m (samp t)))
      ((PMF.pi fun _ : Fin m =>
        discreteLWESample q (fun j => (c' j : ZMod q))
          (roundedGaussian q (Real.sqrt ((r * ‖e‖ / (q : ℝ)) ^ 2 + (α / Real.sqrt 2) ^ 2)))).map
        (fun X => List.ofFn fun i => lweSampleToList (X i)))
      (ENNReal.ofReal ((m : ℝ) * (3 * ε + δ_samp))) := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) :=
    ⟨dualLatticeVec B c', dualLatticeVec_mem_dual hB c'⟩
  have hq : 0 < q := NeZero.pos q
  have hα' : 0 < α / Real.sqrt 2 := by positivity
  have hη' := smoothingParameter_regev_le hq hr hα' (norm_nonneg e)
    (mul_norm_le_of_regevRadius hr he) hη
  have hrep := (CloseTo.iid_replicate hsamp.symm m).symm
  rw [← map_pi_ofFn_eq_map_iid] at hrep
  have hregev := (closeTo_regevSampleRounded_pi (intLattice B) (intLatticeBasis B hB) q r
    (α / Real.sqrt 2) hr hα' x₀ e ε hε hη' m).map
    (fun X => List.ofFn fun i => lweSampleToList (X i))
  rw [dualSecret_intLatticeBasis] at hregev
  refine (hrep.trans hregev).mono ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Idealized `PMF`-level single-round recovery bound (`δ_samp = 0`, step toward `#1213`):
feeding `m` exact independent draws of `regevSampleRounded` directly into any `PMF`-valued
search-LWE solver `W` that succeeds with probability at least `1 - δ_lwe` on `discreteLWESample`
with secret `c' mod q` and width `β ∈ [α / √2, α]` recovers `c' mod q` with probability at least
`1 - (δ_lwe + m * (3 * ε))`. -/
theorem idealRegevModQ_succProb_ge {n m q : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {r α ε δ_lwe : ℝ} (hr : 0 < r) (hα : 0 < α) (hε : 0 < ε)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (tVec : EuclideanSpace ℝ (Fin n)) (c' : Fin n → ℤ)
    (hdist : ‖tVec - dualLatticeVec B c'‖ ≤ α * (q : ℝ) / (Real.sqrt 2 * r))
    (W : (Fin m → (Fin n → ZMod q) × ZMod q) → PMF (List ℤ))
    (hW : ∀ β ∈ Set.Icc (α / Real.sqrt 2) α,
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q (fun j => (c' j : ZMod q)) (roundedGaussian q β)).bind W).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal) :
    1 - (δ_lwe + (m : ℝ) * (3 * ε)) ≤
      (((PMF.pi fun _ : Fin m =>
        regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r (α / Real.sqrt 2) hr tVec).bind
        W).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let e : EuclideanSpace ℝ (Fin n) := tVec - dualLatticeVec B c'
  let x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) :=
    ⟨dualLatticeVec B c', dualLatticeVec_mem_dual hB c'⟩
  have hq : 0 < q := NeZero.pos q
  have htEq : (x₀ : EuclideanSpace ℝ (Fin n)) + e = tVec := by simp [x₀, e]
  have hβ := regevNoiseWidth_mem_Icc hq hr hα (norm_nonneg e) hdist
  have hη' := smoothingParameter_regev_le hq hr (by positivity) (norm_nonneg e)
    (mul_norm_le_of_regevRadius hr hdist) hη
  have hclose := (closeTo_regevSampleRounded_pi (intLattice B) (intLatticeBasis B hB) q r
    (α / Real.sqrt 2) hr (by positivity) x₀ e ε hε hη' m).bind_left W
  rw [htEq, dualSecret_intLatticeBasis] at hclose
  have hdiff := hclose.abs_toReal_sub_le (by positivity)
    {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}
  linarith [(abs_le.mp hdiff).1, hW _ hβ]

/-- Single-round `ProbComp` `CVP^(q)` recovery bound (step toward `#1213`): combining a sampler
`samp` within half-`L¹` distance `δ_samp` of `regevSampleRounded` with a search-LWE solver `W`
succeeding with probability at least `1 - δ_lwe` on `m` ideal rounded samples for every
`β ∈ [α / √2, α]` recovers `c' mod q` with probability at least
`1 - (δ_lwe + m * (3 * ε + δ_samp))`. -/
theorem regevModQOracle_succProb_ge {n m q : ℕ} [NeZero q]
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {r α ε δ_samp δ_lwe : ℝ} (hr : 0 < r) (hα : 0 < α) (hε : 0 < ε) (hδ_samp : 0 ≤ δ_samp)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (t' : Fin n → ℚ) (c' : Fin n → ℤ)
    (hdist : ‖WithLp.toLp 2 (fun i => (t' i : ℝ)) - dualLatticeVec B c'‖ ≤
      α * (q : ℝ) / (Real.sqrt 2 * r))
    (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (hsamp : CloseTo (ProbComp.eval (samp (List.ofFn t')))
      ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r (α / Real.sqrt 2) hr
        (WithLp.toLp 2 (fun i => (t' i : ℝ)))).map lweSampleToList)
      (ENNReal.ofReal δ_samp))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ β ∈ Set.Icc (α / Real.sqrt 2) α,
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q (fun j => (c' j : ZMod q)) (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal) :
    1 - (δ_lwe + (m : ℝ) * (3 * ε + δ_samp)) ≤
      ((ProbComp.eval (regevModQOracle m samp W (List.ofFn t'))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}).toReal := by
  let tVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (t' i : ℝ))
  let e : EuclideanSpace ℝ (Fin n) := tVec - dualLatticeVec B c'
  have htEq : dualLatticeVec B c' + e = tVec := by simp [e]
  have hβ := regevNoiseWidth_mem_Icc (NeZero.pos q) hr hα (norm_nonneg e) hdist
  have hclose := (closeTo_eval_replicate_regevSampleRounded B hB hr hα hε hδ_samp hη
    (List.ofFn t') c' e hdist samp (htEq.symm ▸ hsamp) (m := m)).bind_left
    (fun batch => ProbComp.eval (W batch))
  rw [PMF.bind_map] at hclose
  have hdiff := hclose.abs_toReal_sub_le (by positivity)
    {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = (c' j : ZMod q)}
  simp only [Function.comp_def] at hdiff
  have heval : ProbComp.eval (regevModQOracle m samp W (List.ofFn t')) =
      (ProbComp.eval (OracleComp.replicate m (samp (List.ofFn t')))).bind
        (fun batch => ProbComp.eval (W batch)) := by
    simp [regevModQOracle]
  rw [heval]
  linarith [(abs_le.mp hdiff).1, hW _ hβ]

private theorem shiftLWESamples_ofFn {n m q : ℕ} [NeZero q]
    (u : Fin n → ZMod q) (X : Fin m → (Fin n → ZMod q) × ZMod q) :
    shiftLWESamples q (List.ofFn fun j => (u j).val)
        (List.ofFn fun i => lweSampleToList (X i)) =
      List.ofFn fun i => lweSampleToList ((X i).1, (X i).2 + ∑ j : Fin n, (X i).1 j * u j) := by
  rw [shiftLWESamples, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def, lweSampleToList, Prod.mk.injEq, true_and]
  rw [List.length_ofFn, List.sum_map_range]
  have hdot : ∑ x : Fin n,
      (List.ofFn fun j => ((X i).1 j).val).getD x.val 0 *
        (List.ofFn fun j => (u j).val).getD x.val 0 =
      ∑ x : Fin n, ((X i).1 x).val * (u x).val :=
    Finset.sum_congr rfl fun x _ => by simp
  rw [hdot, ← ZMod.val_natCast (n := q)]
  congr 1
  simp

private theorem map_shift_discreteLWESample {n q : ℕ} [NeZero q]
    (s u : Fin n → ZMod q) (χ : PMF (ZMod q)) :
    (discreteLWESample q s χ).map (fun p => (p.1, p.2 + ∑ j : Fin n, p.1 j * u j)) =
      discreteLWESample q (s + u) χ := by
  simp only [discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun a => congrArg (PMF.map · χ) (funext fun e => Prod.ext rfl ?_))
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem exact_rerand_succProb_le {n m q : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod q)) (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) :
    ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
      (PMF.pi fun _ : Fin m => discreteLWESample q s' χ).bind fun X =>
        (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true ≤
    ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun u =>
      (PMF.pi fun _ : Fin m => discreteLWESample q s χ).bind fun X =>
        ((ProbComp.eval (W (shiftLWESamples q (List.ofFn fun j => (u j).val)
          (List.ofFn fun i => lweSampleToList (X i))))).map fun guess =>
            List.ofFn fun j : Fin n => guess.getD j.val 0 - ((u j).val : ℤ))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j} := by
  rw [PMF.toOuterMeasure_bind_apply, ← PMF.toOuterMeasure_apply_singleton,
    ← PMF.uniformOfFintype_bind_equiv (Equiv.addLeft s)
      (fun s' => (PMF.pi fun _ : Fin m => discreteLWESample q s' χ).bind fun X =>
        (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
          decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)),
    PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ zero_le
  have hshift : (PMF.pi fun _ : Fin m => discreteLWESample q (s + u) χ) =
      (PMF.pi fun _ : Fin m => discreteLWESample q s χ).map
        (fun X i => ((X i).1, (X i).2 + ∑ j : Fin n, (X i).1 j * u j)) := by
    simp_rw [← map_shift_discreteLWESample s u χ]
    exact PMF.pi_map (fun _ : Fin m => discreteLWESample q s χ)
      fun _ p => (p.1, p.2 + ∑ j : Fin n, p.1 j * u j)
  simp only [Equiv.coe_addLeft]
  rw [hshift, PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun X => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [shiftLWESamples_ofFn u X, Function.comp_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun guess hguess j => ?_
  have hg : ∀ k : Fin n, (guess.getD k.val 0 : ZMod q) = s k + u k :=
    decide_eq_true_eq.mp hguess.1
  rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn, Int.cast_sub,
    Int.cast_natCast, ZMod.natCast_zmod_val, hg j, add_sub_cancel_right]

/-- Concrete worst-case-to-average-case search-LWE bound for arbitrary modulus `q ≥ 1`: if `W`
recovers a uniform secret `s' ← (Fin n → ZMod q)` from `m` independent `discreteLWESample q s' χ`
samples with probability at least `1 - δ_lwe`, then `rerandomizeLWESolver n q width W` recovers
every fixed secret `s` with probability at least `1 - (δ_lwe + n * q / 2 ^ width)`. -/
theorem succProb_rerandomizeLWESolver_ge {n m q width : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod q)) {δ_lwe : ℝ}
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : 1 - δ_lwe ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' χ).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    1 - (δ_lwe + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width) ≤
      (((PMF.pi fun _ : Fin m => discreteLWESample q s χ).bind fun X =>
        ProbComp.eval (rerandomizeLWESolver n q width W
          (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal := by
  let cont (u : List ℕ) : PMF (List ℤ) :=
    (PMF.pi fun _ : Fin m => discreteLWESample q s χ).bind fun X =>
      (ProbComp.eval (W (shiftLWESamples q u
        (List.ofFn fun i => lweSampleToList (X i))))).map fun guess =>
          (List.range n).map fun j => guess.getD j 0 - (u.getD j 0 : ℤ)
  have hclose := ((closeTo_replicate_sampleModIndex n width q).bind_left cont).mono
    (δ := ENNReal.ofReal ((n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width)) (by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ENNReal.ofReal_pow two_pos.le]
      norm_cast)
  have hdiff := hclose.abs_toReal_sub_le (by positivity)
    {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}
  have hlist (guess : List ℤ) (u : Fin n → ZMod q) :
      ((List.range n).map fun j =>
        guess.getD j 0 - ((List.ofFn fun k => (u k).val).getD j 0 : ℤ)) =
      List.ofFn fun j : Fin n => guess.getD j.val 0 - ((u j).val : ℤ) :=
    List.ext_getElem (by simp) fun j hj _ => by simp [show j < n by simpa using hj]
  rw [PMF.bind_map] at hdiff
  simp_rw [Function.comp_def, cont, hlist] at hdiff
  have hexact := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (exact_rerand_succProb_le (m := m) s χ W)
  simp only [rerandomizeLWESolver, ProbComp.eval_bind, ProbComp.eval_pure,
    ← sampleModIndex_eq_sampleModNat width (NeZero.pos q)]
  rw [PMF.bind_comm]
  simp only [PMF.map, Function.comp_def] at hdiff hexact hW
  linarith [(abs_le.mp hdiff).2]

private theorem pi_discreteLWESample_eq_publicMatrix {n m q : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF (ZMod q)) :
    (PMF.pi fun _ : Fin m => discreteLWESample q s χ).map
        (fun X => Matrix.of fun (i : Fin m) => Fin.cons (X i).2 (X i).1) =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
        (PMF.pi fun _ : Fin m => χ).map fun e => LWE.publicMatrix A s e := by
  have h1 : (PMF.pi fun _ : Fin m => discreteLWESample q s χ) =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).bind fun A =>
        (PMF.pi fun _ : Fin m => χ).map fun e i => (A i, (A *ᵥ s) i + e i) := by
    simp only [discreteLWESample, PMF.pi_bind, PMF.pi_uniformOfFintype]
    refine congrArg _ (funext fun A => ?_)
    exact PMF.pi_map (fun _ : Fin m => χ) fun i e => (A i, (A *ᵥ s) i + e)
  rw [h1, PMF.map_bind]
  refine congrArg _ (funext fun A => ?_)
  rw [PMF.map_comp]
  rfl

/-- Bridge from `PrimeLWE.searchGame` (prime modulus `q`) to the uniform-secret `discreteLWESample`
batch interface via `wordSolverToListSolver`. -/
theorem succProb_wordSolverToListSolver_ge_primeSearchGame {n m q : ℕ} [Fact (Nat.Prime q)]
    (χ : PMF (ZMod q)) (W : List Bool → ProbComp (List Bool)) :
    (Game.succProbability (PrimeLWE.searchGame n m q χ W) : ℝ) ≤
      (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' χ).bind fun X =>
          (ProbComp.eval (wordSolverToListSolver q W
            (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal := by
  have hq : 0 < q := Nat.Prime.pos Fact.out
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have hgame : PrimeLWE.searchGame n m q χ W =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' χ).bind fun X =>
          (ProbComp.eval (W (PrimeLWE.encMatrix m (n + 1) q
            (Matrix.of fun i => Fin.cons (X i).2 (X i).1)))).map fun w =>
              decide (w = PrimeLWE.encZModVec n q s') := by
    unfold PrimeLWE.searchGame
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine congrArg _ (funext fun s' => ?_)
    let k (P : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : PMF Bool :=
      (ProbComp.eval (W (PrimeLWE.encMatrix m (n + 1) q P))).map fun w =>
        decide (w = PrimeLWE.encZModVec n q s')
    have hbind := congrArg (fun μ => μ.bind k) (pi_discreteLWESample_eq_publicMatrix (m := m) s' χ)
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def, k, PMF.map] at hbind ⊢
    exact hbind.symm
  rw [hgame]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun s' _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun X _ => ?_
  have henc : PrimeLWE.encodeNatRows ((List.ofFn fun i => lweSampleToList (X i)).map
      fun p => p.2 :: p.1) =
      PrimeLWE.encMatrix m (n + 1) q (Matrix.of fun i => Fin.cons (X i).2 (X i).1) := by
    refine PrimeLWE.encodeNatRows_eq_encMatrix _ _ (by simp) (fun row hrow => ?_) (fun i j => ?_)
    · simp only [List.map_ofFn, List.mem_ofFn, Function.comp_def] at hrow
      obtain ⟨i, rfl⟩ := hrow
      refine ⟨by simp [lweSampleToList], fun x hx => ?_⟩
      simp only [lweSampleToList, List.mem_cons, List.mem_ofFn] at hx
      rcases hx with rfl | ⟨j, rfl⟩ <;> exact ZMod.val_lt _
    · simp only [List.map_ofFn, Function.comp_def, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, lweSampleToList, Matrix.of_apply]
      refine Fin.cases (by simp) (fun j' => by simp [j'.isLt]) j
  simp only [wordSolverToListSolver, ProbComp.eval_bind, ProbComp.eval_pure, henc, PMF.map,
    PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun w _ => ?_
  simp only [PMF.pure_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    have hw := decide_eq_true_eq.mp h1.symm
    refine Eq.symm (decide_eq_true fun j => ?_)
    have hget : ((PrimeLWE.decodeZModVecRows q w).map Int.ofNat).getD j.val 0 =
        ((PrimeLWE.decodeZModVecRows q w).getD j.val 0 : ℤ) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (PrimeLWE.decodeZModVecRows q w)[j.val]? <;> rfl
    rw [hget, Int.cast_natCast, PrimeLWE.decodeZModVecRows_getD_cast hq, hw,
      PrimeLWE.decodeZModVec_encZModVec]
  · exact zero_le
  · exact le_rfl

end OracleCloseness

/-! ### 4. Dual-Basis Inversion, Cauchy–Schwarz Round Count, and `bddFromLWE` -/

/-- Compute the rational dual basis `(B⁻¹)ᵀ` of an integer table `T` by solving `T *ᵥ r_i = e_i`
via `BareissElimination.ratSolve` for each `i < T.numRows` and placing `r_i` as row `i`. -/
@[expose] def intTableDualBasis (T : IntTable) : RatTable :=
  let n := T.numRows
  let TR := T.map (Int.cast : ℤ → ℚ)
  ⟨n, n, (List.range n).map fun i =>
    let ei := (List.range n).map fun k => if k == i then (1 : ℚ) else 0
    (ratSolve ⟨TR, ei⟩).solution.getD (List.replicate n 0)⟩

/-- For any nonsingular `B : Matrix (Fin n) (Fin n) ℤ`, `intTableDualBasis (RowTable.ofMatrix B)`
equals `RowTable.ofMatrix (B.map Int.cast)⁻¹ᵀ` exactly. -/
theorem intTableDualBasis_ofMatrix {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    intTableDualBasis (RowTable.ofMatrix B) = RowTable.ofMatrix (B.map (Int.cast : ℤ → ℚ))⁻¹ᵀ := by
  let BQ : Matrix (Fin n) (Fin n) ℚ := B.map Int.cast
  have hBQ : BQ.det ≠ 0 := ((Int.castRingHom ℚ).map_det B).symm ▸ Int.cast_ne_zero.mpr hB
  refine RowTable.eq_of_wellFormed_of_entry_eq ?_ (RowTable.wellFormed_ofMatrix _) ?_ ?_ ?_
  · refine ⟨by simp [intTableDualBasis], fun row hrow => ?_⟩
    simp only [intTableDualBasis, RowTable.numRows_ofMatrix, RowTable.map_ofMatrix, List.mem_map,
      List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    rw [ratSolve_ofMatrix_eq_inv_mulVec BQ hBQ, Option.getD_some, List.length_ofFn]
    simp [intTableDualBasis]
  · simp [intTableDualBasis]
  · simp [intTableDualBasis]
  · intro i hi j hj
    have hi' : i < n := by simpa [intTableDualBasis] using hi
    have hj' : j < n := by simpa [intTableDualBasis] using hj
    rw [RowTable.entry_ofMatrix_of_lt _ hi' hj', Matrix.transpose_apply]
    simp only [intTableDualBasis, RowTable.entry, RowTable.numRows_ofMatrix, RowTable.map_ofMatrix,
      List.getD_map_range _ [] hi']
    change ((ratSolve ⟨RowTable.ofMatrix BQ, _⟩).solution.getD (List.replicate n 0)).getD j 0 = _
    rw [ratSolve_ofMatrix_eq_inv_mulVec BQ hBQ, Option.getD_some,
      List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_ofFn, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single ⟨i, hi'⟩]
    · simp [hi', BQ]
    · intro x _ hx
      have hne : x.val ≠ i := fun h => hx (Fin.ext h)
      simp [x.isLt, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- Squared Frobenius norm `∑_{i, j} (T i j)²` of an `IntTable`. -/
@[expose] def intTableFrobSq (T : IntTable) : ℕ :=
  (T.rows.map fun row => (row.map fun z => z.natAbs * z.natAbs).sum).sum

/-- Explicit computable logarithmic lifting round count for modulus `q ≥ 2`, primal basis `T`, and
squared Euclidean error bound `dSq`: `⌊log₂ (⌊4 * ‖T‖_F² * max(dSq, 0)⌋ + 1) / 2⌋ + 1`. -/
@[expose] def dualLiftRounds (T : IntTable) (dSq : ℚ) : ℕ :=
  Nat.log 2 (4 * intTableFrobSq T * dSq.num.toNat / dSq.den + 1) / 2 + 1

/-- Cauchy–Schwarz bound `|((matR B)ᵀ *ᵥ e) j| ≤ ‖intCol B j‖ * ‖e‖`. -/
theorem abs_transpose_mulVec_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℝ)
    (j : Fin n) :
    |((matR B)ᵀ *ᵥ e) j| ≤ ‖intCol B j‖ * ‖WithLp.toLp 2 e‖ := by
  have hinner : ⟪WithLp.toLp 2 e, intCol B j⟫ = ((matR B)ᵀ *ᵥ e) j := by
    simp [PiLp.inner_apply, intCol, Matrix.mulVec, dotProduct, matR]
  rw [← hinner, mul_comm]
  exact abs_real_inner_le_norm (WithLp.toLp 2 e) (intCol B j)

/-- Squared Frobenius norm `intTableFrobSq (RowTable.ofMatrix B)` equals the sum of squared
column norms `∑ j, ‖intCol B j‖ ^ 2`. -/
theorem intTableFrobSq_ofMatrix_eq_sum_norm_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (intTableFrobSq (RowTable.ofMatrix B) : ℝ) = ∑ j : Fin n, ‖intCol B j‖ ^ 2 := by
  have hfrob : intTableFrobSq (RowTable.ofMatrix B) =
      ∑ i : Fin n, ∑ k : Fin n, (B i k).natAbs * (B i k).natAbs := by
    simp [intTableFrobSq, RowTable.ofMatrix, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [hfrob, Finset.sum_comm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [intCol, Real.norm_eq_abs, sq]

private theorem col_norm_sq_le_intTableFrobSq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    ‖intCol B j‖ ^ 2 ≤ (intTableFrobSq (RowTable.ofMatrix B) : ℝ) := by
  rw [intTableFrobSq_ofMatrix_eq_sum_norm_sq]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖intCol B k‖) (Finset.mem_univ j)

/-- For every `q ≥ 2` and `‖e‖² ≤ dSq`, the automatic round count `dualLiftRounds` discharges
`QAdicLift`'s final-rounding smallness premise for `(intLattice B)*`. -/
theorem dualLiftRounds_lt_half {n q : ℕ} (hq : 2 ≤ q) (B : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n → ℝ) {dSq : ℚ} (he : ‖WithLp.toLp 2 e‖ ^ 2 ≤ (dSq : ℝ)) (j : Fin n) :
    |((matR B)ᵀ *ᵥ e) j| / (q : ℝ) ^ dualLiftRounds (RowTable.ofMatrix B) dSq < 1 / 2 := by
  set F := intTableFrobSq (RowTable.ofMatrix B)
  set N := 4 * F * dSq.num.toNat / dSq.den + 1
  set K := dualLiftRounds (RowTable.ofMatrix B) dSq
  have hd0 : (0 : ℝ) ≤ (dSq : ℝ) := (sq_nonneg _).trans he
  have hnum0 : 0 ≤ dSq.num := Rat.num_nonneg.mpr (by exact_mod_cast hd0)
  have hqK : (0 : ℝ) < (q : ℝ) ^ K := pow_pos (by exact_mod_cast (by omega : 0 < q)) K
  have hcs := abs_transpose_mulVec_le B e j
  have hsq1 : (2 * |((matR B)ᵀ *ᵥ e) j|) ^ 2 ≤ 4 * (F : ℝ) * (dSq : ℝ) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [mul_pow] at h1
    have h2 := mul_le_mul (col_norm_sq_le_intTableFrobSq B j) he (sq_nonneg _) (Nat.cast_nonneg F)
    linarith [show (2 * |((matR B)ᵀ *ᵥ e) j|) ^ 2 = 4 * |((matR B)ᵀ *ᵥ e) j| ^ 2 by ring]
  have hrat_lt : 4 * (F : ℝ) * (dSq : ℝ) < (N : ℝ) := by
    rw [Rat.cast_def, ← Int.toNat_of_nonneg hnum0, Int.cast_natCast, ← mul_div_assoc,
      div_lt_iff₀ (Nat.cast_pos.mpr dSq.den_pos)]
    have hnat : 4 * F * dSq.num.toNat < N * dSq.den :=
      mul_comm dSq.den N ▸ Nat.lt_mul_div_succ (4 * F * dSq.num.toNat) dSq.den_pos
    exact_mod_cast hnat
  have hpow : N < (q ^ K) ^ 2 := by
    have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two N
    have h2 : Nat.log 2 N + 1 ≤ 2 * K := by dsimp [K, dualLiftRounds, F, N]; omega
    calc N < 2 ^ (Nat.log 2 N + 1) := h1
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by omega) h2
      _ ≤ q ^ (2 * K) := Nat.pow_le_pow_left hq _
      _ = (q ^ K) ^ 2 := by rw [mul_comm, pow_mul]
  have hlt : 2 * |((matR B)ᵀ *ᵥ e) j| < (q : ℝ) ^ K := by
    cast_nlinarith [hpow, abs_nonneg (((matR B)ᵀ *ᵥ e) j)]
  rw [div_lt_div_iff₀ hqK two_pos]
  linarith

/-- Computable finite-parameter dual-lattice `BDD`-from-LWE reduction (step toward `#1213`, after
`[Regev2009]`): given modulus `q`, per-round sample count `m`, approximate `regevSampleRounded`
sampler `samp`, search-LWE solver `W`, and `inp : BDDInput` carrying a primal integer basis `B`,
rational target `t`, and rational squared radius `distSq`, computes `(B⁻¹)ᵀ` via `ratSolve`, sets
`K = dualLiftRounds inp.basisB inp.distSq`, and runs `qAdicLiftProb` with `regevModQOracle` to
output candidate dual-basis coordinates `List ℤ` encoding a vector in `(intLattice B)*`. -/
def bddFromLWE (q m : ℕ) (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (inp : BDDInput) : ProbComp (List ℤ) :=
  qAdicLiftProb (regevModQOracle m samp W)
    ⟨q, dualLiftRounds inp.basisB inp.distSq, intTableDualBasis inp.basisB, inp.target⟩

/-- Unfolding equation for `bddFromLWE` in terms of `qAdicLiftProb` and `regevModQOracle`. -/
theorem bddFromLWE_eq (q m : ℕ) (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ)) (inp : BDDInput) :
    bddFromLWE q m samp W inp =
      qAdicLiftProb (regevModQOracle m samp W)
        ⟨q, dualLiftRounds inp.basisB inp.distSq, intTableDualBasis inp.basisB, inp.target⟩ := by
  rw [bddFromLWE]

/-! ### 5. Unconditional Strict-PPT Certificates -/

section PPTCertificates

open scoped QAdicLiftInput

attribute [local irreducible] encRat encIntBin encNat encUnary
  IntTable.enc RatTable.enc BDDInput.enc QAdicLiftInput.enc
  LinearSystemInput.enc LinearSolveResult.enc

/-- `intTableDualBasis` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_intTableDualBasis :
    ComputableInPolyTime intTableDualBasis IntTable.enc RatTable.enc := by
  have _ := computableInPolyTime_intTableToRatTable
  realize_ppt [intTableDualBasis]

@[local fun_prop]
private theorem computableInPolyTime_intTableFrobSq :
    ComputableInPolyTime intTableFrobSq IntTable.enc encNat := by
  realize_ppt [intTableFrobSq]

/-- `dualLiftRounds` is computable in polynomial time in unary from a basis table and a binary
rational squared distance bound. -/
@[fun_prop]
theorem computableInPolyTime_dualLiftRounds :
    ComputableInPolyTime (fun p : IntTable × ℚ => dualLiftRounds p.1 p.2)
      (encProd IntTable.enc encRat) encUnary := by
  have hlog : ComputableInPolyTime (Nat.log 2) encNat encUnary :=
    ComputableInPolyTime.binary_log_two
  have hdiv2 : ComputableInPolyTime (fun k : ℕ => k / 2 + 1) encUnary encUnary := by
    realize_ppt
  have hinner : ComputableInPolyTime
      (fun p : IntTable × ℚ => 4 * intTableFrobSq p.1 * p.2.num.toNat / p.2.den + 1)
      (encProd IntTable.enc encRat) encNat := by
    realize_ppt
  exact hdiv2.comp (hlog.comp hinner)

/-- Unconditional strict-PPT certificate for `regevModQOracle` with unary sample count `m`. -/
@[program_certificate]
theorem isPPTOn_regevModQOracle {α : Type} {encCtx : α ↪ List Bool}
    {m : α → ℕ} {samp : α → List ℚ → ProbComp (List ℕ × ℕ)}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hm : ComputableInPolyTime m encCtx encUnary)
    (hsamp : IsPPTOn (encProd encCtx (encList encRat)) encLWESample (fun p => samp p.1 p.2))
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx (encList encRat)) (encList encIntBin)
      (fun p => regevModQOracle (m p.1) (samp p.1) (W p.1) p.2) := by
  have hrep := hsamp.replicate (hm.comp (ComputableInPolyTime.fst encCtx (encList encRat)))
  exact hrep.bind_with (hW.preprocess
    (prepare := fun p : (α × List ℚ) × List (List ℕ × ℕ) => (p.1.1, p.2)) (by realize_ppt))

/-- Unconditional strict-PPT certificate for `rerandomizeLWESolver` with unary `n, width` and
binary modulus `q`. -/
@[program_certificate]
theorem isPPTOn_rerandomizeLWESolver {α : Type} {encCtx : α ↪ List Bool}
    {n q width : α → ℕ} {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hn : ComputableInPolyTime n encCtx encUnary)
    (hq : ComputableInPolyTime q encCtx encNat)
    (hwidth : ComputableInPolyTime width encCtx encUnary)
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => rerandomizeLWESolver (n p.1) (q p.1) (width p.1) (W p.1) p.2) := by
  let encIn := encProd encCtx encLWESamples
  have hf := ComputableInPolyTime.fst encCtx encLWESamples
  have hu : IsPPTOn encIn (encList encNat)
      (fun p => OracleComp.replicate (n p.1) (ProbComp.sampleModNat (width p.1) (q p.1))) :=
    (isPPTOn_sampleModNat (hwidth.comp hf) (hq.comp hf)).replicate (hn.comp hf)
  have hshift : ComputableInPolyTime
      (fun p : (α × List (List ℕ × ℕ)) × List ℕ =>
        (p.1.1, shiftLWESamples (q p.1.1) p.2 p.1.2))
      (encProd encIn (encList encNat)) encIn := by
    have hq' := hq.comp (hf.comp (ComputableInPolyTime.fst encIn (encList encNat)))
    realize_ppt [shiftLWESamples]
  have hrun : IsPPTOn (encProd encIn (encList encNat)) (encList encIntBin)
      (fun p => W p.1.1 (shiftLWESamples (q p.1.1) p.2 p.1.2)) :=
    hW.preprocess hshift
  let encOut := encProd (encProd encIn (encList encNat)) (encList encIntBin)
  have h1 := ComputableInPolyTime.fst encOut encUnary
  have hp1 := (ComputableInPolyTime.fst encIn (encList encNat)).comp
    (ComputableInPolyTime.fst (encProd encIn (encList encNat)) (encList encIntBin))
  have hn' := hn.comp (hf.comp hp1)
  have hpost : ComputableInPolyTime
      (fun p : ((α × List (List ℕ × ℕ)) × List ℕ) × List ℤ =>
        (List.range (n p.1.1.1)).map fun j => p.2.getD j 0 - (p.1.2.getD j 0 : ℤ))
      encOut (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn') <|
      ComputableInPolyTime.intBin_sub.comp <|
        (ComputableInPolyTime.listGetDWithInput
          ((ComputableInPolyTime.snd (encProd encIn (encList encNat)) (encList encIntBin)).comp h1)
          (ComputableInPolyTime.snd encOut encUnary) 0).prod
        (ComputableInPolyTime.intBin_natCast.comp <|
          ComputableInPolyTime.listGetDWithInput
            (((ComputableInPolyTime.snd encIn (encList encNat)).comp
              (ComputableInPolyTime.fst (encProd encIn (encList encNat)) (encList encIntBin))).comp
              h1)
            (ComputableInPolyTime.snd encOut encUnary) 0)
  exact hu.bind_with (hrun.bind_with hpost.isPPTOn)

/-- Unconditional strict-PPT certificate for `wordSolverToListSolver` with binary modulus `q`. -/
@[program_certificate]
theorem isPPTOn_wordSolverToListSolver {α : Type} {encCtx : α ↪ List Bool}
    {q : α → ℕ} {W : α → List Bool → ProbComp (List Bool)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hW : IsPPTOn (encProd encCtx encBits) encBits (fun p => W p.1 p.2)) :
    IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin)
      (fun p => wordSolverToListSolver (q p.1) (W p.1) p.2) := by
  let encIn := encProd encCtx encLWESamples
  have henc : ComputableInPolyTime
      (fun p : α × List (List ℕ × ℕ) =>
        (p.1, PrimeLWE.encodeNatRows (p.2.map fun s => s.2 :: s.1)))
      encIn (encProd encCtx encBits) := by
    refine (ComputableInPolyTime.fst encCtx encLWESamples).prod ?_
    exact PrimeLWE.computableInPolyTime_encodeNatRows (by realize_ppt)
  refine (hW.preprocess henc).bind_with ?_
  have hdec := PrimeLWE.computableInPolyTime_decodeZModVecRows
    (hq.comp ((ComputableInPolyTime.fst encCtx encLWESamples).comp
      (ComputableInPolyTime.fst encIn encBits)))
    (ComputableInPolyTime.snd encIn encBits)
  exact (ComputableInPolyTime.mapWithInput hdec
    (ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.snd (encProd encIn encBits) encNat))).isPPTOn

/-- Unconditional strict-PPT certificate for `bddFromLWE` (step toward `#1213`): given binary
polytime `q`, unary polytime `m`, polytime `inp : BDDInput`, and strict-PPT `samp` and `W`,
`fun a => bddFromLWE (q a) (m a) (samp a) (W a) (inp a)` is unconditionally strict PPT (including
degenerate inputs such as `q = 0`, `m = 0`, singular `basisB`, or `distSq ≤ 0`). -/
@[program_certificate]
theorem isPPTOn_bddFromLWE {α : Type} {encCtx : α ↪ List Bool}
    {q m : α → ℕ} {inp : α → BDDInput}
    {samp : α → List ℚ → ProbComp (List ℕ × ℕ)}
    {W : α → List (List ℕ × ℕ) → ProbComp (List ℤ)}
    (hq : ComputableInPolyTime q encCtx encNat)
    (hm : ComputableInPolyTime m encCtx encUnary)
    (hinp : ComputableInPolyTime inp encCtx BDDInput.enc)
    (hsamp : IsPPTOn (encProd encCtx (encList encRat)) encLWESample (fun p => samp p.1 p.2))
    (hW : IsPPTOn (encProd encCtx encLWESamples) (encList encIntBin) (fun p => W p.1 p.2)) :
    IsPPTOn encCtx (encList encIntBin)
      (fun a => bddFromLWE (q a) (m a) (samp a) (W a) (inp a)) := by
  have hO := isPPTOn_regevModQOracle hm hsamp hW
  have hlift := isPPTOn_qAdicLiftProb
    (O := fun a t => regevModQOracle (m a) (samp a) (W a) t) hO
  have hprep : ComputableInPolyTime
      (fun a : α =>
        (a, (⟨q a, dualLiftRounds (inp a).basisB (inp a).distSq,
          intTableDualBasis (inp a).basisB, (inp a).target⟩ : QAdicLiftInput)))
      encCtx (encProd encCtx QAdicLiftInput.enc) := by
    have hrounds : ComputableInPolyTime
        (fun a : α => dualLiftRounds (inp a).basisB (inp a).distSq) encCtx encUnary :=
      computableInPolyTime_dualLiftRounds.comp
        ((BDDInput.enc_basisB_polyTime hinp).prod (BDDInput.enc_distSq_polyTime hinp))
    realize_ppt
  exact hlift.preprocess hprep

end PPTCertificates

/-! ### 6. Full Finite-Parameter Dual-Lattice `BDD` Recovery Bounds -/

section BDDSuccess

/-- Finite-parameter classical dual-lattice `BDD` recovery step toward `#1213` (after
`[Regev2009]`; not a standalone formalization of `#1213`, as the `regevSampleRounded`-close
sampler `samp` and rounded search-LWE solver `W` are caller-supplied): for `q ≥ 2`, nonsingular
`B ∈ ℤ^{n × n}`, `√2 * q * η_ε(intLattice B) ≤ r`, target `t₀ = dualLatticeVec B c₀ + e₀` with
`‖e₀‖ ≤ α * q / (√2 * r)` and `‖e₀‖² ≤ dSq`, if `samp` stays within half-`L¹` distance `δ_samp`
of `regevSampleRounded` on every valid dual-lattice `BDD` target `t'` within radius
`α * q / (√2 * r)` and `W` recovers every secret `s : Fin n → ZMod q` with probability at least
`1 - δ_lwe` on `m` independent `discreteLWESample q s (roundedGaussian q β)` draws for all
`β ∈ [α / √2, α]`, then `bddFromLWE` recovers `List.ofFn c₀` with probability at least
`1 - K * (δ_lwe + m * (3 * ε + δ_samp))`, where `K = dualLiftRounds (RowTable.ofMatrix B) dSq`. -/
theorem bddFromLWE_succProb_ge {n q m κ : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ) (dSq : ℚ)
    {r α ε δ_samp δ_lwe : ℝ} (hr : 0 < r) (hα : 0 < α) (hε : 0 < ε) (hδ_samp : 0 ≤ δ_samp)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (he₀_norm : ‖WithLp.toLp 2 e₀‖ ≤ α * (q : ℝ) / (Real.sqrt 2 * r))
    (he₀_sq : ‖WithLp.toLp 2 e₀‖ ^ 2 ≤ (dSq : ℝ))
    (ht₀ : ∀ i : Fin n, (t₀ i : ℝ) = dualLatticeVec B c₀ i + e₀ i)
    (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (hsamp : ∀ t' : Fin n → ℚ,
      let tVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (t' i : ℝ))
      BDD.IsValidInstance
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (α * (q : ℝ) / (Real.sqrt 2 * r)) tVec →
      CloseTo (ProbComp.eval (samp (List.ofFn t')))
        ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r (α / Real.sqrt 2) hr
          tVec).map lweSampleToList)
        (ENNReal.ofReal δ_samp))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ), β ∈ Set.Icc (α / Real.sqrt 2) α →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + δ_samp)) ≤
      ((ProbComp.eval (bddFromLWE q m samp W
        ⟨κ, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure {List.ofFn c₀}).toReal := by
  intro K
  rw [bddFromLWE, intTableDualBasis_ofMatrix hB]
  refine qAdicLiftProb_succProb_ge_dual (q := q) (K := K) (by omega) B hB t₀ c₀ e₀
    (d := α * (q : ℝ) / (Real.sqrt 2 * r)) (δ := δ_lwe + (m : ℝ) * (3 * ε + δ_samp))
    he₀_norm (fun i => by simpa [dualLatticeVec] using ht₀ i)
    (fun j => dualLiftRounds_lt_half hq B e₀ he₀_sq j) (regevModQOracle m samp W) ?_
  intro t' c' hdist
  have hdist' : ‖WithLp.toLp 2 (fun i => (t' i : ℝ)) - dualLatticeVec B c'‖ ≤
      α * (q : ℝ) / (Real.sqrt 2 * r) := hdist
  exact regevModQOracle_succProb_ge B hB hr hα hε hδ_samp hη t' c' hdist' samp
    (hsamp t' ⟨dualLatticeVec B c', dualLatticeVec_mem_dual hB c', hdist'⟩) W
    (hW (fun j => (c' j : ZMod q)))

/-- `BDD.IsSolution` form of the finite-parameter step `bddFromLWE_succProb_ge` (step toward
`#1213`): for any valid dual-lattice `BDD` instance at rational target `t₀` and witness
`x₀ ∈ (intLattice B)*` within distance `d = α * q / (√2 * r)` (and `‖t₀ - x₀‖² ≤ dSq`), the
decoded output `dualLatticeVec B (fun j => raw.getD j.val 0)` equals `x₀` and satisfies
`BDD.IsSolution (intLattice B)* d t₀` with probability at least
`1 - K * (δ_lwe + m * (3 * ε + δ_samp))`. When `2 * d ≤ λ₁((intLattice B)*)`,
`BDD.IsSolution.cvp_of_le_half_minimum` further implies it is an exact `CVP` solution. -/
theorem bddFromLWE_isSolution_prob_ge {n q m κ : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (dSq : ℚ) {x₀ : EuclideanSpace ℝ (Fin n)}
    {r α ε δ_samp δ_lwe : ℝ} (hr : 0 < r) (hα : 0 < α) (hε : 0 < ε) (hδ_samp : 0 ≤ δ_samp)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (hx₀ : BDD.IsSolution
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
      (α * (q : ℝ) / (Real.sqrt 2 * r)) (WithLp.toLp 2 (fun i => (t₀ i : ℝ))) x₀)
    (hsq : ‖WithLp.toLp 2 (fun i => (t₀ i : ℝ)) - x₀‖ ^ 2 ≤ (dSq : ℝ))
    (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (hsamp : ∀ t' : Fin n → ℚ,
      let tVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (t' i : ℝ))
      BDD.IsValidInstance
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (α * (q : ℝ) / (Real.sqrt 2 * r)) tVec →
      CloseTo (ProbComp.eval (samp (List.ofFn t')))
        ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r (α / Real.sqrt 2) hr
          tVec).map lweSampleToList)
        (ENNReal.ofReal δ_samp))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ (s : Fin n → ZMod q) (β : ℝ), β ∈ Set.Icc (α / Real.sqrt 2) α →
      1 - δ_lwe ≤ (((PMF.pi fun _ : Fin m =>
        discreteLWESample q s (roundedGaussian q β)).bind fun X =>
        ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).toOuterMeasure
        {raw | ∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s j}).toReal) :
    let Ldual :=
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (m : ℝ) * (3 * ε + δ_samp)) ≤
      ((ProbComp.eval (bddFromLWE q m samp W
        ⟨κ, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure
        {raw | dualLatticeVec B (fun j => raw.getD j.val 0) = x₀ ∧
          BDD.IsSolution Ldual (α * (q : ℝ) / (Real.sqrt 2 * r))
            (WithLp.toLp 2 (fun i => (t₀ i : ℝ)))
            (dualLatticeVec B (fun j => raw.getD j.val 0))}).toReal := by
  intro Ldual K
  obtain ⟨c₀, rfl, -⟩ := existsUnique_dualLatticeVec_of_mem_dual hB hx₀.mem
  let e₀ : Fin n → ℝ := fun i => (t₀ i : ℝ) - dualLatticeVec B c₀ i
  have hprob := bddFromLWE_succProb_ge (κ := κ) hq B hB t₀ c₀ e₀ dSq hr hα hε hδ_samp hη
    hx₀.dist_le hsq (fun i => by simp [e₀]) samp hsamp W hW
  refine hprob.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  rintro raw rfl
  have hvec : dualLatticeVec B (fun j => (List.ofFn c₀).getD j.val 0) = dualLatticeVec B c₀ :=
    congrArg (dualLatticeVec B) (funext fun j => by simp)
  exact ⟨hvec, hvec.symm ▸ hx₀⟩

/-- Average-case (uniform-secret) search-LWE corollary of `bddFromLWE_succProb_ge` (step toward
`#1213`): wrapping `W` in `rerandomizeLWESolver n q width` removes the all-secret hypothesis at
the cost of an additive `n * q / 2 ^ width` sampling error per round. Combine with
`succProb_wordSolverToListSolver_ge_primeSearchGame` to plug in a `PrimeLWE.searchGame` solver. -/
theorem bddFromLWE_avgLWE_succProb_ge {n q m width κ : ℕ} [NeZero q] (hq : 2 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (t₀ : Fin n → ℚ) (c₀ : Fin n → ℤ) (e₀ : Fin n → ℝ) (dSq : ℚ)
    {r α ε δ_samp δ_lwe : ℝ} (hr : 0 < r) (hα : 0 < α) (hε : 0 < ε) (hδ_samp : 0 ≤ δ_samp)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter (intLattice B) ε ≤ r)
    (he₀_norm : ‖WithLp.toLp 2 e₀‖ ≤ α * (q : ℝ) / (Real.sqrt 2 * r))
    (he₀_sq : ‖WithLp.toLp 2 e₀‖ ^ 2 ≤ (dSq : ℝ))
    (ht₀ : ∀ i : Fin n, (t₀ i : ℝ) = dualLatticeVec B c₀ i + e₀ i)
    (samp : List ℚ → ProbComp (List ℕ × ℕ))
    (hsamp : ∀ t' : Fin n → ℚ,
      let tVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (t' i : ℝ))
      BDD.IsValidInstance
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (α * (q : ℝ) / (Real.sqrt 2 * r)) tVec →
      CloseTo (ProbComp.eval (samp (List.ofFn t')))
        ((regevSampleRounded (intLattice B) (intLatticeBasis B hB) q r (α / Real.sqrt 2) hr
          tVec).map lweSampleToList)
        (ENNReal.ofReal δ_samp))
    (W : List (List ℕ × ℕ) → ProbComp (List ℤ))
    (hW : ∀ β ∈ Set.Icc (α / Real.sqrt 2) α,
      1 - δ_lwe ≤ (((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s' =>
        (PMF.pi fun _ : Fin m => discreteLWESample q s' (roundedGaussian q β)).bind fun X =>
          (ProbComp.eval (W (List.ofFn fun i => lweSampleToList (X i)))).map fun raw =>
            decide (∀ j : Fin n, (raw.getD j.val 0 : ZMod q) = s' j)) true).toReal) :
    let K := dualLiftRounds (RowTable.ofMatrix B) dSq
    1 - (K : ℝ) * (δ_lwe + (n : ℝ) * (q : ℝ) / (2 : ℝ) ^ width + (m : ℝ) * (3 * ε + δ_samp)) ≤
      ((ProbComp.eval (bddFromLWE q m samp (rerandomizeLWESolver n q width W)
        ⟨κ, RowTable.ofMatrix B, List.ofFn t₀, dSq⟩)).toOuterMeasure {List.ofFn c₀}).toReal :=
  bddFromLWE_succProb_ge (κ := κ) hq B hB t₀ c₀ e₀ dSq hr hα hε hδ_samp hη he₀_norm he₀_sq ht₀
    samp hsamp (rerandomizeLWESolver n q width W) fun s β hβ =>
      succProb_rerandomizeLWESolver_ge s (roundedGaussian q β) W (hW β hβ)

end BDDSuccess

end Cslib.Crypto
