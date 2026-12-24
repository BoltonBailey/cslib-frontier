/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
public import CslibFrontier.Foundations.Quantum.JordanProjectors
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Init
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.PhaseGap
public import CslibFrontier.Foundations.Quantum.Walk.SzegedyWalk.Swap
public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.RandomWalk
public import CslibFrontier.Probability.MarkovChain.Spectral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing

/-!
# Szegedy Quantum Walk

Formalizes Szegedy's single-chain (`Q = P`) discrete-time quantum walk on a finite Markov chain
`P : Cslib.Probability.MarkovChain V`, re-exporting `SzegedyWalk.Init`, `SzegedyWalk.Swap`, and
`SzegedyWalk.PhaseGap`:

1. Core operator definitions, `simp` / `szegedy_simps` operator algebra (`Aᴴ A = Bᴴ B = 1`,
   `Aᴴ B = Bᴴ A = D_ℂ`, unitarity, `W = U²`), discriminant norm bound `|μ| ≤ 1`, forward spectral
   mapping, converse spectral exhaustion, and eigenvector reconstruction.
2. Orthogonal invariant-block decomposition (`szegedyEigenbasis`, `invBlock`, `busyOrth`,
   `decompBlock`), inert swap-symmetry projections, and invariance / eigenvector splitting.
3. Exact `λ = ±1` eigenspace characterizations, 2D Jordan plane rotation, `ProjectorPair` /
   Marriott–Watrous alternating-measurement bridge, and block dimension / orthogonality.
4. Walk-level quadratic phase-gap amplification, reversible `D_π^{1/2}` similarity, lazy-chain
   and simple-graph random-walk / Cheeger conductance bridges, and two-state tightness witnesses.

## References

- M. Szegedy, *Quantum Speed-Up of Markov Chain Based Algorithms*, FOCS 2004, pp. 32–41.
- F. Magniez, A. Nayak, J. Roland, M. Santha, *Search via Quantum Walk*, SIAM J. Comput. 40, 2011.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix ComplexOrder
open Cslib.Probability
open Cslib.Probability.MarkovChain (randomWalk degreeStationary isReversible_randomWalk)

public section

namespace Cslib.Quantum

/-! ## 1. Core Definitions, Operator Algebra, Discriminant Bound, and Spectral Correspondence -/

section MatrixEntries
variable {V : Type*}

/-- Transition matrix `(P x y).toReal` of a finite Markov chain `P`. -/
@[expose] noncomputable def transitionMatrix (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun x y => (P x y).toReal

/-- Real symmetric Szegedy discriminant matrix `D_{x,y} = √(P(x, y) P(y, x))`. -/
@[expose] noncomputable def discriminant (P : MarkovChain V) : Matrix V V ℝ :=
  Matrix.of fun x y => Real.sqrt ((P x y).toReal * (P y x).toReal)

/-- Complexification of the Szegedy discriminant matrix `discriminant P`. -/
@[expose] noncomputable def discriminantC (P : MarkovChain V) : Matrix V V ℂ :=
  (discriminant P).map Complex.ofReal

/-- Left-register Szegedy isometry `A_{(x, y), z} = δ_{x, z} √(P(x, y))`. -/
@[expose] noncomputable def szegedyIsometryA [DecidableEq V] (P : MarkovChain V) :
    Matrix (V × V) V ℂ :=
  Matrix.of fun p z => if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0

/-- Entrywise evaluation of `transitionMatrix P`. -/
theorem transitionMatrix_apply (P : MarkovChain V) (x y : V) :
    transitionMatrix P x y = (P x y).toReal := rfl

/-- Every entry of `transitionMatrix P` is non-negative. -/
theorem transitionMatrix_nonneg (P : MarkovChain V) (x y : V) : 0 ≤ transitionMatrix P x y :=
  ENNReal.toReal_nonneg

/-- Entrywise evaluation of `discriminant P`. -/
theorem discriminant_apply (P : MarkovChain V) (x y : V) :
    discriminant P x y = Real.sqrt ((P x y).toReal * (P y x).toReal) := rfl

/-- Every entry of `discriminant P` is non-negative. -/
theorem discriminant_nonneg (P : MarkovChain V) (x y : V) : 0 ≤ discriminant P x y :=
  Real.sqrt_nonneg _

/-- `discriminant P` is a symmetric real matrix. -/
theorem discriminant_transpose (P : MarkovChain V) : (discriminant P)ᵀ = discriminant P :=
  Matrix.ext fun _ _ => by simp only [Matrix.transpose_apply, discriminant_apply, mul_comm]

/-- `discriminant P` is Hermitian. -/
theorem discriminant_isHermitian (P : MarkovChain V) : (discriminant P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, discriminant_transpose]

/-- Entrywise evaluation of `discriminantC P`. -/
theorem discriminantC_apply (P : MarkovChain V) (x y : V) :
    discriminantC P x y = ((Real.sqrt ((P x y).toReal * (P y x).toReal) : ℝ) : ℂ) := rfl

/-- `discriminantC P` is Hermitian. -/
theorem discriminantC_isHermitian (P : MarkovChain V) : (discriminantC P).IsHermitian :=
  Matrix.ext fun _ _ => by simp only [Matrix.conjTranspose_apply, discriminantC_apply,
    Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Each row of `transitionMatrix P` sums to `1`. -/
theorem sum_transitionMatrix_row [Fintype V] (P : MarkovChain V) (x : V) :
    ∑ y : V, transitionMatrix P x y = 1 := Cslib.Probability.PMF.sum_toReal (P x)

/-- Action of `discriminantC P` on a real vector lifted to `ℂ`. -/
theorem discriminantC_mulVec_ofReal [Fintype V] (P : MarkovChain V) (v : V → ℝ) :
    (discriminantC P).mulVec (fun x => (v x : ℂ)) = fun x => ((discriminant P).mulVec v x : ℂ) :=
  funext fun _ => by simp only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

private theorem discriminantC_mulVec_ofReal_comp [Fintype V] (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    (discriminantC P).mulVec (Complex.ofReal ∘ v) = (μ : ℂ) • (Complex.ofReal ∘ v) :=
  funext fun x => by simpa only [Function.comp_def, heig, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul] using congrFun (discriminantC_mulVec_ofReal P v) x

/-- Entrywise evaluation of `szegedyIsometryA P`. -/
theorem szegedyIsometryA_apply [DecidableEq V] (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryA P p z =
      if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0 := rfl

attribute [simp]
  transitionMatrix_apply discriminant_apply discriminantC_apply szegedyIsometryA_apply

end MatrixEntries

section WalkOperatorsAndAlgebra
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Right-register Szegedy isometry `B = S A : ℂ^V → ℂ^(V × V)`. -/
@[expose] noncomputable def szegedyIsometryB (P : MarkovChain V) : Matrix (V × V) V ℂ :=
  szegedySwap V * szegedyIsometryA P

/-- Orthogonal projector `Π_A = A Aᴴ` onto the range of `szegedyIsometryA P`. -/
@[expose] noncomputable def szegedyProjA (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedyIsometryA P * (szegedyIsometryA P)ᴴ

/-- Orthogonal projector `Π_B = B Bᴴ` onto the range of `szegedyIsometryB P`. -/
@[expose] noncomputable def szegedyProjB (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedyIsometryB P * (szegedyIsometryB P)ᴴ

/-- Reflection `R_A = 2 Π_A - 1` about the range of `szegedyIsometryA P`. -/
@[expose] noncomputable def szegedyRefA (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  (2 : ℂ) • szegedyProjA P - 1

/-- Reflection `R_B = 2 Π_B - 1` about the range of `szegedyIsometryB P`. -/
@[expose] noncomputable def szegedyRefB (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  (2 : ℂ) • szegedyProjB P - 1

/-- Single-step Szegedy quantum walk operator `U = S R_A`. -/
@[expose] noncomputable def szegedyStep (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedySwap V * szegedyRefA P

/-- Two-step Szegedy quantum walk operator `W = R_B R_A`. -/
@[expose] noncomputable def szegedyWalk (P : MarkovChain V) : Matrix (V × V) (V × V) ℂ :=
  szegedyRefB P * szegedyRefA P

/-- Entrywise evaluation of `szegedyIsometryB P`. -/
theorem szegedyIsometryB_apply (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryB P p z =
      if p.2 = z then ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) else 0 :=
  szegedySwap_mulVec (fun q => szegedyIsometryA P q z) p

/-- Coordinatewise action of `szegedyIsometryA P` on a vector. -/
theorem szegedyIsometryA_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryA P).mulVec v p = ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) * v p.1 := by
  simp [Matrix.mulVec, dotProduct]

/-- Coordinatewise action of `szegedyIsometryB P` on a vector. -/
theorem szegedyIsometryB_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryB P).mulVec v p = ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) * v p.2 := by
  rw [szegedyIsometryB, ← Matrix.mulVec_mulVec, szegedySwap_mulVec, szegedyIsometryA_mulVec]

/-- `S * A = B`. -/
theorem szegedySwap_mul_isometryA (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryA P = szegedyIsometryB P := rfl

/-- `S * B = A`. -/
theorem szegedySwap_mul_isometryB (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryB P = szegedyIsometryA P :=
  by rw [szegedyIsometryB, ← Matrix.mul_assoc, szegedySwap_mul_self, Matrix.one_mul]

/-- `Aᴴ * S = Bᴴ`. -/
theorem isometryA_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedySwap V = (szegedyIsometryB P)ᴴ :=
  by rw [szegedyIsometryB, Matrix.conjTranspose_mul, szegedySwap_conjTranspose]

/-- `Bᴴ * S = Aᴴ`. -/
theorem isometryB_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedySwap V = (szegedyIsometryA P)ᴴ :=
  by rw [← isometryA_conjTranspose_mul_swap, Matrix.mul_assoc, szegedySwap_mul_self, Matrix.mul_one]

/-- Coordinatewise action of `(szegedyIsometryA P)ᴴ` on a vector. -/
theorem szegedyIsometryA_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (x : V) :
    (szegedyIsometryA P)ᴴ.mulVec ψ x =
      ∑ y : V, ((Real.sqrt (P x y).toReal : ℝ) : ℂ) * ψ (x, y) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, apply_ite star, Finset.sum_ite_irrel]

/-- Coordinatewise action of `(szegedyIsometryB P)ᴴ` on a vector. -/
theorem szegedyIsometryB_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (y : V) :
    (szegedyIsometryB P)ᴴ.mulVec ψ y =
      ∑ x : V, ((Real.sqrt (P y x).toReal : ℝ) : ℂ) * ψ (x, y) := by
  simp only [← isometryA_conjTranspose_mul_swap, ← Matrix.mulVec_mulVec,
    szegedyIsometryA_conjTranspose_mulVec, szegedySwap_mulVec]

/-- `szegedyIsometryA P` is an isometry: `Aᴴ * A = 1`. -/
theorem isometryA_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryA P = 1 := Matrix.ext fun x z => by
  change (szegedyIsometryA P)ᴴ.mulVec (fun p => szegedyIsometryA P p z) x = _
  simp [szegedyIsometryA_conjTranspose_mulVec, Matrix.one_apply, Finset.sum_ite_irrel,
    ← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg, ← Complex.ofReal_sum,
    Cslib.Probability.PMF.sum_toReal (P x)]

/-- `szegedyIsometryB P` is an isometry: `Bᴴ * B = 1`. -/
theorem isometryB_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryB P = 1 := by
  rw [← isometryA_conjTranspose_mul_swap, Matrix.mul_assoc, szegedySwap_mul_isometryB,
    isometryA_conjTranspose_mul_isometryA]

/-- Fundamental overlap identity: `Aᴴ * B = discriminantC P`. -/
theorem isometryA_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryB P = discriminantC P := Matrix.ext fun x y => by
  change (szegedyIsometryA P)ᴴ.mulVec (fun p => szegedyIsometryB P p y) x = _
  simp only [szegedyIsometryA_conjTranspose_mulVec, discriminantC_apply, szegedyIsometryB_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Complex.ofReal_mul,
    ← Real.sqrt_mul ENNReal.toReal_nonneg]

/-- Symmetric overlap identity: `Bᴴ * A = discriminantC P`. -/
theorem isometryB_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryA P = discriminantC P := by
  simpa [(discriminantC_isHermitian P).eq] using
    congrArg Matrix.conjTranspose (isometryA_conjTranspose_mul_isometryB P)

attribute [simp]
  szegedyIsometryB_apply szegedyIsometryA_mulVec szegedyIsometryB_mulVec szegedySwap_mul_isometryB
attribute [simp, szegedy_simps]
  szegedySwap_mul_isometryA isometryA_conjTranspose_mul_swap isometryB_conjTranspose_mul_swap
  isometryA_conjTranspose_mul_isometryA isometryB_conjTranspose_mul_isometryB
  isometryA_conjTranspose_mul_isometryB isometryB_conjTranspose_mul_isometryA

private theorem mulVec_eq_zero_iff_of_isometry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℂ} (hM : Mᴴ * M = 1) (v : n → ℂ) :
    M.mulVec v = 0 ↔ v = 0 :=
  ⟨fun h => by simpa [Matrix.mulVec_mulVec, hM] using congrArg Mᴴ.mulVec h,
   fun h => h ▸ Matrix.mulVec_zero M⟩

private theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    star (M.mulVec u) ⬝ᵥ v = star u ⬝ᵥ Mᴴ.mulVec v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

private theorem dotProduct_star_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix m n ℂ) (u v : n → ℂ) :
    star (M.mulVec u) ⬝ᵥ N.mulVec v = star u ⬝ᵥ (Mᴴ * N).mulVec v := by
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec]

/-- `szegedyIsometryA P` has trivial kernel. -/
theorem szegedyIsometryA_mulVec_eq_zero_iff (P : MarkovChain V) (v : V → ℂ) :
    (szegedyIsometryA P).mulVec v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_isometry (isometryA_conjTranspose_mul_isometryA P) v

/-- `szegedyIsometryB P` has trivial kernel. -/
theorem szegedyIsometryB_mulVec_eq_zero_iff (P : MarkovChain V) (v : V → ℂ) :
    (szegedyIsometryB P).mulVec v = 0 ↔ v = 0 :=
  mulVec_eq_zero_iff_of_isometry (isometryB_conjTranspose_mul_isometryB P) v

/-- `szegedyIsometryA P` preserves Hermitian dot products. -/
theorem dotProduct_star_isometryA_mulVec (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryA P).mulVec u) ⬝ᵥ (szegedyIsometryA P).mulVec v = star u ⬝ᵥ v := by
  rw [dotProduct_star_mulVec, isometryA_conjTranspose_mul_isometryA, Matrix.one_mulVec]

/-- `szegedyIsometryB P` preserves Hermitian dot products. -/
theorem dotProduct_star_isometryB_mulVec (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryB P).mulVec u) ⬝ᵥ (szegedyIsometryB P).mulVec v = star u ⬝ᵥ v := by
  rw [dotProduct_star_mulVec, isometryB_conjTranspose_mul_isometryB, Matrix.one_mulVec]

/-- Cross Hermitian dot product between ranges of `A` and `B` equals the `D` bilinear form. -/
theorem dotProduct_star_isometryA_isometryB (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryA P).mulVec u) ⬝ᵥ (szegedyIsometryB P).mulVec v =
      star u ⬝ᵥ (discriminantC P).mulVec v := by
  rw [dotProduct_star_mulVec, isometryA_conjTranspose_mul_isometryB]

/-- Cross Hermitian dot product between ranges of `B` and `A` equals the `D` bilinear form. -/
theorem dotProduct_star_isometryB_isometryA (P : MarkovChain V) (u v : V → ℂ) :
    star ((szegedyIsometryB P).mulVec u) ⬝ᵥ (szegedyIsometryA P).mulVec v =
      star u ⬝ᵥ (discriminantC P).mulVec v := by
  rw [dotProduct_star_mulVec, isometryB_conjTranspose_mul_isometryA]

attribute [szegedy_simps]
  dotProduct_star_isometryA_mulVec dotProduct_star_isometryB_mulVec
  dotProduct_star_isometryA_isometryB dotProduct_star_isometryB_isometryA

/-- `szegedyProjA P` is Hermitian. -/
theorem szegedyProjA_isHermitian (P : MarkovChain V) : (szegedyProjA P).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (szegedyIsometryA P)

/-- `szegedyProjB P` is Hermitian. -/
theorem szegedyProjB_isHermitian (P : MarkovChain V) : (szegedyProjB P).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (szegedyIsometryB P)

private theorem proj_mul_self_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℂ} (hM : Mᴴ * M = 1) : (M * Mᴴ) * (M * Mᴴ) = M * Mᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul]

/-- `szegedyProjA P` is idempotent: `Π_A * Π_A = Π_A`. -/
theorem szegedyProjA_mul_self (P : MarkovChain V) :
    szegedyProjA P * szegedyProjA P = szegedyProjA P :=
  proj_mul_self_of_isometry (isometryA_conjTranspose_mul_isometryA P)

/-- `szegedyProjB P` is idempotent: `Π_B * Π_B = Π_B`. -/
theorem szegedyProjB_mul_self (P : MarkovChain V) :
    szegedyProjB P * szegedyProjB P = szegedyProjB P :=
  proj_mul_self_of_isometry (isometryB_conjTranspose_mul_isometryB P)

/-- Conjugating `Π_A` by `S` gives `Π_B`. -/
theorem szegedySwap_mul_projA_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyProjA P * szegedySwap V = szegedyProjB P := by
  simp only [szegedyProjA, szegedyProjB, szegedyIsometryB, Matrix.conjTranspose_mul,
    szegedySwap_conjTranspose, Matrix.mul_assoc]

/-- Conjugating `Π_B` by `S` gives `Π_A`. -/
theorem szegedySwap_mul_projB_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyProjB P * szegedySwap V = szegedyProjA P := by
  rw [← szegedySwap_mul_projA_mul_swap, ← Matrix.mul_assoc (szegedySwap V),
    ← Matrix.mul_assoc (szegedySwap V), szegedySwap_mul_self, Matrix.one_mul,
    Matrix.mul_assoc, szegedySwap_mul_self, Matrix.mul_one]

/-- `Π_A * A = A`. -/
theorem szegedyProjA_mul_isometryA (P : MarkovChain V) :
    szegedyProjA P * szegedyIsometryA P = szegedyIsometryA P := by
  rw [szegedyProjA, Matrix.mul_assoc, isometryA_conjTranspose_mul_isometryA, Matrix.mul_one]

/-- `Π_B * B = B`. -/
theorem szegedyProjB_mul_isometryB (P : MarkovChain V) :
    szegedyProjB P * szegedyIsometryB P = szegedyIsometryB P := by
  rw [szegedyProjB, Matrix.mul_assoc, isometryB_conjTranspose_mul_isometryB, Matrix.mul_one]

/-- `Π_A * B = A * D`. -/
theorem szegedyProjA_mul_isometryB (P : MarkovChain V) :
    szegedyProjA P * szegedyIsometryB P = szegedyIsometryA P * discriminantC P := by
  rw [szegedyProjA, Matrix.mul_assoc, isometryA_conjTranspose_mul_isometryB]

/-- `Π_B * A = B * D`. -/
theorem szegedyProjB_mul_isometryA (P : MarkovChain V) :
    szegedyProjB P * szegedyIsometryA P = szegedyIsometryB P * discriminantC P := by
  rw [szegedyProjB, Matrix.mul_assoc, isometryB_conjTranspose_mul_isometryA]

/-- Jordan compression identity: `Π_A * Π_B * Π_A = A * D² * Aᴴ`. -/
theorem szegedyProjA_mul_projB_mul_projA (P : MarkovChain V) :
    szegedyProjA P * szegedyProjB P * szegedyProjA P =
      szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ := by
  simp only [szegedyProjA, szegedyProjB, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryA P)ᴴ,
    isometryA_conjTranspose_mul_isometryB, ← Matrix.mul_assoc (szegedyIsometryB P)ᴴ,
    isometryB_conjTranspose_mul_isometryA]

private theorem reflection_mul_self_of_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M * M = M) : ((2 : ℂ) • M - 1) * ((2 : ℂ) • M - 1) = 1 := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hM,
    Matrix.mul_one, Matrix.one_mul]
  module

private theorem reflection_mul_of_proj_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} {M : Matrix m n ℂ} (hPM : P * M = M) : ((2 : ℂ) • P - 1) * M = M := by
  rw [Matrix.sub_mul, Matrix.smul_mul, hPM, Matrix.one_mul, two_smul, add_sub_cancel_right]

private theorem reflection_isHermitian {n : Type*} [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : ((2 : ℂ) • M - 1).IsHermitian := by
  simp [Matrix.IsHermitian, hM.eq]

/-- `szegedyRefA P` is Hermitian. -/
theorem szegedyRefA_isHermitian (P : MarkovChain V) : (szegedyRefA P).IsHermitian :=
  reflection_isHermitian (szegedyProjA_isHermitian P)

/-- `szegedyRefB P` is Hermitian. -/
theorem szegedyRefB_isHermitian (P : MarkovChain V) : (szegedyRefB P).IsHermitian :=
  reflection_isHermitian (szegedyProjB_isHermitian P)

/-- `szegedyRefA P` is an involution: `R_A * R_A = 1`. -/
theorem szegedyRefA_mul_self (P : MarkovChain V) : szegedyRefA P * szegedyRefA P = 1 :=
  reflection_mul_self_of_idemp (szegedyProjA_mul_self P)

/-- `szegedyRefB P` is an involution: `R_B * R_B = 1`. -/
theorem szegedyRefB_mul_self (P : MarkovChain V) : szegedyRefB P * szegedyRefB P = 1 :=
  reflection_mul_self_of_idemp (szegedyProjB_mul_self P)

/-- `szegedyRefA P` belongs to the unitary group. -/
theorem szegedyRefA_mem_unitaryGroup (P : MarkovChain V) :
    szegedyRefA P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  (szegedyRefA_isHermitian P).mem_unitaryGroup_of_mul_self (szegedyRefA_mul_self P)

/-- `szegedyRefB P` belongs to the unitary group. -/
theorem szegedyRefB_mem_unitaryGroup (P : MarkovChain V) :
    szegedyRefB P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  (szegedyRefB_isHermitian P).mem_unitaryGroup_of_mul_self (szegedyRefB_mul_self P)

/-- Conjugating `R_A` by `S` yields `R_B`. -/
theorem szegedySwap_mul_refA_mul_swap (P : MarkovChain V) :
    szegedySwap V * szegedyRefA P * szegedySwap V = szegedyRefB P := by
  simp [szegedyRefA, szegedyRefB, Matrix.mul_sub, Matrix.sub_mul, szegedySwap_mul_projA_mul_swap]

/-- `R_A * A = A`. -/
theorem szegedyRefA_mul_isometryA (P : MarkovChain V) :
    szegedyRefA P * szegedyIsometryA P = szegedyIsometryA P :=
  reflection_mul_of_proj_mul (szegedyProjA_mul_isometryA P)

/-- `R_B * B = B`. -/
theorem szegedyRefB_mul_isometryB (P : MarkovChain V) :
    szegedyRefB P * szegedyIsometryB P = szegedyIsometryB P :=
  reflection_mul_of_proj_mul (szegedyProjB_mul_isometryB P)

/-- `R_A * B = 2 A D - B`. -/
theorem szegedyRefA_mul_isometryB (P : MarkovChain V) :
    szegedyRefA P * szegedyIsometryB P =
      (2 : ℂ) • (szegedyIsometryA P * discriminantC P) - szegedyIsometryB P := by
  rw [szegedyRefA, Matrix.sub_mul, Matrix.smul_mul, szegedyProjA_mul_isometryB, Matrix.one_mul]

/-- `R_B * A = 2 B D - A`. -/
theorem szegedyRefB_mul_isometryA (P : MarkovChain V) :
    szegedyRefB P * szegedyIsometryA P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P := by
  rw [szegedyRefB, Matrix.sub_mul, Matrix.smul_mul, szegedyProjB_mul_isometryA, Matrix.one_mul]

/-- Single-step action on `A`: `U * A = B`. -/
theorem szegedyStep_mul_isometryA (P : MarkovChain V) :
    szegedyStep P * szegedyIsometryA P = szegedyIsometryB P := by
  rw [szegedyStep, Matrix.mul_assoc, szegedyRefA_mul_isometryA, szegedySwap_mul_isometryA]

/-- Single-step action on `B`: `U * B = 2 B D - A`. -/
theorem szegedyStep_mul_isometryB (P : MarkovChain V) :
    szegedyStep P * szegedyIsometryB P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P := by
  rw [szegedyStep, Matrix.mul_assoc, szegedyRefA_mul_isometryB, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc, szegedySwap_mul_isometryA, szegedySwap_mul_isometryB]

/-- Two-step Szegedy walk equals the square of the single-step operator: `W = U * U`. -/
theorem szegedyWalk_eq_step_mul_step (P : MarkovChain V) :
    szegedyWalk P = szegedyStep P * szegedyStep P := by
  rw [szegedyStep, szegedyWalk, ← Matrix.mul_assoc (szegedySwap V * szegedyRefA P),
    szegedySwap_mul_refA_mul_swap]

/-- Two-step action on `A`: `W * A = 2 B D - A`. -/
theorem szegedyWalk_mul_isometryA (P : MarkovChain V) :
    szegedyWalk P * szegedyIsometryA P =
      (2 : ℂ) • (szegedyIsometryB P * discriminantC P) - szegedyIsometryA P := by
  rw [szegedyWalk, Matrix.mul_assoc, szegedyRefA_mul_isometryA, szegedyRefB_mul_isometryA]

/-- `szegedyStep P` belongs to the unitary group. -/
theorem szegedyStep_mem_unitaryGroup (P : MarkovChain V) :
    szegedyStep P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  Submonoid.mul_mem _ szegedySwap_mem_unitaryGroup (szegedyRefA_mem_unitaryGroup P)

/-- `szegedyWalk P` belongs to the unitary group. -/
theorem szegedyWalk_mem_unitaryGroup (P : MarkovChain V) :
    szegedyWalk P ∈ Matrix.unitaryGroup (V × V) ℂ :=
  Submonoid.mul_mem _ (szegedyRefB_mem_unitaryGroup P) (szegedyRefA_mem_unitaryGroup P)

attribute [simp]
  szegedyProjA_mul_self szegedyProjB_mul_self szegedySwap_mul_projA_mul_swap
  szegedySwap_mul_projB_mul_swap szegedyProjA_mul_isometryA szegedyProjB_mul_isometryB
  szegedyProjA_mul_isometryB szegedyProjB_mul_isometryA szegedyRefA_mul_self szegedyRefB_mul_self
  szegedySwap_mul_refA_mul_swap szegedyRefA_mul_isometryA szegedyRefB_mul_isometryB
  szegedyStep_mul_isometryA

private theorem inner_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = star u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem inner_B_sub_smul_A (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) (α β : ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w)) =
    (1 - (β + star α) * (μ : ℂ) + star α * β) * ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
  simp only [inner_toLp_eq_star_dotProduct, Complex.ofReal_pow,
    ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq, szegedy_simps,
    star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hD]
  ring

private theorem norm_sq_B_sub_real_smul_A (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) (r : ℝ) :
    ‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - (r : ℂ) • (szegedyIsometryA P).mulVec w)‖ ^ 2 =
      (1 - 2 * r * μ + r ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_B_sub_smul_A P hD (r : ℂ) (r : ℂ))
  simp only [← @InnerProductSpace.norm_sq_eq_re_inner ℂ, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    RCLike.re_to_complex, Complex.ofReal_re] at h
  linear_combination h

end WalkOperatorsAndAlgebra

section DiscriminantBound
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem ofReal_comp_ne_zero {v : V → ℝ} (hv : v ≠ 0) : (Complex.ofReal ∘ v) ≠ 0 :=
  fun h => hv (funext fun x => Complex.ofReal_eq_zero.mp (congrFun h x))

private theorem abs_le_one_of_discriminantC_eigen {P : MarkovChain V} {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (h : (discriminantC P).mulVec w = (μ : ℂ) • w) : |μ| ≤ 1 := by
  classical
  have hwpos : 0 < ‖WithLp.toLp 2 w‖ ^ 2 :=
    sq_pos_of_pos <| norm_pos_iff.mpr fun h0 => hw (congrArg WithLp.ofLp h0)
  have hbound (s : ℝ) : 0 ≤ (1 - 2 * s * μ + s ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 :=
    norm_sq_B_sub_real_smul_A P h s ▸ sq_nonneg _
  exact abs_le.mpr ⟨by nlinarith [hbound (-1)], by nlinarith [hbound 1]⟩

/-- Every real eigenvalue `μ` of the Szegedy discriminant matrix satisfies `|μ| ≤ 1`. -/
theorem discriminant_eigenvalue_abs_le_one {P : MarkovChain V} {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (h : (discriminant P).mulVec v = μ • v) : |μ| ≤ 1 :=
  abs_le_one_of_discriminantC_eigen (ofReal_comp_ne_zero hv) (discriminantC_mulVec_ofReal_comp P h)

/-- Real parts of a real-eigenvalue equation for `discriminantC P` give an eigenvector of
`discriminant P`. -/
theorem discriminant_mulVec_re_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).re) = μ • (fun x => (v x).re) := funext fun x => by
  simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun heig x)

/-- Imaginary parts of a real-eigenvalue equation for `discriminantC P` give an eigenvector of
`discriminant P`. -/
theorem discriminant_mulVec_im_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).im) = μ • (fun x => (v x).im) := funext fun x => by
  simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun heig x)

/-- Every complex eigenvector of `discriminantC P` for a real eigenvalue `μ` yields a nonzero real
eigenvector of `discriminant P` for `μ`. -/
theorem exists_real_eigenvector_of_discriminantC {P : MarkovChain V} {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (h : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ∃ v : V → ℝ, v ≠ 0 ∧ (discriminant P).mulVec v = μ • v := by
  by_cases hre0 : (fun x => (w x).re) = 0
  · exact ⟨fun x => (w x).im,
      fun him0 => hw (funext fun x => Complex.ext (congrFun hre0 x) (congrFun him0 x)),
      discriminant_mulVec_im_of_discriminantC h⟩
  · exact ⟨fun x => (w x).re, hre0, discriminant_mulVec_re_of_discriminantC h⟩

/-- Every real eigenvalue `μ` of `discriminantC P` satisfies `|μ| ≤ 1`. -/
theorem discriminantC_eigenvalue_abs_le_one {P : MarkovChain V} {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (h : (discriminantC P).mulVec w = (μ : ℂ) • w) : |μ| ≤ 1 :=
  abs_le_one_of_discriminantC_eigen hw h

end DiscriminantBound

section SpectralCorrespondence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `+`-branch Szegedy eigenvector `w_+ = B w - exp(-i θ) A w` for eigenvalue `exp(i θ)`. -/
@[expose] noncomputable def szegedyEigenvecPos (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    V × V → ℂ :=
  (szegedyIsometryB P).mulVec w -
    Complex.exp (-(Complex.I * (θ : ℂ))) • (szegedyIsometryA P).mulVec w

/-- `-`-branch Szegedy eigenvector `w_- = B w - exp(i θ) A w` for eigenvalue `exp(-i θ)`. -/
@[expose] noncomputable def szegedyEigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    V × V → ℂ :=
  (szegedyIsometryB P).mulVec w -
    Complex.exp (Complex.I * (θ : ℂ)) • (szegedyIsometryA P).mulVec w

private theorem star_exp_neg_I_ofReal (θ : ℝ) :
    star (Complex.exp (-(Complex.I * (θ : ℂ)))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  simp [← Complex.exp_conj]

/-- The left lifting map `A` preserves Euclidean inner products. -/
theorem inner_szegedyIsometryA_mulVec (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) := by
  simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The right lifting map `B` preserves Euclidean inner products. -/
theorem inner_szegedyIsometryB_mulVec (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 w) := by
  simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The cross inner product `⟨A u, B w⟩` equals `⟨u, D_ℂ w⟩`. -/
theorem inner_szegedyIsometryA_szegedyIsometryB (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryA P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) :=
  by simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The cross inner product `⟨B u, A w⟩` equals `⟨u, D_ℂ w⟩`. -/
theorem inner_szegedyIsometryB_szegedyIsometryA (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) :=
  by simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The left lifting map `A` is an isometry on `EuclideanSpace ℂ V`. -/
theorem norm_szegedyIsometryA_mulVec (P : MarkovChain V) (w : V → ℂ) :
    ‖WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)‖ = ‖WithLp.toLp 2 w‖ :=
  Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (isometryA_conjTranspose_mul_isometryA P) (WithLp.toLp 2 w)

/-- The right lifting map `B` is an isometry on `EuclideanSpace ℂ V`. -/
theorem norm_szegedyIsometryB_mulVec (P : MarkovChain V) (w : V → ℂ) :
    ‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w)‖ = ‖WithLp.toLp 2 w‖ :=
  Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (isometryB_conjTranspose_mul_isometryB P) (WithLp.toLp 2 w)

/-- The left lift `A w` is nonzero whenever `w ≠ 0`. -/
theorem szegedyIsometryA_mulVec_ne_zero (P : MarkovChain V) {w : V → ℂ} (hw : w ≠ 0) :
    (szegedyIsometryA P).mulVec w ≠ 0 := mt (szegedyIsometryA_mulVec_eq_zero_iff P w).mp hw

/-- The right lift `B w` is nonzero whenever `w ≠ 0`. -/
theorem szegedyIsometryB_mulVec_ne_zero (P : MarkovChain V) {w : V → ℂ} (hw : w ≠ 0) :
    (szegedyIsometryB P).mulVec w ≠ 0 := mt (szegedyIsometryB_mulVec_eq_zero_iff P w).mp hw

/-- Applying `szegedyStep P` to `A w` produces `B w`. -/
theorem szegedyStep_mulVec_liftA (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryB P).mulVec w :=
  by rw [Matrix.mulVec_mulVec, szegedyStep_mul_isometryA]

/-- Applying `szegedyStep P` to `B w` produces `2 • B (D_ℂ w) - A w`. -/
theorem szegedyStep_mulVec_liftB (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec w) =
      (2 : ℂ) • (szegedyIsometryB P).mulVec ((discriminantC P).mulVec w) -
        (szegedyIsometryA P).mulVec w := by
  simp [Matrix.mulVec_mulVec, szegedyStep_mul_isometryB, Matrix.sub_mulVec, Matrix.smul_mulVec]

private theorem szegedyWalk_mulVec_of_step_eigen (P : MarkovChain V) {α : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = α • ψ) :
    (szegedyWalk P).mulVec ψ = (α * α) • ψ := by
  rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]

private theorem szegedyWalk_mulVec_of_step_exp (P : MarkovChain V) {c : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = Complex.exp c • ψ) :
    (szegedyWalk P).mulVec ψ = Complex.exp (2 * c) • ψ := by
  rw [szegedyWalk_mulVec_of_step_eigen P h, ← Complex.exp_add, two_mul]

attribute [szegedy_simps]
  inner_szegedyIsometryA_mulVec inner_szegedyIsometryB_mulVec
  inner_szegedyIsometryA_szegedyIsometryB inner_szegedyIsometryB_szegedyIsometryA

private theorem isometryB_eq_smul_isometryA_of_eigen_sign (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : μ ^ 2 = 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyIsometryB P).mulVec w = (μ : ℂ) • (szegedyIsometryA P).mulVec w := by
  have h := norm_sq_B_sub_real_smul_A P hD μ
  rw [show 1 - 2 * μ * μ + μ ^ 2 = 0 by linear_combination -hμ, zero_mul, sq_eq_zero_iff,
    norm_eq_zero] at h
  exact sub_eq_zero.mp (congrArg WithLp.ofLp h)

/-! ### Boundary eigenvalues `μ = 1` and `μ = -1` -/

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w = B w`. -/
theorem szegedyIsometryA_mulVec_eq_B_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyIsometryA P).mulVec w = (szegedyIsometryB P).mulVec w := by
  simpa using (isometryB_eq_smul_isometryA_of_eigen_sign P (μ := 1) (one_pow 2) (by simpa)).symm

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyStep P`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w :=
  by rw [szegedyStep_mulVec_liftA, ← szegedyIsometryA_mulVec_eq_B_of_eigen_one P hD]

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_liftA_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  simpa only [mul_one, one_smul] using szegedyWalk_mulVec_of_step_eigen P (α := 1)
    (by simpa only [one_smul] using szegedyStep_mulVec_liftA_of_eigen_one P hD)

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `B w = -(A w)`. -/
theorem szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyIsometryB P).mulVec w = -((szegedyIsometryA P).mulVec w) := by
  simpa using isometryB_eq_smul_isometryA_of_eigen_sign P (μ := -1) (by norm_num) (by simpa)

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `U (A w) = -(A w)`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = -((szegedyIsometryA P).mulVec w) :=
  by rw [szegedyStep_mulVec_liftA, szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hD]

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  simpa only [neg_mul_neg, mul_one, one_smul] using szegedyWalk_mulVec_of_step_eigen P (α := -1)
    (by simpa only [neg_one_smul] using szegedyStep_mulVec_liftA_of_eigen_neg_one P hD)

/-- Forward spectral mapping for a real `(+1)`-eigenpair `(1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryA P).mulVec vC = (szegedyIsometryB P).mulVec vC ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC :=
  have hDC : (discriminantC P).mulVec (Complex.ofReal ∘ v) = Complex.ofReal ∘ v := by
    simpa only [Complex.ofReal_one, one_smul] using discriminantC_mulVec_ofReal_comp P hD
  ⟨szegedyIsometryA_mulVec_eq_B_of_eigen_one P hDC,
   szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
   szegedyStep_mulVec_liftA_of_eigen_one P hDC, szegedyWalk_mulVec_liftA_of_eigen_one P hDC⟩

/-- Forward spectral mapping for a real `(-1)`-eigenpair `(-1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_neg_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (-1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryB P).mulVec vC = -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) = -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC :=
  have hDC : (discriminantC P).mulVec (Complex.ofReal ∘ v) = -(Complex.ofReal ∘ v) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      discriminantC_mulVec_ofReal_comp P hD
  ⟨szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hDC,
   szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
   szegedyStep_mulVec_liftA_of_eigen_neg_one P hDC, szegedyWalk_mulVec_liftA_of_eigen_neg_one P hDC⟩

/-! ### Interior eigenvalues `|μ| < 1` (and general `|μ| ≤ 1`) -/

private theorem exp_sub_exp_neg_eq_two_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, mul_comm Complex.I (θ : ℂ), ← neg_mul]
  linear_combination
    -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_mul_I

private theorem exp_I_cos_pair {θ μ : ℝ} (hcos : Real.cos θ = μ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) = 2 * (μ : ℂ) ∧
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 :=
  ⟨by rw [← hcos, Complex.ofReal_cos, Complex.cos, mul_comm Complex.I, ← neg_mul]
      ring,
   by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

private theorem szegedyEigenvecNeg_eq_pos_neg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    szegedyEigenvecNeg P w θ = szegedyEigenvecPos P w (-θ) := by
  rw [szegedyEigenvecNeg, szegedyEigenvecPos, Complex.ofReal_neg, mul_neg, neg_neg]

private theorem szegedyStep_mulVec_eigenvecPos_of_cos (P : MarkovChain V) {θ μ : ℝ} {w : V → ℂ}
    (hcos : Real.cos θ = μ) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecPos P w θ) =
      Complex.exp (Complex.I * (θ : ℂ)) • szegedyEigenvecPos P w θ := by
  obtain ⟨hsum, hprod⟩ := exp_I_cos_pair hcos
  rw [szegedyEigenvecPos, Matrix.mulVec_sub, Matrix.mulVec_smul, szegedyStep_mulVec_liftB,
    szegedyStep_mulVec_liftA, hD, Matrix.mulVec_smul, smul_smul, ← hsum, smul_sub, smul_smul,
    hprod, add_smul, one_smul]
  module

private theorem norm_sq_szegedyEigenvecPos_of_cos (P : MarkovChain V) {θ μ : ℝ} {w : V → ℂ}
    (hcos : Real.cos θ = μ) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecPos P w θ)‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨hsum, hprod⟩ := exp_I_cos_pair hcos
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, szegedyEigenvecPos, inner_B_sub_smul_A P hD,
    star_exp_neg_I_ofReal, add_comm (Complex.exp (-(Complex.I * (θ : ℂ)))), hsum, hprod]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_add, RCLike.re_to_complex, Complex.ofReal_re]
  ring

private theorem cos_arccos_of_abs_le {μ : ℝ} (hμ : |μ| ≤ 1) : Real.cos (Real.arccos μ) = μ :=
  Real.cos_arccos (abs_le.mp hμ).1 (abs_le.mp hμ).2

/-- Exact eigenrelation `U w_+ = exp(i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) • szegedyEigenvecPos P w (Real.arccos μ) :=
  szegedyStep_mulVec_eigenvecPos_of_cos P (cos_arccos_of_abs_le hμ) hD

/-- Exact eigenrelation `U w_- = exp(-i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
        szegedyEigenvecNeg P w (Real.arccos μ) := by
  simpa only [szegedyEigenvecNeg_eq_pos_neg, ← mul_neg, ← Complex.ofReal_neg] using
    szegedyStep_mulVec_eigenvecPos_of_cos P (by rw [Real.cos_neg, cos_arccos_of_abs_le hμ]) hD

/-- Exact eigenrelation `W w_+ = exp(2 i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) •
        szegedyEigenvecPos P w (Real.arccos μ) :=
  mul_assoc (2 : ℂ) _ _ ▸ szegedyWalk_mulVec_of_step_exp P (szegedyStep_mulVec_eigenvecPos P hμ hD)

/-- Exact eigenrelation `W w_- = exp(-2 i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) •
        szegedyEigenvecNeg P w (Real.arccos μ) :=
  mul_assoc (2 : ℂ) _ _ ▸ mul_neg (2 : ℂ) _ ▸
    szegedyWalk_mulVec_of_step_exp P (szegedyStep_mulVec_eigenvecNeg P hμ hD)

/-- Exact squared-norm identity `‖w_+‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 :=
  norm_sq_szegedyEigenvecPos_of_cos P (cos_arccos_of_abs_le hμ) hD

/-- Exact squared-norm identity `‖w_-‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 :=
  szegedyEigenvecNeg_eq_pos_neg P w _ ▸
    norm_sq_szegedyEigenvecPos_of_cos P (by rw [Real.cos_neg, cos_arccos_of_abs_le hμ]) hD

omit [DecidableEq V] in
private theorem one_sub_sq_pos_of_abs_lt_one {μ : ℝ} (hμ : |μ| < 1) : 0 < 1 - μ ^ 2 :=
  sub_pos.mpr (sq_abs μ ▸ pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero)

omit [DecidableEq V] in
private theorem ne_zero_of_norm_sq_eq {μ : ℝ} {w : V → ℂ} {u : V × V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1)
    (hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2) : u ≠ 0 := fun h0 => by
  rw [h0, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero] at hsq
  exact (mul_pos (mul_pos two_pos (one_sub_sq_pos_of_abs_lt_one hμ))
    (sq_pos_of_pos (norm_pos_iff.mpr fun hlp => hw (congrArg WithLp.ofLp hlp)))).ne hsq

/-- When `w ≠ 0` and `|μ| < 1`, the `+`-branch eigenvector `w_+` is nonzero. -/
theorem szegedyEigenvecPos_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecPos P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq hw hμ (norm_sq_szegedyEigenvecPos P (le_of_lt hμ) hD)

/-- When `w ≠ 0` and `|μ| < 1`, the `-`-branch eigenvector `w_-` is nonzero. -/
theorem szegedyEigenvecNeg_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecNeg P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq hw hμ (norm_sq_szegedyEigenvecNeg P (le_of_lt hμ) hD)

/-- The two forward-branch eigenvectors `w_+` and `w_-` are mutually orthogonal. -/
theorem inner_szegedyEigenvecPos_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    inner ℂ (WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ)))
      (WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))) = 0 := by
  obtain ⟨hsum, hprod⟩ := exp_I_cos_pair (cos_arccos_of_abs_le hμ)
  set z := Complex.exp (Complex.I * (Real.arccos μ : ℂ))
  rw [szegedyEigenvecPos, szegedyEigenvecNeg, inner_B_sub_smul_A P hD, star_exp_neg_I_ofReal,
    show 1 - (z + z) * (μ : ℂ) + z * z = 0 by linear_combination z * hsum - hprod, zero_mul]

/-! ### Explicit span reconstruction of `A w` and `B w` from `w_+` and `w_-` -/

/-- Difference of the two branch eigenvectors: `w_+ - w_- = (2 i sin θ) • A w`. -/
theorem szegedyEigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    szegedyEigenvecPos P w θ - szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryA P).mulVec w := by
  rw [szegedyEigenvecPos, szegedyEigenvecNeg, ← exp_sub_exp_neg_eq_two_I_sin θ]
  module

/-- Weighted difference `e^{i θ} w_+ - e^{-i θ} w_- = (2 i sin θ) • B w`. -/
theorem exp_smul_eigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • szegedyEigenvecPos P w θ -
      Complex.exp (-(Complex.I * (θ : ℂ))) • szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryB P).mulVec w := by
  rw [szegedyEigenvecPos, szegedyEigenvecNeg, ← exp_sub_exp_neg_eq_two_I_sin θ]
  module

private theorem two_mul_I_mul_sin_arccos_ne_zero {μ : ℝ} (hμ : |μ| < 1) :
    (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) <| Complex.ofReal_ne_zero.mpr <|
    Real.sin_arccos μ ▸ (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hμ)).ne'

/-- When `|μ| < 1`, `A w` is an explicit linear combination of `w_+` and `w_-`. -/
theorem szegedyIsometryA_mulVec_eq_linComb_eigenvecs (P : MarkovChain V) {μ : ℝ} (w : V → ℂ)
    (hμ : |μ| < 1) :
    (szegedyIsometryA P).mulVec w =
      (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ))⁻¹ •
        (szegedyEigenvecPos P w (Real.arccos μ) - szegedyEigenvecNeg P w (Real.arccos μ)) := by
  rw [szegedyEigenvecPos_sub_eigenvecNeg, smul_smul,
    inv_mul_cancel₀ (two_mul_I_mul_sin_arccos_ne_zero hμ), one_smul]

/-- When `|μ| < 1`, `B w` is an explicit linear combination of `w_+` and `w_-`. -/
theorem szegedyIsometryB_mulVec_eq_linComb_eigenvecs (P : MarkovChain V) {μ : ℝ} (w : V → ℂ)
    (hμ : |μ| < 1) :
    (szegedyIsometryB P).mulVec w =
      (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ))⁻¹ •
        (Complex.exp (Complex.I * (Real.arccos μ : ℂ)) • szegedyEigenvecPos P w (Real.arccos μ) -
        Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
          szegedyEigenvecNeg P w (Real.arccos μ)) := by
  rw [exp_smul_eigenvecPos_sub_eigenvecNeg, smul_smul,
    inv_mul_cancel₀ (two_mul_I_mul_sin_arccos_ne_zero hμ), one_smul]

/-- Bundled forward spectral mapping for a real interior eigenpair `(μ, v)` (`|μ| < 1`). -/
theorem szegedyForward_interior (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (hD : (discriminant P).mulVec v = μ • v) (hμ : |μ| < 1) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    let θ : ℝ := Real.arccos μ
    let wPos := szegedyEigenvecPos P vC θ
    let wNeg := szegedyEigenvecNeg P vC θ
    wPos ≠ 0 ∧ wNeg ≠ 0 ∧
      ‖WithLp.toLp 2 wPos‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 ∧
      ‖WithLp.toLp 2 wNeg‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 ∧
      inner ℂ (WithLp.toLp 2 wPos) (WithLp.toLp 2 wNeg) = 0 ∧
      (szegedyStep P).mulVec wPos = Complex.exp (Complex.I * (θ : ℂ)) • wPos ∧
      (szegedyStep P).mulVec wNeg = Complex.exp (-(Complex.I * (θ : ℂ))) • wNeg ∧
      (szegedyWalk P).mulVec wPos = Complex.exp (2 * Complex.I * (θ : ℂ)) • wPos ∧
      (szegedyWalk P).mulVec wNeg = Complex.exp (-(2 * Complex.I * (θ : ℂ))) • wNeg :=
  have hDC := discriminantC_mulVec_ofReal_comp P hD
  have hnormV : ‖WithLp.toLp 2 (Complex.ofReal ∘ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Function.comp_apply, Complex.norm_real]
  ⟨szegedyEigenvecPos_ne_zero P (ofReal_comp_ne_zero hv) hμ hDC,
   szegedyEigenvecNeg_ne_zero P (ofReal_comp_ne_zero hv) hμ hDC,
   hnormV ▸ norm_sq_szegedyEigenvecPos P hμ.le hDC, hnormV ▸ norm_sq_szegedyEigenvecNeg P hμ.le hDC,
   inner_szegedyEigenvecPos_eigenvecNeg P hμ.le hDC,
   szegedyStep_mulVec_eigenvecPos P hμ.le hDC, szegedyStep_mulVec_eigenvecNeg P hμ.le hDC,
   szegedyWalk_mulVec_eigenvecPos P hμ.le hDC, szegedyWalk_mulVec_eigenvecNeg P hμ.le hDC⟩

/-- Complete forward spectral trichotomy for any real eigenpair `(μ, v)` of `discriminant P`. -/
theorem szegedyForward_of_real_eigenpair (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (hD : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ 1 ∧
      ((μ = 1 ∧ (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          (szegedyIsometryA P).mulVec (Complex.ofReal ∘ v) ∧
        (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          (szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) ∨
      (μ = -1 ∧ (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          -((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) ∧
        (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) =
          (szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) ∨
      (|μ| < 1 ∧
        szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ) ≠ 0 ∧
        szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ) ≠ 0 ∧
        (szegedyStep P).mulVec (szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (Complex.I * (Real.arccos μ : ℂ)) •
            szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ) ∧
        (szegedyStep P).mulVec (szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) •
            szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ) ∧
        (szegedyWalk P).mulVec (szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) •
            szegedyEigenvecPos P (Complex.ofReal ∘ v) (Real.arccos μ) ∧
        (szegedyWalk P).mulVec (szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ)) =
          Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) •
            szegedyEigenvecNeg P (Complex.ofReal ∘ v) (Real.arccos μ))) := by
  have hle : |μ| ≤ 1 := discriminant_eigenvalue_abs_le_one hv hD
  refine ⟨hle, ?_⟩
  rcases eq_or_lt_of_le hle with habs | hlt
  · rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · exact Or.inl ⟨rfl, (szegedyForward_eigen_one P hv hD).2.2⟩
    · exact Or.inr (Or.inl ⟨rfl, (szegedyForward_eigen_neg_one P hv hD).2.2⟩)
  · obtain ⟨h1, h2, _, _, _, hrest⟩ := szegedyForward_interior P hv hD hlt
    exact Or.inr (Or.inr ⟨hlt, h1, h2, hrest⟩)

/-! ### Action and orthogonal `±1` swap splitting on `ker Aᴴ ∩ ker Bᴴ` -/

/-- On `ker Aᴴ`, the reflection `szegedyRefA P` acts as negation. -/
theorem szegedyRefA_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) : (szegedyRefA P).mulVec ψ = -ψ := by
  simp only [szegedyRefA, szegedyProjA, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero, smul_zero, Matrix.one_mulVec, zero_sub]

/-- On `ker Bᴴ`, the reflection `szegedyRefB P` acts as negation. -/
theorem szegedyRefB_mulVec_of_kerB (P : MarkovChain V) {ψ : V × V → ℂ}
    (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) : (szegedyRefB P).mulVec ψ = -ψ := by
  simp only [szegedyRefB, szegedyProjB, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero, smul_zero, Matrix.one_mulVec, zero_sub]

/-- On `ker Aᴴ`, the single-step walk `szegedyStep P` acts as `-S`. -/
theorem szegedyStep_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec ψ = -((szegedySwap V).mulVec ψ) :=
  by rw [szegedyStep, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_of_kerA P hA, Matrix.mulVec_neg]

/-- On the inert subspace `ker Aᴴ ∩ ker Bᴴ`, `szegedyWalk P` acts as the identity. -/
theorem szegedyWalk_mulVec_of_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec ψ = ψ := by
  rw [szegedyWalk, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_of_kerA P hA, Matrix.mulVec_neg,
    szegedyRefB_mulVec_of_kerB P hB, neg_neg]

/-- Bundled action of `R_A`, `R_B`, `U`, and `W` on `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInert_action (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyRefA P).mulVec ψ = -ψ ∧ (szegedyRefB P).mulVec ψ = -ψ ∧
      (szegedyStep P).mulVec ψ = -((szegedySwap V).mulVec ψ) ∧ (szegedyWalk P).mulVec ψ = ψ :=
  ⟨szegedyRefA_mulVec_of_kerA P hA, szegedyRefB_mulVec_of_kerB P hB,
   szegedyStep_mulVec_of_kerA P hA, szegedyWalk_mulVec_of_inert P hA hB⟩

/-! ### Converse spectral exhaustion and eigenvector reconstruction -/

private theorem norm_eq_one_of_unitary_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {ψ : ι → ℂ} {lam : ℂ}
    (hψ : ψ ≠ 0) (heig : U *ᵥ ψ = lam • ψ) : ‖lam‖ = 1 := by
  have hnorm := Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (Matrix.mem_unitaryGroup_iff'.mp hU) (WithLp.toLp 2 ψ)
  rw [WithLp.ofLp_toLp, heig, WithLp.toLp_smul, norm_smul] at hnorm
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr fun h0 => hψ (congrArg WithLp.ofLp h0))
    (hnorm.trans (one_mul _).symm)

private theorem unit_eq_exp_I_arccos {lam : ℂ} (hnorm : ‖lam‖ = 1) :
    |lam.re| ≤ 1 ∧ lam.re ^ 2 + lam.im ^ 2 = 1 ∧
      (lam = Complex.exp (Complex.I * Real.arccos lam.re) ∨
        lam = Complex.exp (-(Complex.I * Real.arccos lam.re))) := by
  have hsq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, hnorm, one_pow, ← sq] using Complex.normSq_eq_norm_sq lam
  have hre : |lam.re| ≤ 1 := hnorm ▸ Complex.abs_re_le_norm lam
  have hcos := cos_arccos_of_abs_le hre
  refine ⟨hre, hsq, (sq_eq_sq_iff_eq_or_eq_neg.mp
    (show lam.im ^ 2 = Real.sin (Real.arccos lam.re) ^ 2 by
      linear_combination hsq - Real.sin_sq_add_cos_sq (Real.arccos lam.re) +
        (Real.cos (Real.arccos lam.re) + lam.re) * hcos)).imp (fun him => ?_) (fun him => ?_)⟩
  · exact Complex.ext (by rw [mul_comm, Complex.exp_ofReal_mul_I_re, hcos])
      (by rw [mul_comm, Complex.exp_ofReal_mul_I_im, him])
  · rw [← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I]
    exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos])
      (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, him])

/-- Every eigenvalue of `szegedyStep P` lies on the unit circle. -/
theorem szegedyStep_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyStep P).mulVec ψ = lam • ψ) : ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyStep_mem_unitaryGroup P) hψ h

/-- Every eigenvalue of `szegedyWalk P` lies on the unit circle. -/
theorem szegedyWalk_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) : ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyWalk_mem_unitaryGroup P) hψ h

private theorem szegedySwap_mulVec_of_step_eigen (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam • (szegedySwap V *ᵥ ψ) =
      (2 : ℂ) • (szegedyIsometryA P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ)) - ψ := by
  rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, szegedyStep, ← Matrix.mul_assoc,
    szegedySwap_mul_self, Matrix.one_mul, szegedyRefA, szegedyProjA, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]

private theorem szegedyStep_eigenvector_discriminant_eq (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hnorm : ‖lam‖ = 1) (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam • ((szegedyIsometryB P)ᴴ *ᵥ ψ) = (szegedyIsometryA P)ᴴ *ᵥ ψ ∧
      discriminantC P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ) =
        (lam.re : ℂ) • ((szegedyIsometryA P)ᴴ *ᵥ ψ) := by
  set a := (szegedyIsometryA P)ᴴ *ᵥ ψ
  have hS := szegedySwap_mulVec_of_step_eigen P h
  have hab : lam • ((szegedyIsometryB P)ᴴ *ᵥ ψ) = a := by
    simpa only [a, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, szegedy_simps, Matrix.one_mul, ← one_add_one_eq_two, add_smul, one_smul,
      add_sub_cancel_right] using congrArg (szegedyIsometryA P)ᴴ.mulVec hS
  have hDa : lam • a = (2 : ℂ) • (discriminantC P *ᵥ a) - (szegedyIsometryB P)ᴴ *ᵥ ψ := by
    simpa only [a, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      szegedy_simps] using congrArg (szegedyIsometryB P)ᴴ.mulVec hS
  have hb_eq : (szegedyIsometryB P)ᴴ *ᵥ ψ = star lam • a := by
    simpa [smul_smul, Complex.star_def, Complex.conj_mul', hnorm] using congrArg (star lam • ·) hab
  refine ⟨hab, smul_right_injective (V → ℂ) (two_ne_zero (α := ℂ)) <|
    show (2 : ℂ) • (discriminantC P *ᵥ a) = (2 : ℂ) • ((lam.re : ℂ) • a) by
      rw [smul_smul, show (2 : ℂ) * (lam.re : ℂ) = lam + star lam from
        (by exact_mod_cast (Complex.add_conj lam).symm), add_smul, ← hb_eq, hDa, sub_add_cancel]⟩

/-- Converse spectral exhaustion for `szegedyStep P`: every eigenvalue `lam` is `1`, `-1`, or
`exp (± I * arccos μ)` for some real eigenvalue `μ` of `discriminant P` with `|μ| < 1`. -/
theorem szegedyStep_spectrum_exhaustive (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam = 1 ∨ lam = -1 ∨
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(Complex.I * Real.arccos μ))) := by
  refine (em (lam = 1 ∨ lam = -1)).elim (Or.imp_right Or.inl) fun hpm => ?_
  have hnorm := szegedyStep_eigenvalue_norm_eq_one P hψ h
  obtain ⟨hab, hDeig⟩ := szegedyStep_eigenvector_discriminant_eq P hnorm h
  have ha_ne : (szegedyIsometryA P)ᴴ *ᵥ ψ ≠ 0 := fun ha => by
    have hb := (smul_eq_zero.mp (hab.trans ha)).resolve_left
      (norm_ne_zero_iff.mp (hnorm.symm ▸ one_ne_zero))
    exact hpm <| mul_self_eq_one_iff.mp <| smul_left_injective ℂ hψ <|
      show (lam * lam) • ψ = (1 : ℂ) • ψ by
        rw [← szegedyWalk_mulVec_of_step_eigen P h, szegedyWalk_mulVec_of_inert P ha hb, one_smul]
  obtain ⟨v, hv, hveig⟩ := exists_real_eigenvector_of_discriminantC ha_ne hDeig
  obtain ⟨hre_le, hsq, hexp⟩ := unit_eq_exp_I_arccos hnorm
  refine Or.inr (Or.inr ⟨lam.re, v, hv, hveig, lt_of_le_of_ne hre_le fun habs => ?_, hexp⟩)
  have him0 : lam.im = 0 := by nlinarith [sq_abs lam.re, habs]
  exact hpm ((eq_or_eq_neg_of_abs_eq habs).imp (fun hre => Complex.ext hre him0)
    (fun hre => Complex.ext (by simp [hre]) (by simp [him0])))

/-- Converse spectral exhaustion for `szegedyWalk P`: every eigenvalue `lam` is `1` or
`exp (± 2 * I * arccos μ)` for some real eigenvalue `μ` of `discriminant P` with `|μ| < 1`. -/
theorem szegedyWalk_spectrum_exhaustive (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (2 * Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(2 * Complex.I * Real.arccos μ))) := by
  refine (em (lam = 1)).imp_right fun h1 => ?_
  let ζ : ℂ := Complex.exp (((lam.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hζsq : ζ * ζ = lam := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves]
    simpa only [szegedyWalk_eigenvalue_norm_eq_one P hψ h, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I lam
  obtain ⟨z, φ, hzsq, hφ, hstep⟩ :
      ∃ z φ, z * z = lam ∧ φ ≠ 0 ∧ (szegedyStep P).mulVec φ = z • φ := by
    by_cases hφ : szegedyStep P *ᵥ ψ + ζ • ψ = 0
    · exact ⟨-ζ, ψ, by rw [neg_mul_neg, hζsq], hψ,
        (eq_neg_of_add_eq_zero_left hφ).trans (neg_smul ζ ψ).symm⟩
    · exact ⟨ζ, szegedyStep P *ᵥ ψ + ζ • ψ, hζsq, hφ, by
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← szegedyWalk_eq_step_mul_step, h,
          Matrix.mulVec_smul, ← hζsq, smul_add, smul_smul, add_comm]⟩
  rcases szegedyStep_spectrum_exhaustive P hφ hstep with rfl | rfl | ⟨μ, v, hv, hveig, hμlt, hz⟩
  · exact absurd (hzsq.symm.trans (mul_one 1)) h1
  · exact absurd (hzsq.symm.trans (by norm_num)) h1
  · exact ⟨μ, v, hv, hveig, hμlt, hz.imp
      (fun hc => by rw [← hzsq, hc, ← Complex.exp_add, ← two_mul, mul_assoc])
      (fun hc => by rw [← hzsq, hc, ← Complex.exp_add, ← two_mul, mul_neg, mul_assoc])⟩

/-- Reconstruction `(1 - lam ^ 2) • ψ = 2 • (A *ᵥ a - lam • (B *ᵥ a))` for `a = Aᴴ *ᵥ ψ`. -/
theorem szegedyStep_eigenvec_formula (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    (1 - lam ^ 2) • ψ =
      (2 : ℂ) • (szegedyIsometryA P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ) -
        lam • (szegedyIsometryB P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ))) := by
  have heq1 := eq_sub_iff_add_eq.mp (szegedySwap_mulVec_of_step_eigen P h)
  have heq2 : lam • ψ + szegedySwap V *ᵥ ψ =
      (2 : ℂ) • (szegedyIsometryB P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ)) := by
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      szegedy_simps, Matrix.one_mulVec] using congrArg (szegedySwap V).mulVec heq1
  rw [show (1 - lam ^ 2) • ψ =
    (lam • (szegedySwap V *ᵥ ψ) + ψ) - lam • (lam • ψ + szegedySwap V *ᵥ ψ) by module, heq1, heq2]
  module

end SpectralCorrespondence

/-! ## 2. Orthogonal Invariant-Block Decomposition -/

section OrthogonalDecomposition
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Inert swap-symmetry projections on `ker Aᴴ ∩ ker Bᴴ` -/

/-- `szegedyInertPos V ψ` stays in `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInertPos_mem_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyIsometryA P)ᴴ.mulVec (szegedyInertPos V ψ) = 0 ∧
      (szegedyIsometryB P)ᴴ.mulVec (szegedyInertPos V ψ) = 0 := by
  simp only [szegedyInertPos, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    szegedy_simps, hA, hB, sub_self, smul_zero, and_self]

/-- `szegedyInertNeg V ψ` stays in `ker Aᴴ ∩ ker Bᴴ`. -/
theorem szegedyInertNeg_mem_inert (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyIsometryA P)ᴴ.mulVec (szegedyInertNeg V ψ) = 0 ∧
      (szegedyIsometryB P)ᴴ.mulVec (szegedyInertNeg V ψ) = 0 := by
  simp only [szegedyInertNeg, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    szegedy_simps, hA, hB, add_zero, smul_zero, and_self]

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertPos V ψ` is a `(+1)`-eigenvector of `szegedyStep P`. -/
theorem szegedyStep_mulVec_inertPos (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec (szegedyInertPos V ψ) = szegedyInertPos V ψ := by
  rw [szegedyStep_mulVec_of_kerA P (szegedyInertPos_mem_inert P hA hB).1, szegedyInertPos,
    Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, szegedySwap_mul_self,
    Matrix.one_mulVec, ← smul_neg, neg_sub]

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is a `(-1)`-eigenvector of `szegedyStep P`. -/
theorem szegedyStep_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec (szegedyInertNeg V ψ) = -(szegedyInertNeg V ψ) := by
  rw [szegedyStep_mulVec_of_kerA P (szegedyInertNeg_mem_inert P hA hB).1, szegedyInertNeg,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, szegedySwap_mul_self,
    Matrix.one_mulVec, add_comm]

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertPos V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertPos (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertPos V ψ) = szegedyInertPos V ψ :=
  let ⟨hA', hB'⟩ := szegedyInertPos_mem_inert P hA hB
  szegedyWalk_mulVec_of_inert P hA' hB'

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertNeg V ψ) = szegedyInertNeg V ψ :=
  let ⟨hA', hB'⟩ := szegedyInertNeg_mem_inert P hA hB
  szegedyWalk_mulVec_of_inert P hA' hB'

/-! ### Orthogonal invariant-block decomposition -/

private theorem toEuclideanLin_eq_toLp {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin M x = WithLp.toLp 2 (M.mulVec x.ofLp) :=
  WithLp.ofLp_injective 2 rfl

private theorem toEuclideanLin_mul_aux {l m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix l m ℂ) (N : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M N).symm

private theorem toEuclideanLin_inner_adjoint_aux {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    inner ℂ (Matrix.toEuclideanLin M x) y = inner ℂ x (Matrix.toEuclideanLin Mᴴ y) := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Canonical orthonormal eigenbasis of `discriminantC P`. -/
@[expose] noncomputable def szegedyEigenbasis (P : MarkovChain V) :
    OrthonormalBasis V ℂ (EuclideanSpace ℂ V) :=
  (discriminantC_isHermitian P).eigenvectorBasis

/-- Real eigenvalues of `discriminantC P`, indexed by `V`. -/
@[expose] noncomputable def szegedyEigenvalue (P : MarkovChain V) (j : V) : ℝ :=
  (discriminantC_isHermitian P).eigenvalues j

/-- Invariant block `span {A (b j), B (b j)}` for the `j`-th eigenpair of `discriminantC P`. -/
@[expose] noncomputable def invBlock (P : MarkovChain V) (j : V) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  Submodule.span ℂ
    {WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp),
     WithLp.toLp 2 ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp)}

/-- Common orthogonal complement `ker Aᴴ ⊓ ker Bᴴ` of the ranges of `A` and `B`. -/
@[expose] noncomputable def busyOrth (P : MarkovChain V) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  LinearMap.ker (Matrix.toEuclideanLin (szegedyIsometryA P)ᴴ) ⊓
    LinearMap.ker (Matrix.toEuclideanLin (szegedyIsometryB P)ᴴ)

/-- Indexed orthogonal block family over `Option V`: `none ↦ busyOrth P`,
`some j ↦ invBlock P j`. -/
@[expose] noncomputable def decompBlock (P : MarkovChain V) :
    Option V → Submodule ℂ (EuclideanSpace ℂ (V × V))
  | none => busyOrth P
  | some j => invBlock P j

/-- Proof-irrelevance bridge `szegedyEigenbasis P = hDc.eigenvectorBasis`. -/
theorem szegedyEigenbasis_eq_eigenvectorBasis (P : MarkovChain V)
    (hDc : (discriminantC P).IsHermitian) : szegedyEigenbasis P = hDc.eigenvectorBasis := rfl

/-- Proof-irrelevance bridge `szegedyEigenvalue P j = hDc.eigenvalues j`. -/
theorem szegedyEigenvalue_eq_eigenvalues (P : MarkovChain V)
    (hDc : (discriminantC P).IsHermitian) (j : V) : szegedyEigenvalue P j = hDc.eigenvalues j := rfl

/-- Eigenvector equation `(discriminantC P).mulVec (b j) = μ_j • (b j)`. -/
theorem szegedyEigenbasis_mulVec (P : MarkovChain V) (j : V) :
    (discriminantC P).mulVec (szegedyEigenbasis P j).ofLp =
      (szegedyEigenvalue P j : ℂ) • (szegedyEigenbasis P j).ofLp := funext fun x => by
  simpa [szegedyEigenbasis, szegedyEigenvalue, Complex.real_smul] using
    congrFun ((discriminantC_isHermitian P).mulVec_eigenvectorBasis j) x

/-- Euclidean linear-map form of the eigenvector equation for `szegedyEigenbasis P`. -/
theorem szegedyEigenbasis_toEuclideanLin (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (discriminantC P) (szegedyEigenbasis P j) =
      (szegedyEigenvalue P j : ℂ) • szegedyEigenbasis P j :=
  WithLp.ofLp_injective 2 (szegedyEigenbasis_mulVec P j)

/-- Every basis vector in `szegedyEigenbasis P` is nonzero. -/
theorem szegedyEigenbasis_ne_zero (P : MarkovChain V) (j : V) : szegedyEigenbasis P j ≠ 0 :=
  (szegedyEigenbasis P).orthonormal.ne_zero j

/-- `szegedyIsometryA P` preserves inner products (`Aᴴ A = I`). -/
theorem inner_toEuclideanLin_szegedyIsometryA (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryA P) u)
      (Matrix.toEuclideanLin (szegedyIsometryA P) v) = inner ℂ u v := by
  simp only [toEuclideanLin_eq_toLp, szegedy_simps, WithLp.toLp_ofLp]

/-- `szegedyIsometryB P` preserves inner products (`Bᴴ B = I`). -/
theorem inner_toEuclideanLin_szegedyIsometryB (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) = inner ℂ u v := by
  simp only [toEuclideanLin_eq_toLp, szegedy_simps, WithLp.toLp_ofLp]

/-- Cross inner product `⟪A u, B v⟫ = ⟪u, D v⟫`. -/
theorem inner_toEuclideanLin_szegedyIsometryA_B (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryA P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by
  simp only [toEuclideanLin_eq_toLp, szegedy_simps, WithLp.toLp_ofLp]

/-- Cross inner product `⟪B u, A v⟫ = ⟪u, D v⟫`. -/
theorem inner_toEuclideanLin_szegedyIsometryB_A (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryA P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by
  simp only [toEuclideanLin_eq_toLp, szegedy_simps, WithLp.toLp_ofLp]

/-- Equivalent `Matrix.toEuclideanLin` span presentation of `invBlock P j`. -/
theorem invBlock_eq_span_toEuclideanLin (P : MarkovChain V) (j : V) :
    invBlock P j = Submodule.span ℂ
      {Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j),
       Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)} := rfl

/-- Explicit linear-combination characterization of membership in `invBlock P j`. -/
theorem mem_invBlock_iff (P : MarkovChain V) (j : V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ invBlock P j ↔
      ∃ α β : ℂ,
        α • Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) +
          β • Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) = φ := by
  rw [invBlock_eq_span_toEuclideanLin, Submodule.mem_span_pair]

/-- Explicit `WithLp.toLp` characterization of membership in `invBlock P j`. -/
theorem mem_invBlock_iff_toLp (P : MarkovChain V) (j : V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ invBlock P j ↔
      ∃ α β : ℂ,
        α • WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp) +
          β • WithLp.toLp 2 ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp) = φ :=
  Submodule.mem_span_pair

/-- Coordinatewise `mulVec` characterization of membership in `busyOrth P`. -/
theorem mem_busyOrth_iff (P : MarkovChain V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ busyOrth P ↔
      (szegedyIsometryA P)ᴴ.mulVec φ.ofLp = 0 ∧ (szegedyIsometryB P)ᴴ.mulVec φ.ofLp = 0 := by
  simp [busyOrth, toEuclideanLin_eq_toLp, ← WithLp.toLp_zero, (WithLp.toLp_injective 2).eq_iff]

private theorem inner_eq_zero_of_mem_span_lifts (P : MarkovChain V) {u v : V → ℂ} {ν : ℝ}
    (hv : (discriminantC P).mulVec v = (ν : ℂ) • v)
    (horth : inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = 0) :
    ∀ x ∈ Submodule.span ℂ
        {WithLp.toLp 2 ((szegedyIsometryA P).mulVec u),
         WithLp.toLp 2 ((szegedyIsometryB P).mulVec u)},
      ∀ y ∈ Submodule.span ℂ
        {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v),
         WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)}, inner ℂ x y = 0 := by
  intro x hx y hy
  rcases Submodule.mem_span_pair.mp hx with ⟨a₁, a₂, rfl⟩
  rcases Submodule.mem_span_pair.mp hy with ⟨b₁, b₂, rfl⟩
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, szegedy_simps,
    hv, WithLp.toLp_smul, horth, mul_zero, add_zero]

/-- Distinct invariant blocks `invBlock P j` and `invBlock P k` (`j ≠ k`) are orthogonal. -/
theorem invBlock_isOrtho (P : MarkovChain V) {j k : V} (hjk : j ≠ k) :
    invBlock P j ⟂ invBlock P k :=
  Submodule.isOrtho_iff_inner_eq.mpr <|
    inner_eq_zero_of_mem_span_lifts P (szegedyEigenbasis_mulVec P k)
      (by simpa only [WithLp.toLp_ofLp] using (szegedyEigenbasis P).orthonormal.inner_eq_zero hjk)

/-- Elementwise orthogonality between distinct invariant blocks. -/
theorem inner_eq_zero_of_mem_invBlock (P : MarkovChain V) {j k : V} (hjk : j ≠ k)
    {x y : EuclideanSpace ℂ (V × V)} (hx : x ∈ invBlock P j) (hy : y ∈ invBlock P k) :
    inner ℂ x y = 0 :=
  (invBlock_isOrtho P hjk).inner_eq hx hy

/-- Every invariant block `invBlock P j` is orthogonal to `busyOrth P`. -/
theorem invBlock_isOrtho_busyOrth (P : MarkovChain V) (j : V) :
    invBlock P j ⟂ busyOrth P := Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy => by
  rcases (mem_invBlock_iff P j x).mp hx with ⟨α, β, rfl⟩
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker] at hy
  simp [inner_add_left, inner_smul_left, toEuclideanLin_inner_adjoint_aux, hy.1, hy.2]

/-- `busyOrth P` is orthogonal to every invariant block `invBlock P j`. -/
theorem busyOrth_isOrtho_invBlock (P : MarkovChain V) (j : V) : busyOrth P ⟂ invBlock P j :=
  (invBlock_isOrtho_busyOrth P j).symm

/-- Elementwise orthogonality between `invBlock P j` and `busyOrth P`. -/
theorem inner_eq_zero_of_mem_invBlock_busyOrth (P : MarkovChain V) (j : V)
    {x y : EuclideanSpace ℂ (V × V)} (hx : x ∈ invBlock P j) (hy : y ∈ busyOrth P) :
    inner ℂ x y = 0 :=
  (invBlock_isOrtho_busyOrth P j).inner_eq hx hy

/-- The family `j ↦ invBlock P j` forms an `OrthogonalFamily`. -/
theorem invBlock_orthogonalFamily (P : MarkovChain V) :
    OrthogonalFamily ℂ (fun j : V => ↥(invBlock P j)) (fun j => (invBlock P j).subtypeₗᵢ) :=
  fun _ _ hjk x y => (invBlock_isOrtho P hjk).inner_eq x.property y.property

/-- The combined `Option V` family `decompBlock P` forms an `OrthogonalFamily`. -/
theorem decompBlock_orthogonalFamily (P : MarkovChain V) :
    OrthogonalFamily ℂ (fun o : Option V => ↥(decompBlock P o))
      (fun o => (decompBlock P o).subtypeₗᵢ) := by
  rintro (_ | j) (_ | k) hne x y
  · exact absurd rfl hne
  · exact (busyOrth_isOrtho_invBlock P k).inner_eq x.property y.property
  · exact (invBlock_isOrtho_busyOrth P j).inner_eq x.property y.property
  · exact (invBlock_isOrtho P fun h => hne (congrArg some h)).inner_eq x.property y.property

/-- The orthogonal complement of `⨆ j, invBlock P j` is `busyOrth P`. -/
theorem orthogonal_iSup_invBlock (P : MarkovChain V) : (⨆ j : V, invBlock P j)ᗮ = busyOrth P := by
  refine le_antisymm (fun ψ hψ => ?_)
    (Submodule.isOrtho_iff_le.mp (Submodule.isOrtho_iSup_right.mpr (busyOrth_isOrtho_invBlock P)))
  have hker (M : Matrix (V × V) V ℂ)
      (hM : ∀ j, Matrix.toEuclideanLin M (szegedyEigenbasis P j) ∈ invBlock P j) :
      Matrix.toEuclideanLin Mᴴ ψ = 0 := (szegedyEigenbasis P).repr.injective <| by
    ext j
    simpa only [map_zero, WithLp.ofLp_zero, Pi.zero_apply, OrthonormalBasis.repr_apply_apply,
      ← toEuclideanLin_inner_adjoint_aux] using
      (Submodule.mem_orthogonal _ _).mp hψ _ (Submodule.mem_iSup_of_mem j (hM j))
  exact ⟨hker _ fun j => Submodule.subset_span (Set.mem_insert _ _),
    hker _ fun j => Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- The orthogonal complement of `busyOrth P` is `⨆ j, invBlock P j`. -/
theorem orthogonal_busyOrth (P : MarkovChain V) : (busyOrth P)ᗮ = ⨆ j : V, invBlock P j := by
  rw [← orthogonal_iSup_invBlock P, Submodule.orthogonal_orthogonal]

/-- Completeness of the orthogonal direct sum: `busyOrth P ⊔ ⨆ j, invBlock P j = ⊤`. -/
theorem busyOrth_sup_iSup_invBlock_eq_top (P : MarkovChain V) :
    busyOrth P ⊔ ⨆ j : V, invBlock P j = ⊤ := by
  rw [← orthogonal_iSup_invBlock P, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Completeness of the `Option V`-indexed family `decompBlock P`. -/
theorem iSup_decompBlock_eq_top (P : MarkovChain V) : ⨆ o : Option V, decompBlock P o = ⊤ :=
  (iSup_option _).trans (busyOrth_sup_iSup_invBlock_eq_top P)

/-- Explicit `starProjection` decomposition of every `ψ : EuclideanSpace ℂ (V × V)`. -/
theorem starProjection_decomp (P : MarkovChain V) (ψ : EuclideanSpace ℂ (V × V)) :
    (busyOrth P).starProjection ψ + ∑ j : V, (invBlock P j).starProjection ψ = ψ := by
  simpa only [Fintype.sum_option, decompBlock] using
    (decompBlock_orthogonalFamily P).sum_projection_of_mem_iSup ψ
      (iSup_decompBlock_eq_top P ▸ Submodule.mem_top)

/-- Existence of an orthogonal decomposition `ψ = ψ₀ + ∑ j, ψb j`. -/
theorem exists_orthogonal_decomp (P : MarkovChain V) (ψ : EuclideanSpace ℂ (V × V)) :
    ∃ (ψ₀ : EuclideanSpace ℂ (V × V)) (ψb : V → EuclideanSpace ℂ (V × V)),
      ψ₀ ∈ busyOrth P ∧ (∀ j, ψb j ∈ invBlock P j) ∧ ψ = ψ₀ + ∑ j, ψb j :=
  ⟨(busyOrth P).starProjection ψ, fun j => (invBlock P j).starProjection ψ,
    Submodule.starProjection_apply_mem _ ψ, fun _ => Submodule.starProjection_apply_mem _ ψ,
    (starProjection_decomp P ψ).symm⟩

/-- A zero sum of orthogonal components in `busyOrth P` and `invBlock P j` vanishes term-by-term. -/
theorem orthogonal_decomp_eq_zero (P : MarkovChain V)
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j) (hsum : ψ₀ + ∑ j, ψb j = 0) :
    ψ₀ = 0 ∧ ∀ j, ψb j = 0 := by
  let f : ∀ o : Option V, ↥(decompBlock P o) := Option.rec ⟨ψ₀, h₀⟩ fun j => ⟨ψb j, hb j⟩
  have h0 : ∑ o : Option V, ‖f o‖ ^ 2 = 0 := by
    simpa only [Fintype.sum_option, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, f, hsum,
      norm_zero, zero_pow two_ne_zero] using
      ((decompBlock_orthogonalFamily P).norm_sum f Finset.univ).symm
  have hall (o : Option V) : (f o).val = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 o (Finset.mem_univ o)
  exact ⟨hall none, fun j => hall (some j)⟩

/-- Uniqueness of the orthogonal decomposition into `busyOrth P` and `invBlock P j`. -/
theorem orthogonal_decomp_unique (P : MarkovChain V)
    {ψ₀ φ₀ : EuclideanSpace ℂ (V × V)} {ψb φb : V → EuclideanSpace ℂ (V × V)}
    (hψ₀ : ψ₀ ∈ busyOrth P) (hφ₀ : φ₀ ∈ busyOrth P)
    (hψb : ∀ j, ψb j ∈ invBlock P j) (hφb : ∀ j, φb j ∈ invBlock P j)
    (heq : ψ₀ + ∑ j, ψb j = φ₀ + ∑ j, φb j) : ψ₀ = φ₀ ∧ ∀ j, ψb j = φb j := by
  have hz := orthogonal_decomp_eq_zero P (Submodule.sub_mem _ hψ₀ hφ₀)
    (fun j => Submodule.sub_mem _ (hψb j) (hφb j))
    (by rw [Finset.sum_sub_distrib, sub_add_sub_comm, sub_eq_zero.mpr heq])
  exact ⟨sub_eq_zero.mp hz.1, fun j => sub_eq_zero.mp (hz.2 j)⟩

/-- Any orthogonal decomposition `ψ = ψ₀ + ∑ j, ψb j` equals the `starProjection` components. -/
theorem orthogonal_decomp_eq_starProjection (P : MarkovChain V)
    {ψ ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j) (hsum : ψ = ψ₀ + ∑ j, ψb j) :
    ψ₀ = (busyOrth P).starProjection ψ ∧ ∀ j, ψb j = (invBlock P j).starProjection ψ :=
  orthogonal_decomp_unique P h₀ (Submodule.starProjection_apply_mem _ ψ)
    hb (fun _ => Submodule.starProjection_apply_mem _ ψ)
    (hsum.symm.trans (starProjection_decomp P ψ).symm)

/-! ### Action, invariance, and eigenvector splitting -/

/-- Single-step action on `A (b j)`: `U (A (b j)) = B (b j)`. -/
theorem szegedyStep_apply_liftA_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyStep P)
      (Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j)) =
      Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) := by
  rw [← toEuclideanLin_mul_aux, szegedyStep_mul_isometryA]

/-- Single-step action on `B (b j)`: `U (B (b j)) = (2 μ_j) • B (b j) - A (b j)`. -/
theorem szegedyStep_apply_liftB_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyStep P)
      (Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)) =
      ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) :=
  WithLp.ofLp_injective 2 <| by
    simpa only [toEuclideanLin_eq_toLp, WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_smul,
      szegedyEigenbasis_mulVec, Matrix.mulVec_smul, smul_smul] using
      szegedyStep_mulVec_liftB P (szegedyEigenbasis P j).ofLp

/-- Two-step walk action on `A (b j)`: `W (A (b j)) = (2 μ_j) • B (b j) - A (b j)`. -/
theorem szegedyWalk_apply_liftA_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyWalk P)
      (Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j)) =
      ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux, szegedyStep_apply_liftA_eigenbasis,
    szegedyStep_apply_liftB_eigenbasis]

/-- Two-step walk action on `B (b j)`:
`W (B (b j)) = (4 μ_j^2 - 1) • B (b j) - (2 μ_j) • A (b j)`. -/
theorem szegedyWalk_apply_liftB_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyWalk P)
      (Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j)) =
      ((4 : ℂ) * (szegedyEigenvalue P j : ℂ) ^ 2 - 1) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
          Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux, szegedyStep_apply_liftB_eigenbasis,
    map_sub, map_smul, szegedyStep_apply_liftB_eigenbasis, szegedyStep_apply_liftA_eigenbasis]
  module

/-- The swap operator preserves `busyOrth P`. -/
theorem szegedySwap_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedySwap V) φ ∈ busyOrth P := by
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker] at hφ ⊢
  exact ⟨by rw [← toEuclideanLin_mul_aux, isometryA_conjTranspose_mul_swap, hφ.2],
    by rw [← toEuclideanLin_mul_aux, isometryB_conjTranspose_mul_swap, hφ.1]⟩

/-- On `busyOrth P`, `szegedyStep P` acts as `-szegedySwap V`. -/
theorem szegedyStep_apply_of_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) :
    Matrix.toEuclideanLin (szegedyStep P) φ = -(Matrix.toEuclideanLin (szegedySwap V) φ) :=
  WithLp.ofLp_injective 2 (szegedyStep_mulVec_of_kerA P ((mem_busyOrth_iff P φ).mp hφ).1)

/-- On `busyOrth P`, `szegedyWalk P` acts as the identity. -/
theorem szegedyWalk_apply_of_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyWalk P) φ = φ :=
  let ⟨hA, hB⟩ := (mem_busyOrth_iff P φ).mp hφ
  WithLp.ofLp_injective 2 (szegedyWalk_mulVec_of_inert P hA hB)

/-- `busyOrth P` is invariant under `szegedyStep P`. -/
theorem szegedyStep_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyStep P) φ ∈ busyOrth P :=
  szegedyStep_apply_of_mem_busyOrth P hφ ▸ Submodule.neg_mem _ (szegedySwap_mem_busyOrth P hφ)

/-- `busyOrth P` is invariant under `szegedyWalk P`. -/
theorem szegedyWalk_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyWalk P) φ ∈ busyOrth P := by
  rwa [szegedyWalk_apply_of_mem_busyOrth P hφ]

/-- Every invariant block `invBlock P j` is invariant under `szegedyStep P`. -/
theorem szegedyStep_mem_invBlock (P : MarkovChain V) (j : V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ invBlock P j) : Matrix.toEuclideanLin (szegedyStep P) φ ∈ invBlock P j := by
  rcases (mem_invBlock_iff P j φ).mp hφ with ⟨α, β, rfl⟩
  refine (mem_invBlock_iff P j _).mpr ⟨-β, α + (2 : ℂ) * (szegedyEigenvalue P j : ℂ) * β, ?_⟩
  rw [map_add, map_smul, map_smul, szegedyStep_apply_liftA_eigenbasis,
    szegedyStep_apply_liftB_eigenbasis]
  module

/-- Every invariant block `invBlock P j` is invariant under `szegedyWalk P`. -/
theorem szegedyWalk_mem_invBlock (P : MarkovChain V) (j : V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ invBlock P j) : Matrix.toEuclideanLin (szegedyWalk P) φ ∈ invBlock P j := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux]
  exact szegedyStep_mem_invBlock P j (szegedyStep_mem_invBlock P j hφ)

/-- Submodule-map invariance of `busyOrth P` under `szegedyStep P`. -/
theorem map_szegedyStep_busyOrth_le (P : MarkovChain V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyStep P)) (busyOrth P) ≤ busyOrth P :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyStep_mem_busyOrth P hφ

/-- Submodule-map invariance of `busyOrth P` under `szegedyWalk P`. -/
theorem map_szegedyWalk_busyOrth_le (P : MarkovChain V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyWalk P)) (busyOrth P) ≤ busyOrth P :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyWalk_mem_busyOrth P hφ

/-- Submodule-map invariance of `invBlock P j` under `szegedyStep P`. -/
theorem map_szegedyStep_invBlock_le (P : MarkovChain V) (j : V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyStep P)) (invBlock P j) ≤ invBlock P j :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyStep_mem_invBlock P j hφ

/-- Submodule-map invariance of `invBlock P j` under `szegedyWalk P`. -/
theorem map_szegedyWalk_invBlock_le (P : MarkovChain V) (j : V) :
    Submodule.map (Matrix.toEuclideanLin (szegedyWalk P)) (invBlock P j) ≤ invBlock P j :=
  fun _ ⟨_, hφ, h⟩ => h ▸ szegedyWalk_mem_invBlock P j hφ

/-- Any eigenvalue of `szegedyStep P` attained in `busyOrth P` is `±1`. -/
theorem szegedyStep_eigenvalue_of_mem_busyOrth (P : MarkovChain V) {lam : ℂ}
    {φ : EuclideanSpace ℂ (V × V)} (hφ : φ ∈ busyOrth P) (hne : φ ≠ 0)
    (heig : Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ) : lam = 1 ∨ lam = -1 :=
  mul_self_eq_one_iff.mp <| smul_left_injective ℂ hne <| show (lam * lam) • φ = (1 : ℂ) • φ by
    rw [← smul_smul, ← heig, ← map_smul, ← heig, ← toEuclideanLin_mul_aux,
      ← szegedyWalk_eq_step_mul_step, szegedyWalk_apply_of_mem_busyOrth P hφ, one_smul]

/-- Any eigenvalue of `szegedyWalk P` attained in `busyOrth P` is `1`. -/
theorem szegedyWalk_eigenvalue_of_mem_busyOrth (P : MarkovChain V) {lam : ℂ}
    {φ : EuclideanSpace ℂ (V × V)} (hφ : φ ∈ busyOrth P) (hne : φ ≠ 0)
    (heig : Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ) : lam = 1 :=
  smul_left_injective ℂ hne <| show lam • φ = (1 : ℂ) • φ by
    rw [← heig, szegedyWalk_apply_of_mem_busyOrth P hφ, one_smul]

/-- General orthogonal-component eigenvector splitting for any operator preserving `busyOrth P`
and every `invBlock P j`. -/
theorem orthogonal_decomp_eigenvector_split (P : MarkovChain V)
    (T : EuclideanSpace ℂ (V × V) →ₗ[ℂ] EuclideanSpace ℂ (V × V))
    (hT₀ : ∀ x ∈ busyOrth P, T x ∈ busyOrth P) (hTb : ∀ j, ∀ x ∈ invBlock P j, T x ∈ invBlock P j)
    {lam : ℂ} {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : T (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    T ψ₀ = lam • ψ₀ ∧ ∀ j, T (ψb j) = lam • ψb j :=
  orthogonal_decomp_unique P (hT₀ ψ₀ h₀) (Submodule.smul_mem _ lam h₀)
    (fun j => hTb j (ψb j) (hb j)) (fun j => Submodule.smul_mem _ lam (hb j))
    (by rw [← map_sum, ← map_add, ← Finset.smul_sum, ← smul_add, heig])

/-- `starProjection` form of general orthogonal-component eigenvector splitting. -/
theorem orthogonal_decomp_starProjection_eigenvector_split (P : MarkovChain V)
    (T : EuclideanSpace ℂ (V × V) →ₗ[ℂ] EuclideanSpace ℂ (V × V))
    (hT₀ : ∀ x ∈ busyOrth P, T x ∈ busyOrth P) (hTb : ∀ j, ∀ x ∈ invBlock P j, T x ∈ invBlock P j)
    {lam : ℂ} {ψ : EuclideanSpace ℂ (V × V)} (heig : T ψ = lam • ψ) :
    T ((busyOrth P).starProjection ψ) = lam • (busyOrth P).starProjection ψ ∧
      ∀ j, T ((invBlock P j).starProjection ψ) = lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_eigenvector_split P T hT₀ hTb (Submodule.starProjection_apply_mem _ ψ)
    (fun _ => Submodule.starProjection_apply_mem _ ψ) (by rwa [starProjection_decomp P ψ])

/-- Orthogonal-component eigenvector splitting for `szegedyStep P`. -/
theorem szegedyStep_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : Matrix.toEuclideanLin (szegedyStep P) (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    Matrix.toEuclideanLin (szegedyStep P) ψ₀ = lam • ψ₀ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyStep P) (ψb j) = lam • ψb j :=
  orthogonal_decomp_eigenvector_split P _ (fun _ => szegedyStep_mem_busyOrth P)
    (fun j _ => szegedyStep_mem_invBlock P j) h₀ hb heig

/-- `starProjection` eigenvector splitting for `szegedyStep P`. -/
theorem szegedyStep_starProjection_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ : EuclideanSpace ℂ (V × V)} (heig : Matrix.toEuclideanLin (szegedyStep P) ψ = lam • ψ) :
    Matrix.toEuclideanLin (szegedyStep P) ((busyOrth P).starProjection ψ) =
        lam • (busyOrth P).starProjection ψ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyStep P) ((invBlock P j).starProjection ψ) =
        lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_starProjection_eigenvector_split P _ (fun _ => szegedyStep_mem_busyOrth P)
    (fun j _ => szegedyStep_mem_invBlock P j) heig

/-- Orthogonal-component eigenvector splitting for `szegedyWalk P`. -/
theorem szegedyWalk_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : Matrix.toEuclideanLin (szegedyWalk P) (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    Matrix.toEuclideanLin (szegedyWalk P) ψ₀ = lam • ψ₀ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyWalk P) (ψb j) = lam • ψb j :=
  orthogonal_decomp_eigenvector_split P _ (fun _ => szegedyWalk_mem_busyOrth P)
    (fun j _ => szegedyWalk_mem_invBlock P j) h₀ hb heig

/-- `starProjection` eigenvector splitting for `szegedyWalk P`. -/
theorem szegedyWalk_starProjection_eigenvector_split (P : MarkovChain V) {lam : ℂ}
    {ψ : EuclideanSpace ℂ (V × V)} (heig : Matrix.toEuclideanLin (szegedyWalk P) ψ = lam • ψ) :
    Matrix.toEuclideanLin (szegedyWalk P) ((busyOrth P).starProjection ψ) =
        lam • (busyOrth P).starProjection ψ ∧
      ∀ j, Matrix.toEuclideanLin (szegedyWalk P) ((invBlock P j).starProjection ψ) =
        lam • (invBlock P j).starProjection ψ :=
  orthogonal_decomp_starProjection_eigenvector_split P _ (fun _ => szegedyWalk_mem_busyOrth P)
    (fun j _ => szegedyWalk_mem_invBlock P j) heig

private theorem exists_nonzero_decomp_eigenvector (P : MarkovChain V)
    (M : Matrix (V × V) (V × V) ℂ)
    (hM₀ : ∀ x ∈ busyOrth P, Matrix.toEuclideanLin M x ∈ busyOrth P)
    (hMb : ∀ j, ∀ x ∈ invBlock P j, Matrix.toEuclideanLin M x ∈ invBlock P j)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : M.mulVec ψ = lam • ψ) :
    (∃ φ ∈ busyOrth P, φ ≠ 0 ∧ Matrix.toEuclideanLin M φ = lam • φ) ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin M φ = lam • φ := by
  let ψE : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 ψ
  have hsplit := orthogonal_decomp_starProjection_eigenvector_split P _ hM₀ hMb
    (WithLp.ofLp_injective 2 heig)
  by_cases h0 : (busyOrth P).starProjection ψE = 0
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (f := fun j : V => (invBlock P j).starProjection ψE)
      fun hz => hψ <| congrArg WithLp.ofLp <|
        (starProjection_decomp P ψE).symm.trans (by rw [h0, hz, add_zero, WithLp.toLp_zero])
    exact Or.inr ⟨j, _, Submodule.starProjection_apply_mem _ ψE, hj, hsplit.2 j⟩
  · exact Or.inl ⟨_, Submodule.starProjection_apply_mem _ ψE, h0, hsplit.1⟩

/-- Every nonzero `lam`-eigenvector of `szegedyStep P` either forces `lam = ±1` or projects to a
nonzero `lam`-eigenvector in some `invBlock P j`. -/
theorem szegedyStep_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam = 1 ∨ lam = -1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ :=
  (exists_nonzero_decomp_eigenvector P (szegedyStep P) (fun _ => szegedyStep_mem_busyOrth P)
    (fun j _ => szegedyStep_mem_invBlock P j) hψ heig).elim
    (fun ⟨_, hφ, hne, hφeig⟩ =>
      (szegedyStep_eigenvalue_of_mem_busyOrth P hφ hne hφeig).imp_right Or.inl)
    (Or.inr ∘ Or.inr)

/-- Every nonzero `lam`-eigenvector of `szegedyWalk P` either forces `lam = 1` or projects to a
nonzero `lam`-eigenvector in some `invBlock P j`. -/
theorem szegedyWalk_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ :=
  (exists_nonzero_decomp_eigenvector P (szegedyWalk P) (fun _ => szegedyWalk_mem_busyOrth P)
    (fun j _ => szegedyWalk_mem_invBlock P j) hψ heig).imp_left
    fun ⟨_, hφ, hne, hφeig⟩ => szegedyWalk_eigenvalue_of_mem_busyOrth P hφ hne hφeig

end OrthogonalDecomposition

/-! ## 3. Exact `±1` Eigenspaces, 2D Jordan Planes, and `ProjectorPair` Bridge -/

section JordanSubspaces
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Exact `λ = ±1` eigenspace characterizations -/

private theorem dotProduct_star_isometryA_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ = 0) (v : V → ℂ) :
    star ψ ⬝ᵥ (szegedyIsometryA P *ᵥ v) = 0 := by
  rw [← Matrix.conjTranspose_conjTranspose (szegedyIsometryA P), ← star_mulVec_dotProduct,
    hkerA, star_zero, zero_dotProduct]

private theorem szegedyStep_eigenspace_sign_iff (P : MarkovChain V) (ψ : V × V → ℂ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    szegedyStep P *ᵥ ψ = (ε : ℂ) • ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = (-(ε : ℂ)) • ψ_perp ∧ discriminantC P *ᵥ v = (ε : ℂ) • v ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v) = 0 := by
  have ⟨hεsq, hεnorm⟩ : ε ^ 2 = 1 ∧ ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> norm_num
  constructor
  · intro hψ
    obtain ⟨hab, hDv⟩ := szegedyStep_eigenvector_discriminant_eq P hεnorm hψ
    rw [Complex.ofReal_re] at hDv
    set v := (szegedyIsometryA P)ᴴ *ᵥ ψ
    set ψ_perp := ψ - szegedyIsometryA P *ᵥ v
    have hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 := by
      simp [ψ_perp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, v]
    have hBψ : (szegedyIsometryB P)ᴴ *ᵥ ψ = (ε : ℂ) • v := by
      simpa [smul_smul, ← sq, ← Complex.ofReal_pow, hεsq] using congrArg ((ε : ℂ) • ·) hab
    refine ⟨ψ_perp, v, (sub_add_cancel _ _).symm, hkerA,
      by simp [ψ_perp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBψ, hDv],
      ?_, hDv, dotProduct_star_isometryA_of_kerA P hkerA v⟩
    rw [neg_smul, ← neg_eq_iff_eq_neg]
    refine add_right_cancel (b := (ε : ℂ) • (szegedyIsometryA P *ᵥ v)) ?_
    rw [← smul_add, ← szegedyStep_mulVec_of_kerA P hkerA,
      ← isometryB_eq_smul_isometryA_of_eigen_sign P hεsq hDv, ← szegedyStep_mulVec_liftA,
      ← Matrix.mulVec_add, sub_add_cancel, hψ]
  · rintro ⟨ψ_perp, v, rfl, hkerA, -, hswap, hv, -⟩
    rw [Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA, hswap, neg_smul, neg_neg,
      szegedyStep_mulVec_liftA, isometryB_eq_smul_isometryA_of_eigen_sign P hεsq hv, smul_add]

/-- A vector `ψ` is fixed by `szegedyWalk P` if and only if `Π_A ψ = Π_B ψ`. -/
theorem szegedyWalk_mulVec_eq_self_iff_projA_eq_projB (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyWalk P *ᵥ ψ = ψ ↔ szegedyProjA P *ᵥ ψ = szegedyProjB P *ᵥ ψ := by
  have hR : szegedyWalk P *ᵥ ψ = ψ ↔ szegedyRefA P *ᵥ ψ = szegedyRefB P *ᵥ ψ :=
    ⟨fun h => by simpa only [szegedyWalk, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        szegedyRefB_mul_self, Matrix.one_mul] using congrArg (szegedyRefB P).mulVec h,
     fun h => by rw [szegedyWalk, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec,
        szegedyRefB_mul_self, Matrix.one_mulVec]⟩
  simpa only [szegedyRefA, szegedyRefB, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_left_inj,
    (smul_right_injective (V × V → ℂ) (two_ne_zero (α := ℂ))).eq_iff] using hR

/-- Complete orthogonal decomposition of the `λ = 1` eigenspace of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_decomp (P : MarkovChain V) {ψ : V × V → ℂ}
    (hψ : szegedyWalk P *ᵥ ψ = ψ) :
    ∃ (ψ_perp : V × V → ℂ) (v_pos v_neg : V → ℂ),
      ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg ∧
      (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
      discriminantC P *ᵥ v_pos = v_pos ∧ discriminantC P *ᵥ v_neg = -v_neg ∧
      star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 ∧
      star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 ∧
      star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  have hU2 : szegedyStep P *ᵥ (szegedyStep P *ᵥ ψ) = ψ := by
    rwa [Matrix.mulVec_mulVec, ← szegedyWalk_eq_step_mul_step]
  obtain ⟨p₁, v_pos, h1, hA1, hB1, -, hvpos, -⟩ :=
    (szegedyStep_eigenspace_sign_iff P ((2 : ℂ)⁻¹ • (ψ + szegedyStep P *ᵥ ψ)) (Or.inl rfl)).1 <| by
      simp [Matrix.mulVec_smul, Matrix.mulVec_add, hU2, add_comm]
  obtain ⟨p₂, v_neg, h2, hA2, hB2, -, hvneg, -⟩ :=
    (szegedyStep_eigenspace_sign_iff P ((2 : ℂ)⁻¹ • (ψ - szegedyStep P *ᵥ ψ)) (Or.inr rfl)).1 <| by
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hU2]
      module
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_one_smul] at hvpos hvneg
  have hkerA : (szegedyIsometryA P)ᴴ *ᵥ (p₁ + p₂) = 0 := by simp [Matrix.mulVec_add, hA1, hA2]
  refine ⟨p₁ + p₂, v_pos, v_neg, ?_, hkerA, by simp [Matrix.mulVec_add, hB1, hB2], hvpos, hvneg,
    dotProduct_star_isometryA_of_kerA P hkerA v_pos,
    dotProduct_star_isometryA_of_kerA P hkerA v_neg, ?_⟩
  · rw [show ψ = (2 : ℂ)⁻¹ • (ψ + szegedyStep P *ᵥ ψ) + (2 : ℂ)⁻¹ • (ψ - szegedyStep P *ᵥ ψ) by
      module, h1, h2]
    module
  · rw [dotProduct_star_isometryA_mulVec]
    refine self_eq_neg.mp ?_
    simpa [star_mulVec_dotProduct, (discriminantC_isHermitian P).eq, hvneg] using
      (congrArg (· ⬝ᵥ v_neg) (congrArg star hvpos)).symm

/-- Exact characterization of the `λ = 1` eigenspace of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyWalk P *ᵥ ψ = ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_pos v_neg : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        discriminantC P *ᵥ v_pos = v_pos ∧ discriminantC P *ᵥ v_neg = -v_neg ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 ∧
        star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 :=
  ⟨szegedyWalk_eigenspace_one_decomp P, by
    rintro ⟨ψ_perp, v_pos, v_neg, rfl, hkerA, hkerB, hvpos, hvneg, -, -, -⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_add, szegedyWalk_mulVec_of_inert P hkerA hkerB,
      szegedyWalk_mulVec_liftA_of_eigen_one P hvpos,
      szegedyWalk_mulVec_liftA_of_eigen_neg_one P hvneg]⟩

/-- Uniqueness of the `λ = 1` eigenspace decomposition of `szegedyWalk P`. -/
theorem szegedyWalk_eigenspace_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_pos v_pos' v_neg v_neg' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg =
      ψ_perp' + szegedyIsometryA P *ᵥ v_pos' + szegedyIsometryA P *ᵥ v_neg')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0)
    (hpos : discriminantC P *ᵥ v_pos = v_pos) (hpos' : discriminantC P *ᵥ v_pos' = v_pos')
    (hneg : discriminantC P *ᵥ v_neg = -v_neg) (hneg' : discriminantC P *ᵥ v_neg' = -v_neg') :
    ψ_perp = ψ_perp' ∧ v_pos = v_pos' ∧ v_neg = v_neg' := by
  have hsum : v_pos + v_neg = v_pos' + v_neg' := by
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec,
      hkerA, hkerA', zero_add] using congrArg (szegedyIsometryA P)ᴴ.mulVec heq
  have hdiff : v_pos - v_neg = v_pos' - v_neg' := by
    simpa only [Matrix.mulVec_add, hpos, hpos', hneg, hneg', ← sub_eq_add_neg] using
      congrArg (discriminantC P).mulVec hsum
  simp only [funext_iff, Pi.add_apply, Pi.sub_apply] at hsum hdiff
  have hvpos : v_pos = v_pos' := funext fun x => by linear_combination (hsum x + hdiff x) / 2
  have hvneg : v_neg = v_neg' := funext fun x => by linear_combination (hsum x - hdiff x) / 2
  exact ⟨add_right_cancel (add_right_cancel (hvpos ▸ hvneg ▸ heq)), hvpos, hvneg⟩

/-- Exact characterization of the `λ = +1` eigenspace of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_pos : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = -ψ_perp ∧ discriminantC P *ᵥ v_pos = v_pos ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 := by
  simpa using szegedyStep_eigenspace_sign_iff P ψ (Or.inl rfl)

/-- Exact characterization of the `λ = -1` eigenspace of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_neg_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = -ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_neg : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_neg ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = ψ_perp ∧ discriminantC P *ᵥ v_neg = -v_neg ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  simpa using szegedyStep_eigenspace_sign_iff P ψ (Or.inr rfl)

/-- Uniqueness of the `λ = +1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_pos v_pos' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_pos = ψ_perp' + szegedyIsometryA P *ᵥ v_pos')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_pos = v_pos' := by
  have hv : v_pos = v_pos' := by
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec,
      hkerA, hkerA', zero_add] using congrArg (szegedyIsometryA P)ᴴ.mulVec heq
  exact ⟨add_right_cancel (hv ▸ heq), hv⟩

/-- Uniqueness of the `λ = -1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_neg_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_neg v_neg' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_neg = ψ_perp' + szegedyIsometryA P *ᵥ v_neg')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_neg = v_neg' :=
  szegedyStep_eigenspace_one_decomp_unique P heq hkerA hkerA'

/-! ### 2D Jordan plane and rotation iteration -/

/-- Orthogonal partner of `A *ᵥ v` in `span {A *ᵥ v, B *ᵥ v}` for eigenangle `θ`. -/
@[expose] noncomputable def jordanOrtho (P : MarkovChain V) (v : V → ℂ) (θ : ℝ) : V × V → ℂ :=
  ((Real.sin θ)⁻¹ : ℂ) •
    (szegedyIsometryB P *ᵥ v - (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v))

/-- Expansion of `B *ᵥ v` in the `(A *ᵥ v, jordanOrtho P v θ)` basis. -/
theorem szegedyIsometryB_mulVec_eq_jordan (P : MarkovChain V) (v : V → ℂ) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    szegedyIsometryB P *ᵥ v =
      (Real.cos θ : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin θ : ℂ) • jordanOrtho P v θ := by
  rw [jordanOrtho, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hsin), one_smul,
    add_sub_cancel]

private theorem sin_sq_add_cos_sq_C (θ : ℝ) : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq θ

/-- `A *ᵥ v` and `jordanOrtho P v θ` are orthogonal. -/
theorem star_isometryA_dotProduct_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    star (szegedyIsometryA P *ᵥ v) ⬝ᵥ jordanOrtho P v θ = 0 := by
  simp only [jordanOrtho, dotProduct_smul, dotProduct_sub, szegedy_simps, hv, sub_self, smul_zero]

/-- `jordanOrtho P v θ` has the same squared norm as `v`. -/
theorem star_jordanOrtho_dotProduct_self (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    star (jordanOrtho P v θ) ⬝ᵥ jordanOrtho P v θ = star v ⬝ᵥ v := by
  have hinv := inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hsin)
  simp only [jordanOrtho, star_smul, smul_dotProduct, dotProduct_smul, star_sub, sub_dotProduct,
    dotProduct_sub, szegedy_simps, hv, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  linear_combination (Real.sin θ : ℂ)⁻¹ ^ 2 * (star v ⬝ᵥ v) * -(sin_sq_add_cos_sq_C θ) +
    ((Real.sin θ : ℂ)⁻¹ * (Real.sin θ : ℂ) + 1) * (star v ⬝ᵥ v) * hinv

/-- For a unit eigenvector `v` of `discriminantC P` with eigenvalue `cos θ` (`sin θ ≠ 0`),
`(A *ᵥ v, jordanOrtho P v θ)` is orthonormal. -/
theorem orthonormal_jordanPlane_of_unit (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v)
    (hunit : star v ⬝ᵥ v = 1) :
    Orthonormal ℂ (fun i : Fin 2 =>
      if i = 0 then WithLp.toLp 2 (szegedyIsometryA P *ᵥ v)
      else WithLp.toLp 2 (jordanOrtho P v θ)) := orthonormal_iff_ite.mpr fun i j => by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
      inner_toLp_eq_star_dotProduct, dotProduct_star_isometryA_mulVec,
      star_isometryA_dotProduct_jordanOrtho P hv, star_jordanOrtho_dotProduct_self P hsin hv, hunit]
  rw [← inner_toLp_eq_star_dotProduct, inner_eq_zero_symm, inner_toLp_eq_star_dotProduct,
    star_isometryA_dotProduct_jordanOrtho P hv]

private theorem szegedyStep_mulVec_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    szegedyStep P *ᵥ jordanOrtho P v θ =
      -(Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.cos θ : ℂ) • jordanOrtho P v θ := by
  have hB := szegedyStep_mulVec_liftB P v
  rw [hv, Matrix.mulVec_smul, szegedyIsometryB_mulVec_eq_jordan P v hsin, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, szegedyStep_mulVec_liftA,
    szegedyIsometryB_mulVec_eq_jordan P v hsin] at hB
  exact smul_right_injective (V × V → ℂ) (Complex.ofReal_ne_zero.2 hsin) <| funext fun p => by
    have hp := congrFun hB p
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hp ⊢
    linear_combination hp + (szegedyIsometryA P *ᵥ v) p * sin_sq_add_cos_sq_C θ

/-- Exact `T`-step 2D plane rotation of `szegedyStep P ^ T` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyStep_pow_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) (α : ℝ) :
    (szegedyStep P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  induction T with
  | zero => simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, szegedyStep_mulVec_liftA, szegedyIsometryB_mulVec_eq_jordan P v hsin,
      szegedyStep_mulVec_jordanOrtho P hsin hv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← add_assoc, Real.cos_add (α + (k : ℝ) * θ) θ, Real.sin_add (α + (k : ℝ) * θ) θ]
    push_cast
    module

/-- Exact `T`-step 2D plane rotation of `szegedyWalk P ^ T` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyWalk_pow_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) (α : ℝ) :
    (szegedyWalk P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  simpa [szegedyWalk_eq_step_mul_step, ← sq, ← pow_mul] using
    szegedyStep_pow_mulVec_jordanPlane P hsin hv (2 * T) α

/-- Single-step 2D plane rotation of `szegedyWalk P` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyWalk_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (α : ℝ) :
    szegedyWalk P *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * θ) : ℂ) • jordanOrtho P v θ := by
  simpa using szegedyWalk_pow_mulVec_jordanPlane P hsin hv 1 α

/-- `T`-step rotation of `szegedyWalk P ^ T` starting from `szegedyIsometryA P *ᵥ v`. -/
theorem szegedyWalk_pow_mulVec_isometryA (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) :
    (szegedyWalk P ^ T) *ᵥ (szegedyIsometryA P *ᵥ v) =
      (Real.cos (2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  simpa using szegedyWalk_pow_mulVec_jordanPlane P hsin hv T 0

omit [DecidableEq V] in
private theorem real_eigen_to_cos_discriminantC (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) :
    Real.sin (Real.arccos μ) ≠ 0 ∧
      discriminantC P *ᵥ (fun x => (v x : ℂ)) =
        (Real.cos (Real.arccos μ) : ℂ) • (fun x => (v x : ℂ)) :=
  ⟨Real.sin_arccos μ ▸ (Real.sqrt_pos.2 (one_sub_sq_pos_of_abs_lt_one hμ)).ne',
   (Real.cos_arccos (abs_lt.1 hμ).1.le (abs_lt.1 hμ).2.le).symm ▸
     discriminantC_mulVec_ofReal_comp P hv⟩

/-- Real-eigenvector specialization of `szegedyWalk_pow_mulVec_jordanPlane`. -/
theorem szegedyWalk_pow_mulVec_of_real_eigen (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) (T : ℕ) (α : ℝ) :
    let vC : V → ℂ := fun x => (v x : ℂ)
    let θ : ℝ := Real.arccos μ
    (szegedyWalk P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ vC) + (Real.sin α : ℂ) • jordanOrtho P vC θ) =
      (Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ vC) +
        (Real.sin (α + 2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P vC θ :=
  let ⟨hsin, hvC⟩ := real_eigen_to_cos_discriminantC P hμ hv
  szegedyWalk_pow_mulVec_jordanPlane P hsin hvC T α

/-- Real-eigenvector specialization of `szegedyStep_pow_mulVec_jordanPlane`. -/
theorem szegedyStep_pow_mulVec_of_real_eigen (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) (T : ℕ) (α : ℝ) :
    let vC : V → ℂ := fun x => (v x : ℂ)
    let θ : ℝ := Real.arccos μ
    (szegedyStep P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ vC) + (Real.sin α : ℂ) • jordanOrtho P vC θ) =
      (Real.cos (α + (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ vC) +
        (Real.sin (α + (T : ℝ) * θ) : ℂ) • jordanOrtho P vC θ :=
  let ⟨hsin, hvC⟩ := real_eigen_to_cos_discriminantC P hμ hv
  szegedyStep_pow_mulVec_jordanPlane P hsin hvC T α

/-! ### Canonical `ProjectorPair` and Marriott–Watrous spectral bridge -/

/-- The canonical `ProjectorPair` `(Π_A, Π_B)` on `EuclideanSpace ℂ (V × V)` associated to `P`. -/
@[expose] noncomputable def szegedyProjectorPair (P : MarkovChain V) :
    ProjectorPair (EuclideanSpace ℂ (V × V)) where
  P0 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P)
  P1 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P)
  isIdemp_P0 := by rw [← map_mul, szegedyProjA_mul_self]
  isSelfAdjoint_P0 := by
    rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, (szegedyProjA_isHermitian P).eq]
  isIdemp_P1 := by rw [← map_mul, szegedyProjB_mul_self]
  isSelfAdjoint_P1 := by
    rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, (szegedyProjB_isHermitian P).eq]

/-- First projector of `szegedyProjectorPair P`. -/
@[simp] theorem szegedyProjectorPair_P0 (P : MarkovChain V) :
    (szegedyProjectorPair P).P0 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P) := rfl

/-- Second projector of `szegedyProjectorPair P`. -/
@[simp] theorem szegedyProjectorPair_P1 (P : MarkovChain V) :
    (szegedyProjectorPair P).P1 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P) := rfl

private theorem norm_sq_sum_smul_of_inner_eq_zero {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ι → ℂ) (u : ι → E) (horth : ∀ j k : ι, j ≠ k → inner ℂ (u j) (u k) = 0) :
    ‖∑ j : ι, c j • u j‖ ^ 2 = ∑ j : ι, ‖c j‖ ^ 2 * ‖u j‖ ^ 2 := by
  classical
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hkj => by
      simp only [inner_smul_left, inner_smul_right, horth j k hkj.symm, mul_zero],
    ← @InnerProductSpace.norm_sq_eq_re_inner ℂ, norm_smul, mul_pow]

/-- Jordan acceptance operator `(szegedyProjectorPair P).acceptOp = Π_A Π_B Π_A`. -/
theorem szegedyProjectorPair_acceptOp_eq (P : MarkovChain V) :
    (szegedyProjectorPair P).acceptOp =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ) := by
  simp [ProjectorPair.acceptOp, ← map_mul, szegedyProjA_mul_projB_mul_projA]

/-- `(szegedyProjectorPair P).P0` fixes every lifted vector `A v`. -/
theorem szegedyProjectorPair_P0_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P0 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  simp [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]

/-- `(szegedyProjectorPair P).P1` fixes every lifted vector `B v`. -/
theorem szegedyProjectorPair_P1_isometryB (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) := by
  simp [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]

/-- Action of `(szegedyProjectorPair P).P1` on `A v`: `Π_B (A v) = B (D_ℂ v)`. -/
theorem szegedyProjectorPair_P1_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec ((discriminantC P).mulVec v)) := by
  simp [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec]

/-- Complex eigenvector `D_ℂ v = μ • v` lifts via `A` to a `μ²`-eigenvector of `acceptOp`. -/
theorem szegedyProjectorPair_acceptOp_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (szegedyProjectorPair P).acceptOp (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      ((μ ^ 2 : ℝ) : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  rw [szegedyProjectorPair_acceptOp_eq, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, isometryA_conjTranspose_mul_isometryA, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul,
    Matrix.mulVec_smul, WithLp.toLp_smul, Complex.ofReal_pow, sq]

/-- Real eigenpair `(μ, v)` of `discriminant P` lifts via `A` to a `μ²`-eigenpair of `acceptOp`. -/
theorem szegedyProjectorPair_acceptOp_mulVec (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    (szegedyProjectorPair P).acceptOp
        (WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v))) =
      ((μ ^ 2 : ℝ) : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)) :=
  szegedyProjectorPair_acceptOp_mulVecC P (discriminantC_mulVec_ofReal_comp P heig)

/-- Exact squared norm `‖P1 (A v)‖² = μ² ‖v‖²` for `D_ℂ v = μ • v`. -/
theorem szegedyProjectorPair_norm_sq_P1_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ‖(szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      μ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
  simpa only [norm_szegedyIsometryA_mulVec] using (szegedyProjectorPair P).norm_sq_P1_of_eigen
    (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig)

/-- Exact squared norm `‖P1 (A v_ℂ)‖² = μ² ‖v_ℂ‖²` for a real eigenpair `(μ, v)`. -/
theorem szegedyProjectorPair_norm_sq_P1_mulVec (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (heig : (discriminant P).mulVec v = μ • v) :
    ‖(szegedyProjectorPair P).P1
        (WithLp.toLp 2 ((szegedyIsometryA P).mulVec (Complex.ofReal ∘ v)))‖ ^ 2 =
      μ ^ 2 * ‖WithLp.toLp 2 (Complex.ofReal ∘ v)‖ ^ 2 :=
  szegedyProjectorPair_norm_sq_P1_mulVecC P (discriminantC_mulVec_ofReal_comp P heig)

/-- Exact complementary squared norm `‖(1 - P1) (A v)‖² = (1 - μ²) ‖v‖²`. -/
theorem szegedyProjectorPair_norm_sq_one_sub_P1_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ‖(1 - (szegedyProjectorPair P).P1) (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      (1 - μ ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
  simpa only [norm_szegedyIsometryA_mulVec] using
    (szegedyProjectorPair P).norm_sq_one_sub_P1_of_eigen
      (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig)

/-- Marriott–Watrous alternating-measurement probability formula on a unit lifted eigenvector. -/
theorem szegedyProjectorPair_norm_sq_altChain_eigenvec (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (hv : ‖WithLp.toLp 2 v‖ = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v)
    {T : ℕ} (a : Fin T → Bool) :
    ‖((szegedyProjectorPair P).altChain a) (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v))‖ ^ 2 =
      (μ ^ 2) ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = true).card *
        (1 - μ ^ 2) ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = false).card :=
  (szegedyProjectorPair P).norm_sq_altChain_eigenvec (by rw [norm_szegedyIsometryA_mulVec, hv])
    (szegedyProjectorPair_P0_isometryA P v) (szegedyProjectorPair_acceptOp_mulVecC P heig) a

/-- Canonical lifted eigenbasis vector `A (b j)` built from `szegedyEigenbasis P`. -/
@[expose] noncomputable def szegedyEigenBasisVec (P : MarkovChain V) (j : V) :
    EuclideanSpace ℂ (V × V) :=
  WithLp.toLp 2 ((szegedyIsometryA P).mulVec (szegedyEigenbasis P j).ofLp)

/-- The canonical lifted eigenbasis vectors `szegedyEigenBasisVec P` are orthonormal. -/
theorem orthonormal_szegedyEigenBasisVec (P : MarkovChain V) :
    Orthonormal ℂ (szegedyEigenBasisVec P) := orthonormal_iff_ite.mpr fun i j => by
  simpa [szegedyEigenBasisVec, szegedy_simps] using
    orthonormal_iff_ite.mp (szegedyEigenbasis P).orthonormal i j

private theorem szegedyEigenBasisVec_sum_repr (P : MarkovChain V) {ξ : EuclideanSpace ℂ (V × V)}
    (hξP0 : (szegedyProjectorPair P).P0 ξ = ξ) :
    ξ = ∑ j : V, inner ℂ (szegedyEigenBasisVec P j) ξ • szegedyEigenBasisVec P j := by
  let u := Matrix.toEuclideanLin (szegedyIsometryA P)ᴴ ξ
  have hAu : Matrix.toEuclideanLin (szegedyIsometryA P) u = ξ :=
    (toEuclideanLin_mul_aux (szegedyIsometryA P) (szegedyIsometryA P)ᴴ ξ).symm.trans hξP0
  conv_lhs => rw [← hAu, ← (szegedyEigenbasis P).sum_repr' u, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, ← inner_toEuclideanLin_szegedyIsometryA, hAu, toEuclideanLin_eq_toLp,
      szegedyEigenBasisVec]

/-- Canonical spectral alternating-measurement mixture for `szegedyProjectorPair P` with Jordan
acceptance probabilities `p j = (szegedyEigenvalue P j)² ∈ [0, 1]`. -/
theorem szegedyProjectorPair_spectral_altChain_mixture (P : MarkovChain V) :
    let ψ := szegedyEigenBasisVec P
    let p : V → ℝ := fun j => szegedyEigenvalue P j ^ 2
    (∀ j, ‖ψ j‖ = 1) ∧ (∀ j, (szegedyProjectorPair P).P0 (ψ j) = ψ j) ∧
    (∀ j, (szegedyProjectorPair P).acceptOp (ψ j) = (p j : ℂ) • ψ j) ∧
    (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧
    (∀ ξ : EuclideanSpace ℂ (V × V), (szegedyProjectorPair P).P0 ξ = ξ →
      (∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 = ‖ξ‖ ^ 2) ∧
      (∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 * p j = ‖(szegedyProjectorPair P).P1 ξ‖ ^ 2) ∧
      (∀ {T : ℕ} (a : Fin T → Bool),
        ‖((szegedyProjectorPair P).altChain a) ξ‖ ^ 2 =
          ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 *
            (p j ^ (Finset.univ.filter fun t : Fin T => transitionBits a t = true).card *
              (1 - p j) ^
                (Finset.univ.filter fun t : Fin T => transitionBits a t = false).card))) := by
  intro ψ p
  have horth : Orthonormal ℂ ψ := orthonormal_szegedyEigenBasisVec P
  have hP0 (j) : (szegedyProjectorPair P).P0 (ψ j) = ψ j := szegedyProjectorPair_P0_isometryA P _
  have hacc (j) : (szegedyProjectorPair P).acceptOp (ψ j) = (p j : ℂ) • ψ j :=
    szegedyProjectorPair_acceptOp_mulVecC P (szegedyEigenbasis_mulVec P j)
  refine ⟨horth.1, hP0, hacc, fun j => (szegedyProjectorPair P).eigenval_mem_Icc
    (horth.ne_zero j) (hP0 j) (hacc j), fun ξ hξP0 => ?_⟩
  have hdecomp {T : ℕ} (a : Fin T → Bool) :
      ‖((szegedyProjectorPair P).altChain a) ξ‖ ^ 2 =
        ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 * ‖((szegedyProjectorPair P).altChain a) (ψ j)‖ ^ 2 := by
    conv_lhs => rw [szegedyEigenBasisVec_sum_repr P hξP0, map_sum]
    simpa only [map_smul] using norm_sq_sum_smul_of_inner_eq_zero _ _ fun j k hjk =>
      (szegedyProjectorPair P).inner_altChain_eq_zero_of_orthog
        (hP0 j) (hP0 k) (hacc j) (hacc k) (horth.2 hjk) a
  exact ⟨by simpa [ProjectorPair.altChain, horth.1] using (hdecomp Fin.elim0).symm,
    by simpa [-szegedyProjectorPair_P1, ProjectorPair.altChain, ProjectorPair.stepOp,
        fun j => (szegedyProjectorPair P).norm_sq_P1_of_eigen (hP0 j) (hacc j), horth.1] using
      (hdecomp (fun _ : Fin 1 => true)).symm,
    fun a => (hdecomp a).trans <| Finset.sum_congr rfl fun j _ =>
      congrArg _
        ((szegedyProjectorPair P).norm_sq_altChain_eigenvec (horth.1 j) (hP0 j) (hacc j) a)⟩

/-! ### Exact geometry, orthogonality, and dimension of invariant Szegedy blocks -/

/-- The invariant subspace `span ℂ {A v, B v}` associated with `v : V → ℂ`. -/
@[expose] noncomputable def szegedySpanBlock (P : MarkovChain V) (v : V → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (V × V)) :=
  Submodule.span ℂ
    {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v), WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)}

/-- Linear independence of the orthogonal pair `![w₊, w₋]` whenever `|μ| < 1` and `v ≠ 0`. -/
theorem linearIndependent_szegedyBlockVecPair (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| < 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    LinearIndependent ℂ
      ![WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
        WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))] :=
  have horth := inner_szegedyEigenvecPos_eigenvecNeg P hμ.le heig
  linearIndependent_of_ne_zero_of_inner_eq_zero
    (Fin.forall_fin_two.mpr
      ⟨mt (congrArg WithLp.ofLp) (szegedyEigenvecPos_ne_zero P hv hμ heig),
       mt (congrArg WithLp.ofLp) (szegedyEigenvecNeg_ne_zero P hv hμ heig)⟩)
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, fun _ => horth⟩,
      Fin.forall_fin_two.mpr ⟨fun _ => inner_eq_zero_symm.mp horth, by simp⟩⟩)

/-- Exact span equality `span {A v, B v} = span {w₊, w₋}` whenever `|μ| < 1`. -/
theorem szegedySpanBlock_eq_span_blockVecs (P : MarkovChain V) (v : V → ℂ) {μ : ℝ} (hμ : |μ| < 1) :
    szegedySpanBlock P v =
      Submodule.span ℂ
        {WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
         WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ (rfl | rfl)
    · rw [szegedyIsometryA_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul, WithLp.toLp_sub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp)))
    · simp only [szegedyIsometryB_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul,
        WithLp.toLp_sub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  · rintro _ (rfl | rfl) <;>
      exact Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))

/-- Coordinate characterization of membership in `szegedySpanBlock P v` when `|μ| < 1`. -/
theorem mem_szegedySpanBlock_iff_exists_coords (P : MarkovChain V) (v : V → ℂ) {μ : ℝ}
    (hμ : |μ| < 1) (ψ : EuclideanSpace ℂ (V × V)) :
    ψ ∈ szegedySpanBlock P v ↔
      ∃ c₁ c₂ : ℂ,
        ψ = c₁ • WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)) +
          c₂ • WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ)) := by
  rw [szegedySpanBlock_eq_span_blockVecs P v hμ, Submodule.mem_span_pair]
  tauto

/-- Every invariant block with `|μ| < 1` and `v ≠ 0` has complex dimension `2`. -/
theorem finrank_szegedySpanBlock_eq_two (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| < 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    Module.finrank ℂ (szegedySpanBlock P v) = 2 := by
  have h := finrank_span_eq_card (linearIndependent_szegedyBlockVecPair P hv hμ heig)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, ← szegedySpanBlock_eq_span_blockVecs P v hμ, Fintype.card_fin] at h
  exact h

/-- For boundary eigenvalues `|μ| = 1`, `B v = μ • A v` and `span {A v, B v} = span {A v}`. -/
theorem szegedySpanBlock_eq_span_isometryA_of_abs_eq_one (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hμ : |μ| = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
        (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) ∧
      szegedySpanBlock P v =
        Submodule.span ℂ {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)} :=
  have hBA : WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
      (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) :=
    congrArg (WithLp.toLp 2)
      (isometryB_eq_smul_isometryA_of_eigen_sign P (by rw [← sq_abs, hμ, one_pow]) heig)
  ⟨hBA, by rw [szegedySpanBlock, Set.pair_comm,
    Submodule.span_insert_eq_span (hBA ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))]⟩

/-- Every boundary invariant block with `|μ| = 1` and `v ≠ 0` has complex dimension `1`. -/
theorem finrank_szegedySpanBlock_eq_one_of_abs_eq_one (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hv : v ≠ 0) (hμ : |μ| = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    Module.finrank ℂ (szegedySpanBlock P v) = 1 := by
  rw [(szegedySpanBlock_eq_span_isometryA_of_abs_eq_one P hμ heig).2]
  exact finrank_span_singleton fun h0 =>
    szegedyIsometryA_mulVec_ne_zero P hv (congrArg WithLp.ofLp h0)

/-- Cross-block orthogonality: if `u` is orthogonal to an eigenvector `v` of `discriminantC P`,
then `szegedySpanBlock P u` and `szegedySpanBlock P v` are mutually orthogonal. -/
theorem szegedySpanBlock_orthogonal_of_orthogonal (P : MarkovChain V) {u v : V → ℂ} {ν : ℝ}
    (hv : (discriminantC P).mulVec v = (ν : ℂ) • v)
    (horth : inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = 0) :
    ∀ x ∈ szegedySpanBlock P u, ∀ y ∈ szegedySpanBlock P v, inner ℂ x y = 0 :=
  inner_eq_zero_of_mem_span_lifts P hv horth

end JordanSubspaces

/-! ## 4. Walk-Level Amplification, Reversible Similarity, and Two-State Tightness -/

section WalkLevel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Walk-level single-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004). -/
theorem szegedyStep_phase_gap_ge (P : MarkovChain V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → μ ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ Real.sqrt (2 * δ) ≤ ‖lam - 1‖ := by
  rcases szegedyStep_spectrum_exhaustive P hψ heig with rfl | rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · have hsqrt2 : Real.sqrt (2 * δ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    exact ⟨(hsqrt2.trans Real.two_le_pi).trans_eq
        (by rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos]),
      hsqrt2.trans_eq (by norm_num)⟩
  · exact szegedyStep_eigenphase_gap_of_le hδ0 (le_of_lt (abs_lt.mp hlt).1)
      (hgap μ v hv hveig hlt) hlam

/-- Two-sided walk-level single-step Szegedy quadratic phase-gap amplification. -/
theorem szegedyStep_phase_gap_ge_of_abs_le (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → |μ| ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) (hne_neg1 : lam ≠ -1) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ |lam.arg| ≤ Real.pi - Real.sqrt (2 * δ) ∧
      Real.sqrt (2 * δ) ≤ ‖lam - 1‖ ∧ Real.sqrt (2 * δ) ≤ ‖lam + 1‖ :=
  (szegedyStep_spectrum_exhaustive P hψ heig).elim (fun h => absurd h hne1) fun h =>
    h.elim (fun h => absurd h hne_neg1) fun ⟨μ, v, hv, hveig, hlt, hlam⟩ =>
      szegedyStep_eigenphase_gap_of_abs_le hδ (hgap μ v hv hveig hlt) hlam

/-- Walk-level two-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004). -/
theorem szegedyWalk_phase_gap_ge (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → |μ| ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ :=
  (szegedyWalk_spectrum_exhaustive P hψ heig).elim (fun h => absurd h hne1)
    fun ⟨μ, v, hv, hveig, hlt, hlam⟩ =>
      szegedyWalk_eigenphase_gap_of_abs_le hδ (hgap μ v hv hveig hlt) hlam

/-- Lazy / nonnegative-discriminant two-step Szegedy quadratic phase-gap amplification. -/
theorem szegedyWalk_phase_gap_ge_of_nonneg (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → 0 ≤ μ ∧ μ ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge P hδ (fun μ v hv hveig hlt =>
    (abs_of_nonneg (hgap μ v hv hveig hlt).1).trans_le (hgap μ v hv hveig hlt).2) hψ heig hne1

end WalkLevel

/-! ### Row-Stochastic Adapter and Stationary Similarity -/

private theorem pmf_toReal_pos {V : Type*} {p : PMF V} (hpos : ∀ x, p x ≠ 0) (x : V) :
    0 < (p x).toReal := ENNReal.toReal_pos (hpos x) (p.apply_ne_top x)

section PointwiseAdapter
variable {V : Type*}

/-- Entrywise evaluation of `transitionMatrix P.lazy` in terms of `transitionMatrix P`. -/
theorem transitionMatrix_lazy_apply [DecidableEq V] (P : MarkovChain V) (x y : V) :
    transitionMatrix P.lazy x y =
      2⁻¹ * transitionMatrix P x y + if y = x then (2⁻¹ : ℝ) else 0 := by
  rw [transitionMatrix_apply, MarkovChain.lazy_apply]
  ennreal_to_real
  rfl

/-- Matrix formula for the lazy transition matrix: `transitionMatrix P.lazy = 2⁻¹ • (T + 1)`. -/
theorem transitionMatrix_lazy [DecidableEq V] (P : MarkovChain V) :
    transitionMatrix P.lazy = (2⁻¹ : ℝ) • (transitionMatrix P + 1) := Matrix.ext fun x y =>
  (transitionMatrix_lazy_apply P x y).trans <| by
    by_cases hxy : x = y <;> simp [hxy, eq_comm, mul_add]

/-- The stationary amplitude vector `sqrtPi π x = √(π x)` in `ℝ^V`. -/
@[expose] noncomputable def sqrtPi (π : PMF V) : V → ℝ := fun x => Real.sqrt (π x).toReal

/-- Similarity scaling map `f ↦ (x ↦ √(π x) · f x)` from `L²(π)` to `ℓ²(V)`. -/
@[expose] noncomputable def sqrtPiScale (π : PMF V) (f : V → ℝ) : V → ℝ :=
  fun x => Real.sqrt (π x).toReal * f x

/-- Inverse similarity scaling map `v ↦ (x ↦ (√(π x))⁻¹ · v x)` from `ℓ²(V)` to `L²(π)`. -/
@[expose] noncomputable def sqrtPiUnscale (π : PMF V) (v : V → ℝ) : V → ℝ :=
  fun x => (Real.sqrt (π x).toReal)⁻¹ * v x

/-- Every entry of `sqrtPi π` is strictly positive when `π` has full support. -/
theorem sqrtPi_pos {π : PMF V} (hpos : ∀ x, π x ≠ 0) (x : V) : 0 < sqrtPi π x :=
  Real.sqrt_pos.mpr (pmf_toReal_pos hpos x)

/-- The stationary amplitude vector `sqrtPi π` is always nonzero. -/
theorem sqrtPi_ne_zero (π : PMF V) : sqrtPi π ≠ 0 := by
  obtain ⟨x, hx⟩ := π.support_nonempty
  exact fun h0 => (Real.sqrt_pos.mpr (ENNReal.toReal_pos hx (π.apply_ne_top x))).ne' (congrFun h0 x)

/-- `sqrtPiUnscale π` is left inverse to `sqrtPiScale π` when `π` has full support. -/
theorem sqrtPiUnscale_sqrtPiScale {π : PMF V} (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    sqrtPiUnscale π (sqrtPiScale π f) = f :=
  funext fun x => inv_mul_cancel_left₀ (sqrtPi_pos hpos x).ne' (f x)

/-- `sqrtPiScale π` is left inverse to `sqrtPiUnscale π` when `π` has full support. -/
theorem sqrtPiScale_sqrtPiUnscale {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    sqrtPiScale π (sqrtPiUnscale π v) = v :=
  funext fun x => mul_inv_cancel_left₀ (sqrtPi_pos hpos x).ne' (v x)

private theorem pointwise_mul_eq_zero_iff {w f : V → ℝ} (hw : ∀ x, w x ≠ 0) :
    (fun x => w x * f x) = 0 ↔ f = 0 :=
  ⟨fun h => funext fun x => (mul_eq_zero.mp (congrFun h x)).resolve_left (hw x),
   fun h => funext fun x => by rw [h, Pi.zero_apply, mul_zero]⟩

/-- `sqrtPiScale π f = 0 ↔ f = 0` when `π` has full support. -/
theorem sqrtPiScale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    sqrtPiScale π f = 0 ↔ f = 0 :=
  pointwise_mul_eq_zero_iff fun x => (sqrtPi_pos hpos x).ne'

/-- `sqrtPiUnscale π v = 0 ↔ v = 0` when `π` has full support. -/
theorem sqrtPiUnscale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    sqrtPiUnscale π v = 0 ↔ v = 0 :=
  pointwise_mul_eq_zero_iff fun x => inv_ne_zero (sqrtPi_pos hpos x).ne'

/-- Entrywise reversible similarity `D(P)_{x,y} = √(π x) · P(x,y) · (√(π y))⁻¹`. -/
theorem discriminant_apply_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (x y : V) :
    discriminant P x y =
      Real.sqrt (π x).toReal * transitionMatrix P x y * (Real.sqrt (π y).toReal)⁻¹ := by
  rw [discriminant_apply, transitionMatrix_apply,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
    Real.sq_sqrt ENNReal.toReal_nonneg]
  have hdb : (π x).toReal * (P x y).toReal = (π y).toReal * (P y x).toReal := by
    simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal (hrev x y)
  field_simp [(pmf_toReal_pos hpos y).ne']
  linear_combination -(P x y).toReal * hdb

/-- Unconditional lazy discriminant `discriminant P.lazy = (1 / 2) • (1 + discriminant P)`. -/
theorem discriminant_lazy [DecidableEq V] (P : MarkovChain V) :
    discriminant P.lazy = (1 / 2 : ℝ) • (1 + discriminant P) := Matrix.ext fun x y => by
  simp only [discriminant_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    ← transitionMatrix_apply, transitionMatrix_lazy_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Real.sqrt_mul_self (transitionMatrix_nonneg P x x),
      Real.sqrt_mul_self (by linarith [transitionMatrix_nonneg P x x] :
        0 ≤ 2⁻¹ * transitionMatrix P x x + 2⁻¹)]
    ring
  · simp only [hxy, Ne.symm hxy, ↓reduceIte, add_zero, zero_add, mul_mul_mul_comm,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹ * 2⁻¹),
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2⁻¹), one_div]

end PointwiseAdapter

section FiniteSimilarity
variable {V : Type*} [Fintype V]

/-- Left multiplication by `transitionMatrix P` agrees with `P.stepOp`. -/
theorem transitionMatrix_mulVec_eq_stepOp (P : MarkovChain V) (f : V → ℝ) :
    (transitionMatrix P).mulVec f = P.stepOp f :=
  funext fun _ => by
    simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply, MarkovChain.stepOp_apply]

/-- The transition matrix of any finite Markov chain belongs to `Matrix.rowStochastic ℝ V`. -/
theorem transitionMatrix_mem_rowStochastic [DecidableEq V] (P : MarkovChain V) :
    transitionMatrix P ∈ Matrix.rowStochastic ℝ V :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨transitionMatrix_nonneg P, sum_transitionMatrix_row P⟩

/-- Construct a finite `MarkovChain V` from a real row-stochastic matrix `M`. -/
@[expose] noncomputable def ofRowStochastic [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) : MarkovChain V where
  step x := PMF.ofFintype (fun y => ENNReal.ofReal (M x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Matrix.nonneg_of_mem_rowStochastic hM),
      Matrix.sum_row_of_mem_rowStochastic hM x, ENNReal.ofReal_one])

/-- Transition probabilities of `ofRowStochastic hM`. -/
@[simp] theorem ofRowStochastic_apply [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) (x y : V) :
    (ofRowStochastic hM) x y = ENNReal.ofReal (M x y) := by
  dsimp only [ofRowStochastic]
  exact PMF.ofFintype_apply _ y

/-- Round-trip identity `transitionMatrix (ofRowStochastic hM) = M`. -/
@[simp] theorem transitionMatrix_ofRowStochastic [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) : transitionMatrix (ofRowStochastic hM) = M :=
  Matrix.ext fun _ _ => by simp [ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hM)]

/-- Reverse round-trip `ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P`. -/
@[simp] theorem ofRowStochastic_transitionMatrix [DecidableEq V] (P : MarkovChain V) :
    ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P :=
  match P with
  | ⟨step⟩ => congrArg MarkovChain.mk <| funext fun x => PMF.ext fun y =>
      ENNReal.ofReal_toReal ((step x).apply_ne_top y)

/-- The stationary amplitude vector `sqrtPi π` is a unit vector in `ℓ²(V)`. -/
theorem dotProduct_sqrtPi_self (π : PMF V) : dotProduct (sqrtPi π) (sqrtPi π) = 1 := by
  simp only [dotProduct, sqrtPi, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  exact Cslib.Probability.PMF.sum_toReal π

/-- `sqrtPiScale π` is an isometry from `L²(π)` to `ℓ²(V)`. -/
theorem dotProduct_sqrtPiScale (π : PMF V) (f g : V → ℝ) :
    dotProduct (sqrtPiScale π f) (sqrtPiScale π g) = ∑ x : V, (π x).toReal * f x * g x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [sqrtPiScale]
  linear_combination f x * g x * Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := π x))

/-- `sqrtPiScale π` sends the `π`-mean of `f` to `dotProduct (sqrtPi π) (sqrtPiScale π f)`. -/
theorem dotProduct_sqrtPi_sqrtPiScale (π : PMF V) (f : V → ℝ) :
    dotProduct (sqrtPi π) (sqrtPiScale π f) = ∑ x : V, (π x).toReal * f x := by
  have h1 : sqrtPiScale π (fun _ => 1) = sqrtPi π := funext fun _ => mul_one _
  simpa only [h1, mul_one] using dotProduct_sqrtPiScale π (fun _ => 1) f

/-- `π`-zero-mean functions correspond to vectors orthogonal to `sqrtPi π`. -/
theorem sum_mul_eq_zero_iff_dotProduct_sqrtPi (π : PMF V) (f : V → ℝ) :
    ∑ x : V, (π x).toReal * f x = 0 ↔ dotProduct (sqrtPi π) (sqrtPiScale π f) = 0 := by
  rw [dotProduct_sqrtPi_sqrtPiScale]

/-- Vectors orthogonal to `sqrtPi π` unscale to `π`-zero-mean functions. -/
theorem sum_mul_sqrtPiUnscale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    ∑ x : V, (π x).toReal * sqrtPiUnscale π v x = 0 ↔ dotProduct (sqrtPi π) v = 0 := by
  rw [sum_mul_eq_zero_iff_dotProduct_sqrtPi, sqrtPiScale_sqrtPiUnscale hpos]

/-- Matrix diagonal similarity between `discriminant P` and `transitionMatrix P` for a reversible
Markov chain with strictly positive stationary distribution `π`. -/
theorem discriminant_eq_conj_transitionMatrix [DecidableEq V] {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    discriminant P =
      Matrix.diagonal (fun x => Real.sqrt (π x).toReal) *
        transitionMatrix P * Matrix.diagonal (fun x => (Real.sqrt (π x).toReal)⁻¹) :=
  Matrix.ext fun _ _ => by simp [-discriminant_apply, discriminant_apply_of_isReversible hrev hpos]

/-- Intertwining identity: `discriminant P` acts on `sqrtPiScale π f` as `P.stepOp` on `f`. -/
theorem discriminant_mulVec_sqrtPiScale {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = sqrtPiScale π (P.stepOp f) := funext fun _ => by
  simp only [Matrix.mulVec, dotProduct, sqrtPiScale, MarkovChain.stepOp_apply, Finset.mul_sum,
    discriminant_apply_of_isReversible hrev hpos, transitionMatrix_apply, mul_assoc,
    fun y => inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (pmf_toReal_pos hpos y)).ne']

/-- Eigenpair equivalence (forward) between `discriminant P` and `P.stepOp`. -/
theorem discriminant_mulVec_eq_iff_stepOp_eq {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) (μ : ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = μ • sqrtPiScale π f ↔ P.stepOp f = μ • f := by
  rw [discriminant_mulVec_sqrtPiScale hrev hpos,
    show μ • sqrtPiScale π f = sqrtPiScale π (μ • f) from funext fun _ => mul_left_comm _ _ _]
  exact (Function.LeftInverse.injective (sqrtPiUnscale_sqrtPiScale hpos)).eq_iff

/-- Eigenpair equivalence (inverse) between `discriminant P` and `P.stepOp`. -/
theorem discriminant_mulVec_eq_iff_stepOp_unscale_eq {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) (μ : ℝ) :
    (discriminant P).mulVec v = μ • v ↔
      P.stepOp (sqrtPiUnscale π v) = μ • sqrtPiUnscale π v := by
  conv_lhs => rw [← sqrtPiScale_sqrtPiUnscale hpos v]
  exact discriminant_mulVec_eq_iff_stepOp_eq hrev hpos (sqrtPiUnscale π v) μ

/-- The stationary amplitude vector `sqrtPi π` is a `1`-eigenvector of `discriminant P`. -/
theorem discriminant_mulVec_sqrtPi {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    (discriminant P).mulVec (sqrtPi π) = sqrtPi π := by
  have h1 : sqrtPi π = sqrtPiScale π (fun _ => 1) := funext fun _ => (mul_one _).symm
  rw [h1, discriminant_mulVec_sqrtPiScale hrev hpos, MarkovChain.stepOp_const]

/-- By symmetry of `discriminant P`, every eigenvector with `μ ≠ 1` is orthogonal to `sqrtPi π`. -/
theorem dotProduct_sqrtPi_eq_zero_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hμ : μ ≠ 1) (heig : (discriminant P).mulVec v = μ • v) :
    dotProduct (sqrtPi π) v = 0 := by
  have hsymm : μ * dotProduct (sqrtPi π) v = dotProduct (sqrtPi π) v := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← heig, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, discriminant_transpose, discriminant_mulVec_sqrtPi hrev hpos]
  exact (mul_eq_zero.mp (by linarith : (μ - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hμ)

/-! ### Classical Spectral Transfer -/

private theorem sum_pi_mul_sq_pos {π : PMF V} (hpos : ∀ x, π x ≠ 0) {f : V → ℝ} (hf : f ≠ 0) :
    0 < ∑ x : V, (π x).toReal * f x ^ 2 :=
  let ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf
  Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (pmf_toReal_pos hpos x₀) (sq_pos_of_ne_zero hx₀)⟩

private theorem sum_pi_mul_stepOp_of_eigen {P : MarkovChain V} {π : PMF V}
    {f : V → ℝ} {μ : ℝ} (heig : P.stepOp f = μ • f) :
    ∑ x : V, (π x).toReal * f x * P.stepOp f x = μ * ∑ x : V, (π x).toReal * f x ^ 2 := by
  sum_ring [heig, Pi.smul_apply, smul_eq_mul]

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ P.spectralContraction π`. -/
theorem abs_le_spectralContraction_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) : |μ| ≤ P.spectralContraction π := by
  have hS := sum_pi_mul_sq_pos hpos (mt (sqrtPiUnscale_eq_zero_iff hpos v).mp hv)
  have hbound := hrev.isStationary.abs_sum_mul_stepOp_le_spectralContraction
    ((sum_mul_sqrtPiUnscale_eq_zero_iff hpos v).mpr horth)
  rw [sum_pi_mul_stepOp_of_eigen ((discriminant_mulVec_eq_iff_stepOp_unscale_eq hrev hpos v μ).mp
    heig), abs_mul, abs_of_pos hS] at hbound
  exact le_of_mul_le_mul_right hbound hS

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ 1 - P.absSpectralGap π`. -/
theorem abs_le_one_sub_absSpectralGap_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) : |μ| ≤ 1 - P.absSpectralGap π := by
  rw [MarkovChain.one_sub_absSpectralGap]
  exact abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hv horth heig

/-- Every real eigenvalue `μ` of `discriminant P` on `(sqrtPi π)⊥` satisfies
`μ ≤ 1 - P.spectralGap π`. -/
theorem le_one_sub_spectralGap_of_discriminant_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P).mulVec v = μ • v) : μ ≤ 1 - P.spectralGap π := by
  have hS := sum_pi_mul_sq_pos hpos (mt (sqrtPiUnscale_eq_zero_iff hpos v).mp hv)
  have hgap := P.spectralGap_mul_le_dirichletForm π (sqrtPiUnscale π v)
  simp only [(sum_mul_sqrtPiUnscale_eq_zero_iff hpos v).mpr horth, sub_zero,
    hrev.dirichletForm_eq_sub, sum_pi_mul_stepOp_of_eigen
      ((discriminant_mulVec_eq_iff_stepOp_unscale_eq hrev hpos v μ).mp heig)] at hgap
  linarith [le_of_mul_le_mul_right (by linarith : P.spectralGap π * _ ≤ (1 - μ) * _) hS]

/-- Unconditional positivity of lazy discriminant eigenvalues: every real eigenvalue `μ` of
`discriminant P.lazy` satisfies `0 ≤ μ`. -/
theorem nonneg_of_discriminant_lazy_eigenvalue {P : MarkovChain V}
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : (discriminant P.lazy).mulVec v = μ • v) : 0 ≤ μ := by
  classical
  have heig' : (discriminant P).mulVec v = (2 * μ - 1) • v := funext fun x => by
    have hx := congrFun heig x
    simp only [discriminant_lazy, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linarith
  linarith [(abs_le.mp (discriminant_eigenvalue_abs_le_one hv heig')).1]

/-- Every real eigenvalue `μ` of `discriminant P.lazy` on `(sqrtPi π)⊥` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2`. -/
theorem le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P.lazy).mulVec v = μ • v) : 0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 :=
  ⟨nonneg_of_discriminant_lazy_eigenvalue hv heig,
   by simpa only [MarkovChain.spectralGap_lazy] using
     le_one_sub_spectralGap_of_discriminant_eigenvalue hrev.lazy hpos hv horth heig⟩

/-- Every real eigenvalue `μ` of `discriminant P.lazy` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ 1 - P.spectralGap π / 2`. -/
theorem abs_le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (horth : dotProduct (sqrtPi π) v = 0)
    (heig : (discriminant P.lazy).mulVec v = μ • v) : |μ| ≤ 1 - P.spectralGap π / 2 := by
  rw [abs_of_nonneg (nonneg_of_discriminant_lazy_eigenvalue hv heig)]
  exact (le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv horth heig).2

/-- Attainment of the top nontrivial discriminant eigenvalue `1 - P.spectralGap π`. -/
theorem exists_discriminant_eigenvector_eq_one_sub_spectralGap [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ v : V → ℝ, v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P).mulVec v = (1 - P.spectralGap π) • v :=
  let ⟨f, hf_ne, hf_mean, hf_eig⟩ := hrev.exists_eigenfunction_eq_one_sub_spectralGap hpos
  ⟨sqrtPiScale π f, mt (sqrtPiScale_eq_zero_iff hpos f).mp hf_ne,
    (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean,
    (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f _).mpr hf_eig⟩

/-- Attainment of the maximum-modulus nontrivial discriminant eigenvalue
`|μ| = P.spectralContraction π`. -/
theorem exists_discriminant_eigenvector_abs_eq_spectralContraction [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ (v : V → ℝ) (μ : ℝ), v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P).mulVec v = μ • v ∧ |μ| = P.spectralContraction π :=
  let ⟨f, μ, hf_ne, hf_mean, hf_eig, hμ⟩ :=
    hrev.exists_eigenfunction_abs_eq_spectralContraction hpos
  ⟨sqrtPiScale π f, μ, mt (sqrtPiScale_eq_zero_iff hpos f).mp hf_ne,
    (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean,
    (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f μ).mpr hf_eig, hμ⟩

/-- Classical contraction, absolute-gap, and spectral-gap bounds for `μ ≠ 1`. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧ |μ| ≤ 1 - P.absSpectralGap π ∧ μ ≤ 1 - P.spectralGap π :=
  let horth := dotProduct_sqrtPi_eq_zero_of_ne_one hrev hpos hμ heig
  ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hv horth heig,
   abs_le_one_sub_absSpectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig,
   le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig⟩

/-- Classical bounds for every interior eigenvalue `|μ| < 1` of `discriminant P`. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : |μ| < 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧ |μ| ≤ 1 - P.absSpectralGap π ∧ μ ≤ 1 - P.spectralGap π :=
  spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos hv (ne_of_lt (abs_lt.mp hμ).2) heig

/-- Lazy spectral bounds `0 ≤ μ ≤ 1 - P.spectralGap π / 2` for `μ ≠ 1`. -/
theorem lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P.lazy).mulVec v = μ • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 ∧ |μ| ≤ 1 - P.spectralGap π / 2 :=
  let ⟨h0, h1⟩ := le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv
    (dotProduct_sqrtPi_eq_zero_of_ne_one hrev.lazy hpos hμ heig) heig
  ⟨h0, h1, (abs_of_nonneg h0).trans_le h1⟩

/-- Attainment of the top nontrivial lazy discriminant eigenvalue `1 - P.spectralGap π / 2`. -/
theorem exists_discriminant_lazy_eigenvector_eq_one_sub_spectralGap_div_two [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ v : V → ℝ, v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P.lazy).mulVec v = (1 - P.spectralGap π / 2) • v := by
  simpa only [MarkovChain.spectralGap_lazy] using
    exists_discriminant_eigenvector_eq_one_sub_spectralGap hrev.lazy hpos

/-! ### Complexified Discriminant Lifts and Random-Walk Bridge -/

/-- The complexified stationary vector `fun x => (sqrtPi π x : ℂ)` is a `1`-eigenvector of
`discriminantC P`. -/
theorem discriminantC_mulVec_sqrtPi {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    (discriminantC P).mulVec (fun x => (sqrtPi π x : ℂ)) = fun x => (sqrtPi π x : ℂ) := by
  rw [discriminantC_mulVec_ofReal, discriminant_mulVec_sqrtPi hrev hpos]

private theorem exists_real_part_eigenvector_of_discriminantC {P : MarkovChain V} {π : PMF V}
    {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    ∃ w : V → ℝ, w ≠ 0 ∧ dotProduct (sqrtPi π) w = 0 ∧ (discriminant P).mulVec w = μ • w := by
  by_cases hre : (fun x => (v x).re) = 0
  · exact ⟨fun x => (v x).im,
      fun him => hv (funext fun x => Complex.ext (congrFun hre x) (congrFun him x)),
      by simpa [dotProduct] using congrArg Complex.im horth,
      discriminant_mulVec_im_of_discriminantC heig⟩
  · exact ⟨fun x => (v x).re, hre,
      by simpa [dotProduct] using congrArg Complex.re horth,
      discriminant_mulVec_re_of_discriminantC heig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ P.spectralContraction π` and `μ ≤ 1 - P.spectralGap π`. -/
theorem spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    |μ| ≤ P.spectralContraction π ∧ μ ≤ 1 - P.spectralGap π :=
  let ⟨_, hw, hw_orth, hw_eig⟩ := exists_real_part_eigenvector_of_discriminantC hv horth heig
  ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig,
    le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P.lazy` on `(sqrtPi π)⊥` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2`. -/
theorem lazy_spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P.lazy).mulVec v = (μ : ℂ) • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 :=
  let ⟨_, hw, hw_orth, hw_eig⟩ := exists_real_part_eigenvector_of_discriminantC hv horth heig
  le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hw hw_orth hw_eig

/-- For a nonempty simple graph `G` without isolated vertices, `degreeStationary G hG` has
full support. -/
theorem degreeStationary_ne_zero_of_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (v : V) :
    MarkovChain.degreeStationary G hG v ≠ 0 := by
  simp [MarkovChain.degreeStationary_apply, (hdeg v).ne', ENNReal.mul_ne_top]

/-- Explicit entry formula `D(randomWalk G)_{x,y} = (√(deg x · deg y))⁻¹` for adjacent `x, y`. -/
theorem discriminant_randomWalk_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x y : V) :
    discriminant (MarkovChain.randomWalk G) x y =
      if G.Adj x y then (Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)))⁻¹ else 0 := by
  by_cases hxy : G.Adj x y <;>
    simp only [discriminant_apply, MarkovChain.randomWalk_apply (hdeg _), hxy, G.adj_comm y x,
      ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_zero, mul_zero,
      Real.sqrt_zero, ← mul_inv, Real.sqrt_inv]

/-- Spectral-gap and contraction bounds for the discriminant of `MarkovChain.randomWalk G`. -/
theorem spectral_bounds_of_discriminant_randomWalk_eigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant (MarkovChain.randomWalk G)).mulVec v = μ • v) :
    |μ| ≤ (MarkovChain.randomWalk G).spectralContraction (MarkovChain.degreeStationary G hG) ∧
      μ ≤ 1 - (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) :=
  let ⟨hcontr, _, hgap⟩ := spectral_bounds_of_discriminant_eigenvalue_of_ne_one
    (MarkovChain.isReversible_randomWalk hG) (degreeStationary_ne_zero_of_degree_pos hG hdeg)
    hv hμ heig
  ⟨hcontr, hgap⟩

private theorem degreeStationary_toReal_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (v : V) :
    (MarkovChain.degreeStationary G hG v).toReal =
      (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [MarkovChain.degreeStationary_apply]
  ennreal_to_real

end FiniteSimilarity

/-! ### End-to-End Reversible, Lazy, and Graph-Walk Phase-Gap Amplification -/

section Amplification
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem two_mul_sqrt_div_two (x : ℝ) : 2 * Real.sqrt (x / 2) = Real.sqrt (2 * x) := by
  rw [show 2 * x = 2 ^ 2 * (x / 2) by ring, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]

private theorem conductance_le_sqrt_two_mul_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] : G.conductance ≤ Real.sqrt (2 * G.normSpectralGap) :=
  (Real.sqrt_sq G.conductance_nonneg).symm.trans_le <|
    Real.sqrt_le_sqrt (by linarith [G.conductance_sq_div_two_le_normSpectralGap])

/-- End-to-end one-sided single-step Szegedy amplification for a reversible chain. -/
theorem szegedyStep_phase_gap_ge_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * P.spectralGap π) ≤ |lam.arg| ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ :=
  szegedyStep_phase_gap_ge P (P.spectralGap_nonneg π) hrev.spectralGap_le_two
    (fun _ _ hv hveig hlt =>
      (spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig).2.2)
    hψ heig hne1

/-- End-to-end two-sided single-step Szegedy amplification via `P.absSpectralGap π`. -/
theorem szegedyStep_phase_gap_ge_of_absSpectralGap_of_isReversible {P : MarkovChain V}
    {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1)
    (hne_neg1 : lam ≠ -1) :
    Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      |lam.arg| ≤ Real.pi - Real.sqrt (2 * P.absSpectralGap π) ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ ‖lam + 1‖ :=
  szegedyStep_phase_gap_ge_of_abs_le P hrev.isStationary.absSpectralGap_nonneg
    (fun _ _ hv hveig hlt =>
      (spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig).2.1)
    hψ heig hne1 hne_neg1

/-- End-to-end two-step Szegedy walk amplification via `P.absSpectralGap π`. -/
theorem szegedyWalk_phase_gap_ge_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      2 * Real.sqrt (P.absSpectralGap π * (2 - P.absSpectralGap π)) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt (P.absSpectralGap π) ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge P hrev.isStationary.absSpectralGap_nonneg
    (fun _ _ hv hveig hlt =>
      (spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig).2.1)
    hψ heig hne1

/-- End-to-end lazy single-step Szegedy amplification for a reversible chain. -/
theorem szegedyStep_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧ Real.sqrt (P.spectralGap π) ≤ ‖lam - 1‖ := by
  simpa only [MarkovChain.spectralGap_lazy, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
    szegedyStep_phase_gap_ge_of_isReversible hrev.lazy hpos hψ heig hne1

/-- End-to-end lazy two-step Szegedy walk amplification using only `P.spectralGap π`. -/
theorem szegedyWalk_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧
      2 * Real.sqrt ((P.spectralGap π / 2) * (2 - P.spectralGap π / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ := by
  simpa only [mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), two_mul_sqrt_div_two] using
    szegedyWalk_phase_gap_ge_of_nonneg P.lazy (div_nonneg (P.spectralGap_nonneg π) zero_le_two)
      (fun _ _ hv hveig hlt => by
        obtain ⟨h0, hle, _⟩ := lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos
          hv (ne_of_lt (abs_lt.mp hlt).2) hveig
        exact ⟨h0, hle⟩) hψ heig hne1

/-- Identification of the random-walk Dirichlet form with the normalized graph Laplacian form. -/
theorem dirichletForm_randomWalk_eq_lapMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    (MarkovChain.randomWalk G).dirichletForm (MarkovChain.degreeStationary G hG) f =
      (f ⬝ᵥ (G.lapMatrix ℝ).mulVec f) / (2 * (G.edgeFinset.card : ℝ)) := by
  have hterm (x y : V) : (MarkovChain.degreeStationary G hG x).toReal *
      (MarkovChain.randomWalk G x y).toReal =
      (if G.Adj x y then (1 : ℝ) else 0) / (2 * (G.edgeFinset.card : ℝ)) := by
    rw [degreeStationary_toReal_eq hG x, MarkovChain.randomWalk_apply (hdeg x) y]
    split_ifs <;> simp [Nat.cast_ne_zero.mpr (hdeg x).ne', div_eq_mul_inv, mul_right_comm]
  rw [MarkovChain.dirichletForm_eq_sum, Cslib.ForMathlib.SimpleGraph.dotProduct_mulVec_lapMatrix G,
    SimpleGraph.interedges, Rel.interedges, Finset.sum_filter, Finset.sum_product]
  sum_ring [hterm, div_eq_mul_inv, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]

/-- Exact identification of `(MarkovChain.randomWalk G).spectralGap` with `G.normSpectralGap`. -/
theorem spectralGap_randomWalk_eq_normSpectralGap {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) :
    (randomWalk G).spectralGap (degreeStationary G hG) = G.normSpectralGap := by
  let _ := hdeg
  exact MarkovChain.spectralGap_randomWalk hG

/-- Single-step Szegedy quadratic phase-gap amplification for `MarkovChain.randomWalk G`. -/
theorem szegedyStep_phase_gap_ge_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * (randomWalk G).spectralGap (degreeStationary G hG)) ≤ |lam.arg| ∧
      Real.sqrt (2 * (randomWalk G).spectralGap (degreeStationary G hG)) ≤ ‖lam - 1‖ :=
  szegedyStep_phase_gap_ge_of_isReversible (isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Two-step Szegedy walk quadratic phase-gap amplification for `MarkovChain.randomWalk G`. -/
theorem szegedyWalk_phase_gap_ge_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * (randomWalk G).absSpectralGap (degreeStationary G hG)) ≤ |lam.arg| ∧
      2 * Real.sqrt ((randomWalk G).absSpectralGap (degreeStationary G hG) *
        (2 - (randomWalk G).absSpectralGap (degreeStationary G hG))) ≤ ‖lam - 1‖ ∧
      2 * Real.sqrt ((randomWalk G).absSpectralGap (degreeStationary G hG)) ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge_of_isReversible (isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Lazy two-step Szegedy walk amplification for `(MarkovChain.randomWalk G).lazy`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt ((randomWalk G).spectralGap (degreeStationary G hG)) ≤ |lam.arg| ∧
      2 * Real.sqrt (((randomWalk G).spectralGap (degreeStationary G hG) / 2) *
        (2 - (randomWalk G).spectralGap (degreeStationary G hG) / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * (randomWalk G).spectralGap (degreeStationary G hG)) ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge_lazy_of_isReversible (isReversible_randomWalk hG)
    (degreeStationary_ne_zero_of_degree_pos hG hdeg) hψ heig hne1

/-- Single-step Szegedy amplification for `MarkovChain.randomWalk G` via `G.normSpectralGap`. -/
theorem szegedyStep_phase_gap_ge_randomWalk_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * G.normSpectralGap) ≤ |lam.arg| ∧
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ :=
  spectralGap_randomWalk_eq_normSpectralGap hG hdeg ▸
    szegedyStep_phase_gap_ge_randomWalk hG hdeg hψ heig hne1

/-- Lazy two-step Szegedy amplification for `MarkovChain.randomWalk G` via `G.normSpectralGap`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt G.normSpectralGap ≤ |lam.arg| ∧
      2 * Real.sqrt ((G.normSpectralGap / 2) * (2 - G.normSpectralGap / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ :=
  spectralGap_randomWalk_eq_normSpectralGap hG hdeg ▸
    szegedyWalk_phase_gap_ge_lazy_randomWalk hG hdeg hψ heig hne1

/-- Cheeger-to-Szegedy single-step amplification via `G.conductance`. -/
theorem szegedyStep_phase_gap_ge_randomWalk_conductance {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ :=
  let ⟨harg, hchord⟩ := szegedyStep_phase_gap_ge_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  ⟨conductance_le_sqrt_two_mul_normSpectralGap.trans harg,
    conductance_le_sqrt_two_mul_normSpectralGap.trans hchord⟩

/-- Cheeger-to-Szegedy lazy two-step amplification via `G.conductance`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_conductance {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt 2 * G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ :=
  let ⟨harg, _, hchord⟩ :=
    szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  ⟨((mul_le_mul_of_nonneg_left conductance_le_sqrt_two_mul_normSpectralGap
        (Real.sqrt_nonneg 2)).trans_eq (by
      rw [← Real.sqrt_mul zero_le_two, ← mul_assoc, Real.sqrt_mul (by norm_num),
        Real.sqrt_mul_self zero_le_two])).trans harg,
    conductance_le_sqrt_two_mul_normSpectralGap.trans hchord⟩

end Amplification

/-! ### Two-State Tightness and Asymptotic Quadratic Separation -/

section PrivateTwoStateFamily

private noncomputable def quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain Bool where
  step b := PMF.ofFintype (fun b' => ENNReal.ofReal (if b = b' then 1 - p else p)) (by
    cases b <;>
      simp only [Fintype.sum_bool, reduceCtorEq, ↓reduceIte,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0,
        ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
        sub_add_cancel, add_sub_cancel, ENNReal.ofReal_one])

private def quadSepAltVec : Bool → ℝ := fun b => if b then 1 else -1

private theorem quadSepChain_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b b' : Bool) :
    ((quadSepChain p hp0 hp1) b b').toReal = if b = b' then 1 - p else p := by
  simpa only [quadSepChain, PMF.ofFintype_apply] using
    ENNReal.toReal_ofReal (by split_ifs <;> linarith)

private noncomputable abbrev uniformBool : PMF Bool := PMF.uniformOfFintype Bool

private theorem isReversible_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).IsReversible uniformBool := fun x y => by
  by_cases h : x = y <;>
    simp [uniformBool, PMF.uniformOfFintype_apply, quadSepChain, PMF.ofFintype_apply, h, Ne.symm]

private theorem uniformBool_ne_zero (b : Bool) : uniformBool b ≠ 0 := by
  simp [uniformBool, PMF.uniformOfFintype_apply]

private theorem uniformBool_toReal (b : Bool) : (uniformBool b).toReal = 1 / 2 := by
  norm_num [uniformBool, PMF.uniformOfFintype_apply]

private theorem uniformBool_zero_mean_iff (f : Bool → ℝ) :
    (∑ x : Bool, (uniformBool x).toReal * f x = 0) ↔ f false = -f true := by
  grind [Fintype.sum_bool, uniformBool_toReal]

private theorem quadSepChain_stepOp_of_zero_mean (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Bool → ℝ} (hf : f false = -f true) (b : Bool) :
    (quadSepChain p hp0 hp1).stepOp f b = (1 - 2 * p) * f b := by
  cases b <;> simp [MarkovChain.stepOp_apply, quadSepChain_toReal, hf] <;> ring

private theorem quadSepChain_zero_mean_forms (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Bool → ℝ} (hm : f false = -f true) :
    (∑ x : Bool, (uniformBool x).toReal * f x ^ 2 = f true ^ 2) ∧
      (∑ x : Bool, (uniformBool x).toReal * f x * (quadSepChain p hp0 hp1).stepOp f x =
        (1 - 2 * p) * f true ^ 2) ∧
      ((quadSepChain p hp0 hp1).dirichletForm uniformBool f = 2 * p * f true ^ 2) := by
  have h1 : ∑ x : Bool, (uniformBool x).toReal * f x ^ 2 = f true ^ 2 := by
    grind [Fintype.sum_bool, uniformBool_toReal]
  have h2 : ∑ x : Bool, (uniformBool x).toReal * f x * (quadSepChain p hp0 hp1).stepOp f x =
      (1 - 2 * p) * f true ^ 2 := by
    rw [sum_pi_mul_stepOp_of_eigen (funext (quadSepChain_stepOp_of_zero_mean p hp0 hp1 hm)), h1]
  exact ⟨h1, h2, by linarith [(isReversible_quadSepChain p hp0 hp1).dirichletForm_eq_sub f]⟩

private theorem discriminant_quadSepChain_mulVec_alt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (discriminant (quadSepChain p hp0 hp1)).mulVec quadSepAltVec =
      (1 - 2 * p) • quadSepAltVec := funext fun b => by
  cases b <;> simp [Matrix.mulVec, dotProduct, quadSepChain_toReal, quadSepAltVec,
    Real.sqrt_mul_self (sub_nonneg.mpr hp1), Real.sqrt_mul_self hp0] <;> ring

private theorem spectralContraction_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralContraction uniformBool = |1 - 2 * p| := by
  have hstat := (isReversible_quadSepChain p hp0 hp1).isStationary
  refine le_antisymm ((hstat.spectralContraction_le_iff (abs_nonneg _)).mpr fun f hf => le_of_eq <|
    by sum_ring [quadSepChain_stepOp_of_zero_mean p hp0 hp1 ((uniformBool_zero_mean_iff f).mp hf),
      sq_abs]) ?_
  obtain ⟨h1, h2, _⟩ := quadSepChain_zero_mean_forms p hp0 hp1 (f := quadSepAltVec) rfl
  have hbound := hstat.abs_sum_mul_stepOp_le_spectralContraction
    ((uniformBool_zero_mean_iff quadSepAltVec).mpr rfl)
  rw [h1, h2] at hbound
  simpa only [quadSepAltVec, ↓reduceIte, one_pow, mul_one] using hbound

private theorem spectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralGap uniformBool = 2 * p := by
  refine le_antisymm ?_ ((MarkovChain.le_spectralGap_iff uniformBool_ne_zero).mpr fun f hf => by
    obtain ⟨h1, _, h3⟩ :=
      quadSepChain_zero_mean_forms p hp0 hp1 ((uniformBool_zero_mean_iff f).mp hf)
    rw [h1, h3])
  obtain ⟨h1, _, h3⟩ := quadSepChain_zero_mean_forms p hp0 hp1 (f := quadSepAltVec) rfl
  have hbound := (quadSepChain p hp0 hp1).spectralGap_mul_le_dirichletForm uniformBool quadSepAltVec
  simp only [(uniformBool_zero_mean_iff quadSepAltVec).mpr rfl, sub_zero, h1, h3] at hbound
  simpa only [quadSepAltVec, ↓reduceIte, one_pow, mul_one] using hbound

private theorem absSpectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).absSpectralGap uniformBool = 1 - |1 - 2 * p| := by
  linarith [MarkovChain.one_sub_absSpectralGap (quadSepChain p hp0 hp1) uniformBool,
    spectralContraction_quadSepChain p hp0 hp1]

private theorem exists_small_delta_for_quadratic_sep (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * δ < Real.sqrt δ := by
  set M := max C 0 + 1
  have hM1 : 1 ≤ M := by linarith only [le_max_right C 0]
  refine ⟨1 / M ^ 2, by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ hM1), ?_⟩
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
  exact (mul_lt_mul_of_pos_right (by linarith only [le_max_left C 0] : C < M)
    (by positivity)).trans_eq (by field_simp)

end PrivateTwoStateFamily

/-- Prescribed-gap tightness of Szegedy's quadratic phase-gap amplification on `Bool`. -/
theorem exists_reversible_with_exact_szegedy_eigenphase {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      P.spectralGap π = δ ∧ P.absSpectralGap π = δ ∧ ψ ≠ 0 ∧
      (szegedyStep P).mulVec ψ = Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ)) • ψ ∧
      (szegedyWalk P).mulVec ψ =
        Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ)) • ψ ∧
      |(Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ))).arg| = Real.arccos (1 - δ) ∧
      ‖Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ)) - 1‖ = Real.sqrt (2 * δ) ∧
      |(Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ))).arg| = 2 * Real.arccos (1 - δ) ∧
      ‖Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ)) - 1‖ =
        2 * Real.sqrt (δ * (2 - δ)) := by
  have h2p : 2 * (δ / 2) = δ := mul_div_cancel₀ δ two_ne_zero
  obtain ⟨hψ, _, _, _, _, hstep, _, hwalk, _⟩ := szegedyForward_interior
    (quadSepChain (δ / 2) (by linarith) (by linarith))
    (fun h => one_ne_zero (congrFun h true))
    (by simpa only [h2p] using
      discriminant_quadSepChain_mulVec_alt (δ / 2) (by linarith) (by linarith))
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  exact ⟨_, uniformBool, _, isReversible_quadSepChain _ _ _, uniformBool_ne_zero,
    by rw [spectralGap_quadSepChain, h2p],
    by rw [absSpectralGap_quadSepChain, h2p, abs_of_nonneg (by linarith), sub_sub_cancel],
    hψ, hstep, hwalk, abs_arg_exp_I_mul_arccos (1 - δ),
    by rw [norm_exp_I_mul_arccos_sub_one (by linarith) (by linarith), sub_sub_cancel],
    (abs_arg_exp_two_I_mul_arccos (1 - δ)).trans <| min_eq_left <| by
      linarith [Real.arccos_zero ▸ Real.arccos_le_arccos (show (0 : ℝ) ≤ 1 - δ by linarith)],
    by rw [norm_exp_two_I_mul_arccos_sub_one, show 1 - (1 - δ) ^ 2 = δ * (2 - δ) by ring]⟩

/-- Non-vacuous asymptotic quadratic separation for `szegedyStep`. -/
theorem exists_reversible_szegedyStep_quadratic_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (lam : ℂ) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      ψ ≠ 0 ∧ (szegedyStep P).mulVec ψ = lam • ψ ∧ lam ≠ 1 ∧
      Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      ‖lam - 1‖ = Real.sqrt (2 * P.absSpectralGap π) ∧
      C * P.absSpectralGap π < |lam.arg| ∧ C * P.absSpectralGap π < ‖lam - 1‖ := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, ψ, hrev, hpos, hgap, habs, hψ, hstep, _, harg, hnorm, _, _⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  refine ⟨P, π, _, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hstep,
    fun h1 => (Real.sqrt_pos.mpr (by linarith : 0 < 2 * δ)).ne
      (by rwa [h1, sub_self, norm_zero] at hnorm),
    ?_, by rwa [habs], ?_, ?_⟩ <;> simp only [habs, harg, hnorm] <;>
      linarith [sqrt_two_mul_le_arccos hδ0.le (by linarith),
        Real.sqrt_lt_sqrt hδ0.le (by linarith : δ < 2 * δ)]

/-- Non-vacuous asymptotic quadratic separation for `szegedyWalk`. -/
theorem exists_reversible_szegedyWalk_quadratic_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (lam : ℂ) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      ψ ≠ 0 ∧ (szegedyWalk P).mulVec ψ = lam • ψ ∧ lam ≠ 1 ∧
      2 * Real.sqrt (2 * P.absSpectralGap π) ≤ |lam.arg| ∧
      ‖lam - 1‖ = 2 * Real.sqrt (P.absSpectralGap π * (2 - P.absSpectralGap π)) ∧
      C * P.absSpectralGap π < 2 * Real.sqrt (2 * P.absSpectralGap π) ∧
      C * P.absSpectralGap π < |lam.arg| ∧ C * P.absSpectralGap π < ‖lam - 1‖ := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, ψ, hrev, hpos, hgap, habs, hψ, _, hwalk, _, _, harg2, hnorm2⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  refine ⟨P, π, _, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hwalk,
    fun h1 => (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hδ0 (by linarith : 0 < 2 - δ)))).ne
      (by rwa [h1, sub_self, norm_zero] at hnorm2),
    ?_, by rwa [habs], ?_, ?_, ?_⟩ <;> simp only [habs, harg2, hnorm2] <;>
      linarith [sqrt_two_mul_le_arccos hδ0.le (by linarith),
        Real.sqrt_lt_sqrt hδ0.le (by linarith : δ < 2 * δ),
        Real.sqrt_le_sqrt (le_mul_of_one_le_right hδ0.le (by linarith : 1 ≤ 2 - δ)),
        Real.sqrt_pos.mpr hδ0]

/-- Unconditional asymptotic quadratic separation between the classical gap `δ` and `2√(2δ)`. -/
theorem exists_reversible_quadratic_gap_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      C * P.absSpectralGap π < 2 * Real.sqrt (2 * P.absSpectralGap π) :=
  let ⟨P, π, _, _, hrev, hpos, hposG, hgap, _, _, _, _, _, hC, _, _⟩ :=
    exists_reversible_szegedyWalk_quadratic_separation C
  ⟨P, π, hrev, hpos, hposG, hgap, hC⟩

/-- Sharpness of `absSpectralGap` vs `spectralGap` for `szegedyWalk` on `Bool` (`spectralGap = 2`,
`absSpectralGap = 0`, and a `(-1)`-eigenvector of `szegedyStep P`). -/
theorem exists_reversible_spectralGap_pos_absSpectralGap_zero :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      P.spectralGap π = 2 ∧ P.absSpectralGap π = 0 ∧ ψ ≠ 0 ∧
      (szegedyStep P).mulVec ψ = (-1 : ℂ) • ψ ∧ (szegedyWalk P).mulVec ψ = (1 : ℂ) • ψ := by
  obtain ⟨_, hψ, hstep, hwalk⟩ := szegedyForward_eigen_neg_one (quadSepChain 1 zero_le_one le_rfl)
    (fun h => one_ne_zero (congrFun h true))
    (by simpa only [show (1 : ℝ) - 2 * 1 = -1 by norm_num] using
      discriminant_quadSepChain_mulVec_alt 1 zero_le_one le_rfl)
  exact ⟨_, uniformBool, _, isReversible_quadSepChain 1 zero_le_one le_rfl, uniformBool_ne_zero,
    by norm_num [spectralGap_quadSepChain], by norm_num [absSpectralGap_quadSepChain],
    hψ, by simpa using hstep, by simpa using hwalk⟩

end Cslib.Quantum
