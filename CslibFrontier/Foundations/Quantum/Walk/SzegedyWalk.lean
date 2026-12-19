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
   `Aᴴ B = Bᴴ A = D_ℂ`, unitarity, `W = U²`), and discriminant norm bound `|μ| ≤ 1`.
2. Forward spectral mapping, lifted eigenpairs, span reconstruction, and inert swap splitting.
3. Orthogonal invariant-block decomposition (`szegedyEigenbasis`, `invBlock`, `busyOrth`,
   `decompBlock`) and converse spectral exhaustion.
4. Exact `λ = ±1` eigenspace characterizations, 2D Jordan plane rotation, `ProjectorPair` /
   Marriott–Watrous alternating-measurement bridge, and block dimension / orthogonality.
5. Walk-level quadratic phase-gap amplification, reversible `D_π^{1/2}` similarity, lazy-chain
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

/-! ## 1. Core Definitions, Operator Algebra, and Discriminant Bound -/

section Definitions
variable {V : Type*} [Fintype V] [DecidableEq V]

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
@[expose] noncomputable def szegedyIsometryA (P : MarkovChain V) : Matrix (V × V) V ℂ :=
  Matrix.of fun p z => if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0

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

end Definitions

private theorem inner_toLp_eq_star_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = star u ⬝ᵥ v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, Pi.star_apply]

private theorem star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    star (M.mulVec u) ⬝ᵥ v = star u ⬝ᵥ Mᴴ.mulVec v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private theorem star_exp_I_ofReal (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

section MatrixEntryLemmas
variable {V : Type*}

/-- Entrywise evaluation of `transitionMatrix P`. -/
theorem transitionMatrix_apply (P : MarkovChain V) (x y : V) :
    transitionMatrix P x y = (P x y).toReal := rfl

/-- Every entry of `transitionMatrix P` is non-negative. -/
theorem transitionMatrix_nonneg (P : MarkovChain V) (x y : V) :
    0 ≤ transitionMatrix P x y := ENNReal.toReal_nonneg

/-- Entrywise evaluation of `discriminant P`. -/
theorem discriminant_apply (P : MarkovChain V) (x y : V) :
    discriminant P x y = Real.sqrt ((P x y).toReal * (P y x).toReal) := rfl

/-- Every entry of `discriminant P` is non-negative. -/
theorem discriminant_nonneg (P : MarkovChain V) (x y : V) :
    0 ≤ discriminant P x y := Real.sqrt_nonneg _

/-- `discriminant P` is a symmetric real matrix. -/
theorem discriminant_transpose (P : MarkovChain V) : (discriminant P)ᵀ = discriminant P := by
  ext x y
  simp only [Matrix.transpose_apply, discriminant_apply, mul_comm]

/-- `discriminant P` is Hermitian. -/
theorem discriminant_isHermitian (P : MarkovChain V) : (discriminant P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact discriminant_transpose P

/-- Entrywise evaluation of `discriminantC P`. -/
theorem discriminantC_apply (P : MarkovChain V) (x y : V) :
    discriminantC P x y = ((Real.sqrt ((P x y).toReal * (P y x).toReal) : ℝ) : ℂ) := rfl

/-- `discriminantC P` is Hermitian. -/
theorem discriminantC_isHermitian (P : MarkovChain V) : (discriminantC P).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, discriminantC_apply, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- Each row of `transitionMatrix P` sums to `1`. -/
theorem sum_transitionMatrix_row [Fintype V] (P : MarkovChain V) (x : V) :
    ∑ y : V, transitionMatrix P x y = 1 :=
  Cslib.Probability.PMF.sum_toReal (P x)

/-- Action of `discriminantC P` on a real vector lifted to `ℂ`. -/
theorem discriminantC_mulVec_ofReal [Fintype V] (P : MarkovChain V) (v : V → ℝ) :
    (discriminantC P).mulVec (fun x => (v x : ℂ)) = fun x => ((discriminant P).mulVec v x : ℂ) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- Entrywise evaluation of `szegedyIsometryA P`. -/
theorem szegedyIsometryA_apply [DecidableEq V] (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryA P p z =
      if p.1 = z then ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) else 0 := rfl

end MatrixEntryLemmas

private theorem discriminantC_mulVec_ofReal_comp {V : Type*} [Fintype V] (P : MarkovChain V) {μ : ℝ}
    {v : V → ℝ} (heig : (discriminant P).mulVec v = μ • v) :
    (discriminantC P).mulVec (Complex.ofReal ∘ v) = (μ : ℂ) • (Complex.ofReal ∘ v) := by
  change (discriminantC P).mulVec (fun y => (v y : ℂ)) = (μ : ℂ) • (fun y => (v y : ℂ))
  rw [discriminantC_mulVec_ofReal, heig]
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]


section IsometryAndWalkIdentities
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise evaluation of `szegedyIsometryB P`. -/
theorem szegedyIsometryB_apply (P : MarkovChain V) (p : V × V) (z : V) :
    szegedyIsometryB P p z =
      if p.2 = z then ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) else 0 := by
  change (szegedySwap V).mulVec (fun q => szegedyIsometryA P q z) p = _
  rw [szegedySwap_mulVec, szegedyIsometryA_apply]

/-- Coordinatewise action of `szegedyIsometryA P` on a vector. -/
theorem szegedyIsometryA_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryA P).mulVec v p = ((Real.sqrt (P p.1 p.2).toReal : ℝ) : ℂ) * v p.1 := by
  simp only [Matrix.mulVec, dotProduct, szegedyIsometryA_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinatewise action of `szegedyIsometryB P` on a vector. -/
theorem szegedyIsometryB_mulVec (P : MarkovChain V) (v : V → ℂ) (p : V × V) :
    (szegedyIsometryB P).mulVec v p = ((Real.sqrt (P p.2 p.1).toReal : ℝ) : ℂ) * v p.2 := by
  simp only [Matrix.mulVec, dotProduct, szegedyIsometryB_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `S * A = B`. -/
theorem szegedySwap_mul_isometryA (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryA P = szegedyIsometryB P := rfl

/-- `S * B = A`. -/
theorem szegedySwap_mul_isometryB (P : MarkovChain V) :
    szegedySwap V * szegedyIsometryB P = szegedyIsometryA P := by
  rw [szegedyIsometryB, ← Matrix.mul_assoc, szegedySwap_mul_self, Matrix.one_mul]

/-- `Aᴴ * S = Bᴴ`. -/
theorem isometryA_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedySwap V = (szegedyIsometryB P)ᴴ := by
  rw [szegedyIsometryB, Matrix.conjTranspose_mul, szegedySwap_conjTranspose]

/-- `Bᴴ * S = Aᴴ`. -/
theorem isometryB_conjTranspose_mul_swap (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedySwap V = (szegedyIsometryA P)ᴴ := by
  rw [← isometryA_conjTranspose_mul_swap, Matrix.mul_assoc, szegedySwap_mul_self, Matrix.mul_one]

/-- Coordinatewise action of `(szegedyIsometryA P)ᴴ` on a vector. -/
theorem szegedyIsometryA_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (x : V) :
    (szegedyIsometryA P)ᴴ.mulVec ψ x =
      ∑ y : V, ((Real.sqrt (P x y).toReal : ℝ) : ℂ) * ψ (x, y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, szegedyIsometryA_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun u _ hux => by simp [hux]) (fun h => absurd (Finset.mem_univ x) h)]
  simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]

/-- Coordinatewise action of `(szegedyIsometryB P)ᴴ` on a vector. -/
theorem szegedyIsometryB_conjTranspose_mulVec (P : MarkovChain V) (ψ : V × V → ℂ) (y : V) :
    (szegedyIsometryB P)ᴴ.mulVec ψ y =
      ∑ x : V, ((Real.sqrt (P y x).toReal : ℝ) : ℂ) * ψ (x, y) := by
  rw [← isometryA_conjTranspose_mul_swap, ← Matrix.mulVec_mulVec,
    szegedyIsometryA_conjTranspose_mulVec]
  simp only [szegedySwap_mulVec]

/-- `szegedyIsometryA P` is an isometry: `Aᴴ * A = 1`. -/
theorem isometryA_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryA P = 1 := by
  ext x z
  change (szegedyIsometryA P)ᴴ.mulVec (fun p => szegedyIsometryA P p z) x = _
  rw [szegedyIsometryA_conjTranspose_mulVec, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz
    simp only [szegedyIsometryA_apply, ↓reduceIte, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ENNReal.toReal_nonneg, ← Complex.ofReal_sum, ← Complex.ofReal_one]
    exact congrArg Complex.ofReal (sum_transitionMatrix_row P x)
  · simp only [szegedyIsometryA_apply, hxz, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- `szegedyIsometryB P` is an isometry: `Bᴴ * B = 1`. -/
theorem isometryB_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryB P = 1 := by
  rw [← isometryA_conjTranspose_mul_swap, szegedyIsometryB, Matrix.mul_assoc,
    ← Matrix.mul_assoc (szegedySwap V), szegedySwap_mul_self, Matrix.one_mul,
    isometryA_conjTranspose_mul_isometryA]

/-- Fundamental overlap identity: `Aᴴ * B = discriminantC P`. -/
theorem isometryA_conjTranspose_mul_isometryB (P : MarkovChain V) :
    (szegedyIsometryA P)ᴴ * szegedyIsometryB P = discriminantC P := by
  ext x y
  change (szegedyIsometryA P)ᴴ.mulVec (fun p => szegedyIsometryB P p y) x = _
  rw [szegedyIsometryA_conjTranspose_mulVec, discriminantC_apply]
  simp only [szegedyIsometryB_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← Complex.ofReal_mul, ← Real.sqrt_mul ENNReal.toReal_nonneg]

/-- Symmetric overlap identity: `Bᴴ * A = discriminantC P`. -/
theorem isometryB_conjTranspose_mul_isometryA (P : MarkovChain V) :
    (szegedyIsometryB P)ᴴ * szegedyIsometryA P = discriminantC P := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (discriminantC_isHermitian P).eq] using
    congrArg Matrix.conjTranspose (isometryA_conjTranspose_mul_isometryB P)

private theorem mulVec_eq_zero_iff_of_isometry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℂ} (hM : Mᴴ * M = 1) (v : n → ℂ) :
    M.mulVec v = 0 ↔ v = 0 :=
  ⟨fun h => by
    have h' := congrArg Mᴴ.mulVec h
    rwa [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, Matrix.mulVec_zero] at h',
   fun h => by rw [h, Matrix.mulVec_zero]⟩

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

/-- `szegedyProjA P` is Hermitian. -/
theorem szegedyProjA_isHermitian (P : MarkovChain V) : (szegedyProjA P).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (szegedyIsometryA P)

/-- `szegedyProjB P` is Hermitian. -/
theorem szegedyProjB_isHermitian (P : MarkovChain V) : (szegedyProjB P).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self (szegedyIsometryB P)

/-- `szegedyProjA P` is idempotent: `Π_A * Π_A = Π_A`. -/
theorem szegedyProjA_mul_self (P : MarkovChain V) :
    szegedyProjA P * szegedyProjA P = szegedyProjA P := by
  rw [szegedyProjA, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryA P)ᴴ,
    isometryA_conjTranspose_mul_isometryA, Matrix.one_mul]

/-- `szegedyProjB P` is idempotent: `Π_B * Π_B = Π_B`. -/
theorem szegedyProjB_mul_self (P : MarkovChain V) :
    szegedyProjB P * szegedyProjB P = szegedyProjB P := by
  rw [szegedyProjB, Matrix.mul_assoc, ← Matrix.mul_assoc (szegedyIsometryB P)ᴴ,
    isometryB_conjTranspose_mul_isometryB, Matrix.one_mul]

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

private theorem isHermitian_reflection {n : Type*} [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : ((2 : ℂ) • M - 1).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hM.eq, star_ofNat]

/-- `szegedyRefA P` is Hermitian. -/
theorem szegedyRefA_isHermitian (P : MarkovChain V) : (szegedyRefA P).IsHermitian :=
  isHermitian_reflection (szegedyProjA_isHermitian P)

/-- `szegedyRefB P` is Hermitian. -/
theorem szegedyRefB_isHermitian (P : MarkovChain V) : (szegedyRefB P).IsHermitian :=
  isHermitian_reflection (szegedyProjB_isHermitian P)

private theorem reflection_mul_self_of_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M * M = M) : ((2 : ℂ) • M - 1) * ((2 : ℂ) • M - 1) = 1 := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hM,
    Matrix.mul_one, Matrix.one_mul]
  module

private theorem reflection_mul_of_proj_mul {m n : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} {M : Matrix m n ℂ} (hPM : P * M = M) : ((2 : ℂ) • P - 1) * M = M := by
  rw [Matrix.sub_mul, Matrix.smul_mul, hPM, Matrix.one_mul, two_smul, add_sub_cancel_right]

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
  rw [szegedyRefA, szegedyRefB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    szegedySwap_mul_projA_mul_swap, Matrix.mul_one, szegedySwap_mul_self]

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

/-- The canonical `ProjectorPair` `(Π_A, Π_B)` on `EuclideanSpace ℂ (V × V)` associated to `P`. -/
@[expose] noncomputable def szegedyProjectorPair (P : MarkovChain V) :
    ProjectorPair (EuclideanSpace ℂ (V × V)) where
  P0 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P)
  P1 := Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P)
  isIdemp_P0 := by rw [← map_mul, szegedyProjA_mul_self]
  isSelfAdjoint_P0 := by
    rw [IsSelfAdjoint, ← map_star]
    exact congrArg _ (szegedyProjA_isHermitian P).eq
  isIdemp_P1 := by rw [← map_mul, szegedyProjB_mul_self]
  isSelfAdjoint_P1 := by
    rw [IsSelfAdjoint, ← map_star]
    exact congrArg _ (szegedyProjB_isHermitian P).eq

/-- First projector of `szegedyProjectorPair P`. -/
theorem szegedyProjectorPair_P0 (P : MarkovChain V) :
    (szegedyProjectorPair P).P0 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjA P) := rfl

/-- Second projector of `szegedyProjectorPair P`. -/
theorem szegedyProjectorPair_P1 (P : MarkovChain V) :
    (szegedyProjectorPair P).P1 = Matrix.toEuclideanCLM (𝕜 := ℂ) (szegedyProjB P) := rfl

end IsometryAndWalkIdentities

section DiscriminantSpectrum
variable {V : Type*} [Fintype V]

/-- Every real eigenvalue `μ` of the Szegedy discriminant matrix satisfies `|μ| ≤ 1`. -/
theorem discriminant_eigenvalue_abs_le_one {P : MarkovChain V} {μ : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (h : (discriminant P).mulVec v = μ • v) : |μ| ≤ 1 := by
  classical
  set vC : V → ℂ := Complex.ofReal ∘ v
  have hDC : (discriminantC P).mulVec vC = (μ : ℂ) • vC := discriminantC_mulVec_ofReal_comp P h
  have hvC : 0 < ‖WithLp.toLp 2 vC‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.mpr fun h0 =>
    hv (funext fun x => Complex.ofReal_eq_zero.mp (congrFun (congrArg WithLp.ofLp h0) x))
  have hbound (s : ℝ) (hs : s ^ 2 = 1) : 0 ≤ 1 + s * μ := by
    have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    have hnn : 0 ≤ ‖WithLp.toLp 2 (szegedyIsometryA P *ᵥ vC +
        (s : ℂ) • (szegedyIsometryB P *ᵥ vC))‖ ^ 2 := sq_nonneg _
    have hcalc : ((‖WithLp.toLp 2 (szegedyIsometryA P *ᵥ vC +
        (s : ℂ) • (szegedyIsometryB P *ᵥ vC))‖ ^ 2 : ℝ) : ℂ) =
        ((2 * (1 + s * μ) * ‖WithLp.toLp 2 vC‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat,
        Complex.ofReal_pow, ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq,
        star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, dotProduct_star_isometryA_mulVec,
        dotProduct_star_isometryB_mulVec, dotProduct_star_isometryA_isometryB,
        dotProduct_star_isometryB_isometryA, hDC, Complex.star_def, Complex.conj_ofReal]
      linear_combination (star vC ⬝ᵥ vC) * hsC
    rw [Complex.ofReal_inj.mp hcalc] at hnn
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [hbound 1 (by norm_num)], by linarith [hbound (-1) (by norm_num)]⟩

/-- Real parts of a real-eigenvalue equation for `discriminantC P` give an eigenvector of
`discriminant P`. -/
theorem discriminant_mulVec_re_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).re) = μ • (fun x => (v x).re) := funext fun x => by
  simpa only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply, Pi.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] using congrArg Complex.re (congrFun heig x)

/-- Imaginary parts of a real-eigenvalue equation for `discriminantC P` give an eigenvector of
`discriminant P`. -/
theorem discriminant_mulVec_im_of_discriminantC {P : MarkovChain V} {v : V → ℂ} {μ : ℝ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (discriminant P).mulVec (fun x => (v x).im) = μ • (fun x => (v x).im) := funext fun x => by
  simpa only [Matrix.mulVec, dotProduct, discriminantC_apply, discriminant_apply, Pi.smul_apply,
    smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] using congrArg Complex.im (congrFun heig x)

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
  let ⟨_, hv, hDv⟩ := exists_real_eigenvector_of_discriminantC hw h
  discriminant_eigenvalue_abs_le_one hv hDv

end DiscriminantSpectrum

attribute [simp]
  transitionMatrix_apply discriminant_apply discriminantC_apply
  szegedyIsometryA_apply szegedyIsometryB_apply szegedyIsometryA_mulVec szegedyIsometryB_mulVec
  szegedySwap_mul_isometryA szegedySwap_mul_isometryB isometryA_conjTranspose_mul_swap
  isometryB_conjTranspose_mul_swap isometryA_conjTranspose_mul_isometryA
  isometryB_conjTranspose_mul_isometryB isometryA_conjTranspose_mul_isometryB
  isometryB_conjTranspose_mul_isometryA szegedyProjA_mul_self szegedyProjB_mul_self
  szegedySwap_mul_projA_mul_swap szegedySwap_mul_projB_mul_swap szegedyProjA_mul_isometryA
  szegedyProjB_mul_isometryB szegedyProjA_mul_isometryB szegedyProjB_mul_isometryA
  szegedyRefA_mul_self szegedyRefB_mul_self szegedySwap_mul_refA_mul_swap
  szegedyRefA_mul_isometryA szegedyRefB_mul_isometryB szegedyStep_mul_isometryA
  szegedyProjectorPair_P0 szegedyProjectorPair_P1

attribute [szegedy_simps]
  szegedySwap_mul_isometryA isometryA_conjTranspose_mul_swap isometryB_conjTranspose_mul_swap
  isometryA_conjTranspose_mul_isometryA isometryB_conjTranspose_mul_isometryB
  isometryA_conjTranspose_mul_isometryB isometryB_conjTranspose_mul_isometryA
  dotProduct_star_isometryA_mulVec dotProduct_star_isometryB_mulVec
  dotProduct_star_isometryA_isometryB dotProduct_star_isometryB_isometryA

/-! ## 2. Forward Spectral Mapping and Inert Subspace -/

section ForwardSpectrum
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
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) := by
  simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

/-- The cross inner product `⟨B u, A w⟩` equals `⟨u, D_ℂ w⟩`. -/
theorem inner_szegedyIsometryB_szegedyIsometryA (P : MarkovChain V) (u w : V → ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec u))
      (WithLp.toLp 2 ((szegedyIsometryA P).mulVec w)) =
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 ((discriminantC P).mulVec w)) := by
  simp only [inner_toLp_eq_star_dotProduct, szegedy_simps]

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
    (szegedyIsometryA P).mulVec w ≠ 0 :=
  mt (szegedyIsometryA_mulVec_eq_zero_iff P w).mp hw

/-- The right lift `B w` is nonzero whenever `w ≠ 0`. -/
theorem szegedyIsometryB_mulVec_ne_zero (P : MarkovChain V) {w : V → ℂ} (hw : w ≠ 0) :
    (szegedyIsometryB P).mulVec w ≠ 0 :=
  mt (szegedyIsometryB_mulVec_eq_zero_iff P w).mp hw

/-- Applying `szegedyStep P` to `A w` produces `B w`. -/
theorem szegedyStep_mulVec_liftA (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryB P).mulVec w := by
  rw [Matrix.mulVec_mulVec, szegedyStep_mul_isometryA]

/-- Applying `szegedyStep P` to `B w` produces `2 • B (D_ℂ w) - A w`. -/
theorem szegedyStep_mulVec_liftB (P : MarkovChain V) (w : V → ℂ) :
    (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec w) =
      (2 : ℂ) • (szegedyIsometryB P).mulVec ((discriminantC P).mulVec w) -
        (szegedyIsometryA P).mulVec w := by
  rw [Matrix.mulVec_mulVec, szegedyStep_mul_isometryB, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec]

private theorem szegedyWalk_mulVec_of_step_eigen (P : MarkovChain V) {α : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = α • ψ) :
    (szegedyWalk P).mulVec ψ = (α * α) • ψ := by
  rw [szegedyWalk_eq_step_mul_step, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]

private theorem inner_B_sub_smul_A (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) (α β : ℂ) :
    inner ℂ (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w))
      (WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w)) =
    (1 - (β + star α) * (μ : ℂ) + star α * β) * ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : ℂ) := by
  simp only [inner_toLp_eq_star_dotProduct, Complex.ofReal_pow,
    ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq,
    szegedy_simps, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hD]
  ring

private theorem isometryB_eq_smul_isometryA_of_eigen_sign (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : μ ^ 2 = 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyIsometryB P).mulVec w = (μ : ℂ) • (szegedyIsometryA P).mulVec w := by
  have hinner := inner_B_sub_smul_A P hD (μ : ℂ) (μ : ℂ)
  have hμC : (μ : ℂ) ^ 2 = 1 := by exact_mod_cast hμ
  rw [show (1 : ℂ) - ((μ : ℂ) + star (μ : ℂ)) * (μ : ℂ) + star (μ : ℂ) * (μ : ℂ) = 0 by
      simp only [Complex.star_def, Complex.conj_ofReal]
      linear_combination -hμC,
    zero_mul, inner_self_eq_zero] at hinner
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hinner)

/-! ### Boundary eigenvalues `μ = 1` and `μ = -1` -/

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w = B w`. -/
theorem szegedyIsometryA_mulVec_eq_B_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyIsometryA P).mulVec w = (szegedyIsometryB P).mulVec w := by
  simpa only [Complex.ofReal_one, one_smul] using
    (isometryB_eq_smul_isometryA_of_eigen_sign P (μ := 1) (by norm_num) (by simpa using hD)).symm

/-- For a `(+1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyStep P`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  rw [szegedyStep_mulVec_liftA, ← szegedyIsometryA_mulVec_eq_B_of_eigen_one P hD]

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
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
    isometryB_eq_smul_isometryA_of_eigen_sign P (μ := -1) (by norm_num)
      (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hD)

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `U (A w) = -(A w)`. -/
theorem szegedyStep_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec w) = -((szegedyIsometryA P).mulVec w) := by
  rw [szegedyStep_mulVec_liftA, szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hD]

/-- For a `(-1)`-eigenvector `w` of `discriminantC P`, `A w` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_liftA_of_eigen_neg_one (P : MarkovChain V) {w : V → ℂ}
    (hD : (discriminantC P).mulVec w = -w) :
    (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec w) = (szegedyIsometryA P).mulVec w := by
  simpa only [neg_mul_neg, mul_one, one_smul] using szegedyWalk_mulVec_of_step_eigen P (α := -1)
    (by simpa only [neg_one_smul] using szegedyStep_mulVec_liftA_of_eigen_neg_one P hD)

private theorem ofReal_comp_ne_zero {V : Type*} {v : V → ℝ} (hv : v ≠ 0) :
    (Complex.ofReal ∘ v) ≠ 0 :=
  fun h => hv (funext fun x => Complex.ofReal_eq_zero.mp (congrFun h x))

/-- Forward spectral mapping for a real `(+1)`-eigenpair `(1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryA P).mulVec vC = (szegedyIsometryB P).mulVec vC ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC := by
  intro vC
  have hDC : (discriminantC P).mulVec vC = vC := by
    simpa only [Complex.ofReal_one, one_smul] using discriminantC_mulVec_ofReal_comp P hD
  exact ⟨szegedyIsometryA_mulVec_eq_B_of_eigen_one P hDC,
    szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
    szegedyStep_mulVec_liftA_of_eigen_one P hDC, szegedyWalk_mulVec_liftA_of_eigen_one P hDC⟩

/-- Forward spectral mapping for a real `(-1)`-eigenpair `(-1, v)` of `discriminant P`. -/
theorem szegedyForward_eigen_neg_one (P : MarkovChain V) {v : V → ℝ} (hv : v ≠ 0)
    (hD : (discriminant P).mulVec v = (-1 : ℝ) • v) :
    let vC : V → ℂ := Complex.ofReal ∘ v
    (szegedyIsometryB P).mulVec vC = -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyIsometryA P).mulVec vC ≠ 0 ∧
      (szegedyStep P).mulVec ((szegedyIsometryA P).mulVec vC) = -((szegedyIsometryA P).mulVec vC) ∧
      (szegedyWalk P).mulVec ((szegedyIsometryA P).mulVec vC) = (szegedyIsometryA P).mulVec vC := by
  intro vC
  have hDC : (discriminantC P).mulVec vC = -vC := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      discriminantC_mulVec_ofReal_comp P hD
  exact ⟨szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P hDC,
    szegedyIsometryA_mulVec_ne_zero P (ofReal_comp_ne_zero hv),
    szegedyStep_mulVec_liftA_of_eigen_neg_one P hDC,
    szegedyWalk_mulVec_liftA_of_eigen_neg_one P hDC⟩

/-! ### Interior eigenvalues `|μ| < 1` (and general `|μ| ≤ 1`) -/

private theorem exp_sub_exp_neg_eq_two_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, mul_comm Complex.I (θ : ℂ), ← neg_mul]
  linear_combination
    -(Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I_mul_I

private theorem exp_I_arccos_pair {μ : ℝ} (hμ : |μ| ≤ 1) :
    Complex.exp (Complex.I * (Real.arccos μ : ℂ)) +
        Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) = 2 * (μ : ℂ) ∧
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) *
        Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) = 1 :=
  ⟨by conv_rhs => rw [← Real.cos_arccos (abs_le.mp hμ).1 (abs_le.mp hμ).2]
      rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I, ← neg_mul]
      ring,
   by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

private theorem szegedyStep_mulVec_sub_smul (P : MarkovChain V) {μ : ℝ} {w : V → ℂ} {α β : ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) (hsum : α + β = 2 * (μ : ℂ))
    (hprod : α * β = 1) :
    (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w) =
      α • ((szegedyIsometryB P).mulVec w - β • (szegedyIsometryA P).mulVec w) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, szegedyStep_mulVec_liftB, szegedyStep_mulVec_liftA,
    hD, Matrix.mulVec_smul, smul_smul]
  ext p
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(szegedyIsometryB P).mulVec w p * hsum +
    (szegedyIsometryA P).mulVec w p * hprod

/-- Exact eigenrelation `U w_+ = exp(i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) • szegedyEigenvecPos P w (Real.arccos μ) :=
  let ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  szegedyStep_mulVec_sub_smul P hD hsum hprod

/-- Exact eigenrelation `U w_- = exp(-i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyStep_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyStep P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(Complex.I * (Real.arccos μ : ℂ))) • szegedyEigenvecNeg P w (Real.arccos μ) :=
  let ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  szegedyStep_mulVec_sub_smul P hD ((add_comm _ _).trans hsum) ((mul_comm _ _).trans hprod)

/-- Exact eigenrelation `W w_+ = exp(2 i θ) w_+` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecPos P w (Real.arccos μ)) =
      Complex.exp (2 * Complex.I * (Real.arccos μ : ℂ)) •
        szegedyEigenvecPos P w (Real.arccos μ) := by
  rw [szegedyWalk_mulVec_of_step_eigen P (szegedyStep_mulVec_eigenvecPos P hμ hD),
    ← Complex.exp_add]
  congr 2
  ring

/-- Exact eigenrelation `W w_- = exp(-2 i θ) w_-` for `θ = arccos μ` and `D_ℂ w = μ • w`. -/
theorem szegedyWalk_mulVec_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    (szegedyWalk P).mulVec (szegedyEigenvecNeg P w (Real.arccos μ)) =
      Complex.exp (-(2 * Complex.I * (Real.arccos μ : ℂ))) •
        szegedyEigenvecNeg P w (Real.arccos μ) := by
  rw [szegedyWalk_mulVec_of_step_eigen P (szegedyStep_mulVec_eigenvecNeg P hμ hD),
    ← Complex.exp_add]
  congr 2
  ring

private theorem norm_sq_B_sub_smul_A (P : MarkovChain V) {μ : ℝ} {w : V → ℂ} {α : ℂ}
    (hD : (discriminantC P).mulVec w = (μ : ℂ) • w)
    (hsum : α + star α = 2 * (μ : ℂ)) (hprod : star α * α = 1) :
    ‖WithLp.toLp 2 ((szegedyIsometryB P).mulVec w - α • (szegedyIsometryA P).mulVec w)‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_pow,
    ← Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 _),
    WithLp.ofLp_toLp, ← inner_toLp_eq_star_dotProduct, inner_B_sub_smul_A P hD α α, hsum, hprod]
  push_cast
  ring

/-- Exact squared-norm identity `‖w_+‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecPos (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  have hstar : star (Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) := by rw [← star_exp_I_ofReal, star_star]
  exact norm_sq_B_sub_smul_A P hD (by rw [hstar, add_comm, hsum]) (by rw [hstar, hprod])

/-- Exact squared-norm identity `‖w_-‖² = 2 (1 - μ²) ‖w‖²`. -/
theorem norm_sq_szegedyEigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    ‖WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))‖ ^ 2 =
      2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  exact norm_sq_B_sub_smul_A P hD (by rw [star_exp_I_ofReal, hsum])
    (by rw [star_exp_I_ofReal, mul_comm, hprod])

omit [DecidableEq V] in
private theorem ne_zero_of_norm_sq_eq_two_mul_one_sub_sq {μ : ℝ} {w : V → ℂ} {u : V × V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1)
    (hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 2 * (1 - μ ^ 2) * ‖WithLp.toLp 2 w‖ ^ 2) : u ≠ 0 := by
  intro h0
  rw [h0, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos1 : (0 : ℝ) < 1 - μ ^ 2 := by
    rw [sub_pos, ← sq_abs]
    exact pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero
  have hpos2 : (0 : ℝ) < ‖WithLp.toLp 2 w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun hlp => hw (congrArg WithLp.ofLp hlp))
  exact (mul_pos (mul_pos two_pos hpos1) hpos2).ne hsq

/-- When `w ≠ 0` and `|μ| < 1`, the `+`-branch eigenvector `w_+` is nonzero. -/
theorem szegedyEigenvecPos_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecPos P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq_two_mul_one_sub_sq hw hμ (norm_sq_szegedyEigenvecPos P (le_of_lt hμ) hD)

/-- When `w ≠ 0` and `|μ| < 1`, the `-`-branch eigenvector `w_-` is nonzero. -/
theorem szegedyEigenvecNeg_ne_zero (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hw : w ≠ 0) (hμ : |μ| < 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    szegedyEigenvecNeg P w (Real.arccos μ) ≠ 0 :=
  ne_zero_of_norm_sq_eq_two_mul_one_sub_sq hw hμ (norm_sq_szegedyEigenvecNeg P (le_of_lt hμ) hD)

/-- The two forward-branch eigenvectors `w_+` and `w_-` are mutually orthogonal. -/
theorem inner_szegedyEigenvecPos_eigenvecNeg (P : MarkovChain V) {μ : ℝ} {w : V → ℂ}
    (hμ : |μ| ≤ 1) (hD : (discriminantC P).mulVec w = (μ : ℂ) • w) :
    inner ℂ (WithLp.toLp 2 (szegedyEigenvecPos P w (Real.arccos μ)))
      (WithLp.toLp 2 (szegedyEigenvecNeg P w (Real.arccos μ))) = 0 := by
  obtain ⟨hsum, hprod⟩ := exp_I_arccos_pair hμ
  rw [szegedyEigenvecPos, szegedyEigenvecNeg, inner_B_sub_smul_A P hD]
  rw [show star (Complex.exp (-(Complex.I * (Real.arccos μ : ℂ)))) =
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) by rw [← star_exp_I_ofReal, star_star],
    show 1 - (Complex.exp (Complex.I * (Real.arccos μ : ℂ)) +
      Complex.exp (Complex.I * (Real.arccos μ : ℂ))) * (μ : ℂ) +
      Complex.exp (Complex.I * (Real.arccos μ : ℂ)) *
        Complex.exp (Complex.I * (Real.arccos μ : ℂ)) = 0 by
      linear_combination Complex.exp (Complex.I * (Real.arccos μ : ℂ)) * hsum - hprod, zero_mul]

/-! ### Explicit span reconstruction of `A w` and `B w` from `w_+` and `w_-` -/

/-- Difference of the two branch eigenvectors: `w_+ - w_- = (2 i sin θ) • A w`. -/
theorem szegedyEigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    szegedyEigenvecPos P w θ - szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryA P).mulVec w := by
  ext p
  simp only [szegedyEigenvecPos, szegedyEigenvecNeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← exp_sub_exp_neg_eq_two_I_sin θ]
  ring

/-- Weighted difference `e^{i θ} w_+ - e^{-i θ} w_- = (2 i sin θ) • B w`. -/
theorem exp_smul_eigenvecPos_sub_eigenvecNeg (P : MarkovChain V) (w : V → ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) • szegedyEigenvecPos P w θ -
      Complex.exp (-(Complex.I * (θ : ℂ))) • szegedyEigenvecNeg P w θ =
      (2 * Complex.I * (Real.sin θ : ℂ)) • (szegedyIsometryB P).mulVec w := by
  ext p
  simp only [szegedyEigenvecPos, szegedyEigenvecNeg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [← exp_sub_exp_neg_eq_two_I_sin θ]
  ring

private theorem two_mul_I_mul_sin_arccos_ne_zero {μ : ℝ} (hμ : |μ| < 1) :
    (2 * Complex.I * (Real.sin (Real.arccos μ) : ℂ)) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  rw [Real.sin_arccos]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by
    rw [sub_pos, ← sq_abs]
    exact pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero)).ne'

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

/-- Bundled forward spectral mapping for a real interior eigenpair `(μ, v)` (`|μ| < 1`) of
`discriminant P`. -/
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
      (szegedyWalk P).mulVec wNeg = Complex.exp (-(2 * Complex.I * (θ : ℂ))) • wNeg := by
  intro vC θ wPos wNeg
  have hDC := discriminantC_mulVec_ofReal_comp P hD
  have hnormV : ‖WithLp.toLp 2 vC‖ = ‖WithLp.toLp 2 v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [vC, EuclideanSpace.norm_sq_eq, Function.comp_apply, Complex.norm_real]
  have hvC := ofReal_comp_ne_zero hv
  have hle := le_of_lt hμ
  exact ⟨szegedyEigenvecPos_ne_zero P hvC hμ hDC, szegedyEigenvecNeg_ne_zero P hvC hμ hDC,
    (norm_sq_szegedyEigenvecPos P hle hDC).trans (by rw [hnormV]),
    (norm_sq_szegedyEigenvecNeg P hle hDC).trans (by rw [hnormV]),
    inner_szegedyEigenvecPos_eigenvecNeg P hle hDC,
    szegedyStep_mulVec_eigenvecPos P hle hDC, szegedyStep_mulVec_eigenvecNeg P hle hDC,
    szegedyWalk_mulVec_eigenvecPos P hle hDC, szegedyWalk_mulVec_eigenvecNeg P hle hDC⟩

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
    · rcases szegedyForward_eigen_one P hv hD with ⟨_, _, hstep, hwalk⟩
      exact Or.inl ⟨rfl, hstep, hwalk⟩
    · rcases szegedyForward_eigen_neg_one P hv hD with ⟨_, _, hstep, hwalk⟩
      exact Or.inr (Or.inl ⟨rfl, hstep, hwalk⟩)
  · rcases szegedyForward_interior P hv hD hlt with
      ⟨hpos, hneg, _, _, _, hstepPos, hstepNeg, hwalkPos, hwalkNeg⟩
    exact Or.inr (Or.inr ⟨hlt, hpos, hneg, hstepPos, hstepNeg, hwalkPos, hwalkNeg⟩)

/-! ### Action and orthogonal `±1` swap splitting on `ker Aᴴ ∩ ker Bᴴ` -/

/-- On `ker Aᴴ`, the reflection `szegedyRefA P` acts as negation. -/
theorem szegedyRefA_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) : (szegedyRefA P).mulVec ψ = -ψ := by
  rw [szegedyRefA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    szegedyProjA, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero, smul_zero, zero_sub]

/-- On `ker Bᴴ`, the reflection `szegedyRefB P` acts as negation. -/
theorem szegedyRefB_mulVec_of_kerB (P : MarkovChain V) {ψ : V × V → ℂ}
    (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) : (szegedyRefB P).mulVec ψ = -ψ := by
  rw [szegedyRefB, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    szegedyProjB, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero, smul_zero, zero_sub]

/-- On `ker Aᴴ`, the single-step walk `szegedyStep P` acts as `-S`. -/
theorem szegedyStep_mulVec_of_kerA (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec ψ = -((szegedySwap V).mulVec ψ) := by
  rw [szegedyStep, ← Matrix.mulVec_mulVec, szegedyRefA_mulVec_of_kerA P hA, Matrix.mulVec_neg]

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
    Matrix.one_mulVec]
  ext p
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is a `(-1)`-eigenvector of `szegedyStep P`. -/
theorem szegedyStep_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyStep P).mulVec (szegedyInertNeg V ψ) = -(szegedyInertNeg V ψ) := by
  rw [szegedyStep_mulVec_of_kerA P (szegedyInertNeg_mem_inert P hA hB).1, szegedyInertNeg,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, szegedySwap_mul_self,
    Matrix.one_mulVec]
  ext p
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertPos V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertPos (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertPos V ψ) = szegedyInertPos V ψ :=
  let hmem := szegedyInertPos_mem_inert P hA hB
  szegedyWalk_mulVec_of_inert P hmem.1 hmem.2

/-- On `ker Aᴴ ∩ ker Bᴴ`, `szegedyInertNeg V ψ` is fixed by `szegedyWalk P`. -/
theorem szegedyWalk_mulVec_inertNeg (P : MarkovChain V) {ψ : V × V → ℂ}
    (hA : (szegedyIsometryA P)ᴴ.mulVec ψ = 0) (hB : (szegedyIsometryB P)ᴴ.mulVec ψ = 0) :
    (szegedyWalk P).mulVec (szegedyInertNeg V ψ) = szegedyInertNeg V ψ :=
  let hmem := szegedyInertNeg_mem_inert P hA hB
  szegedyWalk_mulVec_of_inert P hmem.1 hmem.2

end ForwardSpectrum

/-! ## 3. Orthogonal Block Decomposition and Converse Spectral Exhaustion -/

section OrthogonalDecomp
variable {V : Type*} [Fintype V] [DecidableEq V]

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

/-- Invariant block associated with the `j`-th eigenpair of `discriminantC P`,
spanned by `A (b j)` and `B (b j)`. -/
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

/-- Indexed family of orthogonal blocks over `Option V`: `none ↦ busyOrth P`,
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
  simpa only [szegedyEigenbasis, szegedyEigenvalue, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul] using congrFun ((discriminantC_isHermitian P).mulVec_eigenvectorBasis j) x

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
  simpa only [toEuclideanLin_eq_toLp, WithLp.toLp_ofLp] using
    inner_szegedyIsometryA_mulVec P u.ofLp v.ofLp

/-- `szegedyIsometryB P` preserves inner products (`Bᴴ B = I`). -/
theorem inner_toEuclideanLin_szegedyIsometryB (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) = inner ℂ u v := by
  simpa only [toEuclideanLin_eq_toLp, WithLp.toLp_ofLp] using
    inner_szegedyIsometryB_mulVec P u.ofLp v.ofLp

/-- Cross inner product `⟪A u, B v⟫ = ⟪u, D v⟫`. -/
theorem inner_toEuclideanLin_szegedyIsometryA_B (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryA P) u)
      (Matrix.toEuclideanLin (szegedyIsometryB P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by
  simpa only [toEuclideanLin_eq_toLp, WithLp.toLp_ofLp] using
    inner_szegedyIsometryA_szegedyIsometryB P u.ofLp v.ofLp

/-- Cross inner product `⟪B u, A v⟫ = ⟪u, D v⟫`. -/
theorem inner_toEuclideanLin_szegedyIsometryB_A (P : MarkovChain V) (u v : EuclideanSpace ℂ V) :
    inner ℂ (Matrix.toEuclideanLin (szegedyIsometryB P) u)
      (Matrix.toEuclideanLin (szegedyIsometryA P) v) =
      inner ℂ u (Matrix.toEuclideanLin (discriminantC P) v) := by
  simpa only [toEuclideanLin_eq_toLp, WithLp.toLp_ofLp] using
    inner_szegedyIsometryB_szegedyIsometryA P u.ofLp v.ofLp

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
          β • WithLp.toLp 2 ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp) = φ := by
  rw [invBlock, Submodule.mem_span_pair]

/-- Coordinatewise `mulVec` characterization of membership in `busyOrth P`. -/
theorem mem_busyOrth_iff (P : MarkovChain V) (φ : EuclideanSpace ℂ (V × V)) :
    φ ∈ busyOrth P ↔
      (szegedyIsometryA P)ᴴ.mulVec φ.ofLp = 0 ∧ (szegedyIsometryB P)ᴴ.mulVec φ.ofLp = 0 := by
  have hker (M : Matrix V (V × V) ℂ) : Matrix.toEuclideanLin M φ = 0 ↔ M.mulVec φ.ofLp = 0 :=
    ⟨fun h => congrArg WithLp.ofLp h, fun h => WithLp.ofLp_injective 2 h⟩
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker, hker]

/-- Distinct invariant blocks `invBlock P j` and `invBlock P k` (`j ≠ k`) are orthogonal. -/
theorem invBlock_isOrtho (P : MarkovChain V) {j k : V} (hjk : j ≠ k) :
    invBlock P j ⟂ invBlock P k := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rcases (mem_invBlock_iff P j x).mp hx with ⟨α₁, β₁, rfl⟩
  rcases (mem_invBlock_iff P k y).mp hy with ⟨α₂, β₂, rfl⟩
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_toEuclideanLin_szegedyIsometryA, inner_toEuclideanLin_szegedyIsometryB,
    inner_toEuclideanLin_szegedyIsometryA_B, inner_toEuclideanLin_szegedyIsometryB_A,
    szegedyEigenbasis_toEuclideanLin, (szegedyEigenbasis P).orthonormal.inner_eq_zero hjk,
    mul_zero, add_zero]

/-- Elementwise orthogonality between distinct invariant blocks. -/
theorem inner_eq_zero_of_mem_invBlock (P : MarkovChain V) {j k : V} (hjk : j ≠ k)
    {x y : EuclideanSpace ℂ (V × V)} (hx : x ∈ invBlock P j) (hy : y ∈ invBlock P k) :
    inner ℂ x y = 0 :=
  (invBlock_isOrtho P hjk).inner_eq hx hy

/-- Every invariant block `invBlock P j` is orthogonal to `busyOrth P`. -/
theorem invBlock_isOrtho_busyOrth (P : MarkovChain V) (j : V) : invBlock P j ⟂ busyOrth P := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rcases (mem_invBlock_iff P j x).mp hx with ⟨α, β, rfl⟩
  simp only [busyOrth, Submodule.mem_inf, LinearMap.mem_ker] at hy
  simp only [inner_add_left, inner_smul_left, toEuclideanLin_inner_adjoint_aux,
    hy.1, hy.2, inner_zero_right, mul_zero, add_zero]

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
    ((Submodule.isOrtho_iff_le.mp (Submodule.isOrtho_iSup_right.mpr (busyOrth_isOrtho_invBlock P))))
  have hker (M : Matrix (V × V) V ℂ)
      (hM : ∀ j, Matrix.toEuclideanLin M (szegedyEigenbasis P j) ∈ invBlock P j) :
      Matrix.toEuclideanLin Mᴴ ψ = 0 := (szegedyEigenbasis P).repr.injective <| by
    ext j
    rw [map_zero, WithLp.ofLp_zero, Pi.zero_apply, OrthonormalBasis.repr_apply_apply,
      ← toEuclideanLin_inner_adjoint_aux]
    exact (Submodule.mem_orthogonal _ _).mp
      (Submodule.orthogonal_le (le_iSup (invBlock P) j) hψ) _ (hM j)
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
theorem iSup_decompBlock_eq_top (P : MarkovChain V) : ⨆ o : Option V, decompBlock P o = ⊤ := by
  rw [iSup_option, decompBlock]
  exact busyOrth_sup_iSup_invBlock_eq_top P

/-- Explicit `starProjection` decomposition of every `ψ : EuclideanSpace ℂ (V × V)`. -/
theorem starProjection_decomp (P : MarkovChain V) (ψ : EuclideanSpace ℂ (V × V)) :
    (busyOrth P).starProjection ψ + ∑ j : V, (invBlock P j).starProjection ψ = ψ := by
  have hmem : ψ ∈ ⨆ o : Option V, decompBlock P o := by
    rw [iSup_decompBlock_eq_top]
    trivial
  simpa only [Fintype.sum_option, decompBlock] using
    (decompBlock_orthogonalFamily P).sum_projection_of_mem_iSup ψ hmem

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
  have hopt : ∑ o : Option V, (f o).val = 0 := by simpa only [Fintype.sum_option, f] using hsum
  have hall (o : Option V) : (f o).val = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    have h := congrArg (inner ℂ (f o).val) hopt
    rwa [inner_zero_right, inner_sum, Finset.sum_eq_single o
      (fun o' _ hne => show inner ℂ (f o).val (f o').val = 0 from
        (decompBlock_orthogonalFamily P) hne.symm (f o) (f o'))
      (fun hm => absurd (Finset.mem_univ o) hm)] at h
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

/-! ### Action and invariance of `szegedyStep` and `szegedyWalk` -/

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
    change (szegedyStep P).mulVec ((szegedyIsometryB P).mulVec (szegedyEigenbasis P j).ofLp) = _
    rw [szegedyStep_mulVec_liftB, szegedyEigenbasis_mulVec, Matrix.mulVec_smul, smul_smul]
    rfl

/-- Two-step walk action on `A (b j)`: `W (A (b j)) = (2 μ_j) • B (b j) - A (b j)`. -/
theorem szegedyWalk_apply_liftA_eigenbasis (P : MarkovChain V) (j : V) :
    Matrix.toEuclideanLin (szegedyWalk P)
      (Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j)) =
      ((2 : ℂ) * (szegedyEigenvalue P j : ℂ)) •
        Matrix.toEuclideanLin (szegedyIsometryB P) (szegedyEigenbasis P j) -
        Matrix.toEuclideanLin (szegedyIsometryA P) (szegedyEigenbasis P j) := by
  rw [szegedyWalk_eq_step_mul_step, toEuclideanLin_mul_aux,
    szegedyStep_apply_liftA_eigenbasis, szegedyStep_apply_liftB_eigenbasis]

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
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyStep P) φ ∈ busyOrth P := by
  rw [szegedyStep_apply_of_mem_busyOrth P hφ]
  exact Submodule.neg_mem _ (szegedySwap_mem_busyOrth P hφ)

/-- `busyOrth P` is invariant under `szegedyWalk P`. -/
theorem szegedyWalk_mem_busyOrth (P : MarkovChain V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ busyOrth P) : Matrix.toEuclideanLin (szegedyWalk P) φ ∈ busyOrth P := by
  rwa [szegedyWalk_apply_of_mem_busyOrth P hφ]

/-- Every invariant block `invBlock P j` is invariant under `szegedyStep P`. -/
theorem szegedyStep_mem_invBlock (P : MarkovChain V) (j : V) {φ : EuclideanSpace ℂ (V × V)}
    (hφ : φ ∈ invBlock P j) : Matrix.toEuclideanLin (szegedyStep P) φ ∈ invBlock P j := by
  rcases (mem_invBlock_iff P j φ).mp hφ with ⟨α, β, rfl⟩
  rw [map_add, map_smul, map_smul, szegedyStep_apply_liftA_eigenbasis,
    szegedyStep_apply_liftB_eigenbasis]
  have hA : _ ∈ invBlock P j := Submodule.subset_span (Set.mem_insert _ _)
  have hB : _ ∈ invBlock P j :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hB)
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hB) hA))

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
    (heig : Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ) : lam = 1 ∨ lam = -1 := by
  have hsq : (lam ^ 2 - 1) • φ = 0 := by
    rw [sub_smul, one_smul, sq, mul_smul, ← heig, ← map_smul, ← heig, ← toEuclideanLin_mul_aux,
      ← szegedyWalk_eq_step_mul_step, szegedyWalk_apply_of_mem_busyOrth P hφ, sub_self]
  exact sq_eq_one_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp hsq).resolve_right hne))

/-- Any eigenvalue of `szegedyWalk P` attained in `busyOrth P` is `1`. -/
theorem szegedyWalk_eigenvalue_of_mem_busyOrth (P : MarkovChain V) {lam : ℂ}
    {φ : EuclideanSpace ℂ (V × V)} (hφ : φ ∈ busyOrth P) (hne : φ ≠ 0)
    (heig : Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ) : lam = 1 := by
  have h0 : (lam - 1) • φ = 0 := by
    rw [sub_smul, one_smul, ← heig, szegedyWalk_apply_of_mem_busyOrth P hφ, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)

/-! ### Orthogonal-component eigenvector splitting and nonzero-block reduction -/

/-- General orthogonal-component eigenvector splitting for any operator preserving `busyOrth P`
and every `invBlock P j`. -/
theorem orthogonal_decomp_eigenvector_split (P : MarkovChain V)
    (T : EuclideanSpace ℂ (V × V) →ₗ[ℂ] EuclideanSpace ℂ (V × V))
    (hT₀ : ∀ x ∈ busyOrth P, T x ∈ busyOrth P) (hTb : ∀ j, ∀ x ∈ invBlock P j, T x ∈ invBlock P j)
    {lam : ℂ} {ψ₀ : EuclideanSpace ℂ (V × V)} {ψb : V → EuclideanSpace ℂ (V × V)}
    (h₀ : ψ₀ ∈ busyOrth P) (hb : ∀ j, ψb j ∈ invBlock P j)
    (heig : T (ψ₀ + ∑ j, ψb j) = lam • (ψ₀ + ∑ j, ψb j)) :
    T ψ₀ = lam • ψ₀ ∧ ∀ j, T (ψb j) = lam • ψb j := by
  have hz := orthogonal_decomp_eq_zero P
    (Submodule.sub_mem _ (hT₀ ψ₀ h₀) (Submodule.smul_mem _ lam h₀))
    (fun j => Submodule.sub_mem _ (hTb j (ψb j) (hb j)) (Submodule.smul_mem _ lam (hb j)))
    (by rw [Finset.sum_sub_distrib, sub_add_sub_comm, ← map_sum, ← map_add, ← Finset.smul_sum,
          ← smul_add, sub_eq_zero.mpr heig])
  exact ⟨sub_eq_zero.mp hz.1, fun j => sub_eq_zero.mp (hz.2 j)⟩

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
  have hψE : ψE ≠ 0 := fun h0 => hψ (congrArg WithLp.ofLp h0)
  obtain ⟨ψ₀, ψb, h0_mem, hb_mem, hdecomp⟩ := exists_orthogonal_decomp P ψE
  have heigE : Matrix.toEuclideanLin M ψE = lam • ψE := WithLp.ofLp_injective 2 heig
  have hsplit := orthogonal_decomp_eigenvector_split P _ hM₀ hMb h0_mem hb_mem (hdecomp ▸ heigE)
  by_cases h0 : ψ₀ = 0
  · refine Or.inr (by_contra fun hall => hψE ?_)
    rw [hdecomp, h0, zero_add,
      Finset.sum_eq_zero fun j _ => by_contra fun hne => hall ⟨j, ψb j, hb_mem j, hne, hsplit.2 j⟩]
  · exact Or.inl ⟨ψ₀, h0_mem, h0, hsplit.1⟩

/-- Every nonzero `lam`-eigenvector of `szegedyStep P` either forces `lam = ±1` or projects to a
nonzero `lam`-eigenvector in some `invBlock P j`. -/
theorem szegedyStep_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam = 1 ∨ lam = -1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyStep P) φ = lam • φ := by
  rcases exists_nonzero_decomp_eigenvector P (szegedyStep P)
      (fun _ => szegedyStep_mem_busyOrth P) (fun j _ => szegedyStep_mem_invBlock P j) hψ heig with
    ⟨φ, hφ, hne, hφeig⟩ | hblk
  · rcases szegedyStep_eigenvalue_of_mem_busyOrth P hφ hne hφeig with h1 | hm1
    · exact Or.inl h1
    · exact Or.inr (Or.inl hm1)
  · exact Or.inr (Or.inr hblk)

/-- Every nonzero `lam`-eigenvector of `szegedyWalk P` either forces `lam = 1` or projects to a
nonzero `lam`-eigenvector in some `invBlock P j`. -/
theorem szegedyWalk_exists_nonzero_block_eigenvector (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0) (heig : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (j : V) (φ : EuclideanSpace ℂ (V × V)),
        φ ∈ invBlock P j ∧ φ ≠ 0 ∧ Matrix.toEuclideanLin (szegedyWalk P) φ = lam • φ := by
  rcases exists_nonzero_decomp_eigenvector P (szegedyWalk P)
      (fun _ => szegedyWalk_mem_busyOrth P) (fun j _ => szegedyWalk_mem_invBlock P j) hψ heig with
    ⟨φ, hφ, hne, hφeig⟩ | hblk
  · exact Or.inl (szegedyWalk_eigenvalue_of_mem_busyOrth P hφ hne hφeig)
  · exact Or.inr hblk

end OrthogonalDecomp

section ConverseExhaustion
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem norm_eq_one_of_unitary_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {ψ : ι → ℂ} {lam : ℂ}
    (hψ : ψ ≠ 0) (heig : U *ᵥ ψ = lam • ψ) : ‖lam‖ = 1 := by
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hnorm : ‖WithLp.toLp 2 (U *ᵥ ψ)‖ = ‖WithLp.toLp 2 ψ‖ :=
    Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hU' (WithLp.toLp 2 ψ)
  rw [heig, WithLp.toLp_smul, norm_smul] at hnorm
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr fun h0 => hψ (congrArg WithLp.ofLp h0))
    (hnorm.trans (one_mul _).symm)

private theorem unit_eq_exp_I_arccos {lam : ℂ} (hnorm : ‖lam‖ = 1) :
    |lam.re| ≤ 1 ∧ lam.re ^ 2 + lam.im ^ 2 = 1 ∧
      (lam = Complex.exp (Complex.I * Real.arccos lam.re) ∨
        lam = Complex.exp (-(Complex.I * Real.arccos lam.re))) := by
  have hsq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, hnorm, one_pow, sq, one_mul] using
      Complex.normSq_eq_norm_sq lam
  have hre : |lam.re| ≤ 1 := hnorm ▸ Complex.abs_re_le_norm lam
  have hcos := Real.cos_arccos (abs_le.mp hre).1 (abs_le.mp hre).2
  have h1 : 0 ≤ 1 - lam.re ^ 2 := sub_nonneg.mpr (sq_abs lam.re ▸ pow_le_one₀ (abs_nonneg _) hre)
  have him2 : lam.im ^ 2 = Real.sin (Real.arccos lam.re) ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt h1]
    linarith only [hsq]
  refine ⟨hre, hsq, (sq_eq_sq_iff_eq_or_eq_neg.mp him2).imp (fun him => ?_) (fun him => ?_)⟩
  · rw [mul_comm Complex.I]
    exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, hcos])
      (by rw [Complex.exp_ofReal_mul_I_im, him])
  · rw [← star_exp_I_ofReal, Complex.star_def, mul_comm Complex.I]
    exact Complex.ext (by rw [Complex.conj_re, Complex.exp_ofReal_mul_I_re, hcos])
      (by rw [Complex.conj_im, Complex.exp_ofReal_mul_I_im, him])

/-- Every eigenvalue of `szegedyStep P` lies on the unit circle. -/
theorem szegedyStep_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyStep P).mulVec ψ = lam • ψ) : ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyStep_mem_unitaryGroup P) hψ h

/-- Every eigenvalue of `szegedyWalk P` lies on the unit circle. -/
theorem szegedyWalk_eigenvalue_norm_eq_one (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) : ‖lam‖ = 1 :=
  norm_eq_one_of_unitary_eig (szegedyWalk_mem_unitaryGroup P) hψ h

private theorem szegedyStep_eigenvector_discriminant_eq (P : MarkovChain V) {lam : ℂ}
    {ψ : V × V → ℂ} (hnorm : ‖lam‖ = 1) (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam • ((szegedyIsometryB P)ᴴ *ᵥ ψ) = (szegedyIsometryA P)ᴴ *ᵥ ψ ∧
      discriminantC P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ) =
        (lam.re : ℂ) • ((szegedyIsometryA P)ᴴ *ᵥ ψ) := by
  have hBstep : (szegedyIsometryB P)ᴴ * szegedyStep P = (szegedyIsometryA P)ᴴ := by
    rw [szegedyStep, ← Matrix.mul_assoc, isometryB_conjTranspose_mul_swap]
    simpa only [Matrix.conjTranspose_mul, (szegedyRefA_isHermitian P).eq] using
      congrArg Matrix.conjTranspose (szegedyRefA_mul_isometryA P)
  have hAstep : (szegedyIsometryA P)ᴴ * szegedyStep P =
      (2 : ℂ) • (discriminantC P * (szegedyIsometryA P)ᴴ) - (szegedyIsometryB P)ᴴ := by
    rw [szegedyStep, ← Matrix.mul_assoc, isometryA_conjTranspose_mul_swap]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      (szegedyRefA_isHermitian P).eq, (discriminantC_isHermitian P).eq, star_ofNat] using
      congrArg Matrix.conjTranspose (szegedyRefA_mul_isometryB P)
  set a := (szegedyIsometryA P)ᴴ *ᵥ ψ
  set b := (szegedyIsometryB P)ᴴ *ᵥ ψ
  have hab : lam • b = a := by rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, hBstep]
  have hDa : lam • a = (2 : ℂ) • (discriminantC P *ᵥ a) - b := by
    rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, hAstep, Matrix.sub_mulVec,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hinv : star lam * lam = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  have hb_eq : b = star lam • a := by rw [← hab, smul_smul, hinv, one_smul]
  refine ⟨hab, funext fun x => mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_⟩
  have hx := congrFun hDa x
  have hbx := congrFun hb_eq x
  have hre : lam + star lam = 2 * (lam.re : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
    push_cast
    ring
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hx hbx ⊢
  linear_combination -hx + hbx + a x * hre

/-- Converse spectral exhaustion for `szegedyStep P`: every eigenvalue `lam` is `1`, `-1`, or
`exp (± I * arccos μ)` for some real eigenvalue `μ` of `discriminant P` with `|μ| < 1`. -/
theorem szegedyStep_spectrum_exhaustive (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    lam = 1 ∨ lam = -1 ∨
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(Complex.I * Real.arccos μ))) := by
  by_cases h1 : lam = 1
  · exact Or.inl h1
  by_cases hm1 : lam = -1
  · exact Or.inr (Or.inl hm1)
  refine Or.inr (Or.inr ?_)
  have hnorm : ‖lam‖ = 1 := szegedyStep_eigenvalue_norm_eq_one P hψ h
  obtain ⟨hab, hDeig⟩ := szegedyStep_eigenvector_discriminant_eq P hnorm h
  have ha_ne : (szegedyIsometryA P)ᴴ *ᵥ ψ ≠ 0 := fun ha => by
    have hlam0 : lam ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hb := (smul_eq_zero.mp (hab.trans ha)).resolve_left hlam0
    have hsq : (lam * lam) • ψ = ψ :=
      (szegedyWalk_mulVec_of_step_eigen P h).symm.trans (szegedyWalk_mulVec_of_inert P ha hb)
    have hlam2 : lam ^ 2 = 1 := sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, one_smul, sq, hsq, sub_self])).resolve_right hψ)
    rcases sq_eq_one_iff.mp hlam2 with rfl | rfl <;> contradiction
  obtain ⟨v, hv, hveig⟩ := exists_real_eigenvector_of_discriminantC ha_ne hDeig
  obtain ⟨hre_le, hsq, hexp⟩ := unit_eq_exp_I_arccos hnorm
  have hre_lt : |lam.re| < 1 := lt_of_le_of_ne hre_le fun habs => by
    have him0 : lam.im = 0 := by nlinarith [sq_abs lam.re, habs]
    rcases eq_or_eq_neg_of_abs_eq habs with hre1 | hrem1
    · exact h1 (Complex.ext hre1 him0)
    · exact hm1 (Complex.ext (by simpa only [Complex.neg_re, Complex.one_re] using hrem1)
        (by simpa only [Complex.neg_im, Complex.one_im, neg_zero] using him0))
  exact ⟨lam.re, v, hv, hveig, hre_lt, hexp⟩

/-- Converse spectral exhaustion for `szegedyWalk P`: every eigenvalue `lam` is `1` or
`exp (± 2 * I * arccos μ)` for some real eigenvalue `μ` of `discriminant P` with `|μ| < 1`. -/
theorem szegedyWalk_spectrum_exhaustive (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (hψ : ψ ≠ 0) (h : (szegedyWalk P).mulVec ψ = lam • ψ) :
    lam = 1 ∨
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (2 * Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(2 * Complex.I * Real.arccos μ))) := by
  by_cases h1 : lam = 1
  · exact Or.inl h1
  refine Or.inr ?_
  have hnorm : ‖lam‖ = 1 := szegedyWalk_eigenvalue_norm_eq_one P hψ h
  let ζ : ℂ := Complex.exp (((lam.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hζsq : ζ * ζ = lam := by
    have harg : (((lam.arg / 2 : ℝ) : ℂ) * Complex.I) + (((lam.arg / 2 : ℝ) : ℂ) * Complex.I) =
        (lam.arg : ℂ) * Complex.I := by
      push_cast
      ring
    rw [← Complex.exp_add, harg]
    simpa only [hnorm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I lam
  have lift {z : ℂ} {φ : V × V → ℂ} (hzsq : z * z = lam) (hφ : φ ≠ 0)
      (hstep : (szegedyStep P).mulVec φ = z • φ) :
      ∃ (μ : ℝ) (v : V → ℝ), v ≠ 0 ∧ (discriminant P).mulVec v = μ • v ∧ |μ| < 1 ∧
        (lam = Complex.exp (2 * Complex.I * Real.arccos μ) ∨
          lam = Complex.exp (-(2 * Complex.I * Real.arccos μ))) := by
    rcases szegedyStep_spectrum_exhaustive P hφ hstep with
      rfl | rfl | ⟨μ, v, hv, hveig, hμlt, hzpos | hzneg⟩
    · exact absurd (by simpa only [mul_one] using hzsq.symm) h1
    · exact absurd (by simpa only [neg_mul_neg, mul_one] using hzsq.symm) h1
    · refine ⟨μ, v, hv, hveig, hμlt, Or.inl ?_⟩
      rw [← hzsq, hzpos, ← Complex.exp_add]
      congr 1
      ring
    · refine ⟨μ, v, hv, hveig, hμlt, Or.inr ?_⟩
      rw [← hzsq, hzneg, ← Complex.exp_add]
      congr 1
      ring
  let φ : V × V → ℂ := szegedyStep P *ᵥ ψ + ζ • ψ
  by_cases hφ : φ = 0
  · exact lift (by rw [neg_mul_neg, hζsq]) hψ
      ((eq_neg_of_add_eq_zero_left hφ).trans (neg_smul ζ ψ).symm)
  · refine lift hζsq hφ ?_
    dsimp only [φ]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← szegedyWalk_eq_step_mul_step, h,
      Matrix.mulVec_smul, ← hζsq, smul_add, smul_smul, add_comm]

/-- Reconstruction `(1 - lam ^ 2) • ψ = 2 • (A *ᵥ a - lam • (B *ᵥ a))` for `a = Aᴴ *ᵥ ψ`. -/
theorem szegedyStep_eigenvec_formula (P : MarkovChain V) {lam : ℂ} {ψ : V × V → ℂ}
    (h : (szegedyStep P).mulVec ψ = lam • ψ) :
    (1 - lam ^ 2) • ψ =
      (2 : ℂ) • (szegedyIsometryA P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ) -
        lam • (szegedyIsometryB P *ᵥ ((szegedyIsometryA P)ᴴ *ᵥ ψ))) := by
  set a := (szegedyIsometryA P)ᴴ *ᵥ ψ
  have heq1 : ψ + lam • (szegedySwap V *ᵥ ψ) = (2 : ℂ) • (szegedyIsometryA P *ᵥ a) := by
    have hS : lam • (szegedySwap V *ᵥ ψ) = (2 : ℂ) • (szegedyIsometryA P *ᵥ a) - ψ := by
      rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, szegedyStep, ← Matrix.mul_assoc,
        szegedySwap_mul_self, Matrix.one_mul, szegedyRefA, szegedyProjA, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    exact eq_of_sub_eq_zero (by
      rw [add_sub_right_comm, hS]
      abel)
  have heq2 : szegedySwap V *ᵥ ψ + lam • ψ = (2 : ℂ) • (szegedyIsometryB P *ᵥ a) := by
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, szegedy_simps,
      Matrix.one_mulVec] using congrArg (szegedySwap V).mulVec heq1
  ext p
  have hp1 := congrFun heq1 p
  have hp2 := congrFun heq2 p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp1 hp2 ⊢
  linear_combination hp1 - lam * hp2

end ConverseExhaustion

/-! ## 4. `λ = ±1` Eigenspaces, 2D Jordan Plane Rotation, and Projector Bridge -/

section EigenspaceAndJordanPlane
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vector `ψ` is fixed by `szegedyWalk P` if and only if `Π_A ψ = Π_B ψ`. -/
theorem szegedyWalk_mulVec_eq_self_iff_projA_eq_projB (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyWalk P *ᵥ ψ = ψ ↔ szegedyProjA P *ᵥ ψ = szegedyProjB P *ᵥ ψ := by
  have hR : szegedyWalk P *ᵥ ψ = ψ ↔ szegedyRefA P *ᵥ ψ = szegedyRefB P *ᵥ ψ :=
    ⟨fun h => by simpa only [szegedyWalk, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        szegedyRefB_mul_self, Matrix.one_mul] using congrArg (szegedyRefB P).mulVec h,
     fun h => by rw [szegedyWalk, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec,
        szegedyRefB_mul_self, Matrix.one_mulVec]⟩
  rw [hR, szegedyRefA, szegedyRefB, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, sub_left_inj]
  exact ⟨fun h => funext fun p => mul_left_cancel₀ two_ne_zero (congrFun h p),
    fun h => congrArg ((2 : ℂ) • ·) h⟩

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
  let u := (szegedyIsometryA P)ᴴ *ᵥ ψ
  let w := (szegedyIsometryB P)ᴴ *ᵥ ψ
  have hAuBw : szegedyIsometryA P *ᵥ u = szegedyIsometryB P *ᵥ w := by
    simpa only [u, w, szegedyProjA, szegedyProjB, Matrix.mulVec_mulVec] using
      (szegedyWalk_mulVec_eq_self_iff_projA_eq_projB P ψ).1 hψ
  have huDw : u = discriminantC P *ᵥ w := by
    simpa only [Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec] using
      congrArg (szegedyIsometryA P)ᴴ.mulVec hAuBw
  have hwDu : w = discriminantC P *ᵥ u := by
    simpa only [Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec] using
      (congrArg (szegedyIsometryB P)ᴴ.mulVec hAuBw).symm
  have hD2u : discriminantC P *ᵥ (discriminantC P *ᵥ u) = u := by rw [← hwDu, ← huDw]
  let ψ_perp := ψ - szegedyIsometryA P *ᵥ u
  let v_pos := (2 : ℂ)⁻¹ • (u + discriminantC P *ᵥ u)
  let v_neg := (2 : ℂ)⁻¹ • (u - discriminantC P *ᵥ u)
  have hsum_v : v_pos + v_neg = u := funext fun x => by
    simp only [v_pos, v_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA,
      Matrix.one_mulVec, sub_self]
  have hkerB : (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, isometryB_conjTranspose_mul_isometryA,
      ← hwDu, sub_self]
  have hvpos : discriminantC P *ᵥ v_pos = v_pos := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, hD2u, add_comm]
  have hvneg : discriminantC P *ᵥ v_neg = -v_neg := funext fun x => by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hD2u]
    simp only [v_neg, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have horth_perp (v : V → ℂ) : star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v) = 0 := by
    have h := (star_mulVec_dotProduct (szegedyIsometryA P)ᴴ ψ_perp v).symm
    rwa [Matrix.conjTranspose_conjTranspose, hkerA, star_zero, zero_dotProduct] at h
  have horth3 : star (szegedyIsometryA P *ᵥ v_pos) ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
    rw [dotProduct_star_isometryA_mulVec]
    have hneg : star v_pos ⬝ᵥ v_neg = -(star v_pos ⬝ᵥ v_neg) := by
      conv_lhs => rw [← hvpos]
      rw [star_mulVec_dotProduct, (discriminantC_isHermitian P).eq, hvneg, dotProduct_neg]
    exact (mul_eq_zero.1 (by linear_combination hneg : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
  exact ⟨ψ_perp, v_pos, v_neg, by rw [add_assoc, ← Matrix.mulVec_add, hsum_v, sub_add_cancel],
    hkerA, hkerB, hvpos, hvneg, horth_perp v_pos, horth_perp v_neg, horth3⟩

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
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA,
      Matrix.one_mulVec, hkerA, hkerA', zero_add] using congrArg (szegedyIsometryA P)ᴴ.mulVec heq
  have hdiff : v_pos - v_neg = v_pos' - v_neg' := by
    simpa only [Matrix.mulVec_add, hpos, hpos', hneg, hneg', ← sub_eq_add_neg] using
      congrArg (discriminantC P).mulVec hsum
  have hvpos : v_pos = v_pos' := funext fun x => by
    have h1 := congrFun hsum x
    have h2 := congrFun hdiff x
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    exact mul_left_cancel₀ two_ne_zero (by linear_combination h1 + h2)
  subst hvpos
  have hvneg : v_neg = v_neg' := add_left_cancel hsum
  subst hvneg
  exact ⟨add_right_cancel (add_right_cancel heq), rfl, rfl⟩

private theorem szegedyStep_eigenspace_sign_iff (P : MarkovChain V) (ψ : V × V → ℂ) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    szegedyStep P *ᵥ ψ = ε • ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = (-ε) • ψ_perp ∧ discriminantC P *ᵥ v = ε • v ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v) = 0 := by
  constructor
  · intro hψ
    have hW : szegedyWalk P *ᵥ ψ = ψ := by
      rw [szegedyWalk_mulVec_of_step_eigen P hψ,
        show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_smul]
    rcases szegedyWalk_eigenspace_one_decomp P hW with
      ⟨ψ_perp, v_pos, v_neg, hdecomp, hkerA, hkerB, hpos, hneg, horth1, horth2, -⟩
    have hS : -(szegedySwap V *ᵥ ψ_perp) + szegedyIsometryA P *ᵥ v_pos -
        szegedyIsometryA P *ᵥ v_neg =
        ε • (ψ_perp + szegedyIsometryA P *ᵥ v_pos + szegedyIsometryA P *ᵥ v_neg) := by
      have h1 := hψ
      nth_rw 1 [hdecomp] at h1
      rwa [Matrix.mulVec_add, Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA,
        szegedyStep_mulVec_liftA_of_eigen_one P hpos,
        szegedyStep_mulVec_liftA_of_eigen_neg_one P hneg, ← sub_eq_add_neg, hdecomp] at h1
    have hAproj : v_pos - v_neg = ε • (v_pos + v_neg) := by
      simpa only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, szegedy_simps, Matrix.one_mulVec, hkerA, hkerB, neg_zero,
        zero_add] using congrArg (szegedyIsometryA P)ᴴ.mulVec hS
    rcases hε with rfl | rfl
    · have hvneg0 : v_neg = 0 := funext fun x =>
        (mul_eq_zero.1 (by have hx := congrFun hAproj x
                           simp only [Pi.sub_apply, Pi.add_apply, one_smul] at hx
                           linear_combination -hx : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
      rw [hvneg0, Matrix.mulVec_zero, sub_zero, add_zero, one_smul] at hS
      exact ⟨ψ_perp, v_pos, by rw [hdecomp, hvneg0, Matrix.mulVec_zero, add_zero], hkerA, hkerB,
        by
          rw [neg_one_smul]
          exact neg_eq_iff_eq_neg.1 (add_right_cancel hS),
        by rwa [one_smul], horth1⟩
    · have hvpos0 : v_pos = 0 := funext fun x =>
        (mul_eq_zero.1 (by have hx := congrFun hAproj x
                           simp only [Pi.sub_apply, Pi.add_apply, neg_one_smul, Pi.neg_apply] at hx
                           linear_combination hx : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
      rw [hvpos0, Matrix.mulVec_zero, add_zero, add_zero, neg_one_smul, neg_add] at hS
      exact ⟨ψ_perp, v_neg, by rw [hdecomp, hvpos0, Matrix.mulVec_zero, add_zero], hkerA, hkerB,
        by rw [neg_neg, one_smul]
           exact neg_inj.1 (add_right_cancel (by simpa only [sub_eq_add_neg] using hS)),
        by rwa [neg_one_smul], horth2⟩
  · rintro ⟨ψ_perp, v, rfl, hkerA, -, hswap, hv, -⟩
    rcases hε with rfl | rfl
    · rw [one_smul] at hv ⊢
      rw [neg_one_smul] at hswap
      rw [Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA, hswap, neg_neg,
        szegedyStep_mulVec_liftA_of_eigen_one P hv]
    · rw [neg_one_smul] at hv ⊢
      rw [neg_neg, one_smul] at hswap
      rw [Matrix.mulVec_add, szegedyStep_mulVec_of_kerA P hkerA, hswap,
        szegedyStep_mulVec_liftA_of_eigen_neg_one P hv, neg_add]

/-- Exact characterization of the `λ = +1` eigenspace of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_pos : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_pos ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = -ψ_perp ∧ discriminantC P *ᵥ v_pos = v_pos ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_pos) = 0 := by
  simpa only [one_smul, neg_one_smul] using szegedyStep_eigenspace_sign_iff P ψ (Or.inl rfl)

/-- Exact characterization of the `λ = -1` eigenspace of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_neg_one_iff (P : MarkovChain V) (ψ : V × V → ℂ) :
    szegedyStep P *ᵥ ψ = -ψ ↔
      ∃ (ψ_perp : V × V → ℂ) (v_neg : V → ℂ),
        ψ = ψ_perp + szegedyIsometryA P *ᵥ v_neg ∧
        (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0 ∧ (szegedyIsometryB P)ᴴ *ᵥ ψ_perp = 0 ∧
        szegedySwap V *ᵥ ψ_perp = ψ_perp ∧ discriminantC P *ᵥ v_neg = -v_neg ∧
        star ψ_perp ⬝ᵥ (szegedyIsometryA P *ᵥ v_neg) = 0 := by
  simpa only [neg_one_smul, neg_neg, one_smul] using
    szegedyStep_eigenspace_sign_iff P ψ (Or.inr rfl)

/-- Uniqueness of the `λ = +1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_pos v_pos' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_pos = ψ_perp' + szegedyIsometryA P *ᵥ v_pos')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_pos = v_pos' := by
  have hv : v_pos = v_pos' := by
    simpa only [Matrix.mulVec_add, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryA,
      Matrix.one_mulVec, hkerA, hkerA', zero_add] using congrArg (szegedyIsometryA P)ᴴ.mulVec heq
  subst hv
  exact ⟨add_right_cancel heq, rfl⟩

/-- Uniqueness of the `λ = -1` eigenspace decomposition of `szegedyStep P`. -/
theorem szegedyStep_eigenspace_neg_one_decomp_unique (P : MarkovChain V)
    {ψ_perp ψ_perp' : V × V → ℂ} {v_neg v_neg' : V → ℂ}
    (heq : ψ_perp + szegedyIsometryA P *ᵥ v_neg = ψ_perp' + szegedyIsometryA P *ᵥ v_neg')
    (hkerA : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp = 0) (hkerA' : (szegedyIsometryA P)ᴴ *ᵥ ψ_perp' = 0) :
    ψ_perp = ψ_perp' ∧ v_neg = v_neg' :=
  szegedyStep_eigenspace_one_decomp_unique P heq hkerA hkerA'

/-! ### 2D Jordan Plane and Rotation Iteration -/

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
  rw [jordanOrtho, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_star_isometryA_isometryB, dotProduct_star_isometryA_mulVec, hv, dotProduct_smul,
    sub_self, smul_zero]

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
      else WithLp.toLp 2 (jordanOrtho P v θ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm]
  · rw [inner_toLp_eq_star_dotProduct, dotProduct_star_isometryA_mulVec, hunit]
  · rw [inner_toLp_eq_star_dotProduct, star_isometryA_dotProduct_jordanOrtho P hv]
  · rw [← inner_conj_symm, inner_toLp_eq_star_dotProduct,
      star_isometryA_dotProduct_jordanOrtho P hv, map_zero]
  · rw [inner_toLp_eq_star_dotProduct, star_jordanOrtho_dotProduct_self P hsin hv, hunit]

private theorem szegedyStep_mulVec_jordanOrtho (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) :
    szegedyStep P *ᵥ jordanOrtho P v θ =
      -(Real.sin θ : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.cos θ : ℂ) • jordanOrtho P v θ := by
  have hinv := inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hsin)
  have hkerA : (szegedyIsometryA P)ᴴ *ᵥ jordanOrtho P v θ = 0 := by
    rw [jordanOrtho, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, isometryA_conjTranspose_mul_isometryB,
      isometryA_conjTranspose_mul_isometryA, Matrix.one_mulVec, hv, sub_self, smul_zero]
  rw [szegedyStep_mulVec_of_kerA P hkerA, jordanOrtho, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, szegedySwap_mul_isometryB,
    szegedySwap_mul_isometryA, szegedyIsometryB_mulVec_eq_jordan P v hsin]
  ext p
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (Real.sin θ : ℂ)⁻¹ * (szegedyIsometryA P *ᵥ v) p * sin_sq_add_cos_sq_C θ -
    (Real.sin θ : ℂ) * (szegedyIsometryA P *ᵥ v) p * hinv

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
      szegedyStep_mulVec_jordanOrtho P hsin hv,
      show α + ((k + 1 : ℕ) : ℝ) * θ = (α + (k : ℝ) * θ) + θ by
        push_cast
        ring,
      Real.cos_add (α + (k : ℝ) * θ) θ, Real.sin_add (α + (k : ℝ) * θ) θ]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring

/-- Exact `T`-step 2D plane rotation of `szegedyWalk P ^ T` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyWalk_pow_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) (α : ℝ) :
    (szegedyWalk P ^ T) *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  have hW : szegedyWalk P ^ T = szegedyStep P ^ (2 * T) := by
    rw [szegedyWalk_eq_step_mul_step, ← sq, ← pow_mul]
  rw [hW, szegedyStep_pow_mulVec_jordanPlane P hsin hv (2 * T) α,
    show α + ((2 * T : ℕ) : ℝ) * θ = α + 2 * (T : ℝ) * θ by
      push_cast
      ring]

/-- Single-step 2D plane rotation of `szegedyWalk P` on `span {A *ᵥ v, B *ᵥ v}`. -/
theorem szegedyWalk_mulVec_jordanPlane (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (α : ℝ) :
    szegedyWalk P *ᵥ
        ((Real.cos α : ℂ) • (szegedyIsometryA P *ᵥ v) + (Real.sin α : ℂ) • jordanOrtho P v θ) =
      (Real.cos (α + 2 * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (α + 2 * θ) : ℂ) • jordanOrtho P v θ := by
  simpa only [pow_one, Nat.cast_one, mul_one] using szegedyWalk_pow_mulVec_jordanPlane P hsin hv 1 α

/-- `T`-step rotation of `szegedyWalk P ^ T` starting from `szegedyIsometryA P *ᵥ v`. -/
theorem szegedyWalk_pow_mulVec_isometryA (P : MarkovChain V) {v : V → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hv : discriminantC P *ᵥ v = (Real.cos θ : ℂ) • v) (T : ℕ) :
    (szegedyWalk P ^ T) *ᵥ (szegedyIsometryA P *ᵥ v) =
      (Real.cos (2 * (T : ℝ) * θ) : ℂ) • (szegedyIsometryA P *ᵥ v) +
        (Real.sin (2 * (T : ℝ) * θ) : ℂ) • jordanOrtho P v θ := by
  simpa only [Real.cos_zero, Complex.ofReal_one, one_smul, Real.sin_zero, Complex.ofReal_zero,
    zero_smul, add_zero, zero_add] using szegedyWalk_pow_mulVec_jordanPlane P hsin hv T 0

omit [DecidableEq V] in
private theorem real_eigen_to_cos_discriminantC (P : MarkovChain V) {μ : ℝ} {v : V → ℝ}
    (hμ : |μ| < 1) (hv : (discriminant P).mulVec v = μ • v) :
    Real.sin (Real.arccos μ) ≠ 0 ∧
      discriminantC P *ᵥ (fun x => (v x : ℂ)) =
        (Real.cos (Real.arccos μ) : ℂ) • (fun x => (v x : ℂ)) :=
  ⟨by rw [Real.sin_arccos]
      have hpos : 0 < 1 - μ ^ 2 := by
        rw [sub_pos, ← sq_abs]
        exact pow_lt_one₀ (abs_nonneg μ) hμ two_ne_zero
      exact (Real.sqrt_pos.2 hpos).ne',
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

end EigenspaceAndJordanPlane

section JordanBridge
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem norm_sq_sum_smul_of_inner_eq_zero {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ι → ℂ) (u : ι → E) (horth : ∀ j k : ι, j ≠ k → inner ℂ (u j) (u k) = 0) :
    ‖∑ j : ι, c j • u j‖ ^ 2 = ∑ j : ι, ‖c j‖ ^ 2 * ‖u j‖ ^ 2 := by
  classical
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum, Finset.sum_eq_single j
      (fun k _ hkj => by
        rw [inner_smul_left, inner_smul_right, horth j k hkj.symm, mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ j) h),
    ← @InnerProductSpace.norm_sq_eq_re_inner ℂ, norm_smul, mul_pow]

/-- Jordan acceptance operator `(szegedyProjectorPair P).acceptOp = Π_A Π_B Π_A`. -/
theorem szegedyProjectorPair_acceptOp_eq (P : MarkovChain V) :
    (szegedyProjectorPair P).acceptOp =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (szegedyIsometryA P * (discriminantC P * discriminantC P) * (szegedyIsometryA P)ᴴ) := by
  simp only [ProjectorPair.acceptOp, szegedyProjectorPair_P0, szegedyProjectorPair_P1, ← map_mul,
    szegedyProjA_mul_projB_mul_projA]

/-- `(szegedyProjectorPair P).P0` fixes every lifted vector `A v`. -/
theorem szegedyProjectorPair_P0_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P0 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  simp only [szegedyProjectorPair_P0, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
    szegedyProjA_mul_isometryA]

/-- `(szegedyProjectorPair P).P1` fixes every lifted vector `B v`. -/
theorem szegedyProjectorPair_P1_isometryB (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryB P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) := by
  simp only [szegedyProjectorPair_P1, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
    szegedyProjB_mul_isometryB]

/-- Action of `(szegedyProjectorPair P).P1` on `A v`: `Π_B (A v) = B (D_ℂ v)`. -/
theorem szegedyProjectorPair_P1_isometryA (P : MarkovChain V) (v : V → ℂ) :
    (szegedyProjectorPair P).P1 (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      WithLp.toLp 2 ((szegedyIsometryB P).mulVec ((discriminantC P).mulVec v)) := by
  simp only [szegedyProjectorPair_P1, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec,
    szegedyProjB_mul_isometryA]

/-- Complex eigenvector `D_ℂ v = μ • v` lifts via `A` to a `μ²`-eigenvector of `acceptOp`. -/
theorem szegedyProjectorPair_acceptOp_mulVecC (P : MarkovChain V) {μ : ℝ} {v : V → ℂ}
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    (szegedyProjectorPair P).acceptOp (WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)) =
      ((μ ^ 2 : ℝ) : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
  rw [szegedyProjectorPair_acceptOp_eq, Matrix.toEuclideanCLM_toLp, ← WithLp.toLp_smul]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    isometryA_conjTranspose_mul_isometryA, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, Matrix.mulVec_smul]
  congr 1
  push_cast
  ring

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
    Orthonormal ℂ (szegedyEigenBasisVec P) := by
  rw [orthonormal_iff_ite]
  intro i j
  simpa only [szegedyEigenBasisVec, inner_szegedyIsometryA_mulVec, WithLp.toLp_ofLp] using
    orthonormal_iff_ite.mp (szegedyEigenbasis P).orthonormal i j

private theorem szegedyEigenBasisVec_sum_repr (P : MarkovChain V) {ξ : EuclideanSpace ℂ (V × V)}
    (hξP0 : (szegedyProjectorPair P).P0 ξ = ξ) :
    ξ = ∑ j : V, inner ℂ (szegedyEigenBasisVec P j) ξ • szegedyEigenBasisVec P j := by
  let u : EuclideanSpace ℂ V := WithLp.toLp 2 ((szegedyIsometryA P)ᴴ.mulVec ξ.ofLp)
  have hAu : WithLp.toLp 2 ((szegedyIsometryA P).mulVec u.ofLp) = ξ := WithLp.ofLp_injective 2 <| by
    have h2 := congrArg WithLp.ofLp hξP0
    rw [szegedyProjectorPair_P0, Matrix.ofLp_toEuclideanCLM] at h2
    simpa only [u, WithLp.ofLp_toLp, szegedyProjA, Matrix.mulVec_mulVec] using h2
  have hu_exp : u = ∑ j : V, inner ℂ (szegedyEigenbasis P j) u • szegedyEigenbasis P j := by
    simpa only [OrthonormalBasis.repr_apply_apply] using ((szegedyEigenbasis P).sum_repr' u).symm
  apply WithLp.ofLp_injective 2
  conv_lhs => rw [← hAu, hu_exp]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : inner ℂ (szegedyEigenbasis P j) u = inner ℂ (szegedyEigenBasisVec P j) ξ := by
    rw [← hAu]
    simpa only [szegedyEigenBasisVec, WithLp.toLp_ofLp] using
      (inner_szegedyIsometryA_mulVec P (szegedyEigenbasis P j).ofLp u.ofLp).symm
  rw [hc]
  rfl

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
  have hξ_exp := szegedyEigenBasisVec_sum_repr P hξP0
  have hmap (L : EuclideanSpace ℂ (V × V) →L[ℂ] EuclideanSpace ℂ (V × V))
      (hLo : ∀ j k, j ≠ k → inner ℂ (L (ψ j)) (L (ψ k)) = 0) :
      ‖L ξ‖ ^ 2 = ∑ j : V, ‖inner ℂ (ψ j) ξ‖ ^ 2 * ‖L (ψ j)‖ ^ 2 := by
    conv_lhs => rw [hξ_exp, map_sum]
    simp only [map_smul]
    exact norm_sq_sum_smul_of_inner_eq_zero _ _ hLo
  refine ⟨?_, ?_, fun {T} a => ?_⟩
  · conv_rhs => rw [hξ_exp]
    rw [norm_sq_sum_smul_of_inner_eq_zero _ ψ fun _ _ hjk => horth.2 hjk]
    simp only [horth.1, one_pow, mul_one]
    rfl
  · rw [hmap _ fun j k hjk => by
      simp only [ψ, szegedyEigenBasisVec, szegedyProjectorPair_P1_isometryA,
        szegedyEigenbasis_mulVec, Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_left,
        inner_smul_right, inner_szegedyIsometryB_mulVec, WithLp.toLp_ofLp,
        (szegedyEigenbasis P).orthonormal.inner_eq_zero hjk, mul_zero]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnj := (szegedyProjectorPair P).norm_sq_P1_of_eigen (hP0 j) (hacc j)
    rw [horth.1 j, one_pow, mul_one] at hnj
    rw [hnj]
  · rw [hmap _ fun j k hjk => (szegedyProjectorPair P).inner_altChain_eq_zero_of_orthog
      (hP0 j) (hP0 k) (hacc j) (hacc k) (horth.2 hjk) a]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg _ ((szegedyProjectorPair P).norm_sq_altChain_eigenvec (horth.1 j) (hP0 j) (hacc j) a)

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
        WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))] := by
  have horth := inner_szegedyEigenvecPos_eigenvecNeg P (le_of_lt hμ) heig
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact fun h => szegedyEigenvecPos_ne_zero P hv hμ heig (congrArg WithLp.ofLp h)
    · exact fun h => szegedyEigenvecNeg_ne_zero P hv hμ heig (congrArg WithLp.ofLp h)
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact horth
    · dsimp
      rw [← inner_conj_symm, horth, map_zero]
    · exact absurd rfl hij

/-- Exact span equality `span {A v, B v} = span {w₊, w₋}` whenever `|μ| < 1`. -/
theorem szegedySpanBlock_eq_span_blockVecs (P : MarkovChain V) (v : V → ℂ) {μ : ℝ} (hμ : |μ| < 1) :
    szegedySpanBlock P v =
      Submodule.span ℂ
        {WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
         WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))} := by
  set wPos : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ))
  set wNeg : EuclideanSpace ℂ (V × V) := WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))
  apply le_antisymm
  · rw [szegedySpanBlock, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hwP : wPos ∈ Submodule.span ℂ {wPos, wNeg} := Submodule.subset_span (Set.mem_insert _ _)
    have hwN : wNeg ∈ Submodule.span ℂ {wPos, wNeg} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine ⟨?_, ?_⟩
    · rw [szegedyIsometryA_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul, WithLp.toLp_sub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hwP hwN)
    · rw [szegedyIsometryB_mulVec_eq_linComb_eigenvecs P v hμ, WithLp.toLp_smul, WithLp.toLp_sub,
        WithLp.toLp_smul, WithLp.toLp_smul]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.smul_mem _ _ hwP) (Submodule.smul_mem _ _ hwN))
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hA : _ ∈ szegedySpanBlock P v := Submodule.subset_span (Set.mem_insert _ _)
    have hB : _ ∈ szegedySpanBlock P v :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨Submodule.sub_mem _ hB (Submodule.smul_mem _ _ hA),
      Submodule.sub_mem _ hB (Submodule.smul_mem _ _ hA)⟩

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
  rw [szegedySpanBlock_eq_span_blockVecs P v hμ]
  have hrange :
      Set.range ![WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
        WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))] =
        {WithLp.toLp 2 (szegedyEigenvecPos P v (Real.arccos μ)),
         WithLp.toLp 2 (szegedyEigenvecNeg P v (Real.arccos μ))} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hrange, finrank_span_eq_card (linearIndependent_szegedyBlockVecPair P hv hμ heig)]
  exact Fintype.card_fin 2

/-- For boundary eigenvalues `|μ| = 1`, `B v = μ • A v` and `span {A v, B v} = span {A v}`. -/
theorem szegedySpanBlock_eq_span_isometryA_of_abs_eq_one (P : MarkovChain V) {v : V → ℂ} {μ : ℝ}
    (hμ : |μ| = 1) (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
        (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) ∧
      szegedySpanBlock P v =
        Submodule.span ℂ {WithLp.toLp 2 ((szegedyIsometryA P).mulVec v)} := by
  have hBA : WithLp.toLp 2 ((szegedyIsometryB P).mulVec v) =
      (μ : ℂ) • WithLp.toLp 2 ((szegedyIsometryA P).mulVec v) := by
    rcases eq_or_eq_neg_of_abs_eq hμ with rfl | rfl
    · rw [Complex.ofReal_one, one_smul] at heig ⊢
      exact congrArg (WithLp.toLp 2) (szegedyIsometryA_mulVec_eq_B_of_eigen_one P heig).symm
    · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at heig ⊢
      rw [szegedyIsometryB_mulVec_eq_neg_A_of_eigen_neg_one P heig, WithLp.toLp_neg]
  refine ⟨hBA, le_antisymm (Submodule.span_le.mpr fun x hx => ?_)
    (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))⟩
  rcases hx with rfl | rfl
  · exact Submodule.subset_span (Set.mem_singleton _)
  · rw [hBA]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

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
    ∀ x ∈ szegedySpanBlock P u, ∀ y ∈ szegedySpanBlock P v, inner ℂ x y = 0 := by
  intro x hx y hy
  rcases Submodule.mem_span_pair.mp hx with ⟨a₁, a₂, rfl⟩
  rcases Submodule.mem_span_pair.mp hy with ⟨b₁, b₂, rfl⟩
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_szegedyIsometryA_mulVec, inner_szegedyIsometryB_mulVec,
    inner_szegedyIsometryA_szegedyIsometryB, inner_szegedyIsometryB_szegedyIsometryA,
    hv, WithLp.toLp_smul, horth, mul_zero, add_zero]

end JordanBridge

/-! ## 5. Walk-Level Quadratic Phase-Gap Amplification -/

/-! ### Walk-Level Quadratic Phase-Gap Amplification -/

section WalkLevel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Walk-level single-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004):
if `0 ≤ δ ≤ 2` and every strict-unit-disk eigenvalue `μ` of `discriminant P` satisfies
`μ ≤ 1 - δ`, then every eigenvalue `lam ≠ 1` of `szegedyStep P` satisfies `√(2δ) ≤ |lam.arg|`
and `√(2δ) ≤ ‖lam - 1‖`. -/
theorem szegedyStep_phase_gap_ge (P : MarkovChain V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → μ ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ Real.sqrt (2 * δ) ≤ ‖lam - 1‖ := by
  rcases szegedyStep_spectrum_exhaustive P hψ heig with rfl | rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · have hsqrt2 : Real.sqrt (2 * δ) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hδ2]⟩
    have hnorm2 : ‖(-1 : ℂ) - 1‖ = 2 := by
      rw [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    refine ⟨?_, hnorm2.symm ▸ hsqrt2⟩
    rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos]
    exact hsqrt2.trans Real.two_le_pi
  · exact szegedyStep_eigenphase_gap_of_le hδ0 (le_of_lt (abs_lt.mp hlt).1)
      (hgap μ v hv hveig hlt) hlam

/-- Two-sided walk-level single-step Szegedy quadratic phase-gap amplification. -/
theorem szegedyStep_phase_gap_ge_of_abs_le (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → |μ| ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) (hne_neg1 : lam ≠ -1) :
    Real.sqrt (2 * δ) ≤ |lam.arg| ∧ |lam.arg| ≤ Real.pi - Real.sqrt (2 * δ) ∧
      Real.sqrt (2 * δ) ≤ ‖lam - 1‖ ∧ Real.sqrt (2 * δ) ≤ ‖lam + 1‖ := by
  rcases szegedyStep_spectrum_exhaustive P hψ heig with rfl | rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · exact (hne_neg1 rfl).elim
  · exact szegedyStep_eigenphase_gap_of_abs_le hδ (hgap μ v hv hveig hlt) hlam

/-- Walk-level two-step Szegedy quadratic phase-gap amplification (Szegedy, FOCS 2004):
if every strict-unit-disk eigenvalue `μ` of `discriminant P` satisfies `|μ| ≤ 1 - δ`, then every
eigenvalue `lam ≠ 1` of `szegedyWalk P` satisfies `2√(2δ) ≤ |lam.arg|`,
`2√(δ(2 - δ)) ≤ ‖lam - 1‖`, and `2√δ ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_phase_gap_ge (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → |μ| ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ := by
  rcases szegedyWalk_spectrum_exhaustive P hψ heig with rfl | ⟨μ, v, hv, hveig, hlt, hlam⟩
  · exact (hne1 rfl).elim
  · exact szegedyWalk_eigenphase_gap_of_abs_le hδ (hgap μ v hv hveig hlt) hlam

/-- Lazy / nonnegative-discriminant two-step Szegedy quadratic phase-gap amplification. -/
theorem szegedyWalk_phase_gap_ge_of_nonneg (P : MarkovChain V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ (μ : ℝ) (v : V → ℝ), v ≠ 0 →
      (discriminant P).mulVec v = μ • v → |μ| < 1 → 0 ≤ μ ∧ μ ≤ 1 - δ)
    {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (2 * δ) ≤ |lam.arg| ∧
      2 * Real.sqrt (δ * (2 - δ)) ≤ ‖lam - 1‖ ∧ 2 * Real.sqrt δ ≤ ‖lam - 1‖ :=
  szegedyWalk_phase_gap_ge P hδ (fun μ v hv hveig hlt => by
    obtain ⟨h0, hle⟩ := hgap μ v hv hveig hlt
    rwa [abs_of_nonneg h0]) hψ heig hne1

end WalkLevel

/-! ## 6. Reversible Markov-Chain Bridge and Graph-Walk Amplification -/

private theorem pmf_toReal_pos {V : Type*} {p : PMF V} (hpos : ∀ x, p x ≠ 0) (x : V) :
    0 < (p x).toReal :=
  ENNReal.toReal_pos (hpos x) (p.apply_ne_top x)

/-! ### Row-Stochastic Adapter and Stationary Similarity -/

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
    transitionMatrix P.lazy = (2⁻¹ : ℝ) • (transitionMatrix P + 1) := by
  ext x y
  rw [transitionMatrix_lazy_apply]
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

/-- `sqrtPiScale π f = 0 ↔ f = 0` when `π` has full support. -/
theorem sqrtPiScale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    sqrtPiScale π f = 0 ↔ f = 0 :=
  ⟨fun h => funext fun x => (mul_eq_zero.mp (congrFun h x)).resolve_left (sqrtPi_pos hpos x).ne',
   fun h => by
     subst h
     exact funext fun _ => mul_zero _⟩

/-- `sqrtPiUnscale π v = 0 ↔ v = 0` when `π` has full support. -/
theorem sqrtPiUnscale_eq_zero_iff {π : PMF V} (hpos : ∀ x, π x ≠ 0) (v : V → ℝ) :
    sqrtPiUnscale π v = 0 ↔ v = 0 :=
  ⟨fun h => funext fun x =>
      (mul_eq_zero.mp (congrFun h x)).resolve_left (inv_ne_zero (sqrtPi_pos hpos x).ne'),
   fun h => by
     subst h
     exact funext fun _ => mul_zero _⟩

/-- Entrywise reversible similarity `D(P)_{x,y} = √(π x) · P(x,y) · (√(π y))⁻¹`. -/
theorem discriminant_apply_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (x y : V) :
    discriminant P x y =
      Real.sqrt (π x).toReal * transitionMatrix P x y * (Real.sqrt (π y).toReal)⁻¹ := by
  rw [discriminant_apply, transitionMatrix_apply]
  have hpx := pmf_toReal_pos hpos x
  have hpy := pmf_toReal_pos hpos y
  have hdb : (π x).toReal * (P x y).toReal = (π y).toReal * (P y x).toReal := by
    simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal (hrev x y)
  have hpyx : (P y x).toReal = (π x).toReal * (P x y).toReal * (π y).toReal⁻¹ := by
    rw [hdb, mul_comm (π y).toReal, mul_inv_cancel_right₀ hpy.ne']
  rw [show (P x y).toReal * (P y x).toReal =
      (Real.sqrt (π x).toReal * (P x y).toReal * (Real.sqrt (π y).toReal)⁻¹) ^ 2 by
      rw [hpyx, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpx.le, Real.sq_sqrt hpy.le]
      ring,
    Real.sqrt_sq (by positivity)]

/-- Unconditional lazy discriminant `discriminant P.lazy = (1 / 2) • (1 + discriminant P)`. -/
theorem discriminant_lazy [DecidableEq V] (P : MarkovChain V) :
    discriminant P.lazy = (1 / 2 : ℝ) • (1 + discriminant P) := by
  ext x y
  simp only [discriminant_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  have hxy_lazy := transitionMatrix_lazy_apply P x y
  have hyx_lazy := transitionMatrix_lazy_apply P y x
  simp only [transitionMatrix_apply] at hxy_lazy hyx_lazy
  by_cases hxy : x = y
  · subst hxy
    simp only [hxy_lazy, ↓reduceIte, Real.sqrt_mul_self ENNReal.toReal_nonneg]
    rw [Real.sqrt_mul_self (by linarith [ENNReal.toReal_nonneg (a := P x x)])]
    ring
  · simp only [hxy_lazy, hyx_lazy, hxy, Ne.symm hxy, ↓reduceIte, add_zero, zero_add]
    rw [show 2⁻¹ * (P x y).toReal * (2⁻¹ * (P y x).toReal) =
        (2⁻¹ : ℝ) ^ 2 * ((P x y).toReal * (P y x).toReal) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    ring

end PointwiseAdapter

section FiniteSimilarity
variable {V : Type*} [Fintype V]

/-- Left multiplication by `transitionMatrix P` agrees with `P.stepOp`. -/
theorem transitionMatrix_mulVec_eq_stepOp (P : MarkovChain V) (f : V → ℝ) :
    (transitionMatrix P).mulVec f = P.stepOp f :=
  funext fun x => by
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
theorem ofRowStochastic_apply [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) (x y : V) :
    (ofRowStochastic hM) x y = ENNReal.ofReal (M x y) := by
  dsimp only [ofRowStochastic]
  exact PMF.ofFintype_apply _ y

/-- Round-trip identity `transitionMatrix (ofRowStochastic hM) = M`. -/
theorem transitionMatrix_ofRowStochastic [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ V) : transitionMatrix (ofRowStochastic hM) = M := by
  ext x y
  rw [transitionMatrix_apply, ofRowStochastic_apply,
    ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic hM)]

/-- Reverse round-trip `ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P`. -/
theorem ofRowStochastic_transitionMatrix [DecidableEq V] (P : MarkovChain V) :
    ofRowStochastic (transitionMatrix_mem_rowStochastic P) = P := by
  cases P with
  | mk step =>
    unfold ofRowStochastic
    congr 1
    funext x
    ext y
    rw [PMF.ofFintype_apply, transitionMatrix_apply,
      ENNReal.ofReal_toReal ((step x).apply_ne_top y)]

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
        transitionMatrix P * Matrix.diagonal (fun x => (Real.sqrt (π x).toReal)⁻¹) := by
  ext x y
  rw [discriminant_apply_of_isReversible hrev hpos]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Intertwining identity: `discriminant P` acts on `sqrtPiScale π f` as `P.stepOp` on `f`. -/
theorem discriminant_mulVec_sqrtPiScale {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = sqrtPiScale π (P.stepOp f) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, sqrtPiScale, MarkovChain.stepOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [discriminant_apply_of_isReversible hrev hpos x y, transitionMatrix_apply]
  have hinv : (Real.sqrt (π y).toReal)⁻¹ * Real.sqrt (π y).toReal = 1 :=
    inv_mul_cancel₀ (sqrtPi_pos hpos y).ne'
  linear_combination Real.sqrt (π x).toReal * (P x y).toReal * f y * hinv

/-- Eigenpair equivalence (forward): `sqrtPiScale π f` is a `μ`-eigenvector of `discriminant P`
iff `f` is a `μ`-eigenfunction of `P.stepOp`. -/
theorem discriminant_mulVec_eq_iff_stepOp_eq {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) (f : V → ℝ) (μ : ℝ) :
    (discriminant P).mulVec (sqrtPiScale π f) = μ • sqrtPiScale π f ↔ P.stepOp f = μ • f := by
  rw [discriminant_mulVec_sqrtPiScale hrev hpos,
    show μ • sqrtPiScale π f = sqrtPiScale π (μ • f) from
      funext fun x => by
        simp only [Pi.smul_apply, sqrtPiScale, smul_eq_mul]
        ring]
  exact ⟨fun h => by simpa only [sqrtPiUnscale_sqrtPiScale hpos] using congrArg (sqrtPiUnscale π) h,
    fun h => congrArg (sqrtPiScale π) h⟩

/-- Eigenpair equivalence (inverse): `v` is a `μ`-eigenvector of `discriminant P` iff
`sqrtPiUnscale π v` is a `μ`-eigenfunction of `P.stepOp`. -/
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
  have hsymm : dotProduct ((discriminant P).mulVec (sqrtPi π)) v =
      dotProduct (sqrtPi π) ((discriminant P).mulVec v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, discriminant_transpose]
  rw [discriminant_mulVec_sqrtPi hrev hpos, heig, dotProduct_smul, smul_eq_mul] at hsymm
  exact (mul_eq_zero.mp (by linarith : (1 - μ) * dotProduct (sqrtPi π) v = 0)).resolve_left
    (sub_ne_zero.mpr hμ.symm)

/-! ### Classical Spectral Transfer -/

private theorem sum_pi_mul_sq_pos {π : PMF V} (hpos : ∀ x, π x ≠ 0) {f : V → ℝ} (hf : f ≠ 0) :
    0 < ∑ x : V, (π x).toReal * f x ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf
  exact Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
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
  rw [(sum_mul_sqrtPiUnscale_eq_zero_iff hpos v).mpr horth] at hgap
  simp only [sub_zero] at hgap
  rw [hrev.dirichletForm_eq_sub, sum_pi_mul_stepOp_of_eigen
    ((discriminant_mulVec_eq_iff_stepOp_unscale_eq hrev hpos v μ).mp heig)] at hgap
  linarith [le_of_mul_le_mul_right (by linarith : P.spectralGap π * _ ≤ (1 - μ) * _) hS]

/-- Unconditional positivity of lazy discriminant eigenvalues: every real eigenvalue `μ` of
`discriminant P.lazy` satisfies `0 ≤ μ`. -/
theorem nonneg_of_discriminant_lazy_eigenvalue {P : MarkovChain V}
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (heig : (discriminant P.lazy).mulVec v = μ • v) : 0 ≤ μ := by
  classical
  have heig' : (discriminant P).mulVec v = (2 * μ - 1) • v := by
    rw [discriminant_lazy, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at heig
    ext x
    have hx := congrFun heig x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢
    linarith only [hx]
  linarith only [(abs_le.mp (discriminant_eigenvalue_abs_le_one hv heig')).1]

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
  obtain ⟨h0, h1⟩ :=
    le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv horth heig
  rwa [abs_of_nonneg h0]

/-- Attainment of the top nontrivial discriminant eigenvalue `1 - P.spectralGap π`. -/
theorem exists_discriminant_eigenvector_eq_one_sub_spectralGap [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ v : V → ℝ, v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P).mulVec v = (1 - P.spectralGap π) • v := by
  obtain ⟨f, hf_ne, hf_mean, hf_eig⟩ := hrev.exists_eigenfunction_eq_one_sub_spectralGap hpos
  exact ⟨sqrtPiScale π f, mt (sqrtPiScale_eq_zero_iff hpos f).mp hf_ne,
    (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean,
    (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f _).mpr hf_eig⟩

/-- Attainment of the maximum-modulus nontrivial discriminant eigenvalue
`|μ| = P.spectralContraction π`. -/
theorem exists_discriminant_eigenvector_abs_eq_spectralContraction [Nontrivial V]
    {P : MarkovChain V} {π : PMF V} (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) :
    ∃ (v : V → ℝ) (μ : ℝ), v ≠ 0 ∧ dotProduct (sqrtPi π) v = 0 ∧
      (discriminant P).mulVec v = μ • v ∧ |μ| = P.spectralContraction π := by
  obtain ⟨f, μ, hf_ne, hf_mean, hf_eig, hμ⟩ :=
    hrev.exists_eigenfunction_abs_eq_spectralContraction hpos
  exact ⟨sqrtPiScale π f, μ, mt (sqrtPiScale_eq_zero_iff hpos f).mp hf_ne,
    (sum_mul_eq_zero_iff_dotProduct_sqrtPi π f).mp hf_mean,
    (discriminant_mulVec_eq_iff_stepOp_eq hrev hpos f μ).mpr hf_eig, hμ⟩

/-- Every real eigenvalue `μ ≠ 1` of `discriminant P` satisfies the classical contraction,
absolute-gap, and spectral-gap bounds. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧ |μ| ≤ 1 - P.absSpectralGap π ∧ μ ≤ 1 - P.spectralGap π :=
  let horth := dotProduct_sqrtPi_eq_zero_of_ne_one hrev hpos hμ heig
  ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hv horth heig,
   abs_le_one_sub_absSpectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig,
   le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hv horth heig⟩

/-- Every interior eigenvalue `|μ| < 1` of `discriminant P` satisfies the classical bounds. -/
theorem spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : |μ| < 1)
    (heig : (discriminant P).mulVec v = μ • v) :
    |μ| ≤ P.spectralContraction π ∧ |μ| ≤ 1 - P.absSpectralGap π ∧ μ ≤ 1 - P.spectralGap π :=
  spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos hv (ne_of_lt (abs_lt.mp hμ).2) heig

/-- Every real eigenvalue `μ ≠ 1` of `discriminant P.lazy` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2` and `|μ| ≤ 1 - P.spectralGap π / 2`. -/
theorem lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant P.lazy).mulVec v = μ • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 ∧ |μ| ≤ 1 - P.spectralGap π / 2 := by
  obtain ⟨h0, h1⟩ := le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hv
    (dotProduct_sqrtPi_eq_zero_of_ne_one hrev.lazy hpos hμ heig) heig
  exact ⟨h0, h1, by rwa [abs_of_nonneg h0]⟩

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
      by simpa only [dotProduct, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] using congrArg Complex.im horth,
      discriminant_mulVec_im_of_discriminantC heig⟩
  · exact ⟨fun x => (v x).re, hre,
      by simpa only [dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re horth,
      discriminant_mulVec_re_of_discriminantC heig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P` on `(sqrtPi π)⊥` satisfies
`|μ| ≤ P.spectralContraction π` and `μ ≤ 1 - P.spectralGap π`. -/
theorem spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P).mulVec v = (μ : ℂ) • v) :
    |μ| ≤ P.spectralContraction π ∧ μ ≤ 1 - P.spectralGap π := by
  obtain ⟨w, hw, hw_orth, hw_eig⟩ := exists_real_part_eigenvector_of_discriminantC hv horth heig
  exact ⟨abs_le_spectralContraction_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig,
    le_one_sub_spectralGap_of_discriminant_eigenvalue hrev hpos hw hw_orth hw_eig⟩

/-- Complex lift: every real eigenvalue `μ` of `discriminantC P.lazy` on `(sqrtPi π)⊥` satisfies
`0 ≤ μ ≤ 1 - P.spectralGap π / 2`. -/
theorem lazy_spectral_bounds_of_discriminantC_eigenvalue {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {v : V → ℂ} {μ : ℝ} (hv : v ≠ 0)
    (horth : dotProduct (fun x => (sqrtPi π x : ℂ)) v = 0)
    (heig : (discriminantC P.lazy).mulVec v = (μ : ℂ) • v) :
    0 ≤ μ ∧ μ ≤ 1 - P.spectralGap π / 2 := by
  obtain ⟨w, hw, hw_orth, hw_eig⟩ := exists_real_part_eigenvector_of_discriminantC hv horth heig
  exact le_one_sub_spectralGap_div_two_of_discriminant_lazy_eigenvalue hrev hpos hw hw_orth hw_eig

/-- For a nonempty simple graph `G` with no isolated vertices, `degreeStationary G hG` has
full support. -/
theorem degreeStationary_ne_zero_of_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (v : V) :
    MarkovChain.degreeStationary G hG v ≠ 0 := by
  rw [MarkovChain.degreeStationary_apply]
  exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (hdeg v).ne',
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)⟩

/-- Explicit entry formula `D(randomWalk G)_{x,y} = (√(deg x · deg y))⁻¹` for adjacent `x, y`. -/
theorem discriminant_randomWalk_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (x y : V) :
    discriminant (MarkovChain.randomWalk G) x y =
      if G.Adj x y then (Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)))⁻¹ else 0 := by
  rw [discriminant_apply, MarkovChain.randomWalk_apply (hdeg x) y,
    MarkovChain.randomWalk_apply (hdeg y) x]
  by_cases hxy : G.Adj x y
  · simp only [hxy, hxy.symm, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← mul_inv, Real.sqrt_inv]
  · simp only [hxy, show ¬ G.Adj y x from fun h => hxy h.symm, ↓reduceIte, ENNReal.toReal_zero,
      mul_zero, Real.sqrt_zero]

/-- Spectral-gap and contraction bounds for the discriminant of `MarkovChain.randomWalk G`. -/
theorem spectral_bounds_of_discriminant_randomWalk_eigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v)
    {v : V → ℝ} {μ : ℝ} (hv : v ≠ 0) (hμ : μ ≠ 1)
    (heig : (discriminant (MarkovChain.randomWalk G)).mulVec v = μ • v) :
    |μ| ≤ (MarkovChain.randomWalk G).spectralContraction (MarkovChain.degreeStationary G hG) ∧
      μ ≤ 1 - (MarkovChain.randomWalk G).spectralGap (MarkovChain.degreeStationary G hG) := by
  obtain ⟨hcontr, _, hgap⟩ := spectral_bounds_of_discriminant_eigenvalue_of_ne_one
    (MarkovChain.isReversible_randomWalk hG) (degreeStationary_ne_zero_of_degree_pos hG hdeg)
    hv hμ heig
  exact ⟨hcontr, hgap⟩

private theorem degreeStationary_toReal_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (v : V) :
    (MarkovChain.degreeStationary G hG v).toReal =
      (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [MarkovChain.degreeStationary_apply]
  ennreal_to_real

private theorem sum_degreeStationary_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (g : V → ℝ) :
    ∑ v : V, (MarkovChain.degreeStationary G hG v).toReal * g v =
      (∑ v : V, g v * (G.degree v : ℝ)) / (2 * (G.edgeFinset.card : ℝ)) := by
  sum_ring [degreeStationary_toReal_eq hG]

end FiniteSimilarity

/-! ### End-to-End Reversible, Lazy, and Graph-Walk Phase-Gap Amplification -/

section Amplification
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem two_mul_sqrt_div_two (x : ℝ) : 2 * Real.sqrt (x / 2) = Real.sqrt (2 * x) := by
  conv_lhs =>
    arg 1
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [← Real.sqrt_mul (sq_nonneg 2)]
  congr 1
  ring

private theorem conductance_le_sqrt_two_mul_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] : G.conductance ≤ Real.sqrt (2 * G.normSpectralGap) :=
  (Real.sqrt_sq G.conductance_nonneg).symm.trans_le <|
    Real.sqrt_le_sqrt (by linarith [G.conductance_sq_div_two_le_normSpectralGap])

/-- End-to-end one-sided single-step Szegedy quadratic phase-gap amplification for a reversible
Markov chain `P`: every eigenvalue `lam ≠ 1` of `szegedyStep P` satisfies
`√(2 · P.spectralGap π) ≤ |lam.arg|` and `√(2 · P.spectralGap π) ≤ ‖lam - 1‖`. -/
theorem szegedyStep_phase_gap_ge_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (2 * P.spectralGap π) ≤ |lam.arg| ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ :=
  szegedyStep_phase_gap_ge P (P.spectralGap_nonneg π) hrev.spectralGap_le_two
    (fun _ _ hv hveig hlt =>
      (spectral_bounds_of_discriminant_eigenvalue_of_abs_lt_one hrev hpos hv hlt hveig).2.2)
    hψ heig hne1

/-- End-to-end two-sided single-step Szegedy quadratic phase-gap amplification for a reversible
Markov chain `P` in terms of `P.absSpectralGap π`. -/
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

/-- End-to-end two-step Szegedy walk quadratic phase-gap amplification for a reversible Markov
chain `P` in terms of `P.absSpectralGap π`. -/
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

/-- End-to-end lazy single-step Szegedy quadratic phase-gap amplification for a reversible chain. -/
theorem szegedyStep_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧ Real.sqrt (P.spectralGap π) ≤ ‖lam - 1‖ := by
  simpa only [MarkovChain.spectralGap_lazy, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
    szegedyStep_phase_gap_ge_of_isReversible hrev.lazy hpos hψ heig hne1

/-- End-to-end lazy two-step Szegedy walk quadratic phase-gap amplification using only the
one-sided spectral gap `P.spectralGap π` (valid even on bipartite chains). -/
theorem szegedyWalk_phase_gap_ge_lazy_of_isReversible {P : MarkovChain V} {π : PMF V}
    (hrev : P.IsReversible π) (hpos : ∀ x, π x ≠ 0) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk P.lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt (P.spectralGap π) ≤ |lam.arg| ∧
      2 * Real.sqrt ((P.spectralGap π / 2) * (2 - P.spectralGap π / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * P.spectralGap π) ≤ ‖lam - 1‖ := by
  obtain ⟨harg, hsharp, hchord⟩ := szegedyWalk_phase_gap_ge_of_nonneg P.lazy
    (div_nonneg (P.spectralGap_nonneg π) zero_le_two)
    (fun _ _ hv hveig hlt => by
      obtain ⟨h0, hle, _⟩ := lazy_spectral_bounds_of_discriminant_eigenvalue_of_ne_one hrev hpos
        hv (ne_of_lt (abs_lt.mp hlt).2) hveig
      exact ⟨h0, hle⟩) hψ heig hne1
  rw [mul_div_cancel₀ _ two_ne_zero] at harg
  rw [two_mul_sqrt_div_two] at hchord
  exact ⟨harg, hsharp, hchord⟩

/-- Identification between the Markov-chain Dirichlet form of `MarkovChain.randomWalk G` and the
normalized graph Laplacian quadratic form `(f ⬝ᵥ (G.lapMatrix ℝ).mulVec f) / (2 * |E(G)|)`. -/
theorem dirichletForm_randomWalk_eq_lapMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    (MarkovChain.randomWalk G).dirichletForm (MarkovChain.degreeStationary G hG) f =
      (f ⬝ᵥ (G.lapMatrix ℝ).mulVec f) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [(MarkovChain.isReversible_randomWalk hG).dirichletForm_eq_sub f,
    sum_degreeStationary_mul hG (fun x => f x ^ 2)]
  have h2 : ∑ x : V, (MarkovChain.degreeStationary G hG x).toReal * f x *
      (MarkovChain.randomWalk G).stepOp f x =
      (∑ x : V, f x * ∑ y ∈ G.neighborFinset x, f y) / (2 * (G.edgeFinset.card : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MarkovChain.stepOp_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      show G.neighborFinset x = Finset.univ.filter (fun y => y ∈ G.neighborFinset x) from by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and],
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [degreeStationary_toReal_eq hG x, MarkovChain.randomWalk_apply (hdeg x) y]
    simp only [SimpleGraph.mem_neighborFinset]
    by_cases hxy : G.Adj x y
    · simp only [hxy, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hdx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg x).ne'
      field_simp [hdx]
    · simp only [hxy, ↓reduceIte, ENNReal.toReal_zero, zero_mul, mul_zero]
  rw [h2, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  ring

/-- Exact identification of `(MarkovChain.randomWalk G).spectralGap` with `G.normSpectralGap`. -/
theorem spectralGap_randomWalk_eq_normSpectralGap {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) :
    (randomWalk G).spectralGap (degreeStationary G hG) = G.normSpectralGap := by
  have : Nontrivial V := by
    obtain ⟨e, he⟩ := SimpleGraph.edgeFinset_nonempty.mpr hG
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨u, v, G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)⟩⟩
  have hpos := degreeStationary_ne_zero_of_degree_pos hG hdeg
  have hE : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) :=
    mul_pos two_pos (Nat.cast_pos.mpr (SimpleGraph.edgeFinset_nonempty.mpr hG).card_pos)
  have hmean (f : V → ℝ) :
      (∑ v : V, (degreeStationary G hG v).toReal * f v = 0) ↔
        (∑ v : V, f v * (G.degree v : ℝ) = 0) := by
    rw [sum_degreeStationary_mul hG f, div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right hE.ne', Or.inl⟩
  have hdir (c : ℝ) (f : V → ℝ) :
      c * (∑ v : V, (degreeStationary G hG v).toReal * f v ^ 2) ≤
        (randomWalk G).dirichletForm (degreeStationary G hG) f ↔
      c * (∑ v : V, f v ^ 2 * (G.degree v : ℝ)) ≤ f ⬝ᵥ (G.lapMatrix ℝ).mulVec f := by
    rw [sum_degreeStationary_mul hG (fun v => f v ^ 2),
      dirichletForm_randomWalk_eq_lapMatrix hG hdeg, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hE]
  apply le_antisymm
  · rw [SimpleGraph.le_normSpectralGap_iff G hG]
    intro f hf_mean hf_pos
    rw [SimpleGraph.normRayleigh_def, le_div_iff₀ hf_pos, ← hdir]
    exact (MarkovChain.le_spectralGap_iff hpos).mp le_rfl f ((hmean f).mpr hf_mean)
  · rw [MarkovChain.le_spectralGap_iff hpos]
    intro f hf_mean
    rcases (Finset.sum_nonneg fun v _ => by positivity :
        0 ≤ ∑ v : V, f v ^ 2 * (G.degree v : ℝ)).eq_or_lt with hzero | hpos_var
    · rw [sum_degreeStationary_mul hG (fun v => f v ^ 2), ← hzero, zero_div, mul_zero]
      exact MarkovChain.dirichletForm_nonneg _ _ _
    · rw [hdir]
      exact (le_div_iff₀ hpos_var).mp <|
        SimpleGraph.normRayleigh_def (G := G) (f := f) ▸
          G.normSpectralGap_le_normRayleigh ((hmean f).mp hf_mean) hpos_var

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

/-- Lazy two-step Szegedy walk quadratic phase-gap amplification for
`(MarkovChain.randomWalk G).lazy` (valid even on bipartite graphs). -/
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
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ := by
  rw [← spectralGap_randomWalk_eq_normSpectralGap hG hdeg]
  exact szegedyStep_phase_gap_ge_randomWalk hG hdeg hψ heig hne1

/-- Lazy two-step Szegedy amplification for `MarkovChain.randomWalk G` via `G.normSpectralGap`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    2 * Real.sqrt G.normSpectralGap ≤ |lam.arg| ∧
      2 * Real.sqrt ((G.normSpectralGap / 2) * (2 - G.normSpectralGap / 2)) ≤ ‖lam - 1‖ ∧
      Real.sqrt (2 * G.normSpectralGap) ≤ ‖lam - 1‖ := by
  rw [← spectralGap_randomWalk_eq_normSpectralGap hG hdeg]
  exact szegedyWalk_phase_gap_ge_lazy_randomWalk hG hdeg hψ heig hne1

/-- Cheeger-to-Szegedy single-step amplification: every nontrivial eigenvalue `lam ≠ 1` of
`szegedyStep (MarkovChain.randomWalk G)` has phase and chordal gap `≥ G.conductance`. -/
theorem szegedyStep_phase_gap_ge_randomWalk_conductance {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ} {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyStep (randomWalk G)).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ := by
  obtain ⟨harg, hchord⟩ := szegedyStep_phase_gap_ge_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  exact ⟨conductance_le_sqrt_two_mul_normSpectralGap.trans harg,
    conductance_le_sqrt_two_mul_normSpectralGap.trans hchord⟩

/-- Cheeger-to-Szegedy lazy two-step amplification: every nontrivial eigenvalue `lam ≠ 1` of
`szegedyWalk (MarkovChain.randomWalk G).lazy` satisfies `√2 · G.conductance ≤ |lam.arg|` and
`G.conductance ≤ ‖lam - 1‖`. -/
theorem szegedyWalk_phase_gap_ge_lazy_randomWalk_conductance {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) (hdeg : ∀ v : V, 0 < G.degree v) {lam : ℂ}
    {ψ : V × V → ℂ} (hψ : ψ ≠ 0)
    (heig : (szegedyWalk (randomWalk G).lazy).mulVec ψ = lam • ψ) (hne1 : lam ≠ 1) :
    Real.sqrt 2 * G.conductance ≤ |lam.arg| ∧ G.conductance ≤ ‖lam - 1‖ := by
  obtain ⟨harg, _, hchord⟩ :=
    szegedyWalk_phase_gap_ge_lazy_randomWalk_normSpectralGap hG hdeg hψ heig hne1
  have hcond_arg : Real.sqrt 2 * G.conductance ≤ 2 * Real.sqrt G.normSpectralGap := by
    have hmul : 2 * Real.sqrt (G.conductance ^ 2 / 2) = Real.sqrt 2 * G.conductance := by
      rw [two_mul_sqrt_div_two, Real.sqrt_mul zero_le_two, Real.sqrt_sq G.conductance_nonneg]
    exact hmul.symm.trans_le <| mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt G.conductance_sq_div_two_le_normSpectralGap) zero_le_two
  exact ⟨hcond_arg.trans harg, conductance_le_sqrt_two_mul_normSpectralGap.trans hchord⟩

end Amplification

attribute [simp]
  ofRowStochastic_apply transitionMatrix_ofRowStochastic ofRowStochastic_transitionMatrix

/-! ## 7. Two-State Tightness and Asymptotic Quadratic Separation -/

section PrivateTwoStateFamily

private noncomputable def quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain Bool where
  step b := PMF.ofFintype (fun b' => ENNReal.ofReal (if b = b' then 1 - p else p)) (by
    cases b <;> simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    · rw [← ENNReal.ofReal_add hp0 (by linarith)]
      simp only [add_sub_cancel, ENNReal.ofReal_one]
    · rw [← ENNReal.ofReal_add (by linarith) hp0]
      simp only [sub_add_cancel, ENNReal.ofReal_one])

private def quadSepAltVec : Bool → ℝ := fun b => if b then 1 else -1

private theorem quadSepChain_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b b' : Bool) :
    ((quadSepChain p hp0 hp1) b b').toReal = if b = b' then 1 - p else p := by
  dsimp only [quadSepChain]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]

private noncomputable abbrev uniformBool : PMF Bool := PMF.uniformOfFintype Bool

private theorem isReversible_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).IsReversible uniformBool := fun x y => by
  simp only [uniformBool, PMF.uniformOfFintype_apply, quadSepChain, PMF.ofFintype_apply]
  congr 2
  by_cases h : x = y <;> simp [h, Ne.symm]

private theorem uniformBool_ne_zero (b : Bool) : uniformBool b ≠ 0 := by
  simp [uniformBool, PMF.uniformOfFintype_apply]

private theorem uniformBool_toReal (b : Bool) : (uniformBool b).toReal = 1 / 2 := by
  rw [uniformBool, PMF.uniformOfFintype_apply, Fintype.card_bool]
  norm_num

private theorem uniformBool_zero_mean_iff (f : Bool → ℝ) :
    (∑ x : Bool, (uniformBool x).toReal * f x = 0) ↔ f false = -f true := by
  simp only [Fintype.sum_bool, uniformBool_toReal]
  constructor <;> intro h <;> linarith

private theorem quadSepChain_stepOp_of_zero_mean (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : Bool → ℝ} (hf : f false = -f true) (b : Bool) :
    (quadSepChain p hp0 hp1).stepOp f b = (1 - 2 * p) * f b := by
  cases b <;>
    simp only [MarkovChain.stepOp_apply, Fintype.sum_bool, quadSepChain_toReal, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, hf] <;> ring

private theorem discriminant_quadSepChain_mulVec_alt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (discriminant (quadSepChain p hp0 hp1)).mulVec quadSepAltVec =
      (1 - 2 * p) • quadSepAltVec := by
  ext b
  cases b <;>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul,
      discriminant_apply, quadSepAltVec, quadSepChain_toReal, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, Real.sqrt_mul_self (by linarith : 0 ≤ 1 - p),
      Real.sqrt_mul_self hp0] <;> ring

private theorem spectralContraction_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralContraction uniformBool = |1 - 2 * p| := by
  have hstat := (isReversible_quadSepChain p hp0 hp1).isStationary
  apply le_antisymm
  · rw [hstat.spectralContraction_le_iff (abs_nonneg _)]
    intro f hf
    have hm := (uniformBool_zero_mean_iff f).mp hf
    simp only [Fintype.sum_bool, uniformBool_toReal,
      quadSepChain_stepOp_of_zero_mean p hp0 hp1 hm, hm, sq_abs]
    exact le_of_eq (by ring)
  · have hbound := hstat.abs_sum_mul_stepOp_le_spectralContraction
      ((uniformBool_zero_mean_iff quadSepAltVec).mpr rfl)
    simp only [Fintype.sum_bool, uniformBool_toReal,
      quadSepChain_stepOp_of_zero_mean p hp0 hp1 (f := quadSepAltVec) rfl,
      quadSepAltVec, ↓reduceIte, Bool.false_eq_true] at hbound
    linarith [show |((1 : ℝ) / 2) * 1 * ((1 - 2 * p) * 1) +
        (1 / 2) * -1 * ((1 - 2 * p) * -1)| = |1 - 2 * p| by
          congr 1
          ring,
      show ((1 : ℝ) / 2) * 1 ^ 2 + (1 / 2) * (-1) ^ 2 = 1 by norm_num]

private theorem spectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).spectralGap uniformBool = 2 * p := by
  have hdir (f : Bool → ℝ) (hm : f false = -f true) :
      (quadSepChain p hp0 hp1).dirichletForm uniformBool f = 2 * p * f true ^ 2 := by
    rw [(isReversible_quadSepChain p hp0 hp1).dirichletForm_eq_sub f]
    simp only [Fintype.sum_bool, uniformBool_toReal,
      quadSepChain_stepOp_of_zero_mean p hp0 hp1 hm, hm]
    ring
  apply le_antisymm
  · have hbound := (quadSepChain p hp0 hp1).spectralGap_mul_le_dirichletForm
      uniformBool quadSepAltVec
    rw [(uniformBool_zero_mean_iff quadSepAltVec).mpr rfl, hdir _ rfl] at hbound
    simp only [Fintype.sum_bool, uniformBool_toReal, quadSepAltVec, ↓reduceIte,
      Bool.false_eq_true] at hbound
    linarith [hbound]
  · rw [MarkovChain.le_spectralGap_iff uniformBool_ne_zero]
    intro f hf
    have hm := (uniformBool_zero_mean_iff f).mp hf
    rw [hdir f hm]
    simp only [Fintype.sum_bool, uniformBool_toReal, hm]
    exact le_of_eq (by ring)

private theorem absSpectralGap_quadSepChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (quadSepChain p hp0 hp1).absSpectralGap uniformBool = 1 - |1 - 2 * p| := by
  have h1 := MarkovChain.one_sub_absSpectralGap (quadSepChain p hp0 hp1) uniformBool
  rw [spectralContraction_quadSepChain] at h1
  linarith only [h1]

private theorem exists_small_delta_for_quadratic_sep (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * δ < Real.sqrt δ := by
  set M := max C 0 + 1
  have hM1 : 1 ≤ M := by linarith only [le_max_right C 0]
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨1 / M ^ 2, div_pos zero_lt_one (sq_pos_of_pos hMpos),
    (div_le_one (sq_pos_of_pos hMpos)).mpr (one_le_pow₀ hM1), ?_⟩
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hMpos.le]
  calc C * (1 / M ^ 2) < M * (1 / M ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith only [le_max_left C 0])
          (div_pos zero_lt_one (sq_pos_of_pos hMpos))
    _ = 1 / M := by field_simp

end PrivateTwoStateFamily

/-! ### Matching Upper Bound, Exact Tightness, and Asymptotic Quadratic Separation -/

/-- Prescribed-gap tightness of Szegedy's quadratic phase-gap amplification: for every `δ ∈ (0, 1]`,
there exists a reversible full-support chain `(P, π)` on `Bool` with
`P.spectralGap π = δ = P.absSpectralGap π` witnessing exact eigenphases `arccos (1 - δ)` and
`2 arccos (1 - δ)` and tight chordal distances `√(2δ)` and `2√(δ(2 - δ))`. -/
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
  set p := δ / 2
  have hp0 : 0 < p := div_pos hδ0 two_pos
  have hp1 : p < 1 := by
    dsimp only [p]
    linarith
  have h2p : 2 * p = δ := mul_div_cancel₀ δ two_ne_zero
  set P := quadSepChain p hp0.le hp1.le
  obtain ⟨hψ, _, _, _, _, hstep, _, hwalk, _⟩ := szegedyForward_interior P
    (fun h => one_ne_zero (congrFun h true))
    (discriminant_quadSepChain_mulVec_alt p hp0.le hp1.le)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  refine ⟨P, PMF.uniformOfFintype Bool,
    szegedyEigenvecPos P (Complex.ofReal ∘ quadSepAltVec) (Real.arccos (1 - 2 * p)),
    isReversible_quadSepChain p hp0.le hp1.le, uniformBool_ne_zero,
    by rw [spectralGap_quadSepChain, h2p], ?_,
    hψ, by simpa only [h2p] using hstep, by simpa only [h2p] using hwalk,
    abs_arg_exp_I_mul_arccos (1 - δ), ?_, ?_, ?_⟩
  · rw [absSpectralGap_quadSepChain, h2p, abs_of_nonneg (by linarith)]
    ring
  · rw [norm_exp_I_mul_arccos_sub_one (by linarith) (by linarith)]
    congr 1
    ring
  · rw [abs_arg_exp_two_I_mul_arccos]
    have hhalf : Real.arccos (1 - δ) ≤ Real.pi / 2 :=
      Real.arccos_zero ▸ Real.arccos_le_arccos (by linarith)
    exact min_eq_left (by linarith)
  · rw [norm_exp_two_I_mul_arccos_sub_one]
    congr 2
    ring

/-- Unconditional asymptotic quadratic separation between the classical gap `δ` and `2√(2δ)`. -/
theorem exists_reversible_quadratic_gap_separation (C : ℝ) :
    ∃ (P : MarkovChain Bool) (π : PMF Bool),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      0 < P.absSpectralGap π ∧ P.spectralGap π = P.absSpectralGap π ∧
      C * P.absSpectralGap π < 2 * Real.sqrt (2 * P.absSpectralGap π) := by
  obtain ⟨δ, hδ0, hδ1, hCδ⟩ := exists_small_delta_for_quadratic_sep C
  obtain ⟨P, π, _, hrev, hpos, hgap, habs, _⟩ :=
    exists_reversible_with_exact_szegedy_eigenphase hδ0 hδ1
  refine ⟨P, π, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, ?_⟩
  rw [habs]
  linarith only [hCδ, Real.sqrt_lt_sqrt hδ0.le (by linarith only [hδ0] : δ < 2 * δ),
    Real.sqrt_pos.mpr (by linarith only [hδ0] : 0 < 2 * δ)]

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
  set lam := Complex.exp (Complex.I * (Real.arccos (1 - δ) : ℂ))
  have hsqrt_le := sqrt_two_mul_le_arccos hδ0.le (by linarith)
  have hne1 : lam ≠ 1 := fun h1 =>
    (Real.sqrt_pos.mpr (by linarith : 0 < 2 * δ)).ne (by rwa [h1, sub_self, norm_zero] at hnorm)
  have hlt := Real.sqrt_lt_sqrt hδ0.le (by linarith : δ < 2 * δ)
  refine ⟨P, π, lam, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hstep, hne1,
    by rwa [habs, harg], by rwa [habs], ?_, ?_⟩
  · rw [habs, harg]
    linarith
  · rw [habs, hnorm]
    linarith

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
  set lam := Complex.exp (2 * Complex.I * (Real.arccos (1 - δ) : ℂ))
  have hsqrt_le := sqrt_two_mul_le_arccos hδ0.le (by linarith)
  have hne1 : lam ≠ 1 := fun h1 =>
    (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hδ0 (by linarith : 0 < 2 - δ)))).ne
      (by rwa [h1, sub_self, norm_zero] at hnorm2)
  have hlt1 := Real.sqrt_lt_sqrt hδ0.le (by linarith : δ < 2 * δ)
  have hle2 := Real.sqrt_le_sqrt (le_mul_of_one_le_right hδ0.le (by linarith : 1 ≤ 2 - δ))
  have hpos_s := Real.sqrt_pos.mpr hδ0
  refine ⟨P, π, lam, ψ, hrev, hpos, habs.symm ▸ hδ0, hgap.trans habs.symm, hψ, hwalk, hne1,
    ?_, by rwa [habs], ?_, ?_, ?_⟩
  · rw [habs, harg2]
    linarith
  · rw [habs]
    linarith
  · rw [habs, harg2]
    linarith
  · rw [habs, hnorm2]
    linarith

/-- Sharpness of `absSpectralGap` vs `spectralGap` for `szegedyWalk`: a reversible chain on `Bool`
with `P.spectralGap π = 2`, `P.absSpectralGap π = 0`, and a nonzero `(-1)`-eigenvector of
`szegedyStep P` fixed by `szegedyWalk P`. -/
theorem exists_reversible_spectralGap_pos_absSpectralGap_zero :
    ∃ (P : MarkovChain Bool) (π : PMF Bool) (ψ : Bool × Bool → ℂ),
      P.IsReversible π ∧ (∀ x : Bool, π x ≠ 0) ∧
      P.spectralGap π = 2 ∧ P.absSpectralGap π = 0 ∧ ψ ≠ 0 ∧
      (szegedyStep P).mulVec ψ = (-1 : ℂ) • ψ ∧ (szegedyWalk P).mulVec ψ = (1 : ℂ) • ψ := by
  set P := quadSepChain 1 (by norm_num) (by norm_num)
  have hD : (discriminant P).mulVec quadSepAltVec = (-1 : ℝ) • quadSepAltVec := by
    simpa only [P, show (1 : ℝ) - 2 * 1 = -1 by norm_num] using
      discriminant_quadSepChain_mulVec_alt 1 (by norm_num) (by norm_num)
  obtain ⟨_, hψ, hstep, hwalk⟩ :=
    szegedyForward_eigen_neg_one P (fun h => one_ne_zero (congrFun h true)) hD
  refine ⟨P, PMF.uniformOfFintype Bool,
    (szegedyIsometryA P).mulVec (Complex.ofReal ∘ quadSepAltVec),
    isReversible_quadSepChain 1 (by norm_num) (by norm_num), uniformBool_ne_zero,
    ?_, ?_, hψ, by rw [hstep, neg_one_smul], by rw [hwalk, one_smul]⟩
  · rw [spectralGap_quadSepChain]
    norm_num
  · rw [absSpectralGap_quadSepChain]
    norm_num

end Cslib.Quantum
