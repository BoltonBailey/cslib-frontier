/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, pure-power polynomial quotients and multiplication matrices)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.Residue
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Trace.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.LinearAlgebra.MultiplicationCharacter
import CslibFrontier.Foundations.RingTheory.Trace.Reproducing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Jacobians, traces, and multiplication matrices in pure-power quotients

`jacobian ell r` is the determinant of the derivatives of the actual relations `X i ^ ell - r i`;
it commutes with coefficient specialization (`jacobian_map`). Using the proved normal-monomial
basis and normalized polynomial reproducing kernel from `Residue`, `trace_eq_residue` computes
the trace of multiplication by `v` in `QuotientAlgebra (d + 1) r` as the finite residue of `v`
times `jacobian (d + 1) r`.

`multiplicationMatrix` represents multiplication in the pure-power quotient in the proved
normal-monomial basis indexed by `Fin n → Fin ell`. Its entries commute with coefficient maps
(`multiplicationMatrix_map`), and its power traces are finite residues against the Jacobian
(`multiplicationMatrix_trace_pow`, `multiplicationMatrix_map_trace_pow`), without constructing a
specialized basis or requiring injectivity or simple roots. The coefficient rings are arbitrary
commutative rings. Evaluating the relations at a common zero yields a characteristic root by
Cayley–Hamilton; conversely, every simple characteristic root over a field is attained at a
common zero over that same field.

The matrix is a mathematical specification; it is not expanded machine input. This module
asserts no complexity bound. Adapted from `PurePowerTrace`, `QuotientMultiplicationMatrix`,
`QuotientTraceSpecialization`, and `QuotientEvaluation` in lean-canny at
`970f28a5ecefc1327402ade16c068aa4b1b2c183`.
-/

public section

namespace MvPolynomial.PurePower

open Cslib.ForMathlib.Algebra
  (trace_eq_of_reproducing exists_algHom_of_rootMultiplicity_lmul_eq_one)

variable {S T : Type*} [CommRing S] [CommRing T] {n ell : ℕ}

/-- The Jacobian determinant of the relations `X i ^ ell - r i`. -/
@[expose] noncomputable def jacobian (ell : ℕ)
    (r : Fin n → MvPolynomial (Fin n) S) : MvPolynomial (Fin n) S :=
  Matrix.det (Matrix.of (fun i j => pderiv j (X i ^ ell - r i)))

/-- Differentiating and taking the Jacobian determinant commute with coefficient maps. -/
theorem jacobian_map (φ : S →+* T) (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S) :
    (jacobian ell r).map φ = jacobian ell (fun i => (r i).map φ) := by
  unfold jacobian
  rw [(MvPolynomial.map φ).map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change (pderiv j (X i ^ ell - r i)).map φ = _
  rw [← pderiv_map]
  simp only [map_sub, map_pow, map_X, Matrix.of_apply]

/-- Lower relations of degree at most `d` give a Jacobian of degree at most `n * d`. -/
theorem totalDegree_jacobian_le (d : ℕ) (r : Fin n → MvPolynomial (Fin n) S)
    (hr : ∀ i, (r i).totalDegree ≤ d) :
    (jacobian (d + 1) r).totalDegree ≤ n * d := by
  classical
  have hentry (i j : Fin n) : (pderiv j (X i ^ (d + 1) - r i)).totalDegree ≤ d :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le _ j).trans
      (Nat.sub_le_of_le_add (by total_degree))
  total_degree [jacobian, Matrix.det_apply, Matrix.of_apply]

section Trace

open Module
open scoped BigOperators

/-- In a pure-power quotient, multiplication trace is the finite residue against the Jacobian.
The degree hypotheses ensure a finite normal-monomial basis; simple roots are not required. -/
theorem trace_eq_residue (d : ℕ) (hd : 1 ≤ d)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree ≤ d)
    (v : MvPolynomial (Fin n) S) :
    Algebra.trace S (QuotientAlgebra (d + 1) r) (projection (d + 1) r v) =
      residue (d + 1) r (v * jacobian (d + 1) r) := by
  let A := QuotientAlgebra (d + 1) r
  let φ : S →+* A := algebraMap S A
  let π := projection (d + 1) r
  let x : Fin n → A := fun i => π (X i)
  let r' : Fin n → MvPolynomial (Fin n) A := fun i => (r i).map φ
  have hell : 1 ≤ d + 1 := by omega
  have hrS (i : Fin n) : (r i).totalDegree < d + 1 := (hr i).trans_lt (Nat.lt_succ_self d)
  have hrA (i : Fin n) : (r' i).totalDegree ≤ d := (totalDegree_map_le φ (r i)).trans (hr i)
  have heval (q : MvPolynomial (Fin n) S) : eval x (q.map φ) = π q := by
    rw [eval_map]
    exact congrArg (fun f : MvPolynomial (Fin n) S →ₐ[S] A => f q) (aeval_unique π).symm
  obtain ⟨K, hk, hdiag⟩ := purePower_reproducing_kernel x d hd r' hrA
    fun i => (heval _).trans (projection_X_pow (d + 1) r i).symm
  let L := quotientFunctional hell r hrS
  let m : (Fin n →₀ ℕ) → A := fun e => π (monomial e 1)
  let c : (Fin n →₀ ℕ) → A := fun e => K.coeff e
  have hrep (z : A) : ∑ e ∈ K.support, L (m e * z) • c e = z := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (∑ e ∈ K.support, L (m e * π q) • c e) = π q
    have hsum := (residue_kernel_expansion φ hell r hrS K q).symm.trans (hk (q.map φ))
    rw [heval] at hsum
    refine (Finset.sum_congr rfl fun e _ => ?_).trans hsum
    change quotientFunctional hell r hrS
      (projection (d + 1) r (monomial e 1) * projection (d + 1) r q) • K.coeff e = _
    rw [← map_mul, quotientFunctional_projection]
    exact (Algebra.smul_def (residue (d + 1) r (monomial e 1 * q)) (K.coeff e)).trans (mul_comm _ _)
  have hJac : Matrix.det (Matrix.of (fun i j => eval x (pderiv j (X i ^ (d + 1) - r' i)))) =
      π (jacobian (d + 1) r) := calc
    _ = eval x (jacobian (d + 1) r') :=
      ((eval x).map_det (Matrix.of fun i j => pderiv j (X i ^ (d + 1) - r' i))).symm
    _ = _ := by rw [← jacobian_map φ (d + 1) r, heval]
  have heuler : (∑ e ∈ K.support, c e * m e) = π (jacobian (d + 1) r) := by
    calc
      _ = eval x K := by
        conv_rhs => rw [K.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [c, m, ← heval, eval_monomial]
      _ = _ := hdiag.trans hJac
  let b : Basis (NormalIndex n (d + 1)) S A := normalBasis hell r hrS
  let : Module.Free S A := Module.Free.of_basis b
  let : Module.Finite S A := Module.Finite.of_basis b
  calc
    _ = L (π v * ∑ e ∈ K.support, c e * m e) :=
      trace_eq_of_reproducing L K.support c m hrep (π v)
    _ = _ := by rw [heuler, ← map_mul, quotientFunctional_projection]

end Trace

open Classical in
/-- Multiplication in the proved normal-monomial basis, as an algebra homomorphism. -/
noncomputable def multiplicationMatrix (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell) :
    MvPolynomial (Fin n) S →ₐ[S] Matrix (NormalIndex n ell) (NormalIndex n ell) S :=
  (Algebra.leftMulMatrix (normalBasis hell r hr)).comp (projection ell r)

/-- Polynomials that represent the same quotient element give the same multiplication matrix. -/
theorem multiplicationMatrix_eq_of_projection_eq (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    {v w : MvPolynomial (Fin n) S} (h : projection ell r v = projection ell r w) :
    multiplicationMatrix hell r hr v = multiplicationMatrix hell r hr w :=
  congrArg (Algebra.leftMulMatrix (normalBasis hell r hr)) h

/-- The normal monomial coordinates of multiplication commute with every coefficient map. -/
theorem multiplicationMatrix_map (φ : S →+* T) (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) :
    (multiplicationMatrix hell r hr v).map φ =
      multiplicationMatrix hell (fun i => (r i).map φ)
        (fun i => (totalDegree_map_le φ (r i)).trans_lt (hr i)) (v.map φ) := by
  classical
  let r' : Fin n → MvPolynomial (Fin n) T := fun i => (r i).map φ
  have hr' (i : Fin n) : (r' i).totalDegree < ell :=
    (totalDegree_map_le φ (r i)).trans_lt (hr i)
  let f := (projection ell r').toRingHom.comp (MvPolynomial.map φ)
  have hf : relationIdeal ell r ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (projection ell r') ((X i ^ ell - r i).map φ) = 0
    rw [map_sub, map_pow, map_X, map_sub, map_pow, projection_X_pow]
    exact sub_self _
  let q : QuotientAlgebra ell r →+* QuotientAlgebra ell r' :=
    Ideal.Quotient.lift (relationIdeal ell r) f (fun _ hx => hf hx)
  have hproj (w : MvPolynomial (Fin n) S) :
      q (projection ell r w) = projection ell r' (w.map φ) := rfl
  let b := normalBasis hell r hr
  let b' := normalBasis hell r' hr'
  have hb (j : NormalIndex n ell) : q (b j) = b' j := by
    simp only [b, b', normalBasis_apply, normalClass, hproj, map_monomial, map_one]
  have hscalar (a : S) : q (algebraMap S (QuotientAlgebra ell r) a) =
      algebraMap T (QuotientAlgebra ell r') (φ a) := by
    rw [← (projection ell r).commutes a, ← (projection ell r').commutes (φ a),
      hproj, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, map_C]
  have hterm (a : S) (j : NormalIndex n ell) : q (a • b j) = φ a • b' j := by
    calc
      q (a • b j) = q (algebraMap S (QuotientAlgebra ell r) a * b j) :=
        congrArg q (Algebra.smul_def a (b j))
      _ = algebraMap T (QuotientAlgebra ell r') (φ a) * b' j := by
        rw [map_mul, hscalar, hb]
      _ = φ a • b' j := (Algebra.smul_def _ _).symm
  have hcoord (x : QuotientAlgebra ell r) (i : NormalIndex n ell) :
      φ (b.repr x i) = b'.repr (q x) i := by
    have hx := congrArg q (b.sum_repr x)
    rw [map_sum] at hx
    simp_rw [hterm] at hx
    rw [← hx, b'.repr_sum_self]
  ext i j
  change φ (Algebra.leftMulMatrix b (projection ell r v) i j) =
    Algebra.leftMulMatrix b' (projection ell r' (v.map φ)) i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    hcoord, map_mul, hproj, hb]

/-- Power traces are residues against the Jacobian, including at multiple roots. -/
theorem multiplicationMatrix_trace_pow (d : ℕ) (hd : 1 ≤ d)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree ≤ d)
    (v : MvPolynomial (Fin n) S) (k : ℕ) :
    ((multiplicationMatrix (by omega : 1 ≤ d + 1) r
      (fun i => (hr i).trans_lt (Nat.lt_succ_self d)) v) ^ k).trace =
        residue (d + 1) r (v ^ k * jacobian (d + 1) r) := by
  classical
  rw [← map_pow]
  exact (Algebra.trace_eq_matrix_trace (normalBasis _ r _)
    (projection (d + 1) r (v ^ k))).symm.trans (trace_eq_residue d hd r hr (v ^ k))

/-- Source matrix power traces specialize to the same finite residue formula. No change of
basis between source and specialized quotient presentations is needed. -/
theorem multiplicationMatrix_map_trace_pow (φ : S →+* T)
    (d : ℕ) (hd : 1 ≤ d)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree ≤ d)
    (v : MvPolynomial (Fin n) S) (k : ℕ) :
    (((multiplicationMatrix (by omega : 1 ≤ d + 1) r
      (fun i => (hr i).trans_lt (Nat.lt_succ_self d)) v).map φ) ^ k).trace =
        residue (d + 1) (fun i => (r i).map φ)
          ((v.map φ) ^ k * jacobian (d + 1) (fun i => (r i).map φ)) := by
  classical
  rw [← Matrix.map_pow, ← AddMonoidHom.map_trace,
    multiplicationMatrix_trace_pow d hd r hr v k,
    residue_map φ (by omega) r (fun i => (hr i).trans_lt (Nat.lt_succ_self d)),
    map_mul, map_pow, jacobian_map]

/-- Evaluating at a common zero of the normalized relations gives a root of the actual
multiplication matrix's characteristic polynomial, by Cayley–Hamilton in the quotient. -/
theorem isRoot_charpoly_multiplicationMatrix_of_aeval_eq (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) (x : Fin n → S) (hx : ∀ i, aeval x (r i) = x i ^ ell) :
    (multiplicationMatrix hell r hr v).charpoly.IsRoot (aeval x v) := by
  classical
  have hker : relationIdeal ell r ≤ RingHom.ker (aeval x).toRingHom := Ideal.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩
    change aeval x (X i ^ ell - r i) = 0
    simp only [map_sub, map_pow, aeval_X, hx, sub_self]
  let ev := Ideal.Quotient.liftₐ (relationIdeal ell r) (aeval x) fun _ h => hker h
  have hev : ev (projection ell r v) = aeval x v :=
    DFunLike.congr_fun
      (Ideal.Quotient.liftₐ_comp (relationIdeal ell r) (aeval x) fun _ h => hker h) v
  rw [Polynomial.IsRoot.def, ← Polynomial.coe_aeval_eq_eval, ← hev, Polynomial.aeval_algHom_apply,
    multiplicationMatrix, AlgHom.comp_apply, Algebra.aeval_charpoly_leftMulMatrix, map_zero]

/-- A simple characteristic root of the multiplication matrix is the value of the
multiplier at a common zero of the normalized relations over the coefficient field. -/
theorem exists_common_zero_of_rootMultiplicity_multiplicationMatrix_eq_one {K : Type*} [Field K]
    (hell : 1 ≤ ell) (r : Fin n → MvPolynomial (Fin n) K)
    (hr : ∀ i, (r i).totalDegree < ell) (v : MvPolynomial (Fin n) K) {η : K}
    (hsimple : (multiplicationMatrix hell r hr v).charpoly.rootMultiplicity η = 1) :
    ∃ x : Fin n → K, (∀ i, aeval x (r i) = x i ^ ell) ∧ aeval x v = η := by
  let A := QuotientAlgebra ell r
  let b := normalBasis hell r hr
  let : Module.Finite K A := Module.Finite.of_basis b
  let π := projection ell r
  have hchar : (multiplicationMatrix hell r hr v).charpoly =
      (Algebra.lmul K A (π v)).charpoly := by
    change (Algebra.leftMulMatrix b (π v)).charpoly = _
    rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hchar] at hsimple
  obtain ⟨χ, hχ⟩ := exists_algHom_of_rootMultiplicity_lmul_eq_one (π v) hsimple
  let x : Fin n → K := fun i => χ (π (X i))
  have hcomp : χ.comp π = aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, x]
  have heval (q : MvPolynomial (Fin n) K) : χ (π q) = aeval x q :=
    congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] K => f q) hcomp
  refine ⟨x, fun i => ?_, (heval v).symm.trans hχ⟩
  rw [← heval, ← projection_X_pow ell r i]
  simp only [map_pow, x, π]

end MvPolynomial.PurePower
