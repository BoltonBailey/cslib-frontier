/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Hessian
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations of Lorentzian Homogeneous Polynomials

Core definitions, Cauchy–Sylvester Lorentzian matrix signature, discrete M-convex supports,
iterated partial derivatives `iterPDeriv`, Euler's identity, and basic closure properties of
`IsLorentzian`.

## Main definitions

* `Cslib.Lorentzian.HasAtMostOnePosEig`: Cauchy–Sylvester Lorentzian signature on real symmetric
  matrices.
* `Cslib.Lorentzian.IsMConvexSupport`: Murota's discrete-polymatroid exchange axiom on supports.
* `Cslib.Lorentzian.IsAllPosCoeff`, `Cslib.Lorentzian.iterPDeriv`, `Cslib.Lorentzian.posOrthant`,
  `Cslib.Lorentzian.dirDeriv`, `Cslib.Lorentzian.bivHomog`.
* `Cslib.Lorentzian.IsStrictlyLorentzian`, `Cslib.Lorentzian.IsLorentzian`,
  `Cslib.Lorentzian.IsStronglyLogConcave`, `Cslib.Lorentzian.InStrictLorentzianClosure`.

## Main results

* `Cslib.Lorentzian.HasAtMostOnePosEig.transpose_mul`,
  `Cslib.Lorentzian.HasAtMostOnePosEig.sub_of_quad_nonneg`,
  `Cslib.Lorentzian.HasAtMostOnePosEig.strict_sub_of_quad_pos`,
  `Cslib.Lorentzian.hasAtMostOnePosEig_of_tendsto`.
* `Cslib.Lorentzian.coeff_iterPDeriv`, `Cslib.Lorentzian.iterPDeriv_zero`,
  `Cslib.Lorentzian.iterPDeriv_single`, `Cslib.Lorentzian.iterPDeriv_add_single`,
  `Cslib.Lorentzian.iterPDeriv_add`, `Cslib.Lorentzian.iterPDeriv_pderiv`,
  `Cslib.Lorentzian.iterPDeriv_zero_poly`, `Cslib.Lorentzian.isHomogeneous_iterPDeriv`.
* `Cslib.Lorentzian.IsLorentzian.zero`, `Cslib.Lorentzian.IsStrictlyLorentzian.isLorentzian`,
  `Cslib.Lorentzian.IsLorentzian.pderiv`, `Cslib.Lorentzian.IsLorentzian.iterPDeriv`.

## Implementation notes

Multi-condition predicates (`HasAtMostOnePosEig`, `IsAllPosCoeff`, `IsLorentzian`,
`IsStronglyLogConcave`, `InStrictLorentzianClosure`) are packaged as `Prop`-valued structures with
named fields to avoid positional projection chains. `iterPDeriv` is defined via a fixed fold over
`Fintype.equivFin σ` and immediately characterized coefficientwise by `coeff_iterPDeriv`, which
makes all algebraic identities order-independent.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open scoped BigOperators

/-! ### Cauchy–Sylvester Lorentzian Signature & Discrete M-Convexity -/

section Signature

variable {σ : Type*} [Fintype σ]

/-- A real symmetric matrix `H` has **at most one positive eigenvalue** (Cauchy–Sylvester form):
it is symmetric and satisfies the reverse Cauchy–Schwarz inequality whenever `uᵀ H u > 0`. -/
structure HasAtMostOnePosEig (H : Matrix σ σ ℝ) : Prop where
  /-- The matrix `H` is symmetric. -/
  isSymm : H.IsSymm
  /-- Reverse Cauchy–Schwarz inequality on directions with positive quadratic form. -/
  cauchy_sylvester : ∀ u v : σ → ℝ,
    0 < dotProduct u (H.mulVec u) →
      dotProduct u (H.mulVec u) * dotProduct v (H.mulVec v) ≤ (dotProduct u (H.mulVec v)) ^ 2

/-- Symmetry of the bilinear form `u ↦ v ↦ uᵀ H v` for a symmetric matrix `H`. -/
lemma dotProduct_mulVec_symm {H : Matrix σ σ ℝ} (hH : H.IsSymm) (u v : σ → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm]

/-- Bilinear expansion of `xᵀ H (a • y - b • z)`. -/
private lemma dotProduct_mulVec_smul_sub {H : Matrix σ σ ℝ} (x y z : σ → ℝ) (a b : ℝ) :
    dotProduct x (H.mulVec (a • y - b • z)) =
      a * dotProduct x (H.mulVec y) - b * dotProduct x (H.mulVec z) := by
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Quadratic expansion of `(a • y - b • z)ᵀ H (a • y - b • z)` for a symmetric matrix `H`. -/
private lemma quad_smul_sub {H : Matrix σ σ ℝ} (hH : H.IsSymm) (y z : σ → ℝ) (a b : ℝ) :
    dotProduct (a • y - b • z) (H.mulVec (a • y - b • z)) =
      a ^ 2 * dotProduct y (H.mulVec y) - 2 * a * b * dotProduct y (H.mulVec z) +
        b ^ 2 * dotProduct z (H.mulVec z) := by
  simp only [dotProduct_mulVec_smul_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_mulVec_symm hH z y]
  ring

/-- Quadratic expansion of `(v + t • u)ᵀ H (v + t • u)` for a symmetric matrix `H`. -/
lemma quad_add_smul {H : Matrix σ σ ℝ} (hH : H.IsSymm) (u v : σ → ℝ) (t : ℝ) :
    dotProduct (v + t • u) (H.mulVec (v + t • u)) =
      t ^ 2 * dotProduct u (H.mulVec u) +
        2 * t * dotProduct u (H.mulVec v) + dotProduct v (H.mulVec v) := by
  have h := quad_smul_sub hH v u 1 (-t)
  simp only [one_smul, neg_smul, sub_neg_eq_add, dotProduct_mulVec_symm hH v u] at h
  linarith

/-- A symmetric matrix that is negative semidefinite on the `H`-orthogonal complement of some
vector `w` has at most one positive eigenvalue. -/
lemma hasAtMostOnePosEig_of_orth_nonpos {H : Matrix σ σ ℝ} (hH : H.IsSymm) {w : σ → ℝ}
    (horth : ∀ y : σ → ℝ, dotProduct w (H.mulVec y) = 0 → dotProduct y (H.mulVec y) ≤ 0) :
    HasAtMostOnePosEig H := by
  refine ⟨hH, fun u v hu => ?_⟩
  set α := dotProduct u (H.mulVec u)
  set γ := dotProduct u (H.mulVec v)
  let z : σ → ℝ := α • v - γ • u
  have huz : dotProduct u (H.mulVec z) = 0 := by
    rw [dotProduct_mulVec_smul_sub]
    ring
  have hzz : dotProduct z (H.mulVec z) ≤ 0 := by
    by_cases hwz : dotProduct w (H.mulVec z) = 0
    · exact horth z hwz
    · set β := dotProduct w (H.mulVec z)
      set δ := dotProduct w (H.mulVec u)
      have hwy : dotProduct w (H.mulVec (β • u - δ • z)) = 0 := by
        rw [dotProduct_mulVec_smul_sub]
        ring
      have hyy := horth (β • u - δ • z) hwy
      rw [quad_smul_sub hH u z β δ, huz] at hyy
      nlinarith [mul_pos (sq_pos_of_ne_zero hwz) hu, sq_nonneg δ]
  rw [quad_smul_sub hH v u α γ, dotProduct_mulVec_symm hH v u] at hzz
  nlinarith

/-- Nonnegative scalar multiples preserve `HasAtMostOnePosEig`. -/
lemma hasAtMostOnePosEig_smul {H : Matrix σ σ ℝ} (hH : HasAtMostOnePosEig H)
    {c : ℝ} (hc : 0 ≤ c) : HasAtMostOnePosEig (c • H) := by
  refine ⟨by rw [Matrix.IsSymm, transpose_smul, hH.isSymm.eq], fun u v hu => ?_⟩
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at hu ⊢
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp only [zero_mul, lt_self_iff_false] at hu
  · nlinarith [hH.cauchy_sylvester u v (pos_of_mul_pos_right hu hc), sq_nonneg c]

/-- The zero matrix trivially has at most one positive eigenvalue. -/
lemma hasAtMostOnePosEig_zero : HasAtMostOnePosEig (0 : Matrix σ σ ℝ) := by
  refine ⟨Matrix.isSymm_zero, fun u _ hu => ?_⟩
  simp only [zero_mulVec, dotProduct_zero, lt_self_iff_false] at hu

/-- Congruence invariance `Aᵀ H A` of Lorentzian matrix signature. -/
theorem HasAtMostOnePosEig.transpose_mul {τ : Type*} [Fintype τ]
    {H : Matrix σ σ ℝ} (hH : HasAtMostOnePosEig H) (A : Matrix σ τ ℝ) :
    HasAtMostOnePosEig (A.transpose * H * A) := by
  have hsym : (Aᵀ * H * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hH.isSymm.eq, Matrix.mul_assoc]
  have hquad (x y : τ → ℝ) :
      dotProduct x ((Aᵀ * H * A).mulVec y) = dotProduct (A.mulVec x) (H.mulVec (A.mulVec y)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨hsym, fun u v hu => ?_⟩
  rw [hquad u u, hquad v v, hquad u v]
  exact hH.cauchy_sylvester (A.mulVec u) (A.mulVec v) (hquad u u ▸ hu)

private lemma HasAtMostOnePosEig.quad_add_proj_nonpos {K : Matrix σ σ ℝ}
    (hK : HasAtMostOnePosEig K) {u v : σ → ℝ} (huK : 0 < dotProduct u (K.mulVec u)) :
    dotProduct (v + (-(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)) • u)
      (K.mulVec (v + (-(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)) • u)) ≤ 0 := by
  set t₀ := -(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)
  rw [quad_add_smul hK.isSymm u v t₀]
  have hcs := hK.cauchy_sylvester u v huK
  have hcalc : t₀ ^ 2 * dotProduct u (K.mulVec u) +
      2 * t₀ * dotProduct u (K.mulVec v) + dotProduct v (K.mulVec v) =
      (dotProduct u (K.mulVec u) * dotProduct v (K.mulVec v) -
        (dotProduct u (K.mulVec v)) ^ 2) / dotProduct u (K.mulVec u) := by
    dsimp only [t₀]
    field_simp [huK.ne']
    ring
  rw [hcalc]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) huK.le

private lemma quad_sub_mulVec (K E : Matrix σ σ ℝ) (x : σ → ℝ) :
    dotProduct x ((K - E).mulVec x) = dotProduct x (K.mulVec x) - dotProduct x (E.mulVec x) := by
  simp only [sub_mulVec, dotProduct_sub]

/-- Subtracting a positive semidefinite quadratic form preserves Lorentzian signature. -/
theorem HasAtMostOnePosEig.sub_of_quad_nonneg
    {K E : Matrix σ σ ℝ} (hK : HasAtMostOnePosEig K) (hEsym : E.IsSymm)
    (hE : ∀ v : σ → ℝ, 0 ≤ dotProduct v (E.mulVec v)) :
    HasAtMostOnePosEig (K - E) := by
  have hsym : (K - E).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hK.isSymm.eq, hEsym.eq]
  refine ⟨hsym, fun u v hu => ?_⟩
  have huK : 0 < dotProduct u (K.mulVec u) := by linarith [quad_sub_mulVec K E u, hE u]
  set t₀ := -(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)
  have hwH : dotProduct (v + t₀ • u) ((K - E).mulVec (v + t₀ • u)) ≤ 0 := by
    linarith [quad_sub_mulVec K E (v + t₀ • u), hK.quad_add_proj_nonpos (v := v) huK,
      hE (v + t₀ • u)]
  rw [quad_add_smul hsym u v t₀] at hwH
  nlinarith [sq_nonneg (t₀ * dotProduct u ((K - E).mulVec u) + dotProduct u ((K - E).mulVec v))]

/-- Subtracting a strictly positive definite quadratic form yields strict Lorentzian signature. -/
theorem HasAtMostOnePosEig.strict_sub_of_quad_pos
    {K E : Matrix σ σ ℝ} (hK : HasAtMostOnePosEig K) (hEsym : E.IsSymm)
    (hE : ∀ v : σ → ℝ, v ≠ 0 → 0 < dotProduct v (E.mulVec v))
    {u v : σ → ℝ} (hu : 0 < dotProduct u ((K - E).mulVec u)) (huv : ∀ c : ℝ, v ≠ c • u) :
    dotProduct u ((K - E).mulVec u) * dotProduct v ((K - E).mulVec v) <
      (dotProduct u ((K - E).mulVec v)) ^ 2 := by
  have hsym : (K - E).IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, hK.isSymm.eq, hEsym.eq]
  have hEu : 0 ≤ dotProduct u (E.mulVec u) := by
    rcases eq_or_ne u 0 with rfl | h0
    · simp only [mulVec_zero, dotProduct_zero, le_refl]
    · exact (hE u h0).le
  have huK : 0 < dotProduct u (K.mulVec u) := by linarith [quad_sub_mulVec K E u]
  set t₀ := -(dotProduct u (K.mulVec v)) / dotProduct u (K.mulVec u)
  have hw_ne : v + t₀ • u ≠ 0 := fun h => huv (-t₀) <| by
    rw [neg_smul, eq_neg_of_add_eq_zero_left h]
  have hwH : dotProduct (v + t₀ • u) ((K - E).mulVec (v + t₀ • u)) < 0 := by
    linarith [quad_sub_mulVec K E (v + t₀ • u), hK.quad_add_proj_nonpos (v := v) huK, hE _ hw_ne]
  rw [quad_add_smul hsym u v t₀] at hwH
  nlinarith [sq_nonneg (t₀ * dotProduct u ((K - E).mulVec u) + dotProduct u ((K - E).mulVec v))]

/-- Pointwise limit closure of `HasAtMostOnePosEig`. -/
theorem hasAtMostOnePosEig_of_tendsto
    {seq : ℕ → Matrix σ σ ℝ} {H : Matrix σ σ ℝ}
    (hseq : ∀ k, HasAtMostOnePosEig (seq k))
    (hlim : ∀ i j, Filter.Tendsto (fun k => seq k i j) Filter.atTop (nhds (H i j))) :
    HasAtMostOnePosEig H := by
  classical
  have hsym : H.IsSymm := Matrix.ext fun i j => tendsto_nhds_unique (hlim j i) <|
    (hlim i j).congr fun k => (hseq k).isSymm.apply i j |>.symm
  have hdot (u v : σ → ℝ) :
      Filter.Tendsto (fun k => dotProduct u ((seq k).mulVec v))
        Filter.atTop (nhds (dotProduct u (H.mulVec v))) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      Filter.Tendsto.const_mul (u i) <|
        tendsto_finsetSum Finset.univ fun j _ => (hlim i j).mul_const (v j)
  refine ⟨hsym, fun u v hu => le_of_tendsto_of_tendsto ((hdot u u).mul (hdot v v))
    ((hdot u v).pow 2) <| ((hdot u u).eventually (lt_mem_nhds hu)).mono fun k hk =>
      (hseq k).cauchy_sylvester u v hk⟩

end Signature

/-- **Discrete-polymatroid M-convexity** (Murota exchange axiom) on multi-index supports. -/
@[expose] def IsMConvexSupport {σ : Type*} (S : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, ∀ i : σ, β i < α i →
    ∃ j : σ, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S

/-! ### Core Definitions: Strictly Lorentzian, Lorentzian & Strongly Log-Concave Polynomials -/

/-- The positive orthant `ℝ_{>0}^σ`. -/
@[expose] def posOrthant (σ : Type*) : Set (σ → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- The positive orthant `posOrthant σ` is convex. -/
lemma convex_posOrthant (σ : Type*) : Convex ℝ (posOrthant σ) := by
  intro x hx y hy a b ha hb hab i
  simp only [posOrthant, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | hap
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]
    exact hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos hap (hx i)) (mul_nonneg hb (hy i).le)

section CoreDefs

variable {σ : Type*} [Fintype σ]

/-- Degree-`d` homogeneity with strictly positive coefficients on every degree-`d` monomial. -/
structure IsAllPosCoeff (d : ℕ) (P : MvPolynomial σ ℝ) : Prop where
  /-- `P` is homogeneous of degree `d`. -/
  isHomogeneous : P.IsHomogeneous d
  /-- Every monomial of total degree `d` has strictly positive coefficient. -/
  coeff_pos : ∀ α : σ →₀ ℕ, (∑ i : σ, α i) = d → 0 < P.coeff α

open scoped Classical in
/-- Iterated partial derivative `∂^α P = (∏_i ∂_i^{α_i}) P` along `α : σ →₀ ℕ`. -/
noncomputable def iterPDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  let e := (Fintype.equivFin σ).symm
  (List.finRange (Fintype.card σ)).foldr
    (fun k Q => (MvPolynomial.pderiv (e k))^[α (e k)] Q) P

/-- Inductive definition of **strictly Lorentzian** degree-`d` polynomials (Brändén–Huh 2020). -/
@[expose] def IsStrictlyLorentzian : ℕ → MvPolynomial σ ℝ → Prop
  | 0, P => IsAllPosCoeff 0 P
  | 1, P => IsAllPosCoeff 1 P
  | 2, P => IsAllPosCoeff 2 P ∧
      ∀ u v : σ → ℝ, 0 < dotProduct u ((MvPolynomial.hessian 0 P).mulVec u) →
        (∀ c : ℝ, v ≠ c • u) →
        dotProduct u ((MvPolynomial.hessian 0 P).mulVec u) *
            dotProduct v ((MvPolynomial.hessian 0 P).mulVec v) <
          (dotProduct u ((MvPolynomial.hessian 0 P).mulVec v)) ^ 2
  | d + 3, P => IsAllPosCoeff (d + 3) P ∧
      ∀ i : σ, IsStrictlyLorentzian (d + 2) (MvPolynomial.pderiv i P)

/-- **Lorentzian** degree-`d` homogeneous polynomial (Brändén–Huh 2020, Theorem 2.25). -/
structure IsLorentzian (d : ℕ) (P : MvPolynomial σ ℝ) : Prop where
  /-- `P` is homogeneous of degree `d`. -/
  isHomogeneous : P.IsHomogeneous d
  /-- All coefficients of `P` are nonnegative. -/
  coeff_nonneg : ∀ α, 0 ≤ P.coeff α
  /-- The support of `P` is M-convex (discrete polymatroid exchange property). -/
  mConvexSupport : IsMConvexSupport P.support
  /-- Every `(d - 2)`-th iterated partial derivative has a Lorentzian Hessian. -/
  hessian_hasAtMostOnePosEig : ∀ α : σ →₀ ℕ, (∑ i : σ, α i) + 2 = d →
    HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv α P))

/-- **Gurvits strong log-concavity** on `posOrthant σ` (Gurvits 2009; Brändén–Huh 2020). -/
structure IsStronglyLogConcave (d : ℕ) (P : MvPolynomial σ ℝ) : Prop where
  /-- `P` is homogeneous of degree `d`. -/
  isHomogeneous : P.IsHomogeneous d
  /-- All coefficients of `P` are nonnegative. -/
  coeff_nonneg : ∀ α, 0 ≤ P.coeff α
  /-- Every iterated partial derivative is either zero or log-concave on the positive orthant. -/
  concaveOn_log_iterPDeriv : ∀ α : σ →₀ ℕ,
    iterPDeriv α P = 0 ∨
      ConcaveOn ℝ (posOrthant σ) (fun x => Real.log (MvPolynomial.eval x (iterPDeriv α P)))

/-- Coefficientwise membership in the topological closure of `IsStrictlyLorentzian d`. -/
structure InStrictLorentzianClosure (d : ℕ) (P : MvPolynomial σ ℝ) : Prop where
  /-- `P` is homogeneous of degree `d`. -/
  isHomogeneous : P.IsHomogeneous d
  /-- Witness sequence of strictly Lorentzian polynomials converging coefficientwise to `P`. -/
  exists_seq : ∃ seq : ℕ → MvPolynomial σ ℝ,
    (∀ k, IsStrictlyLorentzian d (seq k)) ∧
    ∀ α : σ →₀ ℕ, Filter.Tendsto (fun k => (seq k).coeff α) Filter.atTop (nhds (P.coeff α))

/-- Directional derivative `∂_w P = ∑ i, w_i ∂_i P`. -/
@[expose] noncomputable def dirDeriv (w : σ → ℝ) (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i : σ, MvPolynomial.C (w i) * MvPolynomial.pderiv i P

end CoreDefs

/-- Bivariate homogenization `∑_{k = 0}^d a k * X 0 ^ (d - k) * X 1 ^ k`. -/
@[expose] noncomputable def bivHomog (d : ℕ) (a : ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (d - k) * MvPolynomial.X 1 ^ k

/-! ### Finsupp Multi-Index & Partial Derivative Helpers -/

section Helpers

variable {σ : Type*}

/-- Unit-weight `Finsupp.weight` equals the total coordinate sum over a `Fintype`. -/
lemma finsupp_weight_one_eq_sum [Fintype σ] (α : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) α = ∑ i : σ, α i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

/-- A multi-index with coordinate sum `0` is `0`. -/
lemma finsupp_eq_zero_of_sum_eq_zero [Fintype σ] {α : σ →₀ ℕ}
    (hα : ∑ i : σ, α i = 0) : α = 0 :=
  Finsupp.ext fun i => Finset.sum_eq_zero_iff.mp hα i (Finset.mem_univ i)

/-- A positive coordinate `α i > 0` gives `Finsupp.single i 1 ≤ α`. -/
lemma finsupp_single_le_of_pos {α : σ →₀ ℕ} {i : σ} (hi : 0 < α i) :
    Finsupp.single i (1 : ℕ) ≤ α := by
  classical
  intro k
  grind

/-- Adding a basis vector `Finsupp.single i 1` increases the total degree by `1`. -/
@[scoped grind =]
lemma finsupp_sum_add_single [Fintype σ] (α : σ →₀ ℕ) (i : σ) :
    ∑ j : σ, (α + Finsupp.single i (1 : ℕ)) j = (∑ j : σ, α j) + 1 := by
  classical
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

/-- Subtracting a unit basis vector `Finsupp.single i 1` from a positive coordinate decreases the
total coordinate sum by `1`. -/
lemma finsupp_sum_sub_single [Fintype σ] {α : σ →₀ ℕ} {i : σ} (hi : 0 < α i) :
    ∑ j : σ, (α - Finsupp.single i (1 : ℕ)) j + 1 = ∑ j : σ, α j := by
  rw [← finsupp_sum_add_single, tsub_add_cancel_of_le (finsupp_single_le_of_pos hi)]

/-- Commuting an M-convex exchange step `· - e_i + e_j` past adding a basis vector `e_k` when
`0 < α i`. -/
lemma finsupp_add_single_sub_add_single {α : σ →₀ ℕ} {i j k : σ} (hi : 0 < α i) :
    α + Finsupp.single k (1 : ℕ) - Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
      α - Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) + Finsupp.single k (1 : ℕ) := by
  classical
  ext m
  simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

/-- Every monomial in the support of a degree-`d` homogeneous polynomial has coordinate sum `d`. -/
lemma sum_eq_of_mem_support [Fintype σ] {d : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous d) {α : σ →₀ ℕ} (hα : α ∈ P.support) :
    ∑ i : σ, α i = d :=
  (finsupp_weight_one_eq_sum α).symm.trans (hP (MvPolynomial.mem_support_iff.mp hα))

/-- Induction on `σ →₀ ℕ` by adding unit basis vectors `Finsupp.single i 1`. -/
lemma finsupp_induction_single_one {p : (σ →₀ ℕ) → Prop}
    (h0 : p 0) (hstep : ∀ α i, p α → p (α + Finsupp.single i 1)) (α : σ →₀ ℕ) : p α := by
  induction α using Finsupp.induction with
  | zero => exact h0
  | single_add i k f _ _ ih =>
    suffices ∀ m : ℕ, p (Finsupp.single i m + f) from this k
    intro m
    induction m with
    | zero => simpa only [Finsupp.single_zero, zero_add] using ih
    | succ m ihm =>
      have h1 : Finsupp.single i (m + 1) + f = (Finsupp.single i m + f) + Finsupp.single i 1 := by
        rw [Finsupp.single_add]
        abel
      rw [h1]
      exact hstep _ i ihm

/-- Support characterization for partial derivatives over `ℝ`. -/
lemma mem_support_pderiv_iff {P : MvPolynomial σ ℝ} (i : σ) (γ : σ →₀ ℕ) :
    γ ∈ (MvPolynomial.pderiv i P).support ↔ γ + Finsupp.single i (1 : ℕ) ∈ P.support := by
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, ne_eq, mul_eq_zero, not_or]
  exact ⟨And.left, fun h => ⟨h, by positivity⟩⟩

/-- Any multi-index of total degree `m + 1` decomposes by peeling off one unit coordinate. -/
lemma finsupp_exists_sub_single [Fintype σ] {α : σ →₀ ℕ} {m : ℕ}
    (hα : ∑ i : σ, α i = m + 1) :
    ∃ i : σ, α = (α - Finsupp.single i (1 : ℕ)) + Finsupp.single i (1 : ℕ) ∧
      ∑ j : σ, (α - Finsupp.single i (1 : ℕ)) j = m := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j : σ, α j ≠ 0)
  have hi' := Nat.pos_of_ne_zero hi
  have hsub := finsupp_sum_sub_single hi'
  exact ⟨i, (tsub_add_cancel_of_le (finsupp_single_le_of_pos hi')).symm, by omega⟩

/-- A degree-`1` multi-index nonzero at `j` equals `Finsupp.single j 1`. -/
lemma finsupp_eq_single_of_sum_eq_one [Fintype σ] {α : σ →₀ ℕ}
    (hα : ∑ i : σ, α i = 1) {j : σ} (hj : α j ≠ 0) :
    α = Finsupp.single j (1 : ℕ) := by
  classical
  have hle : α j ≤ 1 := hα ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  ext k
  by_cases hk : k = j
  · subst hk
    simp only [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hk]
    have hpair : α j + α k ≤ 1 := by
      rw [← hα, ← Finset.sum_pair (Ne.symm hk)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    omega

/-- Coefficients of a degree-`d` homogeneous polynomial vanish off total degree `d`. -/
lemma isHomogeneous_coeff_eq_zero [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) {α : σ →₀ ℕ}
    (hα : (∑ i : σ, α i) ≠ d) : P.coeff α = 0 := by
  by_contra hc
  exact hα ((finsupp_weight_one_eq_sum α).symm.trans (hP hc))

/-- Partial derivatives lower homogeneity degree by `1`. -/
lemma isHomogeneous_pderiv [Finite σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous (d + 1)) (i : σ) :
    (MvPolynomial.pderiv i P).IsHomogeneous d := by
  classical
  have := Fintype.ofFinite σ
  intro α hα
  have hdeg := sum_eq_of_mem_support hP ((mem_support_pderiv_iff i α).mp (mem_support_iff.mpr hα))
  grind [finsupp_weight_one_eq_sum]

/-- Partial derivatives preserve coefficient nonnegativity. -/
lemma isNonnegCoeff_pderiv {P : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (i : σ) : ∀ α, 0 ≤ (MvPolynomial.pderiv i P).coeff α := fun α => by
  rw [MvPolynomial.coeff_pderiv]
  exact mul_nonneg (hP _) (by positivity)

/-- Every polynomial with strictly positive degree-`d` coefficients has nonnegative coefficients. -/
lemma IsAllPosCoeff.coeff_nonneg [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d P) : ∀ α, 0 ≤ P.coeff α := fun α => by
  by_cases h : (∑ i : σ, α i) = d
  · exact (hP.coeff_pos α h).le
  · rw [isHomogeneous_coeff_eq_zero hP.isHomogeneous h]

/-- Partial derivatives preserve strict positivity of all top-degree coefficients. -/
lemma IsAllPosCoeff.pderiv [Fintype σ] {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff (d + 1) P) (i : σ) :
    IsAllPosCoeff d (MvPolynomial.pderiv i P) := by
  classical
  refine ⟨isHomogeneous_pderiv hP.isHomogeneous i, fun α hα => ?_⟩
  rw [MvPolynomial.coeff_pderiv]
  exact mul_pos (hP.coeff_pos _ (by grind)) (by positivity)

end Helpers

/-! ### Iterated Partial Derivatives (`iterPDeriv`) -/

section IterPDeriv

variable {σ : Type*}

private lemma factorial_div_mul_succ (a b : ℕ) :
    ((a + 1 + b).factorial / (a + 1).factorial) * (a + 1) =
      (a + (b + 1)).factorial / a.factorial := by
  have hdvd : (a + 1).factorial ∣ (a + 1 + b).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  rw [mul_comm, ← Nat.mul_div_assoc _ hdvd, show a + 1 + b = a + (b + 1) by omega,
    Nat.factorial_succ a, Nat.mul_div_mul_left _ _ (Nat.succ_pos _)]

private lemma coeff_pderiv_iterate (i : σ) (k : ℕ)
    (P : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    ((MvPolynomial.pderiv i)^[k] P).coeff β =
      P.coeff (β + Finsupp.single i k) *
        (((β i + k).factorial / (β i).factorial : ℕ) : ℝ) := by
  induction k generalizing P β with
  | zero => simp [Nat.div_self (Nat.factorial_pos _)]
  | succ k ih =>
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih,
      show β + Finsupp.single i 1 + Finsupp.single i k = β + Finsupp.single i (k + 1) by
        rw [add_assoc, ← Finsupp.single_add, add_comm 1 k], mul_assoc]
    congr 1
    simp only [add_apply, Finsupp.single_eq_same]
    exact_mod_cast factorial_div_mul_succ (β i) k

private lemma foldr_pderiv_coeff [DecidableEq σ] (α : σ →₀ ℕ)
    (l : List σ) (hl : l.Nodup) (P : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    (l.foldr (fun i Q => (MvPolynomial.pderiv i)^[α i] Q) P).coeff β =
      P.coeff (β + ∑ i ∈ l.toFinset, Finsupp.single i (α i)) *
        ∏ i ∈ l.toFinset, (((β i + α i).factorial / (β i).factorial : ℕ) : ℝ) := by
  induction l generalizing β with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, coeff_pderiv_iterate, ih hl.2]
    have ha_not : a ∉ tl.toFinset := by simpa only [List.mem_toFinset] using hl.1
    rw [List.toFinset_cons, Finset.sum_insert ha_not, Finset.prod_insert ha_not,
      add_assoc, add_comm (Finsupp.single a (α a)), ← add_assoc, mul_assoc]
    congr 1
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha_not (h ▸ hi)
    rw [add_apply, Finsupp.single_eq_of_ne hne, add_zero]

variable [Fintype σ]

/-- Coefficient formula for the iterated partial derivative `iterPDeriv α P`. -/
theorem coeff_iterPDeriv
    (α : σ →₀ ℕ) (P : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    (iterPDeriv α P).coeff β =
      P.coeff (β + α) *
        ∏ i : σ, (((β i + α i).factorial / (β i).factorial : ℕ) : ℝ) := by
  classical
  dsimp only [iterPDeriv]
  set e := (Fintype.equivFin σ).symm
  rw [← List.foldr_map (g := fun i Q => (MvPolynomial.pderiv i)^[α i] Q) (f := e),
    foldr_pderiv_coeff α _ ((List.nodup_finRange _).map e.injective) P β]
  have hfin : ((List.finRange (Fintype.card σ)).map e).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨e.symm i, List.mem_finRange _, e.apply_symm_apply i⟩)
  rw [hfin, Finsupp.univ_sum_single α]

/-- Zero-order iterated partial derivative is the identity. -/
@[simp] theorem iterPDeriv_zero (P : MvPolynomial σ ℝ) :
    iterPDeriv 0 P = P := by
  ext β
  rw [coeff_iterPDeriv]
  simp [Nat.div_self (Nat.factorial_pos _)]

/-- Adding a single coordinate to `α` differentiates `iterPDeriv α P` once in that coordinate. -/
theorem iterPDeriv_add_single (α : σ →₀ ℕ) (i : σ) (P : MvPolynomial σ ℝ) :
    iterPDeriv (α + Finsupp.single i 1) P = MvPolynomial.pderiv i (iterPDeriv α P) := by
  classical
  ext β
  rw [coeff_iterPDeriv, MvPolynomial.coeff_pderiv, coeff_iterPDeriv, mul_assoc,
    show β + (α + Finsupp.single i 1) = β + Finsupp.single i 1 + α by abel]
  congr 1
  have hrest : (∏ j ∈ Finset.univ.erase i,
      (((β j + (α + Finsupp.single i (1 : ℕ)) j).factorial / (β j).factorial : ℕ) : ℝ)) =
      ∏ j ∈ Finset.univ.erase i,
      ((((β + Finsupp.single i (1 : ℕ)) j + α j).factorial /
        ((β + Finsupp.single i (1 : ℕ)) j).factorial : ℕ) : ℝ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne := Finset.ne_of_mem_erase hj
    simp only [add_apply, Finsupp.single_eq_of_ne hne, add_zero]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hrest,
    mul_comm _ ((β i : ℝ) + 1), ← mul_assoc]
  congr 1
  simp only [add_apply, Finsupp.single_eq_same]
  rw [mul_comm]
  exact_mod_cast (factorial_div_mul_succ (β i) (α i)).symm

/-- First-order iterated partial derivative along a basis vector equals `MvPolynomial.pderiv`. -/
theorem iterPDeriv_single (i : σ) (P : MvPolynomial σ ℝ) :
    iterPDeriv (Finsupp.single i 1) P = MvPolynomial.pderiv i P := by
  rw [← zero_add (Finsupp.single i 1), iterPDeriv_add_single, iterPDeriv_zero]

/-- Composition law `∂^(α + β) P = ∂^β (∂^α P)` for iterated partial derivatives. -/
theorem iterPDeriv_add (α β : σ →₀ ℕ) (P : MvPolynomial σ ℝ) :
    iterPDeriv (α + β) P = iterPDeriv β (iterPDeriv α P) :=
  finsupp_induction_single_one (p := fun β => iterPDeriv (α + β) P = iterPDeriv β (iterPDeriv α P))
    (by rw [add_zero, iterPDeriv_zero])
    (fun γ i ih => by rw [← add_assoc, iterPDeriv_add_single, iterPDeriv_add_single, ih]) β

/-- Iterated partial derivatives commute with single partial derivatives. -/
theorem iterPDeriv_pderiv (α : σ →₀ ℕ) (i : σ) (P : MvPolynomial σ ℝ) :
    iterPDeriv α (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (iterPDeriv α P) := by
  rw [← iterPDeriv_single, ← iterPDeriv_add, add_comm, iterPDeriv_add_single]

/-- Iterated partial derivative of the zero polynomial is zero. -/
@[simp] theorem iterPDeriv_zero_poly (α : σ →₀ ℕ) :
    iterPDeriv α (0 : MvPolynomial σ ℝ) = 0 := by
  ext β
  simp [coeff_iterPDeriv]

/-- An iterated partial derivative of order `≤ d` of a degree-`d` homogeneous polynomial is
homogeneous of degree `d - ∑ i, α i`. -/
theorem isHomogeneous_iterPDeriv {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d)
    (α : σ →₀ ℕ) (hα : (∑ i : σ, α i) ≤ d) :
    (iterPDeriv α P).IsHomogeneous (d - ∑ i : σ, α i) := by
  intro β hβ
  rw [coeff_iterPDeriv] at hβ
  have hdeg := hP (left_ne_zero_of_mul hβ)
  rw [finsupp_weight_one_eq_sum] at hdeg ⊢
  simp only [add_apply, Finset.sum_add_distrib] at hdeg
  omega

/-- Any iterated partial derivative of order strictly exceeding the homogeneity degree vanishes. -/
lemma iterPDeriv_eq_zero_of_lt {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d)
    {α : σ →₀ ℕ} (hα : d < ∑ i : σ, α i) : iterPDeriv α P = 0 := by
  ext β
  have hne : ∑ i : σ, (β + α) i ≠ d := by
    simp only [add_apply, Finset.sum_add_distrib]
    omega
  rw [coeff_iterPDeriv, isHomogeneous_coeff_eq_zero hP hne, zero_mul]
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]

/-- Iterated partial derivatives preserve coefficient nonnegativity. -/
lemma isNonnegCoeff_iterPDeriv {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α)
    (α : σ →₀ ℕ) : ∀ β, 0 ≤ (iterPDeriv α P).coeff β := fun β => by
  rw [coeff_iterPDeriv]
  exact mul_nonneg (hP _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Entrywise coefficient formula for the Hessian at `0` of `iterPDeriv γ P`. -/
lemma hessian_iterPDeriv_zero_entry (γ : σ →₀ ℕ) (P : MvPolynomial σ ℝ) (i j : σ) :
    MvPolynomial.hessian 0 (iterPDeriv γ P) i j =
      P.coeff (γ + Finsupp.single i 1 + Finsupp.single j 1) *
        ∏ k : σ, (((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) k).factorial : ℝ) := by
  have h1 : MvPolynomial.hessian 0 (iterPDeriv γ P) i j =
      (iterPDeriv (γ + Finsupp.single i 1 + Finsupp.single j 1) P).coeff 0 := by
    simp only [MvPolynomial.hessian, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      iterPDeriv_add_single, MvPolynomial.pderiv_comm]
  rw [h1, coeff_iterPDeriv]
  simp only [zero_add, FunLike.coe_zero, Pi.zero_apply, Nat.factorial_zero, Nat.div_one]

end IterPDeriv

/-! ### Euler Identity, Evaluation & Hessian Lemmas -/

section Calculus

variable {σ : Type*}

/-- A nonzero polynomial with nonnegative coefficients is strictly positive on `posOrthant σ`. -/
lemma eval_pos_of_nonneg_ne_zero {P : MvPolynomial σ ℝ} (hnn : ∀ α, 0 ≤ P.coeff α) (hne : P ≠ 0)
    {x : σ → ℝ} (hx : x ∈ posOrthant σ) : 0 < MvPolynomial.eval x P := by
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hne
  have hc0 : 0 < P.coeff α₀ :=
    lt_of_le_of_ne (hnn α₀) (Ne.symm (MvPolynomial.mem_support_iff.mp hα₀))
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_pos' (fun α _ => ?_) ⟨α₀, hα₀, ?_⟩
  · exact mul_nonneg (hnn α) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i).le _)
  · exact mul_pos hc0 (Finset.prod_pos fun i _ => pow_pos (hx i) _)

/-- Euler's homogeneous function identity `∑ i, x_i ∂_i P(x) = d P(x)`. -/
lemma euler_identity [Fintype σ] {d : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous d) (x : σ → ℝ) :
    ∑ i : σ, x i * MvPolynomial.eval x (MvPolynomial.pderiv i P) =
      (d : ℝ) * MvPolynomial.eval x P := by
  classical
  have hpoly : ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i P =
      MvPolynomial.C (d : ℝ) * P := by
    ext α
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    have hterm (i : σ) : (MvPolynomial.X i * MvPolynomial.pderiv i P).coeff α =
        (α i : ℝ) * P.coeff α := by
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hmem
      · have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le (finsupp_single_le_of_pos hpos),
          Finsupp.tsub_apply, Finsupp.single_eq_same, mul_comm]
        congr 1
        exact_mod_cast Nat.sub_add_cancel hpos
      · simp [Finsupp.notMem_support_iff.mp hmem]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    by_cases hc : P.coeff α = 0
    · simp only [hc, mul_zero]
    · rw [← Nat.cast_sum, sum_eq_of_mem_support hP (MvPolynomial.mem_support_iff.mpr hc)]
  simpa only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] using
    congrArg (MvPolynomial.eval x) hpoly

/-- The Hessian of any multivariate polynomial over `ℝ` is symmetric. -/
lemma hessian_isSymm (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    (MvPolynomial.hessian x P).IsSymm := Matrix.ext fun i j => by
  simp only [MvPolynomial.hessian, transpose_apply, MvPolynomial.pderiv_comm]

/-- The Hessian of the zero polynomial is zero. -/
lemma hessian_zero (x : σ → ℝ) :
    MvPolynomial.hessian x (0 : MvPolynomial σ ℝ) = 0 := by
  simpa only [map_zero] using MvPolynomial.hessian_C x (0 : ℝ)

/-- A degree-`0` homogeneous polynomial evaluates identically to its value at `0`. -/
lemma eval_eq_eval_zero_of_isHomogeneous_zero [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous 0) (x : σ → ℝ) :
    MvPolynomial.eval x P = MvPolynomial.eval 0 P := by
  have := Fintype.ofFinite σ
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [finsupp_eq_zero_of_sum_eq_zero (sum_eq_of_mem_support hP hα)]
  simp only [Finsupp.support_zero, Finset.prod_empty]

/-- Every partial derivative of a degree-`0` homogeneous polynomial vanishes. -/
lemma pderiv_eq_zero_of_isHomogeneous_zero [Finite σ]
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous 0) (i : σ) :
    MvPolynomial.pderiv i P = 0 := by
  classical
  have := Fintype.ofFinite σ
  ext α
  rw [MvPolynomial.coeff_pderiv, isHomogeneous_coeff_eq_zero hP (by grind), zero_mul]
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]

/-- The Hessian of a homogeneous polynomial of degree at most `1` vanishes identically. -/
lemma hessian_eq_zero_of_deg_le_one [Finite σ] {d : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous d) (hd : d ≤ 1) (x : σ → ℝ) :
    MvPolynomial.hessian x P = 0 := Matrix.ext fun i j => by
  rcases d with _ | _ | d
  · simp only [MvPolynomial.hessian, pderiv_eq_zero_of_isHomogeneous_zero hP j, map_zero,
      Matrix.zero_apply]
  · simp only [MvPolynomial.hessian,
      pderiv_eq_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hP j) i, map_zero,
      Matrix.zero_apply]
  · omega

/-- The Hessian of a degree-`2` homogeneous polynomial is constant on `σ → ℝ`. -/
lemma hessian_eq_zero_eval_of_deg_two [Finite σ] {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous 2) (x : σ → ℝ) :
    MvPolynomial.hessian x P = MvPolynomial.hessian 0 P := Matrix.ext fun i j =>
  eval_eq_eval_zero_of_isHomogeneous_zero (isHomogeneous_pderiv (isHomogeneous_pderiv hP j) i) x

/-- Euler identity applied to a Hessian row: `(hessian w Q *ᵥ w) i = m * ∂_i Q(w)` for
degree-`(m + 1)` homogeneous `Q`. -/
lemma hessian_mulVec_self [Fintype σ] {m : ℕ} {Q : MvPolynomial σ ℝ}
    (hdeg : Q.IsHomogeneous (m + 1)) (w : σ → ℝ) (i : σ) :
    ((MvPolynomial.hessian w Q).mulVec w) i =
      (m : ℝ) * MvPolynomial.eval w (MvPolynomial.pderiv i Q) := by
  simp only [mulVec, dotProduct, MvPolynomial.hessian]
  rw [Finset.sum_congr rfl (fun j _ => by rw [MvPolynomial.pderiv_comm, mul_comm]),
    euler_identity (isHomogeneous_pderiv hdeg i) w]

/-- Double Euler identity for the Hessian quadratic form:
`w ⬝ᵥ (hessian w Q *ᵥ w) = (m + 1) * m * Q(w)` for degree-`(m + 1)` homogeneous `Q`. -/
lemma dotProduct_hessian_mulVec_self [Fintype σ] {m : ℕ} {Q : MvPolynomial σ ℝ}
    (hdeg : Q.IsHomogeneous (m + 1)) (w : σ → ℝ) :
    dotProduct w ((MvPolynomial.hessian w Q).mulVec w) =
      (m + 1 : ℝ) * (m : ℝ) * MvPolynomial.eval w Q := by
  have h1 : dotProduct w ((MvPolynomial.hessian w Q).mulVec w) =
      (m : ℝ) * ∑ i : σ, w i * MvPolynomial.eval w (MvPolynomial.pderiv i Q) := by
    simp only [dotProduct, hessian_mulVec_self hdeg w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, euler_identity hdeg w]
  push_cast
  ring

end Calculus

/-! ### Basic Lorentzian Closures -/

section BasicClosures

variable {σ : Type*} [Fintype σ]

private lemma isMConvexSupport_of_isAllPosCoeff
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d P) :
    IsMConvexSupport P.support := by
  classical
  intro α hα β hβ i hi
  have hdegα := sum_eq_of_mem_support hP.isHomogeneous hα
  have hdegβ := sum_eq_of_mem_support hP.isHomogeneous hβ
  have hex : ∃ j : σ, α j < β j := by
    by_contra hall
    push Not at hall
    have := Finset.sum_lt_sum (fun k _ => hall k) ⟨i, Finset.mem_univ i, hi⟩
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, MvPolynomial.mem_support_iff.mpr (hP.coeff_pos _ ?_).ne'⟩
  have := finsupp_sum_sub_single (α := α) (i := i) (by omega)
  grind

/-- Zero polynomial is Lorentzian in every degree `d` and variable type `σ`. -/
theorem IsLorentzian.zero (d : ℕ) :
    IsLorentzian d (0 : MvPolynomial σ ℝ) :=
  ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun _ => by simp, fun _ h => by simp at h, fun α _ => by
    rw [iterPDeriv_zero_poly, hessian_zero]
    exact hasAtMostOnePosEig_zero⟩

/-- Every strictly Lorentzian polynomial is Lorentzian. -/
theorem IsStrictlyLorentzian.isLorentzian
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsStrictlyLorentzian d P) :
    IsLorentzian d P := by
  induction d generalizing P with
  | zero =>
    exact ⟨hP.isHomogeneous, hP.coeff_nonneg, isMConvexSupport_of_isAllPosCoeff hP, by omega⟩
  | succ d ih =>
    rcases d with _ | _ | d
    · exact ⟨hP.isHomogeneous, hP.coeff_nonneg, isMConvexSupport_of_isAllPosCoeff hP, by omega⟩
    · obtain ⟨hpos, hstrict⟩ := hP
      refine ⟨hpos.isHomogeneous, hpos.coeff_nonneg, isMConvexSupport_of_isAllPosCoeff hpos,
        fun α hα => ?_⟩
      rw [finsupp_eq_zero_of_sum_eq_zero (α := α) (by omega), iterPDeriv_zero]
      refine ⟨hessian_isSymm P 0, fun u v hu => ?_⟩
      by_cases hcol : ∃ c : ℝ, v = c • u
      · obtain ⟨c, rfl⟩ := hcol
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        linarith [sq_nonneg (c * dotProduct u ((MvPolynomial.hessian 0 P).mulVec u))]
      · exact (hstrict u v hu (not_exists.mp hcol)).le
    · obtain ⟨hpos, hderiv⟩ := hP
      refine ⟨hpos.isHomogeneous, hpos.coeff_nonneg, isMConvexSupport_of_isAllPosCoeff hpos,
        fun α hα => ?_⟩
      obtain ⟨i, hα_eq, hsum'⟩ := finsupp_exists_sub_single (α := α) (m := d) (by omega)
      have hiter : iterPDeriv α P =
          iterPDeriv (α - Finsupp.single i 1) (MvPolynomial.pderiv i P) := by
        conv_lhs => rw [hα_eq]
        rw [add_comm, iterPDeriv_add, iterPDeriv_single]
      rw [hiter]
      exact (ih (hderiv i)).hessian_hasAtMostOnePosEig _ (by omega)

/-- Partial derivatives preserve `IsLorentzian`. -/
theorem IsLorentzian.pderiv
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P) (i : σ) :
    IsLorentzian d (MvPolynomial.pderiv i P) := by
  classical
  refine ⟨isHomogeneous_pderiv hP.isHomogeneous i, isNonnegCoeff_pderiv hP.coeff_nonneg i, ?_, ?_⟩
  · intro α hα β hβ k hk
    have hk' : (β + Finsupp.single i (1 : ℕ)) k < (α + Finsupp.single i (1 : ℕ)) k := by
      simp only [add_apply]
      omega
    obtain ⟨j, hj', hstep⟩ := hP.mConvexSupport _ ((mem_support_pderiv_iff i α).mp hα) _
      ((mem_support_pderiv_iff i β).mp hβ) k hk'
    refine ⟨j, ?_, (mem_support_pderiv_iff i _).mpr ?_⟩
    · simp only [add_apply] at hj'
      omega
    · rwa [finsupp_add_single_sub_add_single (by omega)] at hstep
  · intro α hα
    rw [iterPDeriv_pderiv, ← iterPDeriv_add_single]
    exact hP.hessian_hasAtMostOnePosEig _ (by grind)

/-- Iterated partial derivatives of order `≤ d` preserve `IsLorentzian`. -/
theorem IsLorentzian.iterPDeriv
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (α : σ →₀ ℕ)
    (hα : (∑ i : σ, α i) ≤ d) :
    IsLorentzian (d - ∑ i : σ, α i) (Lorentzian.iterPDeriv α P) := by
  induction n : ∑ i : σ, α i generalizing d α with
  | zero =>
    rw [finsupp_eq_zero_of_sum_eq_zero n, Nat.sub_zero, iterPDeriv_zero]
    exact hP
  | succ m ih =>
    obtain ⟨i, hα_eq, hsum'⟩ := finsupp_exists_sub_single n
    have hstep := ih hP _ (by omega) hsum'
    rw [show d - m = d - (m + 1) + 1 by omega] at hstep
    rw [hα_eq, iterPDeriv_add_single]
    exact hstep.pderiv i

end BasicClosures

end Cslib.Lorentzian
