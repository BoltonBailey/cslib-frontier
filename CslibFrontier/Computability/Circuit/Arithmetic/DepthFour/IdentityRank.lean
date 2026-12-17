/-
Copyright (c) 2026 Dmitry Novikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitry Novikov, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Factor-Span Rank and Structural Theorems for Quadratic Depth-Four Identities

Algebraic foundations and structural theorems for quadratic depth-four (`ΣΠΣΠ`) polynomial
identities over arbitrary fields `K`. The motivating rank-bound conjecture of
[Gupta][Gupta2014], Conjecture 1, is stated over `ℂ` (characteristic zero) and fails in every
positive characteristic (via Frobenius linearized-polynomial identities); this module develops
the arbitrary-field algebraic model and structural results:

1. Characterization of units and associates in `MvPolynomial (Fin n) K`, linear pivot substitution,
   and irreducibility of `2 × 2` bilinear determinants (`bilinear_det_irreducible`).
2. The quadratic depth-four identity model (`IsQuadraticFactor`, `QuadProductTerm`,
   `QuadraticDepth4Id`), simplicity, minimality, factor-span rank (`factorRank`), UFD
   well-definedness (`factorRank_well_defined`), and `K`-algebra automorphism invariance
   (`factorRank_algEquiv_invariant`).
3. Structural theorems for small fan-in (`no_depth4_id_k1`, `simple_k2_rank_zero`), single-factor
   identities (`single_factor_rank_le_k_sub_one`), and the infinite `k`-cycle quadratic witness
   family (`cycleQuadId`, `cycle_quadratic_rank_k_sub_one`).
4. Homogeneous `k = 3` 3-colored Sylvester–Gallai (`homog_linear_k3_sylvester_gallai`), and
   quadratic prime-pair and Peleg–Shpilka linear-pivot dichotomies (`quad_k3_prime_pair_sg_triple`,
   `quad_k3_linear_pivot_dichotomy`).

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthFour.IsQuadraticFactor`: irreducible polynomial of degree `1` or
  `2`.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadProductTerm`: nonzero scalar times a product of
  quadratic factors.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadraticDepth4Id`: top fan-in `k` quadratic depth-four
  identity `∑ i, (terms i).evalTerm = 0`.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadraticDepth4Id.IsSimpleMinimal`: simple (no common
  non-unit divisor) and minimal (no proper nonempty vanishing subsum) identity.
* `Cslib.Circuits.Arithmetic.DepthFour.QuadraticDepth4Id.factorRank`: `K`-vector-space dimension
  of the span of all irreducible factors occurring in the identity.
* `Cslib.Circuits.Arithmetic.DepthFour.cycleQuadId`: infinite `k`-cycle quadratic depth-four
  identity family (`k ≥ 3`).

## Main results

* `Cslib.Circuits.Arithmetic.DepthFour.bilinear_det_irreducible`: irreducibility of `2 × 2`
  bilinear determinants `X a * X d + C s * (X b * X c)` over any field.
* `Cslib.Circuits.Arithmetic.DepthFour.factorRank_well_defined`: UFD well-definedness of
  `factorRank` over any field.
* `Cslib.Circuits.Arithmetic.DepthFour.factorRank_algEquiv_invariant`: invariance of `factorRank`,
  `IsSimple`, and `IsMinimal` under degree-preserving `K`-algebra automorphisms.
* `Cslib.Circuits.Arithmetic.DepthFour.simple_k2_rank_zero`: every simple `k = 2` identity has
  `factorRank = 0`.
* `Cslib.Circuits.Arithmetic.DepthFour.single_factor_rank_le_k_sub_one`: sharp `k - 1` rank bound
  for single-factor identities.
* `Cslib.Circuits.Arithmetic.DepthFour.cycle_quadratic_rank_k_sub_one`: infinite `k`-cycle
  simple minimal quadratic family of exact `factorRank = k - 1`.
* `Cslib.Circuits.Arithmetic.DepthFour.homog_linear_k3_sylvester_gallai`: 3-colored
  Sylvester–Gallai theorem for simple homogeneous linear `k = 3` identities.
* `Cslib.Circuits.Arithmetic.DepthFour.quad_k3_prime_pair_sg_triple`: prime-pair quadratic
  Sylvester–Gallai theorem for homogeneous `k = 3` identities.
* `Cslib.Circuits.Arithmetic.DepthFour.quad_k3_linear_pivot_dichotomy`: Peleg–Shpilka four-way
  linear-pivot structure theorem for simple mixed quadratic `k = 3` identities.

## References

* [A. Gupta, *Algebraic Geometric Techniques for Depth-4 PIT & Sylvester–Gallai Conjectures for
  Varieties*][Gupta2014], Conjecture 1 formulates the characteristic-zero (over `ℂ`) depth-four
  polynomial identity conjecture bounding transcendence degree of low-degree depth-four
  configurations, motivating the quadratic identity model formalized here.
* [S. Peleg and A. Shpilka, *Polynomial Time Deterministic Identity Testing Algorithm for
  $\Sigma^{[3]}\Pi\Sigma\Pi^{[2]}$ Circuits via Edelstein-Kelly Type Theorem for Quadratic
  Polynomials*][PelegShpilka2021] introduces the linear-pivot quotient method for `k = 3`
  quadratic identities formalized over arbitrary fields in `quad_k3_linear_pivot_dichotomy`.
* The `QuadraticDepth4Id` algebraic model, UFD factor-span invariance, arbitrary-field `k = 3`
  3-colored linear and prime-pair quadratic Sylvester–Gallai theorems, and the infinite `k`-cycle
  family `cycleQuadId` are original algebraic formalizations in this module.
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthFour

open MvPolynomial

/-! ## §1. Units, Linear Substitution, & Bilinear Determinant Irreducibility -/

/-- Exact characterization of units in `MvPolynomial (Fin n) K`: nonzero constants. -/
theorem isUnit_iff_exists_C_ne_zero {K : Type*} [Field K] {n : Nat}
    (p : MvPolynomial (Fin n) K) :
    IsUnit p ↔ ∃ c : K, c ≠ 0 ∧ p = C c := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp [isUnit_iff_ne_zero]

/-- Exact characterization of associates in `MvPolynomial (Fin n) K`: nonzero scalar multiples. -/
theorem associated_iff_exists_C_ne_zero {K : Type*} [Field K] {n : Nat}
    {p q : MvPolynomial (Fin n) K} :
    Associated p q ↔ ∃ c : K, c ≠ 0 ∧ q = C c * p := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, hc, hu⟩ := (isUnit_iff_exists_C_ne_zero (u : MvPolynomial (Fin n) K)).mp u.isUnit
    exact ⟨c, hc, by rw [hu, mul_comm]⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨u, hu⟩ := (isUnit_iff_exists_C_ne_zero _).mpr ⟨c, hc, rfl⟩
    exact ⟨u, by rw [hu, mul_comm]⟩

/-- Any non-unit nonzero polynomial has `1 ≤ p.totalDegree`. -/
theorem one_le_totalDegree_of_not_isUnit {K : Type*} [Field K] {n : Nat}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) (hnu : ¬ IsUnit p) :
    1 ≤ p.totalDegree := by
  by_contra h
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
  have hc0 : p.coeff 0 ≠ 0 := fun h0 => hp (by simpa [h0] using hC)
  exact hnu ((isUnit_iff_exists_C_ne_zero p).mpr ⟨p.coeff 0, hc0, hC⟩)

/-- Every degree-1 polynomial in `MvPolynomial (Fin n) K` is irreducible. -/
theorem irreducible_of_totalDegree_eq_one {K : Type*} [Field K] {n : Nat}
    {L : MvPolynomial (Fin n) K} (hdeg : L.totalDegree = 1) :
    Irreducible L :=
  MvPolynomial.irreducible_of_totalDegree_eq_one hdeg fun x hx =>
    isUnit_iff_ne_zero.mpr fun hx0 =>
      (by rintro rfl; simp at hdeg : L ≠ 0)
        (MvPolynomial.ext _ _ fun m => by simpa [hx0] using hx m)

/-- If `L` has degree `1`, `f` has degree `≤ 1`, and `L ∣ f`, then `f = C β * L`. -/
theorem exists_C_mul_of_dvd_deg_le_one {K : Type*} [Field K] {n : Nat}
    {L f : MvPolynomial (Fin n) K} (hL : L.totalDegree = 1)
    (hf : f.totalDegree ≤ 1) (hdvd : L ∣ f) :
    ∃ β : K, f = C β * L := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  · have hL0 : L ≠ 0 := by rintro rfl; simp at hL
    have hsum := MvPolynomial.totalDegree_mul_of_isDomain hL0 hq
    exact ⟨q.coeff 0, by
      rw [mul_comm, ← MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)]⟩

/-- Every degree-1 polynomial in `MvPolynomial (Fin n) K` is prime. -/
private theorem prime_of_totalDegree_eq_one {K : Type*} [Field K] {n : Nat}
    {L : MvPolynomial (Fin n) K} (hdeg : L.totalDegree = 1) :
    Prime L :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_totalDegree_eq_one hdeg)

/-- **Fundamental Remainder Divisibility Lemma:**
For every `f : MvPolynomial (Fin n) K`, `(X a - A) ∣ (f - aeval (Function.update X a A) f)`. -/
private theorem sub_aeval_update_dvd {K : Type*} [Field K] {n : Nat}
    (a : Fin n) (A f : MvPolynomial (Fin n) K) :
    (X a - A) ∣ (f - aeval (Function.update (X : Fin n → MvPolynomial (Fin n) K) a A) f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    rcases eq_or_ne j a with rfl | hja
    · rw [Function.update_self, show p * X j - aeval (Function.update X j A) p * A =
        (p - aeval (Function.update X j A) p) * X j +
          aeval (Function.update X j A) p * (X j - A) by ring]
      exact dvd_add (hp.mul_right _) (dvd_mul_left _ _)
    · rw [Function.update_of_ne hja, ← sub_mul]
      exact hp.mul_right _

/-- Any degree-1 polynomial `L` admits a linear-pivot substitution `φ` with kernel `(L)` that
reduces polynomials modulo `L`, never increases `totalDegree`, and preserves degree-1 homogeneity
when `L` is homogeneous of degree `1`. -/
private theorem exists_linear_pivot_hom {K : Type*} [Field K] {n : Nat}
    {L : MvPolynomial (Fin n) K} (hdeg : L.totalDegree = 1) :
    ∃ φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K,
      (∀ f, φ f = 0 ↔ L ∣ f) ∧
      (∀ f, L ∣ f - φ f) ∧
      (∀ f, (φ f).totalDegree ≤ f.totalDegree) ∧
      (L.IsHomogeneous 1 → ∀ f, f.IsHomogeneous 1 → (φ f).IsHomogeneous 1) := by
  have hL0 : L ≠ 0 := by rintro rfl; simp at hdeg
  obtain ⟨m, hm, hmdeg⟩ :=
    Finset.exists_mem_eq_sup L.support (MvPolynomial.support_nonempty.mpr hL0) Finsupp.degree
  obtain ⟨a, rfl⟩ : ∃ a : Fin n, Finsupp.single a 1 = m :=
    (Set.ext_iff.mp Finsupp.range_single_one m).mpr (show m.degree = 1 by rw [← hmdeg, ← hdeg]; rfl)
  let c : K := L.coeff (Finsupp.single a 1)
  have hc : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  let R : MvPolynomial (Fin n) K := L - C c * X a
  have hR_no : a ∉ R.vars := by
    rw [MvPolynomial.mem_vars_iff_mem_support]
    rintro ⟨u, hu, hua⟩
    have hu_ne : u ≠ Finsupp.single a 1 := fun h =>
      MvPolynomial.mem_support_iff.mp hu (by simp [h, R, c, MvPolynomial.C_mul_X_eq_monomial])
    have huL : u ∈ L.support := MvPolynomial.mem_support_iff.mpr fun h0 =>
      MvPolynomial.mem_support_iff.mp hu
        (by simp [R, h0, MvPolynomial.C_mul_X_eq_monomial, hu_ne])
    have hdu : u.degree = 1 := le_antisymm (hdeg ▸ MvPolynomial.le_totalDegree huL)
      ((Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hua)).trans (Finsupp.le_degree a u))
    obtain ⟨b, rfl⟩ : ∃ b : Fin n, Finsupp.single b 1 = u :=
      (Set.ext_iff.mp Finsupp.range_single_one u).mpr hdu
    exact hu_ne (congrArg (Finsupp.single · 1)
      (by simpa [Finsupp.mem_support_iff] using hua : a = b).symm)
  let A : MvPolynomial (Fin n) K := -(C c⁻¹ * R)
  let φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval (Function.update X a A)
  have hLfac : L = C c * (X a - A) := by
    simp only [A, R, sub_neg_eq_add, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc,
      map_one, one_mul, add_sub_cancel]
  have hdiff : ∀ f, L ∣ f - φ f := fun f =>
    hLfac ▸ ((isUnit_iff_ne_zero.mpr hc).map C).mul_left_dvd.mpr (sub_aeval_update_dvd a A f)
  have hφR : φ R = R := MvPolynomial.hom_congr_vars (f₁ := φ.toRingHom) (f₂ := RingHom.id _)
    (by ext; simp [φ]) (fun j hj _ => by simp [φ, ne_of_mem_of_not_mem hj hR_no]) rfl
  have hφL : φ L = 0 := by
    rw [hLfac, map_mul, map_sub, aeval_X, Function.update_self,
      show φ A = A by simp [A, hφR], sub_self, mul_zero]
  refine ⟨φ, fun f => ⟨fun h0 => by simpa [h0] using hdiff f, fun ⟨q, hq⟩ => by
    rw [hq, map_mul, hφL, zero_mul]⟩, hdiff, fun f => ?_, fun hLhom f hf => ?_⟩
  · have hA_deg : A.totalDegree ≤ 1 := by total_degree
    simpa [φ] using Cslib.Tactic.TotalDegree.totalDegree_aeval_le_mul (k := 1)
      (g := Function.update X a A) (fun j => by by_cases hj : j = a <;> simp [hj, hA_deg]) f
  · have hA_hom : A.IsHomogeneous 1 :=
      ((hLhom.sub ((MvPolynomial.isHomogeneous_X K a).C_mul c)).C_mul c⁻¹).neg
    simpa only [mul_one, φ] using hf.aeval _ fun j => by
      by_cases hj : j = a <;> simp [hj, hA_hom, MvPolynomial.isHomogeneous_X]

/-- Extracting the coefficient of `X i * X j` in `X u * X v`. -/
theorem coeff_pair_X_mul_X {K : Type*} [CommSemiring K] {n : Nat}
    (i j u v : Fin n) :
    ((X u * X v : MvPolynomial (Fin n) K)).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1
      then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]
  exact if_congr eq_comm rfl rfl

/-- Pairwise distinct singletons sum equality criterion. -/
theorem single_add_single_eq_iff {n : Nat} (u v i j : Fin n) :
    Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
      (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  rw [← Multiset.toFinsupp.symm.injective.eq_iff]
  simp only [Multiset.toFinsupp_symm_apply, Finsupp.toMultiset_add, Finsupp.toMultiset_single,
    one_smul, Multiset.singleton_add, Multiset.cons_eq_cons, Multiset.singleton_inj,
    Multiset.singleton_eq_cons_iff, exists_eq_right_right, and_true]
  grind

/-- **Universal Irreducibility of `2×2` Bilinear Determinants Over Every Field `K`:**
For any field `K`, any variable indices `a, b, c, d : Fin n` with `a ≠ d` and `{a, d}` disjoint
from `{b, c}` (admitting `b = c`), and any nonzero scalar `s : K`, the quadratic polynomial
`X a * X d + C s * (X b * X c)` is irreducible of total degree `2`. -/
theorem bilinear_det_irreducible {K : Type*} [Field K] {n : Nat}
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbd : b ≠ d) (hcd : c ≠ d)
    {s : K} (hs : s ≠ 0) :
    Irreducible ((X a * X d + C s * (X b * X c)) : MvPolynomial (Fin n) K) ∧
      ((X a * X d + C s * (X b * X c)) : MvPolynomial (Fin n) K).totalDegree = 2 := by
  have hirr : Irreducible ((X a * X d + C s * (X b * X c)) : MvPolynomial (Fin n) K) := by
    rw [mul_comm (X a) (X d)]
    refine MvPolynomial.irreducible_mul_X_add (X d) (C s * (X b * X c)) a (MvPolynomial.X_ne_zero d)
      (by simp [had]) ?_ ?_
    · intro ha
      have hsub := MvPolynomial.vars_mul (C s : MvPolynomial (Fin n) K) (X b * X c) ha
      rw [MvPolynomial.vars_C, Finset.empty_union] at hsub
      have hbc_mem := MvPolynomial.vars_mul (X b : MvPolynomial (Fin n) K) (X c) hsub
      simp [MvPolynomial.vars_X, hab, hac] at hbc_mem
    · refine (irreducible_of_totalDegree_eq_one
        (MvPolynomial.totalDegree_X d)).isRelPrime_iff_not_dvd.mpr ?_
      rintro ⟨q, hq⟩
      have hev := congrArg (MvPolynomial.eval (fun k : Fin n => if k = d then (0 : K) else 1)) hq
      simp [hbd, hcd, hs] at hev
  have hhom : ((X a * X d + C s * (X b * X c)) : MvPolynomial (Fin n) K).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X K a).mul (MvPolynomial.isHomogeneous_X K d)).add
      (((MvPolynomial.isHomogeneous_X K b).mul (MvPolynomial.isHomogeneous_X K c)).C_mul s)
  exact ⟨hirr, hhom.totalDegree hirr.ne_zero⟩

/-! ## §2. Faithful `QuadraticDepth4Id K n k`, Simplicity, Minimality, & Factor-Span Rank -/

/-- A nonconstant irreducible polynomial of total degree `∈ {1, 2}` in `MvPolynomial (Fin n) K`. -/
@[expose] def IsQuadraticFactor {K : Type*} [Field K] {n : Nat}
    (P : MvPolynomial (Fin n) K) : Prop :=
  Irreducible P ∧ 1 ≤ P.totalDegree ∧ P.totalDegree ≤ 2

/-- A single factored product term `T_i = α_i * ∏_{j=1}^{m_i} P_{i,j}` with `α_i ≠ 0`
and every `P_{i,j}` an irreducible nonconstant polynomial of degree `1` or `2`. -/
structure QuadProductTerm (K : Type*) [Field K] (n : Nat) where
  /-- Nonzero leading scalar `α_i ∈ K \ {0}`. -/
  coeff : K
  /-- Nonzero witness for `coeff`. -/
  coeff_ne_zero : coeff ≠ 0
  /-- List of irreducible factors `P_{i,j}` of degree `1` or `2`. -/
  factors : List (MvPolynomial (Fin n) K)
  /-- Every factor in `factors` is irreducible with `1 ≤ deg ≤ 2`. -/
  factors_quad : ∀ P ∈ factors, IsQuadraticFactor P

/-- Evaluate a `QuadProductTerm K n` to its polynomial `C coeff * factors.prod`. -/
@[expose] noncomputable def QuadProductTerm.evalTerm {K : Type*} [Field K] {n : Nat}
    (T : QuadProductTerm K n) : MvPolynomial (Fin n) K :=
  C T.coeff * T.factors.prod

/-- Every `QuadProductTerm` evaluates to a nonzero polynomial in `MvPolynomial (Fin n) K`. -/
theorem QuadProductTerm.evalTerm_ne_zero {K : Type*} [Field K] {n : Nat}
    (T : QuadProductTerm K n) : T.evalTerm ≠ 0 := by
  refine mul_ne_zero (by simp [T.coeff_ne_zero]) ?_
  exact List.prod_ne_zero fun h0 => (T.factors_quad 0 h0).1.ne_zero rfl

/-- Every factor `P ∈ T.factors` divides `T.evalTerm`. -/
theorem QuadProductTerm.dvd_evalTerm {K : Type*} [Field K] {n : Nat}
    (T : QuadProductTerm K n) {P : MvPolynomial (Fin n) K} (hP : P ∈ T.factors) :
    P ∣ T.evalTerm :=
  dvd_mul_of_dvd_right (List.dvd_prod hP) _

/-- Any `K`-algebra endomorphism distributes over `QuadProductTerm.evalTerm`. -/
private theorem map_evalTerm {K : Type*} [Field K] {n : Nat}
    (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K) (T : QuadProductTerm K n) :
    φ T.evalTerm = C T.coeff * (T.factors.map φ).prod := by
  simp [QuadProductTerm.evalTerm, map_list_prod]

/-- Dividing `φ T.evalTerm` implies dividing `(T.factors.map φ).prod` since `T.coeff ≠ 0`. -/
private theorem dvd_map_factors_prod_of_dvd_map_evalTerm {K : Type*} [Field K] {n : Nat}
    {P : MvPolynomial (Fin n) K} (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    {T : QuadProductTerm K n} (hdvd : P ∣ φ T.evalTerm) :
    P ∣ (T.factors.map φ).prod := by
  rw [map_evalTerm] at hdvd
  exact ((isUnit_iff_ne_zero.mpr T.coeff_ne_zero).map C).dvd_mul_left.mp hdvd

/-- A prime dividing `(l.map φ).prod` divides `φ Q` for some `Q ∈ l`. -/
private theorem exists_mem_dvd_of_prime_dvd_map_prod {K : Type*} [Field K] {n : Nat}
    {P : MvPolynomial (Fin n) K} (hP : Prime P)
    (φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K)
    {l : List (MvPolynomial (Fin n) K)} (hdvd : P ∣ (l.map φ).prod) :
    ∃ Q ∈ l, P ∣ φ Q := by
  rw [← Multiset.prod_coe] at hdvd
  obtain ⟨R, hR, hPR⟩ := hP.exists_mem_multiset_dvd hdvd
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hR)
  exact ⟨Q, hQ, hPR⟩

/-- A **quadratic depth-four identity of top fan-in `k`** over `K[x_0, ..., x_{n-1}]`:
`∑_{i=0}^{k-1} T_i = 0` where each `T_i` is a nonzero product of irreducible
linear/quadratic polynomials. -/
structure QuadraticDepth4Id (K : Type*) [Field K] (n k : Nat) where
  /-- The `k` factored product terms `(T_0, ..., T_{k-1})`. -/
  terms : Fin k → QuadProductTerm K n
  /-- The polynomial identity `∑_{i : Fin k} T_i = 0` in `MvPolynomial (Fin n) K`. -/
  sum_eq_zero : ∑ i : Fin k, (terms i).evalTerm = 0

/-- **Simplicity (`gcd(T_0, ..., T_{k-1}) = 1`):**
No irreducible polynomial divides every term `T_i`. -/
@[expose] def QuadraticDepth4Id.IsSimple {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Prop :=
  ∀ P : MvPolynomial (Fin n) K, Irreducible P → ¬ (∀ i : Fin k, P ∣ (I.terms i).evalTerm)

/-- **Minimality:** No nonempty proper subset of terms sums to `0`. -/
@[expose] def QuadraticDepth4Id.IsMinimal {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
    ∑ i ∈ S, (I.terms i).evalTerm ≠ 0

/-- Combined simplicity and minimality predicate for quadratic depth-four identities. -/
@[expose] def QuadraticDepth4Id.IsSimpleMinimal {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Prop :=
  I.IsSimple ∧ I.IsMinimal

/-- The set of all irreducible factors appearing across all terms of `I`. -/
@[expose] def QuadraticDepth4Id.factorSet {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Set (MvPolynomial (Fin n) K) :=
  {P | ∃ i : Fin k, P ∈ (I.terms i).factors}

/-- The `K`-linear span of all irreducible factors of `I` in `MvPolynomial (Fin n) K`. -/
@[expose] noncomputable def QuadraticDepth4Id.factorSpan {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K I.factorSet

/-- The **factor-span rank** `rk(T_1, ..., T_k) = dim_K span_K {P_{i,j}}`. -/
@[expose] noncomputable def QuadraticDepth4Id.factorRank {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Nat :=
  Module.finrank K I.factorSpan

/-- Explicit finite list of all factors across all `k` terms. -/
@[expose] noncomputable def QuadraticDepth4Id.allFactorsFinset {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Finset (MvPolynomial (Fin n) K) :=
  letI := Classical.decEq (MvPolynomial (Fin n) K)
  Finset.univ.biUnion fun i : Fin k => (I.terms i).factors.toFinset

/-- `I.factorSet` coincides with the coercion of `I.allFactorsFinset`. -/
theorem QuadraticDepth4Id.coe_allFactorsFinset {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) :
    (I.allFactorsFinset : Set (MvPolynomial (Fin n) K)) = I.factorSet := by
  classical
  ext P
  simp [allFactorsFinset, factorSet]

/-- `I.factorSpan` is finite-dimensional over `K`. -/
private instance QuadraticDepth4Id.finite_factorSpan {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) : Module.Finite K I.factorSpan := by
  unfold QuadraticDepth4Id.factorSpan
  rw [← I.coe_allFactorsFinset]
  exact Module.Finite.span_of_finite K (Finset.finite_toSet _)

/-- `I.factorSpan` is finite-dimensional over `K`, with `I.factorRank ≤ I.allFactorsFinset.card`. -/
theorem QuadraticDepth4Id.factorRank_le_card {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) :
    I.factorRank ≤ I.allFactorsFinset.card := by
  unfold factorRank factorSpan
  rw [← I.coe_allFactorsFinset]
  simpa using finrank_span_le_card (R := K) (I.allFactorsFinset : Set (MvPolynomial (Fin n) K))

/-- If every factor of `I` lies in `Submodule.span K S`, then `I.factorRank ≤ S.card`. -/
private theorem factorRank_le_card_of_span_le {K : Type*} [Field K] {n k : Nat}
    {I : QuadraticDepth4Id K n k} {S : Finset (MvPolynomial (Fin n) K)}
    (hsub : ∀ P ∈ I.factorSet, P ∈ Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :
    I.factorRank ≤ S.card := by
  have : Module.Finite K (Submodule.span K (S : Set (MvPolynomial (Fin n) K))) :=
    Module.Finite.span_of_finite K S.finite_toSet
  exact (Submodule.finrank_mono (Submodule.span_le.mpr hsub)).trans
    (by simpa using finrank_span_le_card (R := K) (S : Set (MvPolynomial (Fin n) K)))

/-- An irreducible polynomial dividing `T.evalTerm` is a nonzero scalar multiple of some factor
`Q ∈ T.factors`. -/
private theorem exists_mem_associated_of_dvd_evalTerm {K : Type*} [Field K] {n : Nat}
    {T : QuadProductTerm K n} {P : MvPolynomial (Fin n) K}
    (hP : Irreducible P) (hdvd : P ∣ T.evalTerm) :
    ∃ Q ∈ T.factors, ∃ α : K, α ≠ 0 ∧ Q = C α * P := by
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_dvd_of_prime_dvd_map_prod
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP) (AlgHom.id K _)
    (dvd_map_factors_prod_of_dvd_map_evalTerm (AlgHom.id K _) hdvd)
  exact ⟨Q, hQ, associated_iff_exists_C_ne_zero.mp
    (hP.associated_of_dvd (T.factors_quad Q hQ).1 hPQ)⟩

/-- **UFD Well-Definedness of Factor-Span:**
Over any field `K`, if two `QuadraticDepth4Id K n k` representations `I, J` have identical term
polynomials `(I.terms i).evalTerm = (J.terms i).evalTerm` for every `i : Fin k`, then
`I.factorSpan = J.factorSpan`. -/
private theorem factorSpan_eq_of_evalTerm_eq {K : Type*} [Field K] {n k : Nat}
    (I J : QuadraticDepth4Id K n k)
    (heq : ∀ i : Fin k, (I.terms i).evalTerm = (J.terms i).evalTerm) :
    I.factorSpan = J.factorSpan := by
  have hsub : ∀ (A B : QuadraticDepth4Id K n k),
      (∀ i : Fin k, (A.terms i).evalTerm = (B.terms i).evalTerm) →
      A.factorSpan ≤ B.factorSpan := by
    intro A B hAB
    rw [QuadraticDepth4Id.factorSpan, Submodule.span_le]
    rintro P ⟨i, hPi⟩
    obtain ⟨Q, hQi, c, hc, hQP⟩ := exists_mem_associated_of_dvd_evalTerm
      ((A.terms i).factors_quad P hPi).1 (hAB i ▸ (A.terms i).dvd_evalTerm hPi)
    have hPQ : P = c⁻¹ • Q := by rw [hQP, MvPolynomial.C_mul', inv_smul_smul₀ hc]
    exact hPQ ▸ Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨i, hQi⟩)
  exact le_antisymm (hsub I J heq) (hsub J I fun i => (heq i).symm)

/-- **UFD Well-Definedness of Factor-Rank:**
Over any field `K`, `factorRank` depends only on the tuple of term polynomials
`((I.terms i).evalTerm)`. -/
theorem factorRank_well_defined {K : Type*} [Field K] {n k : Nat}
    (I J : QuadraticDepth4Id K n k)
    (heq : ∀ i : Fin k, (I.terms i).evalTerm = (J.terms i).evalTerm) :
    I.factorRank = J.factorRank := by
  unfold QuadraticDepth4Id.factorRank
  rw [factorSpan_eq_of_evalTerm_eq I J heq]

/-- Transport a `QuadraticDepth4Id K n k` along any degree-preserving `K`-algebra
automorphism `φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K`
(such as any `GL(n, K)` linear change of variables). -/
noncomputable def QuadraticDepth4Id.mapAlgEquiv {K : Type*} [Field K] {n k : Nat}
    (φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (hdeg : ∀ P, (φ P).totalDegree = P.totalDegree)
    (I : QuadraticDepth4Id K n k) : QuadraticDepth4Id K n k where
  terms i := {
    coeff := (I.terms i).coeff
    coeff_ne_zero := (I.terms i).coeff_ne_zero
    factors := (I.terms i).factors.map φ
    factors_quad := by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
      obtain ⟨hIr, h1, h2⟩ := (I.terms i).factors_quad P hP
      exact ⟨(MulEquiv.irreducible_iff φ.toMulEquiv).mpr hIr, hdeg P ▸ h1, hdeg P ▸ h2⟩
  }
  sum_eq_zero := by
    have hterm : ∀ i : Fin k,
        (C (I.terms i).coeff * ((I.terms i).factors.map φ).prod) = φ ((I.terms i).evalTerm) :=
      fun i => (map_evalTerm φ.toAlgHom (I.terms i)).symm
    change ∑ i : Fin k, (C (I.terms i).coeff * ((I.terms i).factors.map φ).prod) = 0
    simp_rw [hterm, ← map_sum, I.sum_eq_zero, map_zero]

/-- **Invariance of `IsSimple`, `IsMinimal`, and `factorRank` under Degree-Preserving
`K`-Algebra Automorphisms (`GL(n, K)` Change-of-Variables Invariance):** -/
theorem factorRank_algEquiv_invariant {K : Type*} [Field K] {n k : Nat}
    (φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (hdeg : ∀ P, (φ P).totalDegree = P.totalDegree)
    (I : QuadraticDepth4Id K n k) :
    (I.mapAlgEquiv φ hdeg).factorRank = I.factorRank ∧
      ((I.mapAlgEquiv φ hdeg).IsSimple ↔ I.IsSimple) ∧
      ((I.mapAlgEquiv φ hdeg).IsMinimal ↔ I.IsMinimal) := by
  have heval : ∀ i : Fin k,
      ((I.mapAlgEquiv φ hdeg).terms i).evalTerm = φ ((I.terms i).evalTerm) :=
    fun i => (map_evalTerm φ.toAlgHom (I.terms i)).symm
  have hspan : (I.mapAlgEquiv φ hdeg).factorSpan =
      Submodule.map φ.toLinearEquiv.toLinearMap I.factorSpan := by
    unfold QuadraticDepth4Id.factorSpan
    rw [Submodule.map_span]
    congr 1
    ext Q
    simp only [Set.mem_image, QuadraticDepth4Id.factorSet, Set.mem_ofPred_eq,
      QuadraticDepth4Id.mapAlgEquiv, List.mem_map]
    exact ⟨fun ⟨i, P, hPi, h⟩ => ⟨P, ⟨i, hPi⟩, h⟩, fun ⟨P, ⟨i, hPi⟩, h⟩ => ⟨i, P, hPi, h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold QuadraticDepth4Id.factorRank
    rw [hspan]
    exact LinearEquiv.finrank_map_eq φ.toLinearEquiv I.factorSpan
  · simp only [QuadraticDepth4Id.IsSimple, heval]
    refine ⟨fun hS P hPir hAll =>
        hS (φ P) ((MulEquiv.irreducible_iff φ.toMulEquiv).mpr hPir)
          (fun i => (map_dvd_iff φ).mpr (hAll i)),
      fun hS Q hQir hAll =>
        hS (φ.symm Q) ((MulEquiv.irreducible_iff φ.symm.toMulEquiv).mpr hQir)
          (fun i => (map_dvd_iff φ).mp (by simpa using hAll i))⟩
  · simp only [QuadraticDepth4Id.IsMinimal, heval, ← map_sum, ne_eq,
      map_eq_zero_iff φ φ.injective]

/-- **Ambient Degree-`≤ 1` Dimension Bound:**
If every factor of `I` has `totalDegree ≤ 1`, then `I.factorRank ≤ n + 1`. -/
theorem linear_factorRank_le_n_add_one {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k)
    (hlin : ∀ P ∈ I.factorSet, P.totalDegree ≤ 1) :
    I.factorRank ≤ n + 1 := by
  classical
  let basisSet : Finset (MvPolynomial (Fin n) K) := insert 1 (Finset.univ.image X)
  refine (factorRank_le_card_of_span_le (S := basisSet) fun P hP => ?_).trans
    ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1))
  rw [← MvPolynomial.sum_homogeneousComponent P]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdl : d ≤ 1 := Nat.le_of_lt_succ
    ((Finset.mem_range.mp hd).trans_le (Nat.add_le_add_right (hlin P hP) 1))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdl with rfl | rfl
  · rw [MvPolynomial.homogeneousComponent_zero, ← mul_one (C (P.coeff 0)), MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
  · have hsub : Set.range (X : Fin n → MvPolynomial (Fin n) K) ⊆ basisSet := fun _ ⟨a, ha⟩ =>
      ha ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    exact Submodule.span_mono hsub
      (MvPolynomial.homogeneousSubmodule_one_eq_span_X (σ := Fin n) (R := K) ▸
        MvPolynomial.homogeneousComponent_mem 1 P)

open scoped Pointwise in
/-- **Ambient Degree-`≤ 2` Dimension Bound (`I.factorRank ≤ 1 + n + n * n`):**
Every quadratic depth-4 identity in `n` variables has factor-span rank bounded by the
number of monomials of degree `≤ 2` (`≤ (n + 1) * (n + 2) / 2`, and in particular
`≤ 1 + n + n^2`). -/
theorem quad_factorRank_le_ambient_deg2 {K : Type*} [Field K] {n k : Nat}
    (I : QuadraticDepth4Id K n k) :
    I.factorRank ≤ 1 + n + n * n := by
  classical
  let deg1 : Finset (MvPolynomial (Fin n) K) := Finset.univ.image X
  let deg2 : Finset (MvPolynomial (Fin n) K) :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p => X p.1 * X p.2
  let basisSet : Finset (MvPolynomial (Fin n) K) := insert 1 (deg1 ∪ deg2)
  refine (factorRank_le_card_of_span_le (S := basisSet) ?_).trans ?_
  · rintro P ⟨idx, hPidx⟩
    rw [← MvPolynomial.sum_homogeneousComponent P]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdl : d ≤ 2 := Nat.le_of_lt_succ ((Finset.mem_range.mp hd).trans_le
      (Nat.add_le_add_right ((I.terms idx).factors_quad P hPidx).2.2 1))
    match d with
    | 0 =>
      rw [MvPolynomial.homogeneousComponent_zero, ← mul_one (C (P.coeff 0)), MvPolynomial.C_mul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
    | 1 =>
      have hsub : Set.range (X : Fin n → MvPolynomial (Fin n) K) ⊆ basisSet := fun _ ⟨a, ha⟩ =>
        ha ▸ Finset.mem_insert_of_mem
          (Finset.mem_union_left deg2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      exact Submodule.span_mono hsub
        (MvPolynomial.homogeneousSubmodule_one_eq_span_X (σ := Fin n) (R := K) ▸
          MvPolynomial.homogeneousComponent_mem 1 P)
    | 2 =>
      have hmem := MvPolynomial.homogeneousComponent_mem 2 P
      rw [← MvPolynomial.homogeneousSubmodule_one_pow (σ := Fin n) K 2, sq,
        MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.span_mul_span] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right deg1 (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩))
  · have h2 : deg2.card ≤ n * n := Finset.card_image_le.trans_eq
      (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin])
    finset_card

/-! ## §3. Small Fan-In Classification (`k = 1, 2, 3`), Single-Factor Bound, & `k`-Cycle Family -/

/-- **Impossibility for `k = 1`:** There is no quadratic depth-four identity of top fan-in `1`. -/
theorem no_depth4_id_k1 (K : Type*) [Field K] (n : Nat) :
    IsEmpty (QuadraticDepth4Id K n 1) :=
  ⟨fun I => (I.terms 0).evalTerm_ne_zero (by simpa [Fin.sum_univ_one] using I.sum_eq_zero)⟩

/-- Helper: any permutation of a zero sum of 3 terms sums to zero. -/
private theorem sum3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    (h : ∑ t : Fin 3, f t = 0) {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    f i + f j + f r = 0 := by
  have huniv : ({i, j, r} : Finset (Fin 3)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem (by simp [hij, hir]),
      Finset.card_insert_of_notMem (by simp [hjr]), Finset.card_singleton, Fintype.card_fin]
  rw [← huniv, Finset.sum_insert (by simp [hij, hir]),
    Finset.sum_insert (by simp [hjr]), Finset.sum_singleton] at h
  rwa [add_assoc]

/-- **Exact `k = 2` Rank Theorem:**
Every simple quadratic depth-4 identity of top fan-in `2` over any field `K` and any `n`
has exact factor-span rank `0`. -/
theorem simple_k2_rank_zero {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 2) (hS : I.IsSimple) :
    I.factorRank = 0 := by
  have hempty : I.factorSet = ∅ := by
    ext P
    simp only [QuadraticDepth4Id.factorSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro i hP
    apply hS P ((I.terms i).factors_quad P hP).1
    have hdi : P ∣ (I.terms i).evalTerm := (I.terms i).dvd_evalTerm hP
    intro j
    by_cases hji : j = i
    · exact hji ▸ hdi
    · have huniv : ({i, j} : Finset (Fin 2)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair (Ne.symm hji), Fintype.card_fin])
      have hsum : (I.terms i).evalTerm + (I.terms j).evalTerm = 0 := by
        simpa [← huniv, Finset.sum_pair (Ne.symm hji)] using I.sum_eq_zero
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact dvd_neg.mpr hdi
  unfold QuadraticDepth4Id.factorRank QuadraticDepth4Id.factorSpan
  rw [hempty, Submodule.span_empty, finrank_bot]

/-- In every simple quadratic depth-4 identity of top fan-in `3`, no irreducible polynomial
divides two distinct terms `T_i` and `T_j`. -/
private theorem simple_k3_pairwise_coprime {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) (hS : I.IsSimple)
    {i j : Fin 3} (hij : i ≠ j) {P : MvPolynomial (Fin n) K} (hPir : Irreducible P) :
    ¬ (P ∣ (I.terms i).evalTerm ∧ P ∣ (I.terms j).evalTerm) := by
  rintro ⟨hdi, hdj⟩
  apply hS P hPir
  intro r
  by_cases hri : r = i
  · exact hri ▸ hdi
  · by_cases hrj : r = j
    · exact hrj ▸ hdj
    · have h3 := sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero
        hij (Ne.symm hri) (Ne.symm hrj)
      rw [eq_neg_of_add_eq_zero_right h3]
      exact dvd_neg.mpr (dvd_add hdi hdj)

/-- **Exact Sharp Rank Bound for Single-Factor Identities (`m_i = 1` ⇒ `factorRank ≤ k - 1`):**
When every term `T_i` has exactly one factor (`|T_i.factors| = 1`), the polynomial identity
`∑_{i=0}^{k-1} c_i P_i = 0` introduces at least one linear dependence among the factors,
yielding `I.factorRank ≤ k - 1` (achieved tightly by `cycleQuadId`). -/
theorem single_factor_rank_le_k_sub_one {K : Type*} [Field K] {n k : Nat}
    (hk : 1 ≤ k) (I : QuadraticDepth4Id K n k)
    (hsingle : ∀ i : Fin k, (I.terms i).factors.length = 1) :
    I.factorRank ≤ k - 1 := by
  classical
  let f : Fin k → MvPolynomial (Fin n) K := fun i =>
    (I.terms i).factors.head (fun h => by have := hsingle i; simp [h] at this)
  have hf_eq : ∀ i : Fin k, (I.terms i).factors = [f i] := fun i => by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hsingle i)
    simp [f, ha]
  have heval : ∀ i : Fin k, (I.terms i).evalTerm = (I.terms i).coeff • f i := fun i => by
    simp [QuadProductTerm.evalTerm, hf_eq i, MvPolynomial.C_mul']
  let i0 : Fin k := ⟨0, hk⟩
  let S : Finset (MvPolynomial (Fin n) K) := (Finset.univ.erase i0).image f
  refine (factorRank_le_card_of_span_le (S := S) ?_).trans
    (Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem]))
  rintro P ⟨i, hPi⟩
  rw [hf_eq i, List.mem_singleton] at hPi
  subst hPi
  by_cases hi : i = i0
  · subst hi
    have hsum := I.sum_eq_zero
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
    simp_rw [heval] at hsum
    have hfi0 : f i0 = -((I.terms i0).coeff⁻¹ •
        ∑ j ∈ Finset.univ.erase i0, (I.terms j).coeff • f j) := by
      rw [← smul_neg, ← eq_neg_of_add_eq_zero_left hsum,
        inv_smul_smul₀ (I.terms i0).coeff_ne_zero]
    rw [hfi0]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem f hj))))
  · exact Submodule.subset_span
      (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))

/-! ## §4. `k = 3` 3-Colored Sylvester–Gallai & Quadratic Radical-Ideal Structure -/

/-- Under a linear-pivot substitution `φ` with kernel `L`, any factor of a term `t ≠ i` has
nonzero image in a simple `k = 3` identity. -/
private theorem k3_substLinear_ne_zero {K : Type*} [Field K] {n : Nat}
    {I : QuadraticDepth4Id K n 3} (hS : I.IsSimple)
    {i t : Fin 3} (hit : i ≠ t) {L F : MvPolynomial (Fin n) K}
    (hL : L ∈ (I.terms i).factors) (hF : F ∈ (I.terms t).factors)
    {φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K}
    (hker : ∀ f, φ f = 0 ↔ L ∣ f) :
    φ F ≠ 0 := fun h0 =>
  simple_k3_pairwise_coprime I hS hit ((I.terms i).factors_quad L hL).1
    ⟨(I.terms i).dvd_evalTerm hL, dvd_trans ((hker F).mp h0) ((I.terms t).dvd_evalTerm hF)⟩

/-- Under a linear-pivot substitution `φ` with kernel `L ∈ T_i`, `φ Q` divides
`((I.terms r).factors.map φ).prod` for `Q ∈ T_j` (`i, j, r` distinct). -/
private theorem k3_substLinear_dvd_prod {K : Type*} [Field K] {n : Nat}
    {I : QuadraticDepth4Id K n 3} {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {L Q : MvPolynomial (Fin n) K} (hL : L ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors)
    {φ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K}
    (hker : ∀ f, φ f = 0 ↔ L ∣ f) :
    φ Q ∣ ((I.terms r).factors.map φ).prod := by
  have hφTi : φ (I.terms i).evalTerm = 0 := (hker _).mpr ((I.terms i).dvd_evalTerm hL)
  have hφ_jr : φ (I.terms j).evalTerm + φ (I.terms r).evalTerm = 0 := by
    have h := congrArg φ (sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero hij hir hjr)
    simpa [hφTi] using h
  refine dvd_map_factors_prod_of_dvd_map_evalTerm φ ?_
  rw [eq_neg_of_add_eq_zero_right hφ_jr]
  exact dvd_neg.mpr (map_dvd φ ((I.terms j).dvd_evalTerm hQ))

/-- **Exact 3-Colored Sylvester–Gallai Theorem for Simple Homogeneous Linear `ΣΠΣ(3)`:**
Over every field `K` and every `n`, let `I : QuadraticDepth4Id K n 3` be simple with every
factor homogeneous of degree `1`. Then for any distinct indices `i ≠ j` (with third index `r`),
and any factors `P ∈ (I.terms i).factors` and `Q ∈ (I.terms j).factors`, there exists a factor
`R ∈ (I.terms r).factors` and scalars `α β : K` with `α ≠ 0` such that
`Q = C α * R + C β * P` (collinearity / linear dependence of `(P, Q, R)`). -/
theorem homog_linear_k3_sylvester_gallai {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) (hS : I.IsSimple)
    (hhom : ∀ idx : Fin 3, ∀ F ∈ (I.terms idx).factors, F.IsHomogeneous 1)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {P Q : MvPolynomial (Fin n) K}
    (hP : P ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors) :
    ∃ R ∈ (I.terms r).factors, ∃ α β : K, α ≠ 0 ∧ Q = C α * R + C β * P := by
  have hP_deg : P.totalDegree = 1 :=
    (hhom i P hP).totalDegree ((I.terms i).factors_quad P hP).1.ne_zero
  obtain ⟨φ, hker, _, _, hφ_hom⟩ := exists_linear_pivot_hom hP_deg
  have hφQ_ne0 : φ Q ≠ 0 := k3_substLinear_ne_zero hS hij hP hQ hker
  have hφQ_deg : (φ Q).totalDegree = 1 :=
    (hφ_hom (hhom i P hP) Q (hhom j Q hQ)).totalDegree hφQ_ne0
  obtain ⟨R, hR_mem, hφQ_dvd_φR⟩ := exists_mem_dvd_of_prime_dvd_map_prod
    (prime_of_totalDegree_eq_one hφQ_deg) φ (k3_substLinear_dvd_prod hij hir hjr hP hQ hker)
  have hφR_ne0 : φ R ≠ 0 := k3_substLinear_ne_zero hS hir hP hR_mem hker
  have hφR_deg : (φ R).totalDegree = 1 :=
    (hφ_hom (hhom i P hP) R (hhom r R hR_mem)).totalDegree hφR_ne0
  obtain ⟨γ, hγ⟩ := exists_C_mul_of_dvd_deg_le_one hφQ_deg (by omega) hφQ_dvd_φR
  have hγ_ne0 : γ ≠ 0 := fun h0 => hφR_ne0 (by simpa [h0] using hγ)
  have hφ_diff : φ (Q - C γ⁻¹ * R) = 0 := by
    rw [map_sub, map_mul, algHom_C, algebraMap_eq, hγ, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hγ_ne0, map_one, one_mul, sub_self]
  have hdiff_deg : (Q - C γ⁻¹ * R).totalDegree ≤ 1 := by
    total_degree [
      (hhom j Q hQ).totalDegree ((I.terms j).factors_quad Q hQ).1.ne_zero,
      (hhom r R hR_mem).totalDegree ((I.terms r).factors_quad R hR_mem).1.ne_zero]
  obtain ⟨β, hβ⟩ := exists_C_mul_of_dvd_deg_le_one hP_deg hdiff_deg ((hker _).mp hφ_diff)
  exact ⟨R, hR_mem, γ⁻¹, β, inv_ne_zero hγ_ne0, by linear_combination hβ⟩

/-- **Sharp `ΣΠΣ(3)` Rank Bound (`factorRank ≤ |T_r| + 1`):**
In every homogeneous linear `k = 3` identity over any field `K`, the factor-span rank is at most
`(I.terms r).factors.length + 1` for every `r : Fin 3` (tightly achieved by
`x(y - z) + y(z - x) + z(x - y) = 0`, where `|T_r| = 2` and `factorRank = 3`). -/
theorem homog_linear_k3_rank_le_len_succ {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3)
    (hhom : ∀ idx : Fin 3, ∀ F ∈ (I.terms idx).factors, F.IsHomogeneous 1)
    (r : Fin 3) :
    I.factorRank ≤ (I.terms r).factors.length + 1 := by
  classical
  induction hm : (I.terms r).factors.length using Nat.strong_induction_on generalizing I with
  | ind m ih =>
    by_cases hS : I.IsSimple
    · by_cases hne : ∀ idx : Fin 3, (I.terms idx).factors ≠ []
      · have ⟨hij, hir, hjr, htri⟩ : r + 1 ≠ r + 2 ∧ r + 1 ≠ r ∧ r + 2 ≠ r ∧
            ∀ idx, idx = r ∨ idx = r + 1 ∨ idx = r + 2 := by fin_cases r <;> decide
        let S := insert ((I.terms (r + 1)).factors.head (hne _)) (I.terms r).factors.toFinset
        have hmem {a b} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) {G F}
            (hG : G ∈ (I.terms a).factors) (hGS : G ∈ Submodule.span K (S : Set _))
            (hF : F ∈ (I.terms b).factors) : F ∈ Submodule.span K (S : Set _) :=
          let ⟨R, hR, α, β, _, h⟩ := homog_linear_k3_sylvester_gallai I hS hhom hab har hbr hG hF
          by simpa only [h, MvPolynomial.C_mul'] using Submodule.add_mem _ (Submodule.smul_mem _ α
              (Submodule.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hR))))
              (Submodule.smul_mem _ β hGS)
        have hQ_in {F} := hmem hij hir hjr (List.head_mem (hne _))
          (Submodule.subset_span (Finset.mem_insert_self _ _)) (F := F)
        refine (factorRank_le_card_of_span_le (S := S) fun F ⟨idx, hF⟩ => ?_).trans <|
          (Finset.card_insert_le _ _).trans (hm ▸ Nat.add_le_add_right (List.toFinset_card_le _) 1)
        rcases htri idx with rfl | rfl | rfl
        · exact Submodule.subset_span (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hF))
        · exact hmem hij.symm hjr hir (List.head_mem (hne _)) (hQ_in (List.head_mem (hne _))) hF
        · exact hQ_in hF
      · obtain ⟨t, ht⟩ := (not_forall.mp hne).imp fun _ => of_not_not
        refine (factorRank_le_card_of_span_le (S := ∅) fun F ⟨idx, hF⟩ => ?_).trans (Nat.zero_le _)
        have hit : t ≠ idx := fun h => List.not_mem_nil (ht ▸ h ▸ hF)
        obtain ⟨u, htu, hiu⟩ : ∃ u : Fin 3, t ≠ u ∧ idx ≠ u :=
          ⟨-t - idx, (by decide : ∀ a b : Fin 3, a ≠ b → a ≠ -a - b ∧ b ≠ -a - b) t idx hit⟩
        have hev0 {s G} (hG : G ∈ (I.terms s).factors) : constantCoeff (I.terms s).evalTerm = 0 :=
          zero_dvd_iff.mp (((constantCoeff_eq G).trans ((hhom s G hG).coeff_eq_zero (by simp))) ▸
            map_dvd constantCoeff ((I.terms s).dvd_evalTerm hG))
        have h3 := sum3_perm (fun s => (I.terms s).evalTerm) I.sum_eq_zero htu hit hiu.symm
        have h0 : constantCoeff (I.terms t).evalTerm + constantCoeff (I.terms u).evalTerm = 0 := by
          simpa only [map_add, map_zero, hev0 hF, add_zero] using congrArg constantCoeff h3
        have hu : (I.terms u).factors = [] := List.eq_nil_iff_forall_not_mem.mpr fun G hG => by
          rw [hev0 hG, add_zero, QuadProductTerm.evalTerm, ht, List.prod_nil, mul_one] at h0
          exact (I.terms t).coeff_ne_zero (by simpa only [constantCoeff_C] using h0)
        rw [QuadProductTerm.evalTerm, ht, QuadProductTerm.evalTerm, hu] at h3 h0
        simp only [List.prod_nil, mul_one, constantCoeff_C] at h0
        simp only [List.prod_nil, mul_one, ← map_add, h0, map_zero, zero_add] at h3
        exact False.elim ((I.terms idx).evalTerm_ne_zero h3)
    · obtain ⟨P, hP, hAll⟩ := (not_forall.mp hS).imp fun _ h => (not_imp.mp h).imp_right of_not_not
      choose Q hQ α hα hQP using fun idx => exists_mem_associated_of_dvd_evalTerm hP (hAll idx)
      let J' : QuadraticDepth4Id K n 3 := ⟨fun idx => ⟨(I.terms idx).coeff * α idx,
        mul_ne_zero (I.terms idx).coeff_ne_zero (hα idx), (I.terms idx).factors.erase (Q idx),
        fun F hF => (I.terms idx).factors_quad F (List.mem_of_mem_erase hF)⟩,
        (mul_eq_zero.mp ((Finset.sum_mul ..).trans ((Finset.sum_congr rfl fun idx _ => by
          simp only [QuadProductTerm.evalTerm, map_mul, ← List.prod_erase (hQ idx), hQP idx]
          ring).trans I.sum_eq_zero))).resolve_right hP.ne_zero⟩
      have hpos : 0 < m := hm ▸ List.length_pos_of_mem (hQ r)
      have hih := ih _ (Nat.sub_lt hpos Nat.one_pos) J' (fun idx F hF =>
        hhom idx F (List.mem_of_mem_erase hF)) (hm ▸ List.length_erase_of_mem (hQ r))
      have hle : I.factorSpan ≤ J'.factorSpan ⊔ (K ∙ P) := Submodule.span_le.mpr fun F ⟨idx, hF⟩ =>
        if hFQ : F = Q idx then Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr
          ⟨α idx, by rw [← MvPolynomial.C_mul', ← hQP idx, hFQ]⟩)
        else Submodule.mem_sup_left (Submodule.subset_span ⟨idx, (List.mem_erase_of_ne hFQ).mpr hF⟩)
      have hfin : I.factorRank ≤ J'.factorRank + 1 := (Submodule.finrank_mono hle).trans
        ((Nat.le_add_right _ _).trans_eq ((Submodule.finrank_sup_add_finrank_inf_eq
          J'.factorSpan (K ∙ P)).trans (congrArg _ (finrank_span_singleton hP.ne_zero))))
      omega

/-- If `P, Q, R : MvPolynomial (Fin n) K` are homogeneous of degree `d` and
`R ∈ Ideal.span {P, Q}`, then `R = C α * P + C β * Q`. -/
private theorem homog_deg_ideal_span_eq_linear_span {K : Type*} [Field K] {n d : Nat}
    {P Q R : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hR : R.IsHomogeneous d)
    (hmem : R ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K))) :
    ∃ α β : K, R = C α * P + C β * Q := by
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp hmem
  refine ⟨A.coeff 0, B.coeff 0, ?_⟩
  have h := congrArg (MvPolynomial.homogeneousComponent d) hAB.symm
  rw [MvPolynomial.homogeneousComponent_eq_self hR, map_add, mul_comm A P, mul_comm B Q,
    MvPolynomial.homogeneousComponent_mul_of_isHomogeneous_ge hP le_rfl,
    MvPolynomial.homogeneousComponent_mul_of_isHomogeneous_ge hQ le_rfl,
    Nat.sub_self, MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_zero,
    mul_comm P, mul_comm Q] at h
  exact h

/-- In any `QuadraticDepth4Id K n 3`, for any factor `P ∈ T_i` and `Q ∈ T_j` (`i ≠ j`),
the product of factors of the third term `T_r` lies in `Ideal.span {P, Q}`. -/
private theorem quad_k3_third_prod_mem_ideal {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {P Q : MvPolynomial (Fin n) K}
    (hP : P ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors) :
    (I.terms r).factors.prod ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
  have hsum3 := sum3_perm (fun t => (I.terms t).evalTerm) I.sum_eq_zero hij hir hjr
  obtain ⟨u, hu⟩ := (I.terms i).dvd_evalTerm hP
  obtain ⟨v, hv⟩ := (I.terms j).dvd_evalTerm hQ
  have hTi_mem : (I.terms i).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) :=
    hu ▸ Ideal.mul_mem_right u _ (Ideal.subset_span (Set.mem_insert P _))
  have hTj_mem : (I.terms j).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) :=
    hv ▸ Ideal.mul_mem_right v _ (Ideal.subset_span (Set.mem_insert_of_mem P (Set.mem_singleton Q)))
  have hTr_mem : (I.terms r).evalTerm ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) :=
    eq_neg_of_add_eq_zero_right hsum3 ▸ Submodule.neg_mem _ (Submodule.add_mem _ hTi_mem hTj_mem)
  have hprod_eq : (I.terms r).factors.prod = C (I.terms r).coeff⁻¹ * (I.terms r).evalTerm := by
    simp [QuadProductTerm.evalTerm, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (I.terms r).coeff_ne_zero]
  exact hprod_eq ▸ Ideal.mul_mem_left _ _ hTr_mem

/-- **Prime-Pair Quadratic Sylvester–Gallai Theorem for Homogeneous `k = 3`:**
In any homogeneous degree-2 `QuadraticDepth4Id K n 3`, whenever `P ∈ (I.terms i).factors`
and `Q ∈ (I.terms j).factors` (`i ≠ j`) generate a **prime ideal** `Ideal.span {P, Q}`,
there exists a factor `R ∈ (I.terms r).factors` (third term) that lies literally in
`Submodule.span K {P, Q}` (`R = C α * P + C β * Q`). -/
theorem quad_k3_prime_pair_sg_triple {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3)
    (hhom2 : ∀ idx : Fin 3, ∀ F ∈ (I.terms idx).factors, F.IsHomogeneous 2)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {P Q : MvPolynomial (Fin n) K}
    (hP : P ∈ (I.terms i).factors) (hQ : Q ∈ (I.terms j).factors)
    (hprime : (Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K))).IsPrime) :
    ∃ R ∈ (I.terms r).factors, ∃ α β : K, R = C α * P + C β * Q := by
  have hprod := quad_k3_third_prod_mem_ideal I hij hir hjr hP hQ
  obtain ⟨R, hR, hRmem⟩ : ∃ R ∈ (I.terms r).factors,
      R ∈ Ideal.span ({P, Q} : Set (MvPolynomial (Fin n) K)) := by
    simpa using (hprime.multiset_prod_mem_iff_exists_mem ((I.terms r).factors : Multiset _)).mp
      (by simpa using hprod)
  obtain ⟨α, β, hEq⟩ := homog_deg_ideal_span_eq_linear_span
    (hhom2 i P hP) (hhom2 j Q hQ) (hhom2 r R hR) hRmem
  exact ⟨R, hR, α, β, hEq⟩

/-- **Peleg–Shpilka Linear-Pivot Structure Theorem for Mixed Quadratic `k = 3` Identities**
([Peleg and Shpilka][PelegShpilka2021]):
In any simple `QuadraticDepth4Id K n 3` over any field `K`, for any linear factor
`L ∈ (I.terms i).factors` (`L.totalDegree = 1`) and any factor `Q ∈ (I.terms j).factors`
(`j ≠ i`), one of four algebraic outcomes holds:
1. *(Constant modulo `L`)* `∃ γ M, Q = C γ + L * M`; OR
2. *(Associated modulo `L` — Quadratic SG relation)* `∃ R ∈ T_r, ∃ α ≠ 0, M,
   Q = C α * R + L * M`; OR
3. *(Degree-2 factor of `T_r` splits through `Q` modulo `L`)* `∃ R ∈ T_r, ∃ U M,
   U.totalDegree = 1 ∧ R = Q * U + L * M`; OR
4. *(Quadratic `Q` splits modulo `L` into two degree-1 factors dividing factors of `T_r`)*
   `∃ F1 F2 R1 R2, R1 ∈ T_r ∧ R2 ∈ T_r ∧ F1.totalDegree = 1 ∧ F2.totalDegree = 1 ∧
   L ∣ (Q - F1 * F2) ∧ (∃ M1, F1 ∣ (R1 + L * M1)) ∧ (∃ M2, F2 ∣ (R2 + L * M2))`. -/
theorem quad_k3_linear_pivot_dichotomy {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) (hS : I.IsSimple)
    {i j r : Fin 3} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {L Q : MvPolynomial (Fin n) K}
    (hL : L ∈ (I.terms i).factors) (hLdeg : L.totalDegree = 1)
    (hQ : Q ∈ (I.terms j).factors) :
    (∃ (γ : K) (M : MvPolynomial (Fin n) K), Q = C γ + L * M) ∨
    (∃ R ∈ (I.terms r).factors, ∃ (α : K) (M : MvPolynomial (Fin n) K),
      α ≠ 0 ∧ Q = C α * R + L * M) ∨
    (∃ R ∈ (I.terms r).factors, ∃ (U M : MvPolynomial (Fin n) K),
      U.totalDegree = 1 ∧ R = Q * U + L * M) ∨
    (∃ (F1 F2 : MvPolynomial (Fin n) K) (R1 R2 : MvPolynomial (Fin n) K),
      R1 ∈ (I.terms r).factors ∧ R2 ∈ (I.terms r).factors ∧
      F1.totalDegree = 1 ∧ F2.totalDegree = 1 ∧
      L ∣ (Q - F1 * F2) ∧
      (∃ M1, F1 ∣ (R1 + L * M1)) ∧ (∃ M2, F2 ∣ (R2 + L * M2))) := by
  obtain ⟨φ, hker, hdiff_L, hφ_deg, _⟩ := exists_linear_pivot_hom hLdeg
  have hφQ_ne0 : φ Q ≠ 0 := k3_substLinear_ne_zero hS hij hL hQ hker
  have hφQ_deg_le : (φ Q).totalDegree ≤ 2 :=
    (hφ_deg Q).trans ((I.terms j).factors_quad Q hQ).2.2
  have hφQ_dvd_prod := k3_substLinear_dvd_prod hij hir hjr hL hQ hker
  by_cases h0 : (φ Q).totalDegree = 0
  · left
    obtain ⟨M, hM⟩ := hdiff_L Q
    refine ⟨(φ Q).coeff 0, M, ?_⟩
    rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0]
    linear_combination hM
  · by_cases hirr : Irreducible (φ Q)
    · obtain ⟨R, hR_mem, u, hu⟩ := exists_mem_dvd_of_prime_dvd_map_prod
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr) φ hφQ_dvd_prod
      have hφR_ne0 : φ R ≠ 0 := k3_substLinear_ne_zero hS hir hL hR_mem hker
      have hφR_deg_le : (φ R).totalDegree ≤ 2 :=
        (hφ_deg R).trans ((I.terms r).factors_quad R hR_mem).2.2
      have hu_ne0 : u ≠ 0 := fun h => hφR_ne0 (by simpa [h] using hu)
      have hsum_deg := hu ▸ MvPolynomial.totalDegree_mul_of_isDomain hφQ_ne0 hu_ne0
      by_cases hu0 : u.totalDegree = 0
      · right; left
        let α : K := u.coeff 0
        have hCu : u = C α := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu0
        have hc0 : α ≠ 0 := fun h => hu_ne0 (by simpa [h] using hCu)
        have hφ_sub : φ (Q - C α⁻¹ * R) = 0 := by
          rw [map_sub, map_mul, algHom_C, algebraMap_eq, hu, hCu, mul_left_comm, ← map_mul,
            inv_mul_cancel₀ hc0, map_one, mul_one, sub_self]
        obtain ⟨M, hM⟩ := (hker _).mp hφ_sub
        exact ⟨R, hR_mem, α⁻¹, M, inv_ne_zero hc0, by linear_combination hM⟩
      · right; right; left
        obtain ⟨MQ, hMQ⟩ := hdiff_L Q
        obtain ⟨MR, hMR⟩ := hdiff_L R
        exact ⟨R, hR_mem, u, MR - MQ * u, by omega, by linear_combination hMR + hu - hMQ * u⟩
    · right; right; right
      have hnu : ¬ IsUnit (φ Q) := fun hu => by
        obtain ⟨k, _, hk⟩ := (isUnit_iff_exists_C_ne_zero _).mp hu
        exact h0 (hk ▸ MvPolynomial.totalDegree_C k)
      have hdeg2 : (φ Q).totalDegree = 2 := by
        have hge1 := one_le_totalDegree_of_not_isUnit hφQ_ne0 hnu
        have hne1 : (φ Q).totalDegree ≠ 1 := fun h1 => hirr (irreducible_of_totalDegree_eq_one h1)
        omega
      obtain ⟨F1, F2, hF12, hF1u, hF2u⟩ : ∃ F1 F2, φ Q = F1 * F2 ∧ ¬ IsUnit F1 ∧ ¬ IsUnit F2 := by
        by_contra h; push Not at h
        exact hirr ⟨hnu, fun a b hab => by_cases Or.inl fun ha => Or.inr (h a b hab ha)⟩
      have ⟨hF1_ne0, hF2_ne0⟩ := mul_ne_zero_iff.mp (hF12 ▸ hφQ_ne0)
      have hF1_ge1 := one_le_totalDegree_of_not_isUnit hF1_ne0 hF1u
      have hF2_ge1 := one_le_totalDegree_of_not_isUnit hF2_ne0 hF2u
      have hFsum := hF12 ▸ MvPolynomial.totalDegree_mul_of_isDomain hF1_ne0 hF2_ne0
      have hF1_deg : F1.totalDegree = 1 := by omega
      have hF2_deg : F2.totalDegree = 1 := by omega
      have hfac : ∀ {F : MvPolynomial (Fin n) K}, F.totalDegree = 1 → F ∣ φ Q →
          ∃ R ∈ (I.terms r).factors, ∃ M, F ∣ (R + L * M) := fun hFdeg hFdvd => by
        obtain ⟨R, hR, hFR⟩ := exists_mem_dvd_of_prime_dvd_map_prod
          (prime_of_totalDegree_eq_one hFdeg) φ (hFdvd.trans hφQ_dvd_prod)
        obtain ⟨M, hM⟩ := hdiff_L R
        exact ⟨R, hR, -M, by rwa [show R + L * -M = φ R by linear_combination hM]⟩
      obtain ⟨R1, hR1_m, hF1R1⟩ := hfac hF1_deg ⟨F2, hF12⟩
      obtain ⟨R2, hR2_m, hF2R2⟩ := hfac hF2_deg ⟨F1, by rw [mul_comm, hF12]⟩
      obtain ⟨MQ, hMQ⟩ := hdiff_L Q
      exact ⟨F1, F2, R1, R2, hR1_m, hR2_m, hF1_deg, hF2_deg, ⟨MQ, hF12 ▸ hMQ⟩, hF1R1, hF2R2⟩

/-- `totalDegree (X i - X j) = 1` for `i ≠ j`. -/
theorem totalDegree_X_sub_X {K : Type*} [Field K] {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    ((X i - X j : MvPolynomial (Fin n) K)).totalDegree = 1 := by
  have hne : (X i - X j : MvPolynomial (Fin n) K) ≠ 0 := fun h0 => by
    have hc := congrArg (·.coeff (Finsupp.single i 1)) h0
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hij] at hc
  exact ((MvPolynomial.isHomogeneous_X K i).sub (MvPolynomial.isHomogeneous_X K j)).totalDegree hne

/-- `IsQuadraticFactor (X i)`. -/
theorem isQuadraticFactor_X {K : Type*} [Field K] {n : Nat} (i : Fin n) :
    IsQuadraticFactor (X i : MvPolynomial (Fin n) K) := by
  have hd : (X i : MvPolynomial (Fin n) K).totalDegree = 1 := MvPolynomial.totalDegree_X i
  exact ⟨irreducible_of_totalDegree_eq_one hd, by omega, by omega⟩

/-- `IsQuadraticFactor (X i - X j)` for `i ≠ j`. -/
theorem isQuadraticFactor_X_sub_X {K : Type*} [Field K] {n : Nat}
    {i j : Fin n} (hij : i ≠ j) :
    IsQuadraticFactor (X i - X j : MvPolynomial (Fin n) K) := by
  have hd := totalDegree_X_sub_X (K := K) hij
  exact ⟨irreducible_of_totalDegree_eq_one hd, by omega, by omega⟩

/-- Minimality for any `k = 3` identity is automatic: since every term is nonzero and
`T_0 + T_1 + T_2 = 0`, any 1-term sum is `T_i ≠ 0` and any 2-term sum is `-T_r ≠ 0`. -/
theorem isMinimal_of_k3 {K : Type*} [Field K] {n : Nat}
    (I : QuadraticDepth4Id K n 3) : I.IsMinimal := by
  intro S hSne hSuniv hsum
  have hcard_lt : S.card < 3 := by
    simpa using Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSuniv⟩)
  have hcard_pos : 0 < S.card := Finset.Nonempty.card_pos hSne
  by_cases hc1 : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
    exact (I.terms i).evalTerm_ne_zero (by simpa using hsum)
  · have hccard : Sᶜ.card = 1 := by have := Finset.card_compl S; simp at this; omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hccard
    have htot := I.sum_eq_zero
    rw [← Finset.sum_add_sum_compl S, hr, Finset.sum_singleton, hsum, zero_add] at htot
    exact (I.terms r).evalTerm_ne_zero htot

/-- Pair monomial exponent `single (2r) 1 + single (2r + 1) 1` on `Fin (2 * k)`. -/
private noncomputable def cyclePairMono (k : Nat) (r : Fin k) : Fin (2 * k) →₀ Nat :=
  Finsupp.single ⟨2 * r.val, by omega⟩ 1 + Finsupp.single ⟨2 * r.val + 1, by omega⟩ 1

/-- Pair product `X (2i) * X (2i + 1)` on `Fin (2 * k)`. -/
private noncomputable def cyclePairVar (K : Type*) [Field K] (k : Nat) (i : Fin k) :
    MvPolynomial (Fin (2 * k)) K :=
  X ⟨2 * i.val, by omega⟩ * X ⟨2 * i.val + 1, by omega⟩

/-- On `n = 2k` variables `(x_0, y_0, ..., x_{k-1}, y_{k-1})`, the `i`-th irreducible degree-2
bilinear determinant `X (2i) * X (2i + 1) - X (2((i + 1) % k)) * X (2((i + 1) % k) + 1)`. -/
private noncomputable def cycleQuadPoly (K : Type*) [Field K] (k : Nat) (i : Fin k) :
    MvPolynomial (Fin (2 * k)) K :=
  cyclePairVar K k i + C (-1 : K) * cyclePairVar K k (finRotate k i)

/-- `finRotate k i ≠ i` for `k ≥ 3`. -/
private theorem finRotate_ne_self {k : Nat} (hk : 3 ≤ k) (i : Fin k) :
    finRotate k i ≠ i := by
  have : NeZero k := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have hv := congrArg Fin.val (add_left_cancel (h.trans (add_zero i).symm))
  simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv

/-- Every `cycleQuadPoly K k i` (`k ≥ 3`) is an irreducible quadratic factor over `K`. -/
private theorem cycleQuadPoly_isQuadraticFactor (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k)
    (i : Fin k) :
    IsQuadraticFactor (cycleQuadPoly K k i) := by
  have hne : (finRotate k i).val ≠ i.val := Fin.val_ne_of_ne (finRotate_ne_self hk i)
  have hbd : Irreducible (cycleQuadPoly K k i) ∧ (cycleQuadPoly K k i).totalDegree = 2 := by
    unfold cycleQuadPoly cyclePairVar
    refine bilinear_det_irreducible (K := K) (n := 2 * k)
      (a := ⟨2 * i.val, by omega⟩) (b := ⟨2 * (finRotate k i).val, by omega⟩)
      (c := ⟨2 * (finRotate k i).val + 1, by omega⟩) (d := ⟨2 * i.val + 1, by omega⟩)
      ?_ ?_ ?_ ?_ ?_ (neg_ne_zero.mpr one_ne_zero)
    all_goals exact Fin.ne_of_val_ne (by dsimp; omega)
  exact ⟨hbd.1, by omega, by omega⟩

/-- The `k`-cycle quadratic depth-4 identity `∑_{i=0}^{k-1} cycleQuadPoly K k i = 0`. -/
noncomputable def cycleQuadId (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k) :
    QuadraticDepth4Id K (2 * k) k where
  terms i := {
    coeff := 1
    coeff_ne_zero := one_ne_zero
    factors := [cycleQuadPoly K k i]
    factors_quad := fun P hP =>
      List.mem_singleton.mp hP ▸ cycleQuadPoly_isQuadraticFactor K k hk i
  }
  sum_eq_zero := by
    have hterm : ∀ i : Fin k,
        (C (1 : K) * [cycleQuadPoly K k i].prod) =
          cyclePairVar K k i - cyclePairVar K k (finRotate k i) := fun i => by
      simp [cycleQuadPoly, sub_eq_add_neg]
    change ∑ i : Fin k, (C (1 : K) * [cycleQuadPoly K k i].prod) = 0
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate k) (cyclePairVar K k), sub_self]

/-- Helper: coefficient of pair monomial `cyclePairMono k r` in `cycleQuadPoly K k i`. -/
private theorem coeff_pair_cycleQuadPoly (K : Type*) [Field K] (k : Nat) (i r : Fin k) :
    (cycleQuadPoly K k i).coeff (cyclePairMono k r) =
      (if i = r then (1 : K) else 0) - (if finRotate k i = r then (1 : K) else 0) := by
  have hinj : ∀ a b : Fin k,
      (Finsupp.single (⟨2 * a.val, by omega⟩ : Fin (2 * k)) 1 +
        Finsupp.single ⟨2 * a.val + 1, by omega⟩ 1 =
      Finsupp.single ⟨2 * b.val, by omega⟩ 1 +
        Finsupp.single ⟨2 * b.val + 1, by omega⟩ 1) ↔ a = b := fun a b => by
    rw [single_add_single_eq_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [Fin.ext_iff] at h ⊢ <;> omega
    · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
  simp only [cycleQuadPoly, cyclePairVar, cyclePairMono, AddMonoidAlgebra.coeff_add,
    add_apply, MvPolynomial.coeff_C_mul, coeff_pair_X_mul_X]
  rw [if_congr (hinj i r) rfl rfl, if_congr (hinj (finRotate k i) r) rfl rfl]
  ring

/-- **Infinite `k`-Cycle Rank Family Over Every Field `K`:**
For every field `K` and every `k ≥ 3`, `cycleQuadId K k hk` is a simple, minimal
quadratic depth-4 identity of top fan-in `k` with exact `factorRank = k - 1`
(attaining `single_factor_rank_le_k_sub_one`). -/
theorem cycle_quadratic_rank_k_sub_one (K : Type*) [Field K] (k : Nat) (hk : 3 ≤ k) :
    (cycleQuadId K k hk).IsSimpleMinimal ∧ (cycleQuadId K k hk).factorRank = k - 1 := by
  have : NeZero k := ⟨by omega⟩
  have hS : (cycleQuadId K k hk).IsSimple := by
    intro P hPir hAll
    have hd : ∀ i : Fin k, Associated P (cycleQuadPoly K k i) := fun i =>
      hPir.associated_of_dvd (cycleQuadPoly_isQuadraticFactor K k hk i).1
        (by simpa [cycleQuadId, QuadProductTerm.evalTerm] using hAll i)
    obtain ⟨c, hc, hEq⟩ := associated_iff_exists_C_ne_zero.mp ((hd 0).symm.trans (hd 1))
    have hcoeff := congrArg (·.coeff (cyclePairMono k 0)) hEq
    have h10 : (1 : Fin k) ≠ 0 :=
      Fin.ne_of_val_ne (by rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)]; omega)
    have h20 : (1 + 1 : Fin k) ≠ 0 := Fin.ne_of_val_ne (by
      rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < k),
        Nat.mod_eq_of_lt (by omega : 2 < k)]
      omega)
    rw [MvPolynomial.coeff_C_mul, coeff_pair_cycleQuadPoly, coeff_pair_cycleQuadPoly,
      finRotate_apply, finRotate_apply, zero_add] at hcoeff
    simp only [h10, h20, ↓reduceIte, sub_zero, mul_one] at hcoeff
    exact hc hcoeff.symm
  have hM : (cycleQuadId K k hk).IsMinimal := by
    intro S hSne hSuniv hsum
    have hex_edge : ∃ i ∈ S, finRotate k i ∉ S := by
      by_contra hall
      push Not at hall
      obtain ⟨i0, hi0⟩ := hSne
      have hreach : ∀ t : ℕ, (finRotate k)^[t] i0 ∈ S :=
        Nat.rec hi0 fun _ ih => by simpa [Function.iterate_succ_apply'] using hall _ ih
      exact hSuniv (Finset.eq_univ_of_forall fun x => by
        simpa [← finCycle_eq_finRotate_iterate] using hreach (x - i0).val)
    obtain ⟨i, hiS, hnextNotS⟩ := hex_edge
    have hc := congrArg (·.coeff (cyclePairMono k (finRotate k i))) hsum
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_sum,
      cycleQuadId, QuadProductTerm.evalTerm, List.prod_singleton, map_one, one_mul,
      coeff_pair_cycleQuadPoly, Finset.sum_sub_distrib, (finRotate k).injective.eq_iff,
      Finset.sum_ite_eq', hiS, hnextNotS, ↓reduceIte, zero_sub, neg_eq_zero] at hc
    exact one_ne_zero hc
  let v : Fin (k - 1) → MvPolynomial (Fin (2 * k)) K :=
    fun j => cycleQuadPoly K k ⟨j.val, by omega⟩
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hind : ∀ t : Nat, (ht : t < k - 1) → g ⟨t, ht⟩ = 0 := fun t =>
      Nat.strong_induction_on t fun t ih ht => by
        let r : Fin k := ⟨t, by omega⟩
        have hc := congrArg (·.coeff (cyclePairMono k r)) hg
        rw [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_sum,
          Finset.sum_eq_single (⟨t, ht⟩ : Fin (k - 1))] at hc
        · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_pair_cycleQuadPoly] at hc
          have hne := finRotate_ne_self hk r
          simp only [r, hne, ↓reduceIte, sub_zero, mul_one] at hc
          exact hc
        · intro j _ hjt
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_pair_cycleQuadPoly]
          have hj_ne : (⟨j.val, by omega⟩ : Fin k) ≠ r :=
            fun h => hjt (Fin.ext (by simpa [r] using congrArg Fin.val h))
          by_cases hnext : finRotate k ⟨j.val, by omega⟩ = r
          · have hlt : j.val < t := by
              have hv := congrArg Fin.val hnext
              rw [finRotate_apply] at hv
              simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k),
                Nat.mod_eq_of_lt (by omega : j.val + 1 < k), r] at hv
              omega
            rw [ih j.val hlt j.isLt, zero_mul]
          · simp only [hj_ne, hnext, ↓reduceIte, sub_self, mul_zero]
        · exact fun hnot => (hnot (Finset.mem_univ _)).elim
    exact fun j => hind j.val j.isLt
  have hle := single_factor_rank_le_k_sub_one (by omega) (cycleQuadId K k hk) (fun _ => rfl)
  have hge : k - 1 ≤ (cycleQuadId K k hk).factorRank := by
    have hsub : Submodule.span K (Set.range v) ≤ (cycleQuadId K k hk).factorSpan :=
      Submodule.span_le.mpr fun _ ⟨j, hj⟩ =>
        hj ▸ Submodule.subset_span ⟨⟨j.val, by omega⟩, List.mem_singleton_self _⟩
    have h1 := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hv_lin, Fintype.card_fin] at h1
  exact ⟨⟨hS, hM⟩, le_antisymm hle hge⟩

end Cslib.Circuits.Arithmetic.DepthFour
