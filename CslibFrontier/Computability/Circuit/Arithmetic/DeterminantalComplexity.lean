/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Projection
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GrenetPermanent
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HessianPermanent

/-!
# Determinantal complexity: universality, Grenet's upper bound and the Mignon–Ressayre lower bound

A polynomial `f` has a *determinantal representation of size `m`* if it is the determinant of an
`m × m` matrix whose entries are affine-linear polynomials (total degree at most one). Its
*determinantal complexity* `determinantalComplexity f : ℕ∞` is the least such `m`.

**Valiant's universality** [Valiant][Valiant1979Algebra]: over every commutative ring `K` and
arbitrary variable index type `σ` (with no finiteness or decidability assumption on `σ` and no
nontriviality assumption on `K`), every polynomial `f : MvPolynomial σ K` is a projection of a
generic determinant (`exists_isProjection_det` in
`CslibFrontier/Computability/Circuit/Arithmetic/Determinant/Projection.lean`), so `f` has a
determinantal representation of some finite size (`exists_hasDeterminantalRepresentation`), finite
determinantal complexity (`determinantalComplexity_lt_top`), and an attaining representation
(`exists_hasDeterminantalRepresentation_eq_determinantalComplexity`). Arithmetic formulas achieve
the explicit linear bound `F.size + 1` in
`CslibFrontier/Computability/Circuit/Arithmetic/Determinant/Formula.lean`.

**Grenet's theorem** [Grenet][Grenet2011]: the generic `n × n` permanent is a projection of the
generic `(2ⁿ - 1) × (2ⁿ - 1)` determinant (`isProjection_permanent_det_two_pow_sub_one`), over
every commutative ring. Hence `dc(perm_n) ≤ 2ⁿ - 1` (`determinantalComplexity_permanent_le`). The
matrix is `Cslib.ForMathlib.Matrix.grenetMatrix`.

**Mignon–Ressayre theorem** [Mignon and Ressayre][MignonRessayre2004]: over a field of
characteristic zero, the generic `n × n` permanent has determinantal complexity at least `n² / 2`
(`sq_le_two_mul_determinantalComplexity_permanent_of_charZero`). With Grenet's theorem,
`n² / 2 ≤ dc(perm_n) ≤ 2ⁿ - 1` in characteristic zero. The proof compares Hessian ranks
at a zero of the permanent. The Hessian of the determinant of a matrix of affine polynomials has
rank at most `2 m` at every zero of the determinant (`Matrix.rank_hessian_det_le`), while the
Hessian of the permanent has full rank `n²` at the Mignon–Ressayre point
(`Matrix.rank_hessian_permanent_mignonRessayrePoint`).

The general-field statement `sq_le_two_mul_determinantalComplexity_permanent` only assumes
`(n - 1)! ≠ 0` in the field, that is, characteristic zero or a characteristic at least `n`.
Mignon and Ressayre state characteristic zero. For every field with `(2 : K) ≠ 0` and every `n`,
`CslibFrontier/Computability/Circuit/Arithmetic/Determinant/CaiChenLi.lean` gives a
library-original proof of `n² ≤ 2 · dc(perm_n)`
(`sq_le_two_mul_determinantalComplexity_permanent_of_two_ne_zero`), extending Mignon–Ressayre to
all fields of characteristic other than two. To apply the Mignon–Ressayre bound to a concrete
matrix, use the representation form `sq_le_two_mul_of_hasDeterminantalRepresentation_permanent` or
`Matrix.card_mul_card_le_two_mul_card_of_permanent_eq_det`.

## Main definitions

* `Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation`: `f` is the determinant of an
  `m × m` matrix of affine polynomials.
* `Cslib.Circuits.Arithmetic.determinantalComplexity`: the least such `m`, in `ℕ∞`.

## Main results

* `Cslib.Circuits.Arithmetic.hasDeterminantalRepresentation_of_isProjection`: a projection of the
  generic `m × m` determinant has a determinantal representation of size `m`.
* `Cslib.Circuits.Arithmetic.exists_hasDeterminantalRepresentation`,
  `Cslib.Circuits.Arithmetic.determinantalComplexity_lt_top`,
  `Cslib.Circuits.Arithmetic.exists_hasDeterminantalRepresentation_eq_determinantalComplexity`:
  Valiant's universality: every multivariate polynomial over a commutative ring has finite
  determinantal complexity and an attaining representation.
* `Cslib.Circuits.Arithmetic.isProjection_permanent_det_two_pow_sub_one`: Grenet's theorem, the
  `n × n` permanent is a projection of the `(2ⁿ - 1) × (2ⁿ - 1)` determinant.
* `Cslib.Circuits.Arithmetic.determinantalComplexity_permanent_le`: `dc(perm_n) ≤ 2ⁿ - 1`.
* `Cslib.Circuits.Arithmetic.sq_le_two_mul_of_hasDeterminantalRepresentation_permanent`: a
  determinantal representation of the `n × n` permanent has size at least `n² / 2`.
* `Cslib.Circuits.Arithmetic.sq_le_two_mul_determinantalComplexity_permanent_of_charZero`:
  `n² ≤ 2 · dc(perm_n)` in characteristic zero.
* `Cslib.Circuits.Arithmetic.sq_le_two_mul_of_isProjection_permanent_det`: if the `n × n`
  permanent is a projection of the `m × m` determinant, then `n² ≤ 2 m`.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra], §1–§2, Theorem 1
  (pp. 249–251)
* [B. Grenet, *An upper bound for the permanent versus determinant problem*][Grenet2011]
* [T. Mignon, N. Ressayre, *A quadratic bound for the determinant and permanent
  problem*][MignonRessayre2004]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey], chapter "Determinantal Complexity Lower Bounds",
  Theorem `thm:Mignon-Ressayre-mainthm`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.Matrix (grenetMatrix_apply_eq permanent_eq_det_grenetMatrix)

section Defs

variable {K : Type*} [CommRing K] {σ : Type*}

/-- `f` is the determinant of an `m × m` matrix whose entries are affine-linear polynomials, that
is, polynomials of total degree at most one. -/
@[expose] def HasDeterminantalRepresentation (f : MvPolynomial σ K) (m : ℕ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K), (∀ i j, (A i j).totalDegree ≤ 1) ∧ A.det = f

/-- The *determinantal complexity* of `f`: the least size of a determinantal representation of
`f`, or `⊤` if there is none. -/
noncomputable def determinantalComplexity (f : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : HasDeterminantalRepresentation f m), (m : ℕ∞)

/-- Every determinantal representation of size `m` bounds `determinantalComplexity f` by `m`. -/
theorem determinantalComplexity_le {f : MvPolynomial σ K} {m : ℕ}
    (h : HasDeterminantalRepresentation f m) : determinantalComplexity f ≤ m :=
  iInf₂_le m h

/-- `k ≤ determinantalComplexity f` holds exactly when every determinantal representation of `f` has
size at least `k`. -/
theorem le_determinantalComplexity_iff {f : MvPolynomial σ K} {k : ℕ∞} :
    k ≤ determinantalComplexity f ↔ ∀ m, HasDeterminantalRepresentation f m → k ≤ m :=
  le_iInf₂_iff

/-- Monotonicity of exact determinantal representations in matrix dimension: padding with an
identity block preserves the determinant and the affine-entry bound. -/
theorem HasDeterminantalRepresentation.mono {f : MvPolynomial σ K} {m k : ℕ}
    (h : HasDeterminantalRepresentation f m) (hmk : m ≤ k) :
    HasDeterminantalRepresentation f k := by
  obtain ⟨A, hA, rfl⟩ := h
  let e : Fin m ⊕ Fin (k - m) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmk))
  let B : Matrix (Fin k) (Fin k) (MvPolynomial σ K) :=
    Matrix.reindex e e (Matrix.fromBlocks A 0 0 1)
  refine ⟨B, fun i j => ?_, ?_⟩
  · simp only [B, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : e.symm i with
    | inl i' =>
      cases hj : e.symm j with
      | inl j' => simpa [Matrix.fromBlocks_apply₁₁] using hA i' j'
      | inr j' => simp [Matrix.fromBlocks_apply₁₂]
    | inr i' =>
      cases hj : e.symm j with
      | inl j' => simp [Matrix.fromBlocks_apply₂₁]
      | inr j' =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        split_ifs <;> simp
  · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- A projection of the generic `m × m` determinant has a determinantal representation of size
`m`, over every commutative ring `K`. -/
theorem hasDeterminantalRepresentation_of_isProjection {f : MvPolynomial σ K}
    {m : ℕ} (h : IsProjection f (genericMatrix K m).det) : HasDeterminantalRepresentation f m := by
  obtain ⟨ρ, rfl⟩ := h
  refine ⟨(genericMatrix K m).map (projection ρ), fun i j => ?_, ?_⟩
  · simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X]
    rcases ρ (finProdFinEquiv (i, j)) with k | a
    · exact (totalDegree_monomial_le _ _).trans (by simp)
    · simp
  · rw [AlgHom.map_det]
    rfl

/-- The generic `m × m` determinant has a determinantal representation of size `m`. -/
theorem hasDeterminantalRepresentation_det (m : ℕ) :
    HasDeterminantalRepresentation (genericMatrix K m).det m :=
  hasDeterminantalRepresentation_of_isProjection (IsProjection.refl _)

/-- The generic `m × m` determinant has determinantal complexity at most `m`. -/
theorem determinantalComplexity_det_le (m : ℕ) :
    determinantalComplexity (genericMatrix K m).det ≤ m :=
  determinantalComplexity_le (hasDeterminantalRepresentation_det m)

/-- **Valiant's determinantal universality**: over every commutative ring `K` and arbitrary
variable index type `σ`, every polynomial `f : MvPolynomial σ K` has a determinantal representation
of some finite size [Valiant][Valiant1979Algebra]. -/
theorem exists_hasDeterminantalRepresentation (f : MvPolynomial σ K) :
    ∃ m, HasDeterminantalRepresentation f m := by
  obtain ⟨m, hm⟩ := exists_isProjection_det f
  exact ⟨m, hasDeterminantalRepresentation_of_isProjection hm⟩

/-- **Valiant's determinantal universality**: over every commutative ring `K` and arbitrary
variable index type `σ`, every polynomial `f : MvPolynomial σ K` has finite determinantal
complexity [Valiant][Valiant1979Algebra]. -/
theorem determinantalComplexity_lt_top (f : MvPolynomial σ K) :
    determinantalComplexity f < ⊤ := by
  obtain ⟨m, hm⟩ := exists_hasDeterminantalRepresentation f
  exact (determinantalComplexity_le hm).trans_lt (ENat.natCast_lt_top m)

/-- Every polynomial `f : MvPolynomial σ K` over a commutative ring attains its determinantal
complexity at some finite matrix dimension `m`. -/
theorem exists_hasDeterminantalRepresentation_eq_determinantalComplexity
    (f : MvPolynomial σ K) :
    ∃ m : ℕ, HasDeterminantalRepresentation f m ∧ (m : ℕ∞) = determinantalComplexity f := by
  have : Nonempty {m : ℕ // HasDeterminantalRepresentation f m} :=
    nonempty_subtype.2 (exists_hasDeterminantalRepresentation f)
  obtain ⟨⟨m, hm⟩, hmin⟩ := ENat.exists_eq_iInf
    fun m : {m : ℕ // HasDeterminantalRepresentation f m} => (m.val : ℕ∞)
  refine ⟨m, hm, hmin.trans ?_⟩
  simp only [determinantalComplexity, iInf_subtype]

/-- If every determinantal representation of `f` has size `m` satisfying `a ≤ c * m`, then
`(a : ℕ∞) ≤ (c : ℕ∞) * determinantalComplexity f`. -/
theorem le_mul_determinantalComplexity {f : MvPolynomial σ K} {a c : ℕ}
    (h : ∀ m, HasDeterminantalRepresentation f m → a ≤ c * m) :
    (a : ℕ∞) ≤ (c : ℕ∞) * determinantalComplexity f := by
  obtain ⟨m, hm, hmeq⟩ := exists_hasDeterminantalRepresentation_eq_determinantalComplexity f
  rw [← hmeq]
  exact_mod_cast h m hm

/-- Base change of a determinantal representation of `(genericMatrix K n).permanent` along a ring
homomorphism `φ : K →+* L`, reindexing variables from `Fin (n * n)` to `Fin n × Fin n`. -/
theorem HasDeterminantalRepresentation.exists_permanent_eq_det_map {L : Type*} [CommRing L]
    {n m : ℕ} (h : HasDeterminantalRepresentation (genericMatrix K n).permanent m)
    (φ : K →+* L) :
    ∃ A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) L),
      (∀ i j, (A i j).totalDegree ≤ 1) ∧
        (Matrix.mvPolynomialX (Fin n) (Fin n) L).permanent = A.det := by
  obtain ⟨A, hA, hdet⟩ := h
  let f : MvPolynomial (Fin (n * n)) K →+* MvPolynomial (Fin n × Fin n) L :=
    (rename finProdFinEquiv.symm).toRingHom.comp (MvPolynomial.map φ)
  refine ⟨A.map f, fun i j => ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans ((totalDegree_map_le φ (A i j)).trans (hA i j))
  · have hdet' : (A.map f).det = f (genericMatrix K n).permanent := by
      rw [← hdet]
      exact (f.map_det A).symm
    have hpermL : (genericMatrix L n).permanent =
        rename finProdFinEquiv (Matrix.mvPolynomialX (Fin n) (Fin n) L).permanent := by
      rw [AlgHom.map_permanent, genericMatrix_eq_map_rename]
    rw [hdet']
    change _ = rename finProdFinEquiv.symm (MvPolynomial.map φ (genericMatrix K n).permanent)
    rw [map_permanent_genericMatrix, hpermL, rename_rename]
    simp

/-- **Grenet's theorem** [Grenet][Grenet2011]: over every commutative ring, the generic `n × n`
permanent is a projection of the generic `(2ⁿ - 1) × (2ⁿ - 1)` determinant, with every variable
of the determinant sent to a variable of the permanent, to `0` or to `-1`. The matrix is
`Cslib.ForMathlib.Matrix.grenetMatrix`. -/
theorem isProjection_permanent_det_two_pow_sub_one (n : ℕ) :
    IsProjection (genericMatrix K n).permanent (genericMatrix K (2 ^ n - 1)).det := by
  rw [permanent_eq_det_grenetMatrix]
  refine isProjection_det_iff_exists_isSubstMatrix.mpr ⟨_, fun a b => ?_, rfl⟩
  rcases grenetMatrix_apply_eq (genericMatrix K n) a b with ⟨i, j, h⟩ | h | h
  · rw [h]; exact .X (finProdFinEquiv (i, j))
  · rw [h]; exact .zero
  · rw [h]; exact .neg_one

/-- Grenet's theorem as a determinantal representation of size `2ⁿ - 1` of the generic `n × n`
permanent [Grenet][Grenet2011], over every commutative ring. -/
theorem hasDeterminantalRepresentation_permanent_two_pow_sub_one (n : ℕ) :
    HasDeterminantalRepresentation (genericMatrix K n).permanent (2 ^ n - 1) :=
  hasDeterminantalRepresentation_of_isProjection (isProjection_permanent_det_two_pow_sub_one n)

/-- **Grenet's upper bound** [Grenet][Grenet2011]: over every commutative ring, the generic
`n × n` permanent has determinantal complexity at most `2ⁿ - 1`; in particular it is finite. -/
theorem determinantalComplexity_permanent_le (n : ℕ) :
    determinantalComplexity (genericMatrix K n).permanent ≤ (2 ^ n - 1 : ℕ) :=
  determinantalComplexity_le (hasDeterminantalRepresentation_permanent_two_pow_sub_one n)

end Defs

variable {K : Type*} [Field K]

/-- **Mignon–Ressayre bound for representations**: if the generic `n × n` permanent is the
determinant of an `m × m` matrix of affine polynomials over a field with `(n - 1)! ≠ 0`
(characteristic `0` or at least `n`), then `n² ≤ 2 m` [Mignon and Ressayre][MignonRessayre2004]. -/
theorem sq_le_two_mul_of_hasDeterminantalRepresentation_permanent {n m : ℕ}
    (hfact : ((n - 1).factorial : K) ≠ 0)
    (h : HasDeterminantalRepresentation (genericMatrix K n).permanent m) : n ^ 2 ≤ 2 * m := by
  obtain ⟨A, hA, hperm⟩ := h.exists_permanent_eq_det_map (RingHom.id K)
  have := Matrix.card_mul_card_le_two_mul_card_of_permanent_eq_det (ι := Fin n)
    (by simpa using hfact) A hA hperm
  simpa [sq] using this

/-- **Mignon–Ressayre theorem** over a field with `(n - 1)! ≠ 0` (characteristic `0` or at least
`n`): the generic `n × n` permanent has determinantal complexity at least `n² / 2`
[Mignon and Ressayre][MignonRessayre2004]. The determinantal complexity is finite, at most
`2ⁿ - 1` (`determinantalComplexity_permanent_le`); see
`sq_le_two_mul_of_hasDeterminantalRepresentation_permanent` for the form about a given
representation. -/
theorem sq_le_two_mul_determinantalComplexity_permanent {n : ℕ}
    (hfact : ((n - 1).factorial : K) ≠ 0) :
    (n : ℕ∞) ^ 2 ≤ 2 * determinantalComplexity (genericMatrix K n).permanent := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    le_mul_determinantalComplexity fun _ hm =>
      sq_le_two_mul_of_hasDeterminantalRepresentation_permanent hfact hm

/-- **Mignon–Ressayre theorem** [Mignon and Ressayre][MignonRessayre2004]: over a field of
characteristic zero, the generic `n × n` permanent has determinantal complexity at least
`n² / 2`. With `determinantalComplexity_permanent_le`, `n² / 2 ≤ dc(perm_n) ≤ 2ⁿ - 1`; see
`sq_le_two_mul_of_hasDeterminantalRepresentation_permanent` for the form about a given
representation. -/
theorem sq_le_two_mul_determinantalComplexity_permanent_of_charZero [CharZero K] (n : ℕ) :
    (n : ℕ∞) ^ 2 ≤ 2 * determinantalComplexity (genericMatrix K n).permanent :=
  sq_le_two_mul_determinantalComplexity_permanent (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- In characteristic zero, if the generic `n × n` permanent is a projection of the generic
`m × m` determinant, then `n² ≤ 2 m` [Mignon and Ressayre][MignonRessayre2004]. -/
theorem sq_le_two_mul_of_isProjection_permanent_det [CharZero K] {n m : ℕ}
    (h : IsProjection (genericMatrix K n).permanent (genericMatrix K m).det) : n ^ 2 ≤ 2 * m :=
  sq_le_two_mul_of_hasDeterminantalRepresentation_permanent
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (hasDeterminantalRepresentation_of_isProjection h)

end Cslib.Circuits.Arithmetic
