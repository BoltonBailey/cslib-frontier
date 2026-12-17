/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Formula
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.HessianPermanent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.LinearForms
import CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Border determinantal complexity

A polynomial `f : MvPolynomial σ K` has a *border determinantal representation of size `m`*
(`Cslib.Circuits.Arithmetic.HasBorderDeterminantalRepresentation f m`) if some polynomial
`Q : MvPolynomial σ K⸨X⸩` approximating `f` over Laurent series (`Approximates Q f`) has a
determinantal representation of size `m` over `K⸨X⸩`, i.e., `Q = A.det` for an `m × m` matrix `A`
of affine-linear polynomials over `K⸨X⸩`. Its *border determinantal complexity*
`Cslib.Circuits.Arithmetic.borderDeterminantalComplexity f : ℕ∞` is the least such `m`.

This module develops the foundational theory of border determinantal complexity over arbitrary
commutative rings `K`:
1. **Basic bounds & universality:** monotonicity in `m`
   (`HasBorderDeterminantalRepresentation.mono`), exact representations approximate
   (`borderDeterminantalComplexity_le_determinantalComplexity`), Valiant universality and
   attainment (`exists_hasBorderDeterminantalRepresentation`,
   `borderDeterminantalComplexity_lt_top`), border-formula Valiant universality
   (`borderDeterminantalComplexity_le_of_approximates_formula`, dimension `≤ F.size + 1`), and
   the degree lower bound (`totalDegree_le_borderDeterminantalComplexity`).
2. **Laurent-polynomial truncation equivalence**
   (`hasBorderDeterminantalRepresentation_iff_exists_laurentPolynomial`): truncating every entry
   coefficient of an approximating `m × m` matrix below a sufficiently high power of `X` produces
   an equivalent `m × m` affine matrix over Laurent polynomials `K[T;T⁻¹]` whose determinant still
   approximates `f`.
3. **Affine-projection monotonicity** (`borderDeterminantalComplexity_le_of_isAffineProjection`
   and general affine substitutions `HasBorderDeterminantalRepresentation.of_affine_subst`):
   substituting any family of polynomials of total degree at most `1` never increases border
   determinantal complexity.
4. **Mulmuley–Sohoni homogeneous padded `GL`-degeneration equivalence**
   (`hasBorderDeterminantalRepresentation_iff_exists_homogeneous_padded`,
   `hasBorderDeterminantalRepresentation_of_gl_degeneration`): for a homogeneous polynomial `f` of
   degree `d ≤ m`, border determinantal representations of size `m` correspond exactly to
   approximating the padded degree-`m` polynomial `z^{m - d} · f(x)` by determinants of `m × m`
   matrices of homogeneous linear forms over `K⸨X⸩` (including `GL_{m²}(K⸨X⸩)` degenerations of
   `(genericMatrix K⸨X⸩ m).det`).
5. **Smooth-zero Hessian rank bound and Landsberg–Manivel–Ressayre lower bound:**
   - Over any field `K`, at any smooth zero `x₀` of `f` (`eval x₀ f = 0`,
     `eval x₀ (pderiv i₀ f) ≠ 0`), every size-`m` border determinantal representation satisfies
     `(hessian x₀ f).rank ≤ 2 * m`
     (`rank_hessian_le_two_mul_of_hasBorderDeterminantalRepresentation`).
   - Applying this at the Mignon–Ressayre point (whose `(o, o)` partial derivative equals
     `(n - 1)!`, `eval_pderiv_permanent_mignonRessayrePoint`) yields the
     Landsberg–Manivel–Ressayre quadratic lower bound
     `(n : ℕ∞) ^ 2 ≤ 2 * borderDeterminantalComplexity (genericMatrix K n).permanent` whenever
     `((n - 1).factorial : K) ≠ 0` (`sq_le_two_mul_borderDeterminantalComplexity_permanent`, and
     `sq_le_two_mul_borderDeterminantalComplexity_permanent_of_charZero` in characteristic zero).
6. **Sharp characteristic-2 witness and Landsberg–Manivel–Ressayre `3 × 3` boundary witness:**
   - When `(2 : K) = 0`, `borderDeterminantalComplexity (genericMatrix K n).permanent ≤ n`
     (`borderDeterminantalComplexity_permanent_le_of_two_eq_zero`), showing that the factorial
     characteristic hypothesis in the Landsberg–Manivel–Ressayre lower bound cannot be dropped.
   - For the `3 × 3` skew-symmetric / symmetric decomposition `M = A + S`,
     `lmrBoundaryPoly K = vᵀ S v` (`v = (a₁₂, -a₀₂, a₀₁)ᵀ`) satisfies
     `(lmrBoundaryMatrix K).det = C(P_Λ) + X² · C(det S)` (`det_lmrBoundaryMatrix`), where
     `lmrBoundaryMatrix K = diag(X⁻¹, 1, 1) * (A + X S)` has genuine `X⁻¹` poles that cancel in
     the determinant, giving `borderDeterminantalComplexity (lmrBoundaryPoly K) = 3`
     (`borderDeterminantalComplexity_lmrBoundaryPoly`).

## Main definitions

* `Cslib.Circuits.Arithmetic.HasBorderDeterminantalRepresentation`: `f` is approximated by the
  determinant of an `m × m` affine matrix over `K⸨X⸩`.
* `Cslib.Circuits.Arithmetic.borderDeterminantalComplexity`: the least such `m`, in `ℕ∞`.
* `Cslib.Circuits.Arithmetic.lmrSkewMatrix`, `Cslib.Circuits.Arithmetic.lmrSymMatrix`,
  `Cslib.Circuits.Arithmetic.lmrBoundaryPoly`, `Cslib.Circuits.Arithmetic.lmrBoundaryMatrix`:
  the `3 × 3` Landsberg–Manivel–Ressayre boundary witness (`P_Λ`).

## Main results

* `Cslib.Circuits.Arithmetic.hasBorderDeterminantalRepresentation_iff_exists_matrix`
* `Cslib.Circuits.Arithmetic.borderDeterminantalComplexity_le_determinantalComplexity`
* `Cslib.Circuits.Arithmetic.totalDegree_le_borderDeterminantalComplexity`
* `Cslib.Circuits.Arithmetic.hasBorderDeterminantalRepresentation_iff_exists_laurentPolynomial`
* `Cslib.Circuits.Arithmetic.borderDeterminantalComplexity_le_of_isAffineProjection`
* `Cslib.Circuits.Arithmetic.hasBorderDeterminantalRepresentation_iff_exists_homogeneous_padded`
* `Cslib.Circuits.Arithmetic.hasBorderDeterminantalRepresentation_of_gl_degeneration`
* `Cslib.Circuits.Arithmetic.borderDeterminantalComplexity_le_of_approximates_formula`
* `Cslib.Circuits.Arithmetic.rank_hessian_le_two_mul_of_hasBorderDeterminantalRepresentation`
* `Cslib.Circuits.Arithmetic.sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent`,
  `Cslib.Circuits.Arithmetic.sq_le_two_mul_borderDeterminantalComplexity_permanent`,
  `Cslib.Circuits.Arithmetic.sq_le_two_mul_borderDeterminantalComplexity_permanent_of_charZero`,
  `Cslib.Circuits.Arithmetic.sq_le_two_mul_of_padded_gl_degeneration_permanent`
* `Cslib.Circuits.Arithmetic.borderDeterminantalComplexity_permanent_le_of_two_eq_zero`
* `Cslib.Circuits.Arithmetic.det_lmrBoundaryMatrix`,
  `Cslib.Circuits.Arithmetic.borderDeterminantalComplexity_lmrBoundaryPoly`

## References

* [J. M. Landsberg, L. Manivel, N. Ressayre, *Hypersurfaces with degenerate duals and the
  Geometric Complexity Theory Program*][LandsbergManivelRessayre2013]
* [K. D. Mulmuley, M. Sohoni, *Geometric Complexity Theory I*][MulmuleySohoni2001]
* [K. D. Mulmuley, M. Sohoni, *Geometric Complexity Theory II*][MulmuleySohoni2008]
* [J. A. Grochow, *Unifying and Generalizing Known Lower Bounds via Geometric Complexity
  Theory*][Grochow2015]
* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open scoped LaurentSeries LaurentPolynomial

universe u

section Basic

variable {K : Type u} [CommRing K] {σ τ : Type*}

/-- `f : MvPolynomial σ K` has a *border determinantal representation of size `m`* if some
polynomial `Q` over Laurent series `K⸨X⸩` approximating `f` has a determinantal representation
of size `m` over `K⸨X⸩`. -/
@[expose] def HasBorderDeterminantalRepresentation (f : MvPolynomial σ K) (m : ℕ) : Prop :=
  ∃ Q : MvPolynomial σ K⸨X⸩, Approximates Q f ∧ HasDeterminantalRepresentation Q m

/-- The *border determinantal complexity* of `f`: the least size of a border determinantal
representation of `f`, or `⊤` if there is none. -/
noncomputable def borderDeterminantalComplexity (f : MvPolynomial σ K) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : HasBorderDeterminantalRepresentation f m), (m : ℕ∞)

/-- Every border determinantal representation of size `m` bounds
`borderDeterminantalComplexity f` by `m`. -/
theorem borderDeterminantalComplexity_le {f : MvPolynomial σ K} {m : ℕ}
    (h : HasBorderDeterminantalRepresentation f m) : borderDeterminantalComplexity f ≤ m :=
  iInf₂_le m h

/-- `k ≤ borderDeterminantalComplexity f` holds exactly when every border determinantal
representation of `f` has size at least `k`. -/
theorem le_borderDeterminantalComplexity_iff {f : MvPolynomial σ K} {k : ℕ∞} :
    k ≤ borderDeterminantalComplexity f ↔
      ∀ m, HasBorderDeterminantalRepresentation f m → k ≤ m :=
  le_iInf₂_iff

/-- Matrix characterization of border determinantal representations: `f` has a border determinantal
representation of size `m` iff `f` is approximated by `A.det` for some `m × m` matrix `A` of
affine-linear polynomials over `K⸨X⸩`. -/
theorem hasBorderDeterminantalRepresentation_iff_exists_matrix {f : MvPolynomial σ K} {m : ℕ} :
    HasBorderDeterminantalRepresentation f m ↔
      ∃ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K⸨X⸩),
        (∀ i j, (A i j).totalDegree ≤ 1) ∧ Approximates A.det f := by
  constructor
  · rintro ⟨Q, hQ, A, hA, rfl⟩
    exact ⟨A, hA, hQ⟩
  · rintro ⟨A, hA, hQ⟩
    exact ⟨A.det, hQ, A, hA, rfl⟩

/-- A size-`r` border determinantal representation in finitely many variables gives an approximating
circuit, even when each matrix entry involves all variables. The count includes inputs. -/
theorem HasBorderDeterminantalRepresentation.approximatedWithin [Fintype σ]
    {r : ℕ} {P : MvPolynomial σ K} (h : HasBorderDeterminantalRepresentation P r) :
    ApproximatedWithin P
      (5 * (3 * r ^ 4 + 3 * r ^ 2 * (Fintype.card σ + 1) + (Fintype.card σ + 1) + 5)) := by
  classical
  obtain ⟨A, hA, ha⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.mp h
  let a (i j : Fin r) : Option σ → K⸨X⸩
    | none => (A i j).coeff 0
    | some k => (A i j).coeff (Finsupp.single k 1)
  have hdet := computedWithin_det_linearForms a
  rw [Fintype.card_option] at hdet
  refine ⟨_, ha, hdet.of_isAffineProjection ?_⟩
  let ρ : Option σ → MvPolynomial σ K⸨X⸩ := (Option.elim · 1 X)
  refine ⟨ρ, ?_, ?_⟩
  · rintro (_ | k)
    · exact .inl ⟨1, (map_one C).symm⟩
    · exact .inr ⟨k, 1, 0, by simp [ρ]⟩
  rw [AlgHom.map_det]
  congr 1
  ext i j : 1
  have e := eval_eq_affine_of_totalDegree_le_one
    ((totalDegree_map_le (C : K⸨X⸩ →+* MvPolynomial σ K⸨X⸩) _).trans (hA i j)) X
  rw [eval_map] at e
  change aeval X (A i j) = _ at e
  rw [aeval_X_left_apply] at e
  simpa [AlgHom.mapMatrix_apply, Matrix.map_apply, Fintype.sum_option, a, ρ, coeff_map]
    using e.symm

/-- Monotonicity of border determinantal representations in matrix dimension. -/
theorem HasBorderDeterminantalRepresentation.mono {f : MvPolynomial σ K} {m k : ℕ}
    (h : HasBorderDeterminantalRepresentation f m) (hmk : m ≤ k) :
    HasBorderDeterminantalRepresentation f k :=
  let ⟨Q, hQ, hdet⟩ := h
  ⟨Q, hQ, hdet.mono hmk⟩

/-- Every exact determinantal representation of size `m` is a border determinantal representation
of size `m`. -/
theorem HasDeterminantalRepresentation.hasBorderDeterminantalRepresentation {f : MvPolynomial σ K}
    {m : ℕ} (h : HasDeterminantalRepresentation f m) :
    HasBorderDeterminantalRepresentation f m := by
  obtain ⟨A, hA, rfl⟩ := h
  let φ : MvPolynomial σ K →+* MvPolynomial σ K⸨X⸩ :=
    MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩)
  exact ⟨φ A.det, approximates_map_C A.det,
    A.map φ, fun i j => (totalDegree_map_le _ _).trans (hA i j), (φ.map_det A).symm⟩

/-- Border determinantal complexity never exceeds exact determinantal complexity. -/
theorem borderDeterminantalComplexity_le_determinantalComplexity (f : MvPolynomial σ K) :
    borderDeterminantalComplexity f ≤ determinantalComplexity f :=
  le_determinantalComplexity_iff.2 fun _ hm =>
    borderDeterminantalComplexity_le hm.hasBorderDeterminantalRepresentation

/-- Every polynomial over a commutative ring has a border determinantal representation of some
finite size. -/
theorem exists_hasBorderDeterminantalRepresentation (f : MvPolynomial σ K) :
    ∃ m, HasBorderDeterminantalRepresentation f m :=
  let ⟨m, hm⟩ := exists_hasDeterminantalRepresentation f
  ⟨m, hm.hasBorderDeterminantalRepresentation⟩

/-- Every polynomial over a commutative ring has finite border determinantal complexity. -/
theorem borderDeterminantalComplexity_lt_top (f : MvPolynomial σ K) :
    borderDeterminantalComplexity f < ⊤ :=
  (borderDeterminantalComplexity_le_determinantalComplexity f).trans_lt
    (determinantalComplexity_lt_top f)

/-- Every polynomial `f : MvPolynomial σ K` attains its border determinantal complexity at some
finite matrix dimension `m`. -/
theorem exists_hasBorderDeterminantalRepresentation_eq_borderDeterminantalComplexity
    (f : MvPolynomial σ K) :
    ∃ m : ℕ, HasBorderDeterminantalRepresentation f m ∧
      (m : ℕ∞) = borderDeterminantalComplexity f := by
  have : Nonempty {m : ℕ // HasBorderDeterminantalRepresentation f m} :=
    nonempty_subtype.2 (exists_hasBorderDeterminantalRepresentation f)
  obtain ⟨⟨m, hm⟩, hmin⟩ := ENat.exists_eq_iInf
    fun m : {m : ℕ // HasBorderDeterminantalRepresentation f m} => (m.val : ℕ∞)
  refine ⟨m, hm, hmin.trans ?_⟩
  simp only [borderDeterminantalComplexity, iInf_subtype]

/-! ### Degree lower bound -/

/-- If `Q` approximates `f`, then every monomial in the support of `f` lies in the support of `Q`,
so `f.totalDegree ≤ Q.totalDegree`. -/
theorem totalDegree_le_of_approximates {Q : MvPolynomial σ K⸨X⸩} {f : MvPolynomial σ K}
    (hQ : Approximates Q f) : f.totalDegree ≤ Q.totalDegree := by
  classical
  have hsub : f.support ⊆ Q.support := fun d hd => by
    rw [mem_support_iff] at hd ⊢
    intro h0
    have hcoeff := hQ d 0 le_rfl
    simp only [h0, HahnSeries.coeff_zero, ↓reduceIte] at hcoeff
    exact hd hcoeff.symm
  rw [totalDegree, totalDegree]
  exact Finset.sup_mono hsub

/-- Any border determinantal representation of `f` has dimension at least `f.totalDegree`. -/
theorem totalDegree_le_of_hasBorderDeterminantalRepresentation {f : MvPolynomial σ K} {m : ℕ}
    (h : HasBorderDeterminantalRepresentation f m) : f.totalDegree ≤ m := by
  obtain ⟨A, hA, hQ⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.1 h
  exact (totalDegree_le_of_approximates hQ).trans
    ((Cslib.ForMathlib.MvPolynomial.totalDegree_det_le A 1 hA).trans_eq (by simp))

/-- **Degree lower bound**: `f.totalDegree ≤ borderDeterminantalComplexity f`. -/
theorem totalDegree_le_borderDeterminantalComplexity (f : MvPolynomial σ K) :
    (f.totalDegree : ℕ∞) ≤ borderDeterminantalComplexity f :=
  le_borderDeterminantalComplexity_iff.2 fun _ hm =>
    Nat.cast_le.2 (totalDegree_le_of_hasBorderDeterminantalRepresentation hm)

/-! ### Border-formula Valiant universality -/

/-- **Border-formula Valiant universality**: if `f` is approximated by an arithmetic formula `F`
over `K⸨X⸩`, then `f` has a border determinantal representation of size `F.size + 1`. -/
theorem hasBorderDeterminantalRepresentation_of_approximates_formula {n : ℕ}
    {f : MvPolynomial (Fin n) K} (F : Formula (arithSignature K⸨X⸩) n)
    (hF : Approximates (F.eval (arithInterpretationWith K⸨X⸩ C) X) f) :
    HasBorderDeterminantalRepresentation f (F.size + 1) :=
  ⟨F.eval (arithInterpretationWith K⸨X⸩ C) X, hF,
    hasDeterminantalRepresentation_of_isProjection F.isProjection_det⟩

/-- If `f` is approximated by an arithmetic formula `F` over `K⸨X⸩`, then
`borderDeterminantalComplexity f ≤ F.size + 1`. -/
theorem borderDeterminantalComplexity_le_of_approximates_formula {n : ℕ}
    {f : MvPolynomial (Fin n) K} (F : Formula (arithSignature K⸨X⸩) n)
    (hF : Approximates (F.eval (arithInterpretationWith K⸨X⸩ C) X) f) :
    borderDeterminantalComplexity f ≤ F.size + 1 :=
  borderDeterminantalComplexity_le
    (hasBorderDeterminantalRepresentation_of_approximates_formula F hF)

/-! ### Laurent-polynomial truncation equivalence -/

section Truncate

private theorem OrdGe.intCast_mul {t : ℤ} (z : ℤ) {u : MvPolynomial σ K⸨X⸩}
    (hu : OrdGe t u) : OrdGe t ((z : MvPolynomial σ K⸨X⸩) * u) := by
  have hz : OrdGe 0 (z : MvPolynomial σ K⸨X⸩) := by
    intro d i hi
    classical
    rw [← map_intCast (C : K⸨X⸩ →+* MvPolynomial σ K⸨X⸩), coeff_C]
    split_ifs
    · rw [← map_intCast (HahnSeries.C : K →+* K⸨X⸩), HahnSeries.C_apply,
        HahnSeries.coeff_single, ite_eq_right fun h0 => absurd h0 hi.ne]
    · rfl
  simpa only [zero_add] using hz.mul hu

private theorem ordGe_one : OrdGe 0 (1 : MvPolynomial σ K⸨X⸩) := by
  intro d i hi
  classical
  rw [coeff_one]
  split_ifs
  · simp [HahnSeries.coeff_one, hi.ne]
  · rfl

private theorem OrdGe.finset_sum {ι : Type*} {s : Finset ι} {t : ℤ}
    {f : ι → MvPolynomial σ K⸨X⸩} (hf : ∀ x ∈ s, OrdGe t (f x)) :
    OrdGe t (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordGe_zero t
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem OrdGe.finset_prod {ι : Type*} {s : Finset ι} {B : ℤ}
    {f : ι → MvPolynomial σ K⸨X⸩} (hf : ∀ x ∈ s, OrdGe (-B) (f x)) :
    OrdGe (-(B * s.card)) (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordGe_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact h1.mono (by push_cast; ring_nf; rfl)

private theorem OrdGe.finset_prod_sub {ι : Type*} {s : Finset ι} {B T : ℤ} (hB : 0 ≤ B)
    {f g : ι → MvPolynomial σ K⸨X⸩}
    (hf : ∀ x ∈ s, OrdGe (-B) (f x)) (hg : ∀ x ∈ s, OrdGe (-B) (g x))
    (hdiff : ∀ x ∈ s, OrdGe T (f x - g x)) :
    OrdGe (T - B * s.card) (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordGe_zero _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
    rw [hsplit]
    have h1 := (hdiff a (Finset.mem_insert_self a s)).mul
      (OrdGe.finset_prod fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have h2 := (hg a (Finset.mem_insert_self a s)).mul
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hg x (Finset.mem_insert_of_mem hx))
        (fun x hx => hdiff x (Finset.mem_insert_of_mem hx)))
    refine (h1.mono ?_).add (h2.mono ?_)
    · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      omega
    · push_cast; ring_nf; rfl

/-- Truncating every coefficient of a polynomial `u : MvPolynomial σ K⸨X⸩` below `X ^ T` yields a
polynomial over Laurent polynomials `K[T;T⁻¹]` whose degree does not increase and whose image in
`MvPolynomial σ K⸨X⸩` agrees with `u` below `X ^ T`. -/
private theorem exists_laurentPolynomial_trunc (u : MvPolynomial σ K⸨X⸩) (T : ℤ) :
    ∃ u' : MvPolynomial σ K[T;T⁻¹],
      u'.totalDegree ≤ u.totalDegree ∧
      OrdGe T (MvPolynomial.map RingTheory.LaurentSeries.ofLaurentPolynomial u' - u) := by
  classical
  let u' : MvPolynomial σ K[T;T⁻¹] := ∑ d ∈ u.support, monomial d (truncate T (u.coeff d))
  refine ⟨u', ?_, ?_⟩
  · total_degree
  · intro d i hi
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_map, HahnSeries.coeff_sub]
    have hcoeff : u'.coeff d = if d ∈ u.support then truncate T (u.coeff d) else 0 := by
      simp only [u', coeff_sum, coeff_monomial, Finset.sum_ite_eq]
    rw [hcoeff]
    split_ifs with hd
    · rw [coeff_truncate _ hi, sub_self]
    · rw [notMem_support_iff.1 hd, map_zero, HahnSeries.coeff_zero, sub_self]

/-- Perturbing every entry of an `m × m` matrix of pole order at most `M` by terms of order at
least `T ≥ M * m + 1` changes its determinant only at order at least `1`. -/
private theorem ordGe_det_sub {m : ℕ} {M T : ℤ} (hM : 0 ≤ M) (hT : M * m + 1 ≤ T)
    {A' A : Matrix (Fin m) (Fin m) (MvPolynomial σ K⸨X⸩)}
    (hA : ∀ i j, OrdGe (-M) (A i j))
    (hdiff : ∀ i j, OrdGe T (A' i j - A i j)) :
    OrdGe 1 (A'.det - A.det) := by
  have hA' : ∀ i j, OrdGe (-M) (A' i j) := fun i j => by
    rw [show A' i j = (A' i j - A i j) + A i j by ring]
    have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    exact ((hdiff i j).mono (by nlinarith)).add (hA i j)
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine OrdGe.finset_sum fun π _ => ?_
  rw [← mul_sub]
  have hprod : OrdGe (T - M * m) (∏ i : Fin m, A' (π i) i - ∏ i : Fin m, A (π i) i) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      OrdGe.finset_prod_sub (s := (Finset.univ : Finset (Fin m))) hM
        (f := fun i => A' (π i) i) (g := fun i => A (π i) i)
        (fun i _ => hA' (π i) i) (fun i _ => hA (π i) i) (fun i _ => hdiff (π i) i)
  exact (OrdGe.intCast_mul (Equiv.Perm.sign π : ℤ) hprod).mono (by omega)

/-- **Laurent-polynomial truncation equivalence**: `f` has a border determinantal representation of
size `m` over Laurent series `K⸨X⸩` if and only if `f` is approximated by the determinant of an
`m × m` matrix of affine polynomials over Laurent polynomials `K[T;T⁻¹]`. -/
theorem hasBorderDeterminantalRepresentation_iff_exists_laurentPolynomial {f : MvPolynomial σ K}
    {m : ℕ} :
    HasBorderDeterminantalRepresentation f m ↔
      ∃ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K[T;T⁻¹]),
        (∀ i j, (A i j).totalDegree ≤ 1) ∧
          Approximates (MvPolynomial.map RingTheory.LaurentSeries.ofLaurentPolynomial A.det) f := by
  constructor
  · intro h
    obtain ⟨A, hA, hQ⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.1 h
    choose B hB0 hB using fun i j => exists_ordGe (A i j)
    let M : ℤ := ∑ i : Fin m, ∑ j : Fin m, B i j
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0 i j
    have hAM : ∀ i j, OrdGe (-M) (A i j) := fun i j => (hB i j).mono <| by
      have h1 : B i j ≤ ∑ j' : Fin m, B i j' :=
        Finset.single_le_sum (fun j' _ => hB0 i j') (Finset.mem_univ j)
      have h2 : ∑ j' : Fin m, B i j' ≤ M :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hB0 i' j')
          (Finset.mem_univ i)
      omega
    choose A' hA'deg hA'diff using fun i j => exists_laurentPolynomial_trunc (A i j) (M * m + 1)
    let A'M : Matrix (Fin m) (Fin m) (MvPolynomial σ K[T;T⁻¹]) := Matrix.of A'
    let Ã : Matrix (Fin m) (Fin m) (MvPolynomial σ K⸨X⸩) :=
      A'M.map (MvPolynomial.map RingTheory.LaurentSeries.ofLaurentPolynomial)
    refine ⟨A'M, fun i j => (hA'deg i j).trans (hA i j), fun d i hi => ?_⟩
    have hÃdet :
        MvPolynomial.map RingTheory.LaurentSeries.ofLaurentPolynomial A'M.det = Ã.det := by
      rw [RingHom.map_det]
      rfl
    have h0 := ordGe_det_sub (A' := Ã) hM0 le_rfl hAM hA'diff d i (by omega)
    rw [AddMonoidAlgebra.coeff_sub_apply, HahnSeries.coeff_sub, sub_eq_zero] at h0
    rw [hÃdet, h0, hQ d i hi]
  · rintro ⟨A, hA, hQ⟩
    refine hasBorderDeterminantalRepresentation_iff_exists_matrix.2
      ⟨A.map (MvPolynomial.map RingTheory.LaurentSeries.ofLaurentPolynomial),
        fun i j => (totalDegree_map_le _ _).trans (hA i j), ?_⟩
    have hmap : (A.map (MvPolynomial.map RingTheory.LaurentSeries.ofLaurentPolynomial)).det =
        MvPolynomial.map RingTheory.LaurentSeries.ofLaurentPolynomial A.det := by
      rw [RingHom.map_det]
      rfl
    rwa [hmap]

end Truncate

/-! ### Affine-projection monotonicity -/

/-- General affine substitution (`∀ j, (ρ j).totalDegree ≤ 1`) preserves border determinantal
representation size without overhead. -/
theorem HasBorderDeterminantalRepresentation.of_affine_subst {g : MvPolynomial τ K} {m : ℕ}
    (hg : HasBorderDeterminantalRepresentation g m) {ρ : τ → MvPolynomial σ K}
    (hρ : ∀ j, (ρ j).totalDegree ≤ 1) :
    HasBorderDeterminantalRepresentation (aeval ρ g) m := by
  obtain ⟨A, hA, hQ⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.1 hg
  let ρ' : τ → MvPolynomial σ K⸨X⸩ := fun j => MvPolynomial.map HahnSeries.C (ρ j)
  refine hasBorderDeterminantalRepresentation_iff_exists_matrix.2
    ⟨A.map (aeval ρ'), fun i j => by total_degree [Matrix.map_apply], ?_⟩
  have hdet : (A.map (aeval ρ')).det = aeval ρ' A.det := by
    rw [AlgHom.map_det]
    rfl
  rw [hdet]
  exact hQ.aeval fun j => approximates_map_C (ρ j)

/-- Affine-projection monotonicity for border determinantal representations. -/
theorem HasBorderDeterminantalRepresentation.of_isAffineProjection {f : MvPolynomial σ K}
    {g : MvPolynomial τ K} {m : ℕ} (hg : HasBorderDeterminantalRepresentation g m)
    (h : IsAffineProjection f g) : HasBorderDeterminantalRepresentation f m := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  exact hg.of_affine_subst fun j => (hρ j).totalDegree_le

/-- **Affine-projection monotonicity**: if `f` is an affine projection of `g`, then
`borderDeterminantalComplexity f ≤ borderDeterminantalComplexity g`. -/
theorem borderDeterminantalComplexity_le_of_isAffineProjection {f : MvPolynomial σ K}
    {g : MvPolynomial τ K} (h : IsAffineProjection f g) :
    borderDeterminantalComplexity f ≤ borderDeterminantalComplexity g :=
  le_iInf₂_iff.2 fun _ hm => borderDeterminantalComplexity_le (hm.of_isAffineProjection h)

/-- Projection monotonicity for border determinantal complexity. -/
theorem borderDeterminantalComplexity_le_of_isProjection {f : MvPolynomial σ K}
    {g : MvPolynomial τ K} (h : IsProjection f g) :
    borderDeterminantalComplexity f ≤ borderDeterminantalComplexity g :=
  borderDeterminantalComplexity_le_of_isAffineProjection h.isAffineProjection

/-! ### Mulmuley–Sohoni homogeneous padded `GL`-degeneration reduction -/

/-- Homogenizing an affine polynomial `p` of degree at most `1` in variables `σ` into a
homogeneous linear form in `Option σ` (with `none` as the homogenizing variable `z`):
`p = c₀ + ∑ᵢ cᵢ Xᵢ ↦ c₀ · X none + ∑ᵢ cᵢ · X (some i)`. -/
private noncomputable def homogenizeAffine {R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    MvPolynomial (Option σ) R :=
  C (p.coeff 0) * X none + rename some (p - C (p.coeff 0))

private theorem homogenizeAffine_isHomogeneous {R : Type*} [CommRing R] {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ 1) : (homogenizeAffine p).IsHomogeneous 1 := by
  classical
  refine (isHomogeneous_C_mul_X (p.coeff 0) none).add ?_
  have hsum : rename some (p - C (p.coeff 0)) =
      ∑ d ∈ (p - C (p.coeff 0)).support,
        rename some (monomial d ((p - C (p.coeff 0)).coeff d)) := by
    rw [← map_sum, ← MvPolynomial.as_sum]
  rw [hsum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdne : d ≠ 0 := fun hdz => by
    subst hdz
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_zero_C, sub_self] at hd
    exact hd rfl
  have hdeg_le : d.sum (fun _ e => e) ≤ 1 :=
    (le_totalDegree hd).trans (by total_degree : (p - C (p.coeff 0)).totalDegree ≤ 1)
  have hdeg_pos : 0 < d.sum (fun _ e => e) := by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hdne
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hj))
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff d).1 (by omega)
  rw [hj, rename_monomial, Finsupp.mapDomain_single, ← C_mul_X_eq_monomial]
  exact isHomogeneous_C_mul_X _ (some j)

/-- Dehomogenizing `homogenizeAffine p` at `none ↦ 1, some i ↦ X i` recovers `p`. -/
private theorem aeval_dehomogenize_homogenizeAffine {R : Type*} [CommRing R]
    (p : MvPolynomial σ R) :
    aeval (Option.elim' (1 : MvPolynomial σ R) X) (homogenizeAffine p) = p := by
  simp only [homogenizeAffine, map_add, map_mul, aeval_C, aeval_X, Option.elim'_none,
    mul_one, aeval_rename, Function.comp_def, Option.elim'_some, aeval_X_left_apply,
    algebraMap_eq, add_sub_cancel]

private theorem option_support_eq_union [DecidableEq σ] (f : Option σ →₀ ℕ) :
    f.support =
      (if f none = 0 then ∅ else {none}) ∪
        (f.comapDomain some (Option.some_injective σ).injOn).support.image some := by
  ext y
  cases y with
  | none =>
    simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image,
      Option.some_ne_none, and_false, exists_false, or_false]
    split_ifs with h0 <;> simp [h0]
  | some j =>
    simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_image,
      Option.some.injEq, exists_eq_right, Finsupp.comapDomain_apply]
    split_ifs with h0 <;> simp

private theorem disjoint_none_image_some [DecidableEq σ] (f : Option σ →₀ ℕ) :
    Disjoint (if f none = 0 then (∅ : Finset (Option σ)) else {none})
      ((f.comapDomain some (Option.some_injective σ).injOn).support.image some) := by
  rw [Finset.disjoint_left]
  intro y hy hmem
  split_ifs at hy
  · simp at hy
  · rw [Finset.mem_singleton] at hy; subst hy; simp at hmem

private theorem option_sum_split (f : Option σ →₀ ℕ) :
    f.sum (fun _ k => k) = f none +
      (f.comapDomain some (Option.some_injective σ).injOn).sum (fun _ k => k) := by
  classical
  rw [Finsupp.sum, Finsupp.sum]
  rw [Finset.sum_congr (option_support_eq_union f) fun _ _ => rfl,
    Finset.sum_union (disjoint_none_image_some f),
    Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
  split_ifs with h0
  · simp [h0]
  · simp

private theorem aeval_dehomog_monomial {R : Type*} [CommRing R] (e : Option σ →₀ ℕ) :
    (e.prod fun x k => Option.elim' (1 : MvPolynomial σ R) X x ^ k) =
      monomial (e.comapDomain some (Option.some_injective σ).injOn) (1 : R) := by
  classical
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
  rw [Finset.prod_congr (option_support_eq_union e) fun _ _ => rfl,
    Finset.prod_union (disjoint_none_image_some e)]
  have hnone : (∏ x ∈ (if e none = 0 then (∅ : Finset (Option σ)) else {none}),
      Option.elim' (1 : MvPolynomial σ R) X x ^ e x) = 1 := by
    split_ifs <;> simp
  rw [hnone, one_mul, Finset.prod_image (fun _ _ _ _ h => Option.some_injective _ h)]
  rfl

/-- Every homogeneous polynomial `q` of degree `m` in `Option σ` is uniquely determined by its
dehomogenization `p = aeval (Option.elim' 1 X) q`: specifically, for every multi-index `d` on
`Option σ`, `q.coeff d = p.coeff (d.comapDomain some (Option.some_injective σ).injOn)` when
`d.sum = m` and `0` otherwise. -/
private theorem coeff_homog_eq_coeff_dehomog {R : Type*} [CommRing R] {m : ℕ}
    {q : MvPolynomial (Option σ) R} (hq : q.IsHomogeneous m) (d : Option σ →₀ ℕ) :
    q.coeff d =
      if d.sum (fun _ e => e) = m then
        (aeval (Option.elim' (1 : MvPolynomial σ R) X) q).coeff
          (d.comapDomain some (Option.some_injective σ).injOn)
      else 0 := by
  classical
  split_ifs with hdeg
  · have haeval : (aeval (Option.elim' (1 : MvPolynomial σ R) X) q).coeff
        (d.comapDomain some (Option.some_injective σ).injOn) =
        ∑ e ∈ q.support, if e.comapDomain some (Option.some_injective σ).injOn =
            d.comapDomain some (Option.some_injective σ).injOn then q.coeff e else 0 := by
      conv_lhs => rw [q.as_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [aeval_monomial, algebraMap_eq, aeval_dehomog_monomial, C_mul_monomial, mul_one,
        coeff_monomial]
      exact if_congr eq_comm rfl rfl
    rw [haeval]
    have huniq : ∀ e ∈ q.support,
        e.comapDomain some (Option.some_injective σ).injOn =
          d.comapDomain some (Option.some_injective σ).injOn → e = d := by
      intro e he hcomap
      have hed : e.sum (fun _ k => k) = m := (hq.degree_eq_sum_deg_support he).symm
      ext x
      cases x with
      | some i => simpa using Finsupp.ext_iff.1 hcomap i
      | none =>
        have he1 := option_sum_split e
        have hd1 := option_sum_split d
        rw [hcomap] at he1
        omega
    by_cases hdmem : d ∈ q.support
    · rw [Finset.sum_eq_single_of_mem d hdmem]
      · simp
      · exact fun e he hne => ite_eq_right fun hcomap => absurd (huniq e he hcomap) hne
    · rw [notMem_support_iff.1 hdmem]
      symm
      exact Finset.sum_eq_zero fun e he =>
        ite_eq_right fun hcomap => absurd (huniq e he hcomap ▸ he) hdmem
  · by_contra hne
    exact hdeg (hq.degree_eq_sum_deg_support (mem_support_iff.2 hne)).symm

private theorem isHomogeneous_det_of_isHomogeneous_one {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin m) (Fin m) (MvPolynomial σ R)} (hB : ∀ i j, (B i j).IsHomogeneous 1) :
    B.det.IsHomogeneous m := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  rw [← map_intCast (C : R →+* MvPolynomial σ R)]
  have hprod : (∏ i : Fin m, B (π i) i).IsHomogeneous m := by
    simpa using IsHomogeneous.prod Finset.univ (fun i => B (π i) i) (fun _ => 1)
      (fun i _ => hB (π i) i)
  simpa [zero_add] using (isHomogeneous_C σ (Equiv.Perm.sign π : R)).mul hprod

private theorem isHomogeneous_padded {R : Type*} [CommRing R] {f : MvPolynomial σ R} {d m : ℕ}
    (hf : f.IsHomogeneous d) (hdm : d ≤ m) :
    (X none ^ (m - d) * rename some f : MvPolynomial (Option σ) R).IsHomogeneous m := by
  have hren : rename some f = aeval (fun i => (X (some i) : MvPolynomial (Option σ) R)) f := by
    have h : (rename some : MvPolynomial σ R →ₐ[R] MvPolynomial (Option σ) R) =
        aeval (fun i => X (some i)) := MvPolynomial.algHom_ext fun i => by simp
    exact congrArg (fun φ => φ f) h
  have h2 : (rename some f).IsHomogeneous d := by
    rw [hren]
    simpa only [one_mul] using hf.aeval _ fun i => isHomogeneous_X R (some i)
  have hmul := (isHomogeneous_X_pow (none : Option σ) (m - d)).mul h2
  rwa [Nat.sub_add_cancel hdm] at hmul

private theorem aeval_dehomog_padded {R : Type*} [CommRing R] (f : MvPolynomial σ R) (k : ℕ) :
    aeval (Option.elim' (1 : MvPolynomial σ R) X) (X none ^ k * rename some f) = f := by
  rw [map_mul, map_pow, aeval_X, Option.elim'_none, one_pow, one_mul, aeval_rename]
  exact aeval_X_left_apply f

/-- **Mulmuley–Sohoni homogeneous padded degeneration equivalence**: for a homogeneous polynomial
`f : MvPolynomial σ K` of degree `d ≤ m`, `f` has a border determinantal representation of size
`m` if and only if the degree-`m` padded polynomial `X none ^ (m - d) * rename some f` is
approximated by the determinant of an `m × m` matrix of homogeneous linear forms over `K⸨X⸩`. -/
theorem hasBorderDeterminantalRepresentation_iff_exists_homogeneous_padded {f : MvPolynomial σ K}
    {d m : ℕ} (hf : f.IsHomogeneous d) (hdm : d ≤ m) :
    HasBorderDeterminantalRepresentation f m ↔
      ∃ B : Matrix (Fin m) (Fin m) (MvPolynomial (Option σ) K⸨X⸩),
        (∀ i j, (B i j).IsHomogeneous 1) ∧
          Approximates B.det (X none ^ (m - d) * rename some f) := by
  constructor
  · intro h
    obtain ⟨A, hA, hQ⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.1 h
    let B : Matrix (Fin m) (Fin m) (MvPolynomial (Option σ) K⸨X⸩) := A.map homogenizeAffine
    have hBhom : ∀ i j, (B i j).IsHomogeneous 1 := fun i j =>
      homogenizeAffine_isHomogeneous (hA i j)
    have hdehom : aeval (Option.elim' (1 : MvPolynomial σ K⸨X⸩) X) B.det = A.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp only [B, Matrix.map_apply, AlgHom.mapMatrix_apply, aeval_dehomogenize_homogenizeAffine]
    refine ⟨B, hBhom, fun e k hk => ?_⟩
    rw [coeff_homog_eq_coeff_dehomog (isHomogeneous_det_of_isHomogeneous_one hBhom) e,
      coeff_homog_eq_coeff_dehomog (isHomogeneous_padded hf hdm) e,
      hdehom, aeval_dehomog_padded]
    by_cases hdeg : e.sum (fun _ n => n) = m
    · simp only [hdeg, ↓reduceIte]
      exact hQ (e.comapDomain some (Option.some_injective σ).injOn) k hk
    · simp only [hdeg, ↓reduceIte, HahnSeries.coeff_zero, ite_self]
  · rintro ⟨B, hBhom, hQ⟩
    have hpad : HasBorderDeterminantalRepresentation (X none ^ (m - d) * rename some f) m :=
      hasBorderDeterminantalRepresentation_iff_exists_matrix.2
        ⟨B, fun i j => (hBhom i j).totalDegree_le, hQ⟩
    have hsubst := hpad.of_affine_subst (ρ := Option.elim' (1 : MvPolynomial σ K) X) fun x => by
      cases x with
      | none => simp
      | some i => exact totalDegree_X_le i
    rwa [aeval_dehomog_padded] at hsubst

/-- **Mulmuley–Sohoni `GL`-degeneration reduction**: if a homogeneous polynomial `f` of degree
`d ≤ m` has its padded form `X none ^ (m - d) * rename some f` approximated by the
`GL_{m²}(K⸨X⸩)` linear degeneration of `(genericMatrix K⸨X⸩ m).det` restricted along any variable
map `ι : Option σ → Fin (m * m)`, then `HasBorderDeterminantalRepresentation f m`. -/
theorem hasBorderDeterminantalRepresentation_of_gl_degeneration [Fintype σ] {f : MvPolynomial σ K}
    {d m : ℕ} (hf : f.IsHomogeneous d) (hdm : d ≤ m)
    (g : Matrix.GeneralLinearGroup (Fin (m * m)) K⸨X⸩)
    (ι : Option σ → Fin (m * m))
    (happrox : Approximates
      (aeval (fun p : Fin (m * m) =>
          ∑ x : Option σ, C (g.val p (ι x)) * X x)
        (genericMatrix K⸨X⸩ m).det)
      (X none ^ (m - d) * rename some f)) :
    HasBorderDeterminantalRepresentation f m := by
  refine (hasBorderDeterminantalRepresentation_iff_exists_homogeneous_padded hf hdm).2 ?_
  let ρ : Fin (m * m) → MvPolynomial (Option σ) K⸨X⸩ :=
    fun p => ∑ x : Option σ, C (g.val p (ι x)) * X x
  refine ⟨(genericMatrix K⸨X⸩ m).map (aeval ρ), fun i j => ?_, ?_⟩
  · simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, aeval_X, ρ]
    refine IsHomogeneous.sum _ _ _ fun x _ => ?_
    simpa [zero_add] using
      (isHomogeneous_C (Option σ) (g.val (finProdFinEquiv (i, j)) (ι x))).mul (isHomogeneous_X _ x)
  · have hdet : ((genericMatrix K⸨X⸩ m).map (aeval ρ)).det =
        aeval ρ (genericMatrix K⸨X⸩ m).det := by
      rw [AlgHom.map_det]
      rfl
    rwa [hdet]

/-! ### Sharp characteristic-2 witness -/

/-- Over any commutative ring with `(2 : K) = 0`, the generic `n × n` permanent equals the generic
`n × n` determinant. -/
private theorem permanent_eq_det_of_two_eq_zero (h2 : (2 : K) = 0) (n : ℕ) :
    (genericMatrix K n).permanent = (genericMatrix K n).det := by
  have hneg1 : (-1 : K) = 1 := by
    have h11 : (1 : K) + 1 = 0 := by rwa [one_add_one_eq_two]
    exact (eq_neg_of_add_eq_zero_left h11).symm
  have hneg1P : (-1 : MvPolynomial (Fin (n * n)) K) = 1 := by
    rw [← map_one C, ← map_neg C, hneg1]
  rw [Matrix.permanent, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, hneg1P]

/-- **Sharp characteristic-2 witness**: whenever `(2 : K) = 0`, the generic `n × n` permanent has
a border determinantal representation of size `n`. -/
theorem hasBorderDeterminantalRepresentation_permanent_of_two_eq_zero (h2 : (2 : K) = 0) (n : ℕ) :
    HasBorderDeterminantalRepresentation (genericMatrix K n).permanent n := by
  rw [permanent_eq_det_of_two_eq_zero h2 n]
  exact (hasDeterminantalRepresentation_det n).hasBorderDeterminantalRepresentation

/-- Whenever `(2 : K) = 0`, `borderDeterminantalComplexity (genericMatrix K n).permanent ≤ n`. -/
theorem borderDeterminantalComplexity_permanent_le_of_two_eq_zero (h2 : (2 : K) = 0) (n : ℕ) :
    borderDeterminantalComplexity (genericMatrix K n).permanent ≤ n :=
  borderDeterminantalComplexity_le
    (hasBorderDeterminantalRepresentation_permanent_of_two_eq_zero h2 n)

/-! ### Landsberg–Manivel–Ressayre `3 × 3` boundary witness `P_Λ` -/

/-- The generic `3 × 3` skew-symmetric matrix in variables `X 0, X 1, X 2` (representing
`a₀₁, a₀₂, a₁₂`) inside `MvPolynomial (Fin 9) K`. -/
noncomputable def lmrSkewMatrix (K : Type u) [CommRing K] :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 9) K) :=
  !![0, X 0, X 1; -X 0, 0, X 2; -X 1, -X 2, 0]

/-- The generic `3 × 3` symmetric matrix in variables `X 3, …, X 8` (representing
`s₀₀, s₀₁, s₀₂, s₁₁, s₁₂, s₂₂`) inside `MvPolynomial (Fin 9) K`. -/
noncomputable def lmrSymMatrix (K : Type u) [CommRing K] :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 9) K) :=
  !![X 3, X 4, X 5; X 4, X 6, X 7; X 5, X 7, X 8]

/-- The Landsberg–Manivel–Ressayre `3 × 3` boundary cubic `P_Λ = vᵀ S v`, where
`v = (a₁₂, -a₀₂, a₀₁)ᵀ = (X 2, -X 1, X 0)ᵀ` [LandsbergManivelRessayre2013]. -/
noncomputable def lmrBoundaryPoly (K : Type u) [CommRing K] : MvPolynomial (Fin 9) K :=
  X 2 * X 2 * X 3 + X 1 * X 1 * X 6 + X 0 * X 0 * X 8 -
    2 * X 1 * X 2 * X 4 + 2 * X 0 * X 2 * X 5 - 2 * X 0 * X 1 * X 7

/-- The `3 × 3` affine Laurent-series matrix `B(X) = diag(X⁻¹, 1, 1) * (A + X · S)` witnessing
`P_Λ` on the boundary of `det₃`: row `0` contains genuine `X⁻¹` poles that cancel identically in
`det B(X) = P_Λ + X² det S`. -/
noncomputable def lmrBoundaryMatrix (K : Type u) [CommRing K] :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 9) K⸨X⸩) :=
  Matrix.diagonal ![C (HahnSeries.single (-1 : ℤ) (1 : K)), 1, 1] *
    ((lmrSkewMatrix K).map (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩)) +
      (C (HahnSeries.single (1 : ℤ) (1 : K)) : MvPolynomial (Fin 9) K⸨X⸩) •
        (lmrSymMatrix K).map (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩)))

/-- Entry `(0, 1)` of `lmrBoundaryMatrix K` has a genuine `X⁻¹` pole in coefficient `X 0`. -/
theorem lmrBoundaryMatrix_pole :
    (((lmrBoundaryMatrix K 0 1).coeff (Finsupp.single 0 1)).coeff (-1)) = 1 := by
  have h01 : lmrBoundaryMatrix K 0 1 =
      C (HahnSeries.single (-1 : ℤ) (1 : K)) *
        (X 0 + C (HahnSeries.single (1 : ℤ) (1 : K)) * X 4) := by
    rw [lmrBoundaryMatrix, Matrix.diagonal_mul]
    simp [lmrSkewMatrix, lmrSymMatrix]
  have hne : Finsupp.single (4 : Fin 9) 1 ≠ Finsupp.single 0 1 := by
    intro h
    have := Finsupp.ext_iff.1 h 4
    simp at this
  rw [h01, coeff_C_mul]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, coeff_X,
    ↓reduceIte, hne.symm, mul_zero, add_zero, mul_one, HahnSeries.coeff_single]

/-- **Exact LMR boundary determinant identity** [LandsbergManivelRessayre2013]:
`det B(X) = P_Λ + X² · det S`, so all `X⁻¹` poles cancel identically over every commutative
ring `K`. -/
theorem det_lmrBoundaryMatrix :
    (lmrBoundaryMatrix K).det =
      MvPolynomial.map HahnSeries.C (lmrBoundaryPoly K) +
        C (HahnSeries.single (2 : ℤ) (1 : K)) *
          MvPolynomial.map HahnSeries.C (lmrSymMatrix K).det := by
  have hsingle (a b : ℤ) :
      (C (HahnSeries.single a (1 : K)) : MvPolynomial (Fin 9) K⸨X⸩) *
        C (HahnSeries.single b (1 : K)) = C (HahnSeries.single (a + b) (1 : K)) := by
    rw [← map_mul, HahnSeries.single_mul_single, one_mul]
  have h0 : (C (HahnSeries.single 0 (1 : K)) : MvPolynomial (Fin 9) K⸨X⸩) = 1 := by
    rw [show HahnSeries.single (0 : ℤ) (1 : K) = 1 from rfl, map_one]
  set s := (C (HahnSeries.single (1 : ℤ) (1 : K)) : MvPolynomial (Fin 9) K⸨X⸩)
  set si := (C (HahnSeries.single (-1 : ℤ) (1 : K)) : MvPolynomial (Fin 9) K⸨X⸩)
  have h1 : si * s = 1 := by
    rw [hsingle, neg_add_cancel, h0]
  have h2 : si * s ^ 3 = C (HahnSeries.single (2 : ℤ) (1 : K)) := by
    rw [pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc, h1, one_mul, hsingle]
    norm_num
  calc (lmrBoundaryMatrix K).det
      = si * ((lmrSkewMatrix K).map (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩)) +
          s • (lmrSymMatrix K).map (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩))).det := by
        simp [lmrBoundaryMatrix, si, s, Fin.prod_univ_three]
    _ = (si * s) * MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (lmrBoundaryPoly K) +
          (si * s ^ 3) * MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (lmrSymMatrix K).det := by
        simp only [lmrSkewMatrix, lmrSymMatrix, lmrBoundaryPoly, Matrix.det_fin_three,
          Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, smul_eq_mul, map_add, map_sub, map_mul, map_neg, map_zero,
          map_ofNat, MvPolynomial.map_X]
        ring
    _ = MvPolynomial.map HahnSeries.C (lmrBoundaryPoly K) +
          C (HahnSeries.single (2 : ℤ) (1 : K)) *
            MvPolynomial.map HahnSeries.C (lmrSymMatrix K).det := by
        rw [h1, h2, one_mul]

/-- The entries of `lmrBoundaryMatrix K` have total degree at most `1`. -/
private theorem totalDegree_lmrBoundaryMatrix_le (i j : Fin 3) :
    (lmrBoundaryMatrix K i j).totalDegree ≤ 1 := by
  rw [lmrBoundaryMatrix, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [lmrSkewMatrix, lmrSymMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> total_degree

/-- `lmrBoundaryPoly K` has a border determinantal representation of size `3`. -/
theorem hasBorderDeterminantalRepresentation_lmrBoundaryPoly :
    HasBorderDeterminantalRepresentation (lmrBoundaryPoly K) 3 := by
  refine hasBorderDeterminantalRepresentation_iff_exists_matrix.2
    ⟨lmrBoundaryMatrix K, totalDegree_lmrBoundaryMatrix_le, ?_⟩
  rw [det_lmrBoundaryMatrix]
  intro d i hi
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, HahnSeries.coeff_add,
    approximates_map_C (lmrBoundaryPoly K) d i hi]
  have h2 : (HahnSeries.single (2 : ℤ) (1 : K) *
      (MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (lmrSymMatrix K).det).coeff d).coeff i = 0 := by
    rw [coeff_map, HahnSeries.C_apply, HahnSeries.single_mul_single, one_mul,
      HahnSeries.coeff_single, ite_eq_right fun h => by omega]
  rw [h2, add_zero]

private theorem totalDegree_lmrBoundaryPoly_le : (lmrBoundaryPoly K).totalDegree ≤ 3 := by
  unfold lmrBoundaryPoly
  simp only [← map_ofNat (C : K →+* MvPolynomial (Fin 9) K)]
  total_degree

private theorem coeff_lmrBoundaryPoly_witness :
    (lmrBoundaryPoly K).coeff (Finsupp.single 2 2 + Finsupp.single 3 1) = 1 := by
  let d : Fin 9 →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 3 1
  have hXmon (a : Fin 9) :
      (X a : MvPolynomial (Fin 9) K) = monomial (Finsupp.single a 1) 1 := rfl
  have hsq_mul (a b : Fin 9) :
      (X a * X a * X b : MvPolynomial (Fin 9) K) =
        monomial (Finsupp.single a 2 + Finsupp.single b 1) 1 := by
    rw [hXmon a, hXmon b, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
      ← Finsupp.single_add]
  have h2_mul (a b c : Fin 9) :
      (2 * X a * X b * X c : MvPolynomial (Fin 9) K) =
        monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) 2 := by
    rw [← map_ofNat (C : K →+* MvPolynomial (Fin 9) K), mul_assoc, mul_assoc,
      hXmon a, hXmon b, hXmon c, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
      C_mul_monomial, mul_one, add_assoc]
  have hne1 : Finsupp.single (1 : Fin 9) 2 + Finsupp.single 6 1 ≠ d := fun h => by
    have := Finsupp.ext_iff.1 h 2; simp [d] at this
  have hne2 : Finsupp.single (0 : Fin 9) 2 + Finsupp.single 8 1 ≠ d := fun h => by
    have := Finsupp.ext_iff.1 h 2; simp [d] at this
  have hne3 : Finsupp.single (1 : Fin 9) 1 + Finsupp.single 2 1 + Finsupp.single 4 1 ≠ d :=
    fun h => by have := Finsupp.ext_iff.1 h 2; simp [d] at this
  have hne4 : Finsupp.single (0 : Fin 9) 1 + Finsupp.single 2 1 + Finsupp.single 5 1 ≠ d :=
    fun h => by have := Finsupp.ext_iff.1 h 2; simp [d] at this
  have hne5 : Finsupp.single (0 : Fin 9) 1 + Finsupp.single 1 1 + Finsupp.single 7 1 ≠ d :=
    fun h => by have := Finsupp.ext_iff.1 h 2; simp [d] at this
  rw [lmrBoundaryPoly, hsq_mul 2 3, hsq_mul 1 6, hsq_mul 0 8,
    h2_mul 1 2 4, h2_mul 0 2 5, h2_mul 0 1 7]
  simp [d, hne1.symm, hne2.symm, hne3.symm, hne4.symm, hne5.symm]

/-- Over any nontrivial commutative ring, `lmrBoundaryPoly K` has exact total degree `3`. -/
theorem totalDegree_lmrBoundaryPoly [Nontrivial K] :
    (lmrBoundaryPoly K).totalDegree = 3 := by
  refine le_antisymm totalDegree_lmrBoundaryPoly_le ?_
  let d : Fin 9 →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 3 1
  have hmem : d ∈ (lmrBoundaryPoly K).support :=
    mem_support_iff.2 (by rw [coeff_lmrBoundaryPoly_witness]; exact one_ne_zero)
  have hsum : d.sum (fun _ e => e) = 3 := by
    have hd_eq : d.support = {2, 3} := by
      ext k
      simp only [Finsupp.mem_support_iff, d, add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases k <;> decide
    rw [Finsupp.sum, hd_eq, Finset.sum_pair (by decide)]
    simp [d]
  exact hsum ▸ le_totalDegree hmem

/-- Over every nontrivial commutative ring `K`, `lmrBoundaryPoly K` has exact border determinantal
complexity `3`. -/
theorem borderDeterminantalComplexity_lmrBoundaryPoly [Nontrivial K] :
    borderDeterminantalComplexity (lmrBoundaryPoly K) = 3 :=
  le_antisymm
    (borderDeterminantalComplexity_le hasBorderDeterminantalRepresentation_lmrBoundaryPoly)
    (by
      have h := totalDegree_le_borderDeterminantalComplexity (lmrBoundaryPoly K)
      rwa [totalDegree_lmrBoundaryPoly] at h)

end Basic

/-! ### Smoothness of the Mignon–Ressayre point for the permanent -/

/-- At the Mignon–Ressayre point `mignonRessayrePoint o`, the partial derivative of the generic
permanent with respect to entry `(o, o)` equals `(card ι - 1)!`. Hence `mignonRessayrePoint o` is
a smooth zero of the permanent whenever `(card ι - 1)! ≠ 0`. -/
theorem eval_pderiv_permanent_mignonRessayrePoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] (o : ι) :
    eval (Matrix.mignonRessayrePoint (K := K) o)
      (pderiv (o, o) (Matrix.mvPolynomialX ι ι K).permanent) =
      ((Fintype.card ι - 1).factorial : K) := by
  rw [Matrix.permanent_mvPolynomialX_eq_sum, map_sum, map_sum]
  have hterm : ∀ σ : Equiv.Perm ι,
      eval (Matrix.mignonRessayrePoint (K := K) o)
        (pderiv (o, o) ((1 : K) • ∏ i : ι, X (σ i, i))) =
        if σ o = o then (1 : K) else 0 := fun σ => by
    rw [one_smul, Matrix.pderiv_prod_X]
    simp only [Finset.mem_univ, true_and]
    split_ifs with h
    · rw [map_prod]
      refine Finset.prod_eq_one fun i hi => ?_
      rw [eval_X, Matrix.mignonRessayrePoint_apply]
      exact ite_eq_right fun hpair => absurd (congrArg Prod.snd hpair) (Finset.mem_erase.1 hi).1
    · rw [map_zero]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_boole]
  have hcard : Finset.card (Finset.univ.filter fun σ : Equiv.Perm ι => σ o = o) =
      (Fintype.card ι - 1).factorial := by
    simpa using Equiv.Perm.card_filter_forall_eq_self ({o} : Finset ι)
  rw [hcard]

/-! ### Smooth-zero Hessian bound and Landsberg–Manivel–Ressayre lower bound -/

/-- **General smooth-zero Hessian rank bound for border determinantal representations**
[Landsberg, Manivel and Ressayre][LandsbergManivelRessayre2013]: over any field `K`, if `f` has a
border determinantal representation of size `m` and `x₀` is a smooth zero of `f` (`eval x₀ f = 0`
and `eval x₀ (pderiv i₀ f) ≠ 0`), then `(hessian x₀ f).rank ≤ 2 * m`. -/
theorem rank_hessian_le_two_mul_of_hasBorderDeterminantalRepresentation {K : Type u} [Field K]
    {σ : Type*} [Finite σ] {f : MvPolynomial σ K} {m : ℕ}
    (h : HasBorderDeterminantalRepresentation f m) {x₀ : σ → K} {i₀ : σ}
    (hzero : eval x₀ f = 0) (hsmooth : eval x₀ (pderiv i₀ f) ≠ 0) :
    (hessian x₀ f).rank ≤ 2 * m := by
  have : Fintype σ := Fintype.ofFinite σ
  obtain ⟨A, hA, hQ⟩ := hasBorderDeterminantalRepresentation_iff_exists_matrix.1 h
  obtain ⟨xtilde, hx, hQ0⟩ :=
    exists_powerSeries_zero_of_smooth_approximates hQ hzero hsmooth
  exact (rank_hessian_le_rank_hessian_of_approximates hQ hx).trans
    (by simpa [Fintype.card_fin] using Matrix.rank_hessian_det_le A hA hQ0)

/-- **Landsberg–Manivel–Ressayre representation bound**: over any field `K` with `(n - 1)! ≠ 0`
(characteristic `0` or at least `n`), any border determinantal representation of the generic
`n × n` permanent has size `m` satisfying `n ^ 2 ≤ 2 * m`
[Landsberg, Manivel and Ressayre][LandsbergManivelRessayre2013]. -/
theorem sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent {K : Type u} [Field K]
    {n m : ℕ} (hfact : ((n - 1).factorial : K) ≠ 0)
    (h : HasBorderDeterminantalRepresentation (genericMatrix K n).permanent m) :
    n ^ 2 ≤ 2 * m := by
  rcases n with _ | _ | k
  · simp
  · have hdeg : ((genericMatrix K 1).permanent).totalDegree = 1 := by
      have h1 : (genericMatrix K 1).permanent = X (0 : Fin (1 * 1)) := by
        simp [Matrix.permanent, genericMatrix, finProdFinEquiv]
      rw [h1, totalDegree_X]
    have hm := totalDegree_le_of_hasBorderDeterminantalRepresentation h
    rw [hdeg] at hm
    omega
  · set n := k + 2
    have hperm : HasBorderDeterminantalRepresentation
        (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent m := by
      have hrename :
          aeval (fun p : Fin (n * n) =>
              (X (finProdFinEquiv.symm p) : MvPolynomial (Fin n × Fin n) K))
            (genericMatrix K n).permanent =
            (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent := by
        simp only [Matrix.permanent, genericMatrix, Matrix.of_apply, map_sum, map_prod, aeval_X,
          Equiv.symm_apply_apply, Matrix.mvPolynomialX_apply]
      rw [← hrename]
      exact h.of_affine_subst fun _ => totalDegree_X_le _
    let o : Fin n := 0
    have hzero : eval (Matrix.mignonRessayrePoint (K := K) o)
        (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent = 0 :=
      Matrix.eval_permanent_mignonRessayrePoint o
    have hsmooth : eval (Matrix.mignonRessayrePoint (K := K) o)
        (pderiv (o, o) (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent) ≠ 0 := by
      rw [eval_pderiv_permanent_mignonRessayrePoint]
      simpa [Fintype.card_fin] using hfact
    have hrank :
        (hessian (Matrix.mignonRessayrePoint (K := K) o)
          (Matrix.mvPolynomialX (Fin n) (Fin n) K).permanent).rank = n * n := by
      simpa [Fintype.card_fin] using
        Matrix.rank_hessian_permanent_mignonRessayrePoint o
          (by simpa [Fintype.card_fin] using hfact) (by simp [n])
    have hle :=
      rank_hessian_le_two_mul_of_hasBorderDeterminantalRepresentation hperm hzero hsmooth
    rw [hrank] at hle
    simpa [sq] using hle

/-- **Landsberg–Manivel–Ressayre lower bound**: over any field `K` with `(n - 1)! ≠ 0`
(characteristic `0` or at least `n`),
`(n : ℕ∞) ^ 2 ≤ 2 * borderDeterminantalComplexity (genericMatrix K n).permanent`
[Landsberg, Manivel and Ressayre][LandsbergManivelRessayre2013]. -/
theorem sq_le_two_mul_borderDeterminantalComplexity_permanent {K : Type u} [Field K] {n : ℕ}
    (hfact : ((n - 1).factorial : K) ≠ 0) :
    (n : ℕ∞) ^ 2 ≤ 2 * borderDeterminantalComplexity (genericMatrix K n).permanent := by
  obtain ⟨m, hm, hmeq⟩ :=
    exists_hasBorderDeterminantalRepresentation_eq_borderDeterminantalComplexity
      (genericMatrix K n).permanent
  rw [← hmeq]
  exact_mod_cast sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent hfact hm

/-- **Landsberg–Manivel–Ressayre lower bound in characteristic zero**: over any field `K` of
characteristic zero,
`(n : ℕ∞) ^ 2 ≤ 2 * borderDeterminantalComplexity (genericMatrix K n).permanent`
[Landsberg, Manivel and Ressayre][LandsbergManivelRessayre2013]. -/
theorem sq_le_two_mul_borderDeterminantalComplexity_permanent_of_charZero {K : Type u} [Field K]
    [CharZero K] (n : ℕ) :
    (n : ℕ∞) ^ 2 ≤ 2 * borderDeterminantalComplexity (genericMatrix K n).permanent :=
  sq_le_two_mul_borderDeterminantalComplexity_permanent
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))

/-- The generic `n × n` permanent is homogeneous of degree `n`. -/
theorem isHomogeneous_permanent_genericMatrix {K : Type u} [CommRing K] (n : ℕ) :
    (genericMatrix K n).permanent.IsHomogeneous n := by
  rw [Matrix.permanent]
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  simpa [genericMatrix] using IsHomogeneous.prod Finset.univ
    (fun i : Fin n => (X (finProdFinEquiv (π i, i)) : MvPolynomial (Fin (n * n)) K))
    (fun _ => 1) (fun i _ => isHomogeneous_X K _)

/-- **Landsberg–Manivel–Ressayre bound for Mulmuley–Sohoni padded `GL`-degenerations**: over any
field `K` with `(n - 1)! ≠ 0`, if the padded `n × n` permanent
`X none ^ (m - n) * rename some (genericMatrix K n).permanent` (`n ≤ m`) lies in the
`GL_{m²}(K⸨X⸩)`-degeneration closure of `(genericMatrix K⸨X⸩ m).det`, then `n ^ 2 ≤ 2 * m`. -/
theorem sq_le_two_mul_of_padded_gl_degeneration_permanent {K : Type u} [Field K] {n m : ℕ}
    (hfact : ((n - 1).factorial : K) ≠ 0) (hnm : n ≤ m)
    (g : Matrix.GeneralLinearGroup (Fin (m * m)) K⸨X⸩)
    (ι : Option (Fin (n * n)) → Fin (m * m))
    (happrox : Approximates
      (aeval (fun p : Fin (m * m) =>
          ∑ x : Option (Fin (n * n)), C (g.val p (ι x)) * X x)
        (genericMatrix K⸨X⸩ m).det)
      (X none ^ (m - n) * rename some (genericMatrix K n).permanent)) :
    n ^ 2 ≤ 2 * m :=
  sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent hfact
    (hasBorderDeterminantalRepresentation_of_gl_degeneration
      (isHomogeneous_permanent_genericMatrix n) hnm g ι happrox)

end Cslib.Circuits.Arithmetic
