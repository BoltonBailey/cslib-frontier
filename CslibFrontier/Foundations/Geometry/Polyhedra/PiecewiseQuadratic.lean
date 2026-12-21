/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/PiecewiseQuadratic.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.Polyhedra.PiecewiseLinear
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import CslibFrontier.Foundations.Data.Finsupp.SumLeTwo
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree

/-!
# Piecewise-quadratic functions on compact polyhedra

This file develops real-valued quadratic functions on subsets of real vector spaces and
piecewise-quadratic (PQ) functions on compact polyhedra in the style of [RourkeSanderson1982].

## Main definitions

* `Cslib.Polyhedra.IsQuadraticOn`: `f : E → ℝ` agrees on `S` with a finite sum of products of
  pairs of real-valued affine maps.
* `Cslib.Polyhedra.IsPQOn`: `f : E → ℝ` is piecewise-quadratic on a compact polyhedron `P` if `P`
  is the space of a finite polytopal complex on every cell of which `f` is quadratic.

## Main results

* `Cslib.Polyhedra.isQuadraticOn_iff_quadraticMap_add_affineMap`: on finite-dimensional spaces,
  `IsQuadraticOn` agrees with `QuadraticMap + AffineMap`.
* `Cslib.Polyhedra.isQuadraticOn_iff_mvPolynomial_basis`: with respect to a finite basis,
  `IsQuadraticOn` is equivalent to agreement with an `MvPolynomial` of `totalDegree ≤ 2`.
* Closure of `IsPQOn` under restriction, finite closed covers, piecewise union, real linear
  combinations, products of PL functions (`IsPQOn.mul_of_isPLOn`), and precomposition with PL
  maps (`IsPQOn.comp_isPLOn`).
* `Cslib.Polyhedra.IsPQOn.exists_cell_list_mvPolynomial`,
  `Cslib.Polyhedra.IsPQOn.exists_cell_list_mvPolynomial_pi`, and
  `Cslib.Polyhedra.IsPQOn.exists_triangulation_mvPolynomial_basis`: finite cell lists and
  triangulations on whose cells a PQ function equals an `MvPolynomial` of `totalDegree ≤ 2`.

## References

* [RourkeSanderson1982] (background reference cited by issue #4325; specific chapter and theorem
  locators have not been verified against the original book).
* Issue #4325 notes (`STOC 1056 Lemma 3.1` label; unverified against the primary manuscript).
-/

public section

open scoped BigOperators
open Set Finset
open Cslib.ForMathlib.Finsupp (eq_zero_or_single_or_add_single_of_sum_le_two)

namespace Cslib.Polyhedra

section BasicQuadratic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function `f : E → ℝ` is **quadratic on `S`** (meaning a polynomial of total degree at most
`2`) if it agrees on `S` with a finite sum of products of pairs of real-valued affine maps. -/
@[expose] def IsQuadraticOn (f : E → ℝ) (S : Set E) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → E →ᵃ[ℝ] ℝ),
    Set.EqOn f (fun x => ∑ i, a i x * b i x) S

theorem IsQuadraticOn.congr {f f' : E → ℝ} {S : Set E} (hf : IsQuadraticOn f S)
    (heq : Set.EqOn f' f S) : IsQuadraticOn f' S :=
  match hf with | ⟨n, a, b, h⟩ => ⟨n, a, b, heq.trans h⟩

theorem IsQuadraticOn.mono {f : E → ℝ} {S T : Set E} (hf : IsQuadraticOn f S)
    (hTS : T ⊆ S) : IsQuadraticOn f T :=
  match hf with | ⟨n, a, b, h⟩ => ⟨n, a, b, h.mono hTS⟩

theorem IsQuadraticOn.of_isAffineOn {f : E → ℝ} {S : Set E} (hf : IsAffineOn f S) :
    IsQuadraticOn f S :=
  hf.elim fun g hg => ⟨1, fun _ => g, fun _ => AffineMap.const ℝ E 1, fun _ hx => by simp [hg hx]⟩

theorem IsQuadraticOn.affineMap (g : E →ᵃ[ℝ] ℝ) (S : Set E) : IsQuadraticOn g S :=
  IsQuadraticOn.of_isAffineOn (IsAffineOn.affineMap g S)

theorem IsQuadraticOn.const (S : Set E) (c : ℝ) : IsQuadraticOn (fun _ => c) S :=
  IsQuadraticOn.of_isAffineOn (IsAffineOn.const S c)

theorem IsQuadraticOn.add {f g : E → ℝ} {S : Set E}
    (hf : IsQuadraticOn f S) (hg : IsQuadraticOn g S) :
    IsQuadraticOn (fun x => f x + g x) S :=
  hf.elim fun n₁ ⟨a₁, b₁, h₁⟩ => hg.elim fun n₂ ⟨a₂, b₂, h₂⟩ =>
    ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, fun _ hx => by
      simp [h₁ hx, h₂ hx, Fin.sum_univ_add]⟩

theorem IsQuadraticOn.neg {f : E → ℝ} {S : Set E} (hf : IsQuadraticOn f S) :
    IsQuadraticOn (fun x => -f x) S :=
  match hf with | ⟨n, a, b, hf'⟩ => ⟨n, fun i => -(a i), b, fun x hx => by simp [hf' hx]⟩

theorem IsQuadraticOn.sub {f g : E → ℝ} {S : Set E}
    (hf : IsQuadraticOn f S) (hg : IsQuadraticOn g S) :
    IsQuadraticOn (fun x => f x - g x) S :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem IsQuadraticOn.smul (c : ℝ) {f : E → ℝ} {S : Set E} (hf : IsQuadraticOn f S) :
    IsQuadraticOn (fun x => c * f x) S :=
  match hf with | ⟨n, a, b, h⟩ => ⟨n, c • a, b, fun _ hx => by simp [h hx, mul_assoc, mul_sum]⟩

theorem IsQuadraticOn.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {S : Set E}
    (hf : ∀ i ∈ s, IsQuadraticOn (f i) S) :
    IsQuadraticOn (fun x => ∑ i ∈ s, f i x) S :=
  (sum_induction f (IsQuadraticOn · S) (fun _ _ => .add) (.const S 0) hf).congr
    fun _ _ => (Finset.sum_apply _ _ _).symm

theorem IsQuadraticOn.mul_of_isAffineOn {f g : E → ℝ} {S : Set E}
    (hf : IsAffineOn f S) (hg : IsAffineOn g S) :
    IsQuadraticOn (fun x => f x * g x) S :=
  hf.elim fun a ha => hg.elim fun b hb =>
    ⟨1, fun _ => a, fun _ => b, fun _ hx => by simp [ha hx, hb hx]⟩

theorem IsQuadraticOn.comp_affineMap {g : F → ℝ} {T : Set F}
    (hg : IsQuadraticOn g T) (a : E →ᵃ[ℝ] F) {S : Set E} (hmaps : MapsTo a S T) :
    IsQuadraticOn (g ∘ a) S :=
  match hg with | ⟨n, u, v, h⟩ => ⟨n, (u · |>.comp a), (v · |>.comp a), fun _ hx => h (hmaps hx)⟩

end BasicQuadratic

section PolynomialAndQuadraticMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsQuadraticOn.continuousOn [FiniteDimensional ℝ E] {f : E → ℝ} {S : Set E}
    (hf : IsQuadraticOn f S) : ContinuousOn f S :=
  hf.elim fun _ ⟨a, b, h⟩ => (continuousOn_finsetSum _ fun i _ =>
    ((a i).continuous_of_finiteDimensional.mul
      (b i).continuous_of_finiteDimensional).continuousOn).congr h

private lemma isQuadraticOn_of_quadraticMap [FiniteDimensional ℝ E]
    (Q : QuadraticMap ℝ E ℝ) (S : Set E) : IsQuadraticOn Q S := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let b := Module.finBasis ℝ E
  refine ⟨_, fun i => (b.coord i).toAffineMap, fun i => (Q.associated (b i)).toAffineMap,
    fun x _ => by simpa [-Module.Basis.sum_repr, Q.associated_eq_self_apply ℝ] using
      (congrArg (Q.associated · x) (b.sum_repr x)).symm⟩

/-- On a finite-dimensional real normed space, `IsQuadraticOn f S` holds if and only if `f` agrees
on `S` with the sum of a `QuadraticMap` and an `AffineMap`. -/
theorem isQuadraticOn_iff_quadraticMap_add_affineMap [FiniteDimensional ℝ E]
    {f : E → ℝ} {S : Set E} :
    IsQuadraticOn f S ↔
      ∃ (Q : QuadraticMap ℝ E ℝ) (L : E →ᵃ[ℝ] ℝ), Set.EqOn f (fun x => Q x + L x) S := by
  refine ⟨fun ⟨n, a, b, hf⟩ => ?_, fun ⟨Q, L, hQL⟩ =>
    ((isQuadraticOn_of_quadraticMap Q S).add (.affineMap L S)).congr hQL⟩
  refine ⟨∑ i, QuadraticMap.linMulLin (a i).linear (b i).linear,
    (∑ i, (b i 0 • (a i).linear + a i 0 • (b i).linear)).toAffineMap +
      AffineMap.const ℝ E (∑ i, a i 0 * b i 0), fun x hx => ?_⟩
  sum_ring [hf hx, FunLike.coe_sum, Finset.sum_apply, QuadraticMap.linMulLin_apply, FunLike.coe_add,
    Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, AffineMap.const_apply,
    fun i => congrFun (a i).decomp x, fun i => congrFun (b i).decomp x]

private lemma affineMap_eq_mvPolynomial_basis {ι : Type*} [Finite ι]
    (e : Module.Basis ι ℝ E) (a : E →ᵃ[ℝ] ℝ) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ 1 ∧
      ∀ x, MvPolynomial.eval (e.equivFun x) p = a x := by
  have := Fintype.ofFinite ι
  refine ⟨(∑ i, MvPolynomial.C (a.linear (e i)) * MvPolynomial.X i) + MvPolynomial.C (a 0),
    by total_degree, fun x => ?_⟩
  conv_rhs => rw [congrFun (AffineMap.decomp a) x, ← e.sum_repr x]
  simp [-Module.Basis.sum_repr, mul_comm]

/-- On a finite-dimensional real normed space equipped with a finite basis `e`, `f` is quadratic on
`S` if and only if it agrees on `S` with a multivariate polynomial of `totalDegree ≤ 2` in the
`e`-coordinates. -/
theorem isQuadraticOn_iff_mvPolynomial_basis {ι : Type*} [Finite ι]
    (e : Module.Basis ι ℝ E) {f : E → ℝ} {S : Set E} :
    IsQuadraticOn f S ↔ ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ 2 ∧
      Set.EqOn f (fun x => MvPolynomial.eval (e.equivFun x) p) S := by
  refine ⟨fun ⟨n, a, b, hf⟩ => ?_, fun ⟨p, hp, hpf⟩ => ?_⟩
  · choose pa hpa hpa_eq using fun i => affineMap_eq_mvPolynomial_basis e (a i)
    choose pb hpb hpb_eq using fun i => affineMap_eq_mvPolynomial_basis e (b i)
    exact ⟨∑ i : Fin n, pa i * pb i, by total_degree,
      fun _ hx => by simp only [hf hx, map_sum, map_mul, hpa_eq, hpb_eq]⟩
  · refine (IsQuadraticOn.sum p.support (f := fun m x => p.coeff m * m.prod (e.equivFun x · ^ ·))
      fun m hm => .smul (p.coeff m) ?_).congr hpf
    rcases eq_zero_or_single_or_add_single_of_sum_le_two ((Finset.le_sup hm).trans hp) with
      rfl | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · exact (IsQuadraticOn.const S 1).congr fun _ _ => by simp
    · exact (IsQuadraticOn.affineMap (e.coord i).toAffineMap S).congr fun _ _ => by simp
    · exact ⟨1, fun _ => (e.coord i).toAffineMap, fun _ => (e.coord j).toAffineMap,
        fun _ _ => by simp [Finsupp.prod_add_index', pow_add]⟩

/-- Variant of `isQuadraticOn_iff_mvPolynomial_basis` using `Module.finBasis ℝ E`. -/
theorem isQuadraticOn_iff_mvPolynomial [FiniteDimensional ℝ E] {f : E → ℝ} {S : Set E} :
    IsQuadraticOn f S ↔ ∃ p : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ, p.totalDegree ≤ 2 ∧
      Set.EqOn f (fun x => MvPolynomial.eval ((Module.finBasis ℝ E).equivFun x) p) S :=
  isQuadraticOn_iff_mvPolynomial_basis (Module.finBasis ℝ E)

/-- On `Fin d → ℝ`, `IsQuadraticOn f S` is equivalent to agreeing on `S` with an
`MvPolynomial (Fin d) ℝ` of `totalDegree ≤ 2`. -/
theorem isQuadraticOn_iff_mvPolynomial_pi {d : ℕ} {f : (Fin d → ℝ) → ℝ} {S : Set (Fin d → ℝ)} :
    IsQuadraticOn f S ↔ ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 ∧
      Set.EqOn f (fun x => MvPolynomial.eval x p) S :=
  isQuadraticOn_iff_mvPolynomial_basis (Pi.basisFun ℝ (Fin d))

end PolynomialAndQuadraticMap

section GeneralPQ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is **piecewise-quadratic on `P`** (`IsPQOn P f`) if `P` is a compact
polyhedron admitted as the space of a finite polytopal complex on every cell of which `f` agrees
with a polynomial of degree at most `2`. -/
@[expose] def IsPQOn (P : Set E) (f : E → ℝ) : Prop :=
  IsPiecewiseOn IsQuadraticOn P f

theorem IsPQOn.congr {P : Set E} {f f' : E → ℝ} (hf : IsPQOn P f) (heq : Set.EqOn f' f P) :
    IsPQOn P f' :=
  isPiecewiseOn_congr (fun heq hq => hq.congr heq) hf heq

theorem IsPQOn.of_isPLOn {P : Set E} {f : E → ℝ} (hf : IsPLOn P f) : IsPQOn P f :=
  hf.elim fun C ⟨hC, haff⟩ => ⟨C, hC, fun Q hQ => IsQuadraticOn.of_isAffineOn (haff Q hQ)⟩

theorem IsPQOn.neg {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) : IsPQOn P (fun x => -f x) :=
  hf.elim fun C ⟨hC, hquad⟩ => ⟨C, hC, fun Q hQ => (hquad Q hQ).neg⟩

theorem IsPQOn.smul (c : ℝ) {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) :
    IsPQOn P (fun x => c * f x) :=
  hf.elim fun C ⟨hC, hquad⟩ => ⟨C, hC, fun Q hQ => (hquad Q hQ).smul c⟩

theorem isPQOn_empty (f : E → ℝ) : IsPQOn (∅ : Set E) f :=
  isPiecewiseOn_empty IsQuadraticOn f

end GeneralPQ

section FiniteDimPQ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPQOn.isPolyhedron {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) : IsPolyhedron P :=
  hf.elim fun C ⟨hC, _⟩ => isPolyhedron_iff_exists_polytopalComplex.2 ⟨C, hC⟩

theorem isPQOn_iff_simplicialComplex {P : Set E} {f : E → ℝ} :
    IsPQOn P f ↔ ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P ∧
      ∀ s ∈ K.faces, IsQuadraticOn f (convexHull ℝ (s : Set E)) :=
  isPiecewiseOn_iff_simplicialComplex (fun hsub hq => hq.mono hsub)

theorem isPQOn_iff_finite_polytope_cover {P : Set E} {f : E → ℝ} :
    IsPQOn P f ↔ ∃ ℱ : Set (Set E), ℱ.Finite ∧
      (∀ Q ∈ ℱ, IsPolytope Q ∧ IsQuadraticOn f Q) ∧ P = ⋃ Q ∈ ℱ, Q :=
  isPiecewiseOn_iff_finite_polytope_cover (fun hsub hq => hq.mono hsub)

theorem IsPQOn.affineMap {P : Set E} (hP : IsPolyhedron P) (g : E →ᵃ[ℝ] ℝ) : IsPQOn P g :=
  IsPQOn.of_isPLOn (IsPLOn.affineMap hP g)

theorem IsPQOn.const {P : Set E} (hP : IsPolyhedron P) (c : ℝ) : IsPQOn P (fun _ => c) :=
  IsPQOn.of_isPLOn (IsPLOn.const hP c)

theorem IsPQOn.quadraticMap {P : Set E} (hP : IsPolyhedron P) (Q : QuadraticMap ℝ E ℝ) :
    IsPQOn P Q :=
  (isPolyhedron_iff_exists_polytopalComplex.1 hP).imp fun _ hC =>
    ⟨hC, fun R _ => isQuadraticOn_of_quadraticMap Q R⟩

theorem IsPQOn.continuousOn {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) : ContinuousOn f P :=
  isPiecewiseOn_continuousOn (fun h => h.continuousOn) hf

theorem IsPQOn.of_finiteCover {ι : Type*} [Finite ι] {P : Set E} {Q : ι → Set E}
    {f : E → ℝ} (hcov : (⋃ i, Q i) = P) (hf : ∀ i, IsPQOn (Q i) f) : IsPQOn P f :=
  isPiecewiseOn_of_finiteCover (fun hsub hq => hq.mono hsub) hcov hf

open Classical in
theorem IsPQOn.piecewise_union {P Q : Set E} {f g : E → ℝ} (hf : IsPQOn P f) (hg : IsPQOn Q g)
    (hagree : ∀ x ∈ P ∩ Q, f x = g x) :
    IsPQOn (P ∪ Q) (fun x => if x ∈ P then f x else g x) :=
  isPiecewiseOn_piecewise_union (fun h => (·.mono h)) (fun h => (·.congr h)) hf hg hagree

theorem IsPQOn.restrict {P Q : Set E} {f : E → ℝ} (hf : IsPQOn P f)
    (hQ : IsPolyhedron Q) (hQP : Q ⊆ P) : IsPQOn Q f :=
  isPiecewiseOn_restrict (fun hsub hq => hq.mono hsub) hf hQ hQP

theorem IsPQOn.exists_common_complex {P : Set E} {f g : E → ℝ}
    (hf : IsPQOn P f) (hg : IsPQOn P g) :
    ∃ C : PolytopalComplex E, C.space = P ∧
      (∀ Q ∈ C.cells, IsQuadraticOn f Q) ∧ (∀ Q ∈ C.cells, IsQuadraticOn g Q) :=
  isPiecewiseOn_exists_common_complex (fun h => (·.mono h)) (fun h => (·.mono h)) hf hg

theorem IsPQOn.add {P : Set E} {f g : E → ℝ} (hf : IsPQOn P f) (hg : IsPQOn P g) :
    IsPQOn P (fun x => f x + g x) :=
  (hf.exists_common_complex hg).imp fun _ ⟨h, a, b⟩ => ⟨h, fun _ hQ => (a _ hQ).add (b _ hQ)⟩

theorem IsPQOn.sub {P : Set E} {f g : E → ℝ} (hf : IsPQOn P f) (hg : IsPQOn P g) :
    IsPQOn P (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem IsPQOn.sum {ι : Type*} (s : Finset ι) {P : Set E} (hP : IsPolyhedron P)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsPQOn P (f i)) :
    IsPQOn P (fun x => ∑ i ∈ s, f i x) :=
  (sum_induction f (IsPQOn P) (fun _ _ => .add) (.const hP 0) hf).congr
    fun _ _ => (Finset.sum_apply _ _ _).symm

/-- The pointwise product of two real-valued PL functions on `P` is PQ on `P` (cited in issue #4325
notes as `STOC 1056 Lemma 3.1`, unverified against the primary manuscript). -/
theorem IsPQOn.mul_of_isPLOn {P : Set E} {f g : E → ℝ}
    (hf : IsPLOn P f) (hg : IsPLOn P g) : IsPQOn P (fun x => f x * g x) :=
  (hf.exists_common_complex hg).imp fun _ ⟨hC, hf', hg'⟩ =>
    ⟨hC, fun Q hQ => IsQuadraticOn.mul_of_isAffineOn (hf' Q hQ) (hg' Q hQ)⟩

/-- Any finite sum of pairwise products of real-valued PL functions on `P` is PQ on `P`. -/
theorem IsPQOn.sum_mul_of_isPLOn {ι : Type*} (s : Finset ι) {P : Set E} (hP : IsPolyhedron P)
    {f g : ι → E → ℝ} (hf : ∀ i ∈ s, IsPLOn P (f i)) (hg : ∀ i ∈ s, IsPLOn P (g i)) :
    IsPQOn P (fun x => ∑ i ∈ s, f i x * g i x) :=
  IsPQOn.sum s hP fun i hi => IsPQOn.mul_of_isPLOn (hf i hi) (hg i hi)

/-- Precomposing a PQ map with a PL map preserves piecewise-quadraticity. -/
theorem IsPQOn.comp_isPLOn [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {T : Set F} {f : E → F} {g : F → ℝ}
    (hf : IsPLOn P f) (hg : IsPQOn T g) (hmaps : MapsTo f P T) :
    IsPQOn P (g ∘ f) :=
  hg.elim fun CT ⟨hCT, hq⟩ => (hf.exists_preimage_complex CT).imp fun _ ⟨hDsp, hDcell⟩ =>
    ⟨hDsp.trans (hCT ▸ inter_eq_left.2 hmaps), fun S hS =>
      let ⟨⟨a, ha⟩, R, hR, hsub⟩ := hDcell S hS
      ((hq R hR).comp_affineMap a fun _ hx => hsub ⟨_, hx, ha hx⟩).congr ha.comp_left⟩

/-- Every PQ function admits a finite triangulation on each simplex of which it agrees with an
`MvPolynomial` of `totalDegree ≤ 2` in the coordinates of a given basis `e`. -/
theorem IsPQOn.exists_triangulation_mvPolynomial_basis {ι : Type*} [Finite ι]
    (e : Module.Basis ι ℝ E) {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) :
    ∃ K : Geometry.SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = P ∧
      ∃ p : Finset E → MvPolynomial ι ℝ,
        ∀ s ∈ K.faces, (p s).totalDegree ≤ 2 ∧
          Set.EqOn f (fun x => MvPolynomial.eval (e.equivFun x) (p s))
            (convexHull ℝ (s : Set E)) := by
  obtain ⟨K, hfin, hsp, hquad⟩ := isPQOn_iff_simplicialComplex.1 hf
  choose! p hp heq using fun s hs => (isQuadraticOn_iff_mvPolynomial_basis e).1 (hquad s hs)
  exact ⟨K, hfin, hsp, p, fun s hs => ⟨hp s hs, heq s hs⟩⟩

/-- Specialization of `IsPQOn.exists_triangulation_mvPolynomial_basis` to `Fin d → ℝ`. -/
theorem IsPQOn.exists_triangulation_mvPolynomial_pi {d : ℕ} {P : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsPQOn P f) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin d → ℝ), K.faces.Finite ∧ K.space = P ∧
      ∃ p : Finset (Fin d → ℝ) → MvPolynomial (Fin d) ℝ,
        ∀ s ∈ K.faces, (p s).totalDegree ≤ 2 ∧
          Set.EqOn f (fun x => MvPolynomial.eval x (p s))
            (convexHull ℝ (s : Set (Fin d → ℝ))) :=
  hf.exists_triangulation_mvPolynomial_basis (Pi.basisFun ℝ (Fin d))

private lemma IsPQOn.exists_cell_list {β : Type*} [Nonempty β] {P : Set E} {f : E → ℝ}
    (hf : IsPQOn P f) {R : Set E → β → Prop} (hR : ∀ S, IsQuadraticOn f S → ∃ d, R S d) :
    ∃ L : List (Set E × β), (∀ p ∈ L, IsPolytope p.1 ∧ R p.1 p.2) ∧
      (⋃ S ∈ L.map Prod.fst, S) = P := by
  classical
  obtain ⟨K, hfin, rfl, hq⟩ := isPQOn_iff_simplicialComplex.1 hf
  choose! d hd using fun s hs => hR _ (hq s hs)
  exact ⟨hfin.toFinset.toList.map fun s : Finset E => (convexHull ℝ (s : Set E), d s), fun _ h =>
    (List.mem_map.1 h).elim fun s ⟨hs, h⟩ => h ▸ ⟨isPolytope_convexHull s.finite_toSet,
      hd s (by simpa using hs)⟩, Set.ext fun _ => by simp [Geometry.SimplicialComplex.space]⟩

/-- Every PQ function on `P` can be presented as a finite list of convex polytope cells covering
`P` together with a multivariate polynomial of `totalDegree ≤ 2` (in coordinates of basis `e`)
matching `f` on each cell. -/
theorem IsPQOn.exists_cell_list_mvPolynomial_basis {ι : Type*} [Finite ι]
    (e : Module.Basis ι ℝ E) {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) :
    ∃ L : List (Set E × MvPolynomial ι ℝ),
      (∀ S p, (S, p) ∈ L → IsPolytope S ∧ p.totalDegree ≤ 2 ∧
        Set.EqOn f (fun x => MvPolynomial.eval (e.equivFun x) p) S) ∧
      (⋃ S ∈ L.map Prod.fst, S) = P :=
  (hf.exists_cell_list fun _ h => (isQuadraticOn_iff_mvPolynomial_basis e).1 h).imp
    fun _ ⟨h1, h2⟩ => ⟨fun _ _ => h1 _, h2⟩

/-- Specialization of `IsPQOn.exists_cell_list_mvPolynomial_basis` to `Module.finBasis ℝ E`. -/
theorem IsPQOn.exists_cell_list_mvPolynomial {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) :
    ∃ L : List (Set E × MvPolynomial (Fin (Module.finrank ℝ E)) ℝ),
      (∀ S p, (S, p) ∈ L → IsPolytope S ∧ p.totalDegree ≤ 2 ∧
        Set.EqOn f (fun x => MvPolynomial.eval ((Module.finBasis ℝ E).equivFun x) p) S) ∧
      (⋃ S ∈ L.map Prod.fst, S) = P :=
  hf.exists_cell_list_mvPolynomial_basis (Module.finBasis ℝ E)

/-- On `Fin d → ℝ`, every PQ function on `P` admits a finite list of convex polytope cells
covering `P` on each of which `f` agrees with an `MvPolynomial (Fin d) ℝ` of `totalDegree ≤ 2`. -/
theorem IsPQOn.exists_cell_list_mvPolynomial_pi {d : ℕ} {P : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : IsPQOn P f) :
    ∃ L : List (Set (Fin d → ℝ) × MvPolynomial (Fin d) ℝ),
      (∀ S p, (S, p) ∈ L → IsPolytope S ∧ p.totalDegree ≤ 2 ∧
        Set.EqOn f (fun x => MvPolynomial.eval x p) S) ∧
      (⋃ S ∈ L.map Prod.fst, S) = P :=
  hf.exists_cell_list_mvPolynomial_basis (Pi.basisFun ℝ (Fin d))

/-- Coordinate-free finite cell list for a PQ function: a finite list of polytopes covering `P`
together with pairs `(Q, L)` of a `QuadraticMap` and an `AffineMap` agreeing with `f` on each
cell. -/
theorem IsPQOn.exists_cell_list_quadraticMap {P : Set E} {f : E → ℝ} (hf : IsPQOn P f) :
    ∃ L : List (Set E × QuadraticMap ℝ E ℝ × (E →ᵃ[ℝ] ℝ)),
      (∀ S Q L', (S, Q, L') ∈ L → IsPolytope S ∧ Set.EqOn f (fun x => Q x + L' x) S) ∧
      (⋃ S ∈ L.map Prod.fst, S) = P :=
  (hf.exists_cell_list (R := fun S (p : QuadraticMap ℝ E ℝ × (E →ᵃ[ℝ] ℝ)) =>
    Set.EqOn f (fun x => p.1 x + p.2 x) S) fun _ h =>
    (isQuadraticOn_iff_quadraticMap_add_affineMap.1 h).elim fun Q ⟨L, hQL⟩ => ⟨(Q, L), hQL⟩).imp
    fun _ ⟨h1, h2⟩ => ⟨fun _ _ _ => h1 _, h2⟩

end FiniteDimPQ

end Cslib.Polyhedra
