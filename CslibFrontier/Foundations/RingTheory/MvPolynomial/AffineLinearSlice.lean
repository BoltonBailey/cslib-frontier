/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ProjectionIntegrality
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Affine linear normalization over a chosen coefficient subsemiring

A bounded-degree relation in each dependent linear projection gives an integral
normalization whose coordinates are linear forms over the chosen coefficient subsemiring.
The affine algebra can have several components or nilpotents.

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_linear_normalization_of_grid` constructs independent
  generators for an integral extension from an available grid larger than the degree of each chosen
  relation.
* `Cslib.ForMathlib.MvPolynomial.exists_subsemiring_linear_slice` uses that normalization to cut out
  a proper finite fiber.
* `Cslib.ForMathlib.MvPolynomial.exists_subsemiring_linear_slice_of_infinite` supplies the grids
  over an infinite subsemiring.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Algebra Set

variable {E k A : Type*} [CommSemiring E] [Field k] [CommRing A] [Nontrivial A]
  [Algebra E k] [Algebra k A] [Module E A] [IsScalarTower E k A]

omit [Nontrivial A] in
private theorem integral_after_projection {n : ℕ} (x : Fin (n + 1) → A) (u : Fin n → k)
    (hA : Algebra.IsIntegral (adjoin k (range x)) A)
    (hi : ∀ i, IsIntegral (adjoin k (range fun j : Fin n =>
      x j.succ - algebraMap k A (u j) * x 0)) (x i)) :
    Algebra.IsIntegral (adjoin k (range fun j : Fin n =>
      x j.succ - algebraMap k A (u j) * x 0)) A := by
  let T := adjoin k (range x)
  let z (j : Fin n) := x j.succ - algebraMap k A (u j) * x 0
  let S := adjoin k (range z)
  have hx (i) : x i ∈ T := subset_adjoin ⟨i, rfl⟩
  have hST : S ≤ T := by
    apply adjoin_le
    rintro _ ⟨j, rfl⟩
    exact T.sub_mem (hx _) (T.mul_mem (T.algebraMap_mem _) (hx 0))
  let := (Subalgebra.inclusion hST).toAlgebra
  have : IsScalarTower S T A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hT : T ≤ (integralClosure S A).restrictScalars k := by
    apply adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hi i
  have : Algebra.IsIntegral S T := ⟨fun a =>
    IsIntegral.tower_bot (B := A) Subtype.val_injective (hT a.prop)⟩
  exact Algebra.IsIntegral.trans T

variable [FaithfulSMul E k]

/-- Linear Noether normalization with coefficients in a prescribed subsemiring. At every
dependent projection, it suffices to find a nonzero relation of degree strictly less
than the size of a finite grid in that subsemiring. -/
theorem exists_linear_normalization_of_grid {h : ℕ} (U : Submodule E A) (x : Fin h → A)
    (hx : ∀ i, x i ∈ U) (hA : Algebra.IsIntegral (adjoin k (range x)) A)
    (hrel : ∀ r ≤ h, ∀ y : Fin r → A, (∀ j, y j ∈ U) → ¬AlgebraicIndependent k y →
      ∃ (P : MvPolynomial (Fin r) k) (G : Finset E),
        P ≠ 0 ∧ aeval y P = 0 ∧ P.totalDegree < G.card) :
    ∃ r ≤ h, ∃ y : Fin r → A, (∀ j, y j ∈ U) ∧ AlgebraicIndependent k y ∧
      Algebra.IsIntegral (adjoin k (range y)) A := by
  induction h with
  | zero => exact ⟨0, le_rfl, x, hx, algebraicIndependent_empty_type, hA⟩
  | succ n ih =>
    by_cases ha : AlgebraicIndependent k x
    · exact ⟨_, le_rfl, x, hx, ha, hA⟩
    obtain ⟨P, G, hP, hvan, hdeg⟩ := hrel _ le_rfl x hx ha
    classical
    -- Negate in the field so the projected coordinates use only addition in the span.
    have hcard : P.totalDegree < (G.image fun a => -algebraMap E k a).card := by
      exact hdeg.trans_eq (Finset.card_image_of_injective G
        (neg_injective.comp (FaithfulSMul.algebraMap_injective E k))).symm
    obtain ⟨u, hu, hw⟩ := exists_integral_linear_projection _ x P hP hvan hcard
    let z (j : Fin n) := x j.succ - algebraMap k A (u j) * x 0
    have hz (j) : z j ∈ U := by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (hu j)
      unfold z
      rw [← ha, map_neg, neg_mul, sub_neg_eq_add, ← Algebra.smul_def, algebraMap_smul]
      exact U.add_mem (hx _) (U.smul_mem _ (hx 0))
    obtain ⟨r, hr, y, hy, hi, hf⟩ := ih z hz (integral_after_projection x u hA hw)
      (fun r hr => hrel r (hr.trans (Nat.le_succ _)))
    exact ⟨r, hr.trans (Nat.le_succ _), y, hy, hi, hf⟩

omit [Nontrivial A] in
/-- The zero fiber of an integral linear normalization is nonempty and finite over
the coefficient field, even when the ambient algebra has nilpotents. -/
private theorem proper_finite_fiber_of_normalization {I : Type*} [Algebra.FiniteType k A]
    (y : I → A) (hi : AlgebraicIndependent k y) (hint : Algebra.IsIntegral (adjoin k (range y)) A) :
    let J := Ideal.span (range y)
    J ≠ ⊤ ∧ Module.Finite k (A ⧸ J) := by
  let S := adjoin k (range y)
  let ψ := (aeval (R := k) (0 : I → k)).comp hi.repr
  let J := Ideal.span (range y)
  let B := A ⧸ J
  let π := Ideal.Quotient.mkₐ k J
  have hJ (i : I) : π (y i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self i))
  have hcomp : (algebraMap k B).comp ψ.toRingHom = π.toRingHom.comp (algebraMap S A) := by
    ext a
    change algebraMap k B (eval 0 (hi.repr a)) = π (a : A)
    rw [← hi.aeval_repr a, comp_aeval_apply]
    have he : (fun i => π (y i)) = (fun _ => (0 : B)) := funext hJ
    rw [he]
    change (Algebra.ofId k B) ((aeval (0 : I → k)) (hi.repr a)) = _
    simpa only [Pi.zero_apply, map_zero] using
      comp_aeval_apply (0 : I → k) (Algebra.ofId k B) (hi.repr a)
  have hI : Algebra.IsIntegral k B := by
    constructor
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J b
    exact (hint.isIntegral a).map_of_comp_eq ψ.toRingHom π.toRingHom hcomp
  have hp : (RingHom.ker ψ.toRingHom).map (algebraMap S A) ≠ ⊤ := by
    have hf := (algebraMap_isIntegral_iff.mpr hint)
    apply mt (Ideal.map_eq_top_iff _ Subtype.val_injective hf).mp
    exact RingHom.ker_ne_top _
  refine ⟨fun he => hp (top_unique (he ▸ ?_)), Algebra.IsIntegral.finite⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let a := hi.aevalEquiv (X i)
  have ha : a ∈ RingHom.ker ψ.toRingHom := by
    change aeval (0 : I → k) (hi.aevalEquiv.symm (hi.aevalEquiv (X i))) = 0
    simp
  have hb := Ideal.mem_map_of_mem (algebraMap S A) ha
  have he : algebraMap S A a = y i := (hi.algebraMap_aevalEquiv _).trans (aeval_X y i)
  exact he ▸ hb

/-- At most one linear form per coordinate cuts out a nonempty finite subscheme.
All coefficients are taken in the chosen subsemiring. -/
theorem exists_subsemiring_linear_slice {h : ℕ} (x : Fin h → A)
    (hgen : adjoin k (range x) = ⊤)
    (hrel : ∀ r ≤ h, ∀ y : Fin r → A, (∀ j, y j ∈ Submodule.span E (range x)) →
      ¬AlgebraicIndependent k y → ∃ (P : MvPolynomial (Fin r) k) (G : Finset E),
        P ≠ 0 ∧ aeval y P = 0 ∧ P.totalDegree < G.card) :
    ∃ r ≤ h, ∃ w : Fin r → Fin h → E,
      let J := Ideal.span (range fun i => ∑ j, w i j • x j)
      J ≠ ⊤ ∧ Module.Finite k (A ⧸ J) := by
  have : Algebra.FiniteType k A := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range x, hgen⟩⟩
  have hint : Algebra.IsIntegral (adjoin k (range x)) A := by
    constructor
    intro a
    have ha : a ∈ adjoin k (range x) := hgen ▸ trivial
    exact isIntegral_algebraMap (x := (⟨a, ha⟩ : adjoin k (range x)))
  obtain ⟨r, hr, y, hy, hi, hf⟩ := exists_linear_normalization_of_grid
    (Submodule.span E (range x)) x (fun j => Submodule.subset_span ⟨j, rfl⟩) hint hrel
  choose w hw using fun i => (Submodule.mem_span_range_iff_exists_fun E).mp (hy i)
  exact ⟨r, hr, w, (funext hw).symm ▸ proper_finite_fiber_of_normalization y hi hf⟩

/-- An infinite coefficient subsemiring supplies a large enough grid for every step. -/
theorem exists_subsemiring_linear_slice_of_infinite [Infinite E]
    {h : ℕ} (x : Fin h → A) (hgen : adjoin k (range x) = ⊤) :
    ∃ r ≤ h, ∃ w : Fin r → Fin h → E,
      let J := Ideal.span (range fun i => ∑ j, w i j • x j)
      J ≠ ⊤ ∧ Module.Finite k (A ⧸ J) := by
  apply exists_subsemiring_linear_slice x hgen
  intro r _ y _ hdep
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨P, hv, hP⟩ := hdep
  obtain ⟨G, hG⟩ := Cardinal.exists_finset_le_card E (P.totalDegree + 1)
    (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk E))
  exact ⟨P, G, hP, hv, hG⟩

end Cslib.ForMathlib.MvPolynomial
