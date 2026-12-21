/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import CslibFrontier.Foundations.RingTheory.MvPolynomial.BoundedRationalRelations
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution

/-!
# Images of hypersurfaces and avoidance by constant displacements

A proper hypersurface in an affine domain of dimension at most `h` maps into a
hypersurface under `h` regular functions. For a family with one extra output, time,
the resulting equation allows simultaneous avoidance on all components dominating
the time line. A given relation also yields a displacement from any grid larger
than its degree, even in positive characteristic. These algebraic lemmas support
the proof of Proposition 17.2 in [OpenAI2026HamiltonianPermanent, Section 17.2].

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_displacement_avoiding_of_card` chooses a displacement from
  an indexed grid in an integral domain.
* `Cslib.ForMathlib.MvPolynomial.exists_displacement_avoiding` obtains the relation from a dimension
  bound and chooses a displacement over an infinite field.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17.2, proof of Proposition 17.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial _root_.Ideal

variable {R I : Type*} [CommRing R]

section Affine

variable {k : Type*} [Field k] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Fintype I]

variable (k) in
/-- A proper hypersurface maps into a hypersurface under as many regular functions
as the dimension of the ambient affine domain. The relation lies in the principal ideal. -/
private theorem exists_ne_zero_aeval_mem_span_singleton
    (hR : ringKrullDim R ≤ Fintype.card I) (f : I → R) {b : R} (hb : b ≠ 0) :
    ∃ q : MvPolynomial I k, q ≠ 0 ∧ aeval f q ∈ span {b} := by
  let y (i : Option I) := i.elim b f
  have hdep : ¬ AlgebraicIndependent k y := by
    intro hy
    obtain ⟨m, _⟩ := Ideal.exists_maximal R
    obtain ⟨s, he, hs, _⟩ := Cslib.ForMathlib.Ideal.exists_trdeg_eq_height k m
    rw [hs] at hR
    have hle : s ≤ Fintype.card I := by exact_mod_cast hR
    have hlt : Fintype.card I + 1 ≤ s := by
      simpa [he, Cardinal.mk_fintype] using hy.lift_cardinalMk_le_trdeg
    omega
  obtain ⟨q, r, hqr, hne⟩ := Function.not_injective_iff.mp hdep
  obtain ⟨g, hg, _, hmem⟩ := exists_relation_mod_span_singleton_of_aeval_eq_zero
    f hb (q - r) (sub_ne_zero.mpr hne) (by change aeval y _ = _; rw [map_sub, hqr, sub_self])
  exact ⟨g, hg, hmem⟩

end Affine

section Grid

variable {k : Type*} [CommRing k] [IsDomain k] [Algebra k R]

/-- Treating time as a coefficient preserves nonvanishing and does not raise
the degree in the remaining variables. The grid consists of multiples of the
indeterminate, so scaling by time costs no extra point. -/
private theorem exists_aeval_time_mul_ne_zero_of_card [Finite I] {E : Type*}
    (φ : E ↪ k) {q : MvPolynomial (Option I) k} (hq : q ≠ 0)
    (hcard : q.totalDegree < Nat.card E) :
    ∃ v : I → E, aeval (fun i => i.elim (Polynomial.X : Polynomial k)
      (fun j => Polynomial.X * Polynomial.C (φ (v j)))) q ≠ 0 := by
  classical
  let g (i : Option I) := i.elim (C (Polynomial.X : Polynomial k)) (X (σ := I))
  have hd : (optionEquivRight k I q).totalDegree ≤ q.totalDegree := by
    have he : optionEquivRight k I q = aeval g (map Polynomial.C q) := by
      rw [optionEquivRight_apply, aeval_def, aeval_def, eval₂_map]
      rfl
    rw [he]
    refine (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (g := g) ?_ _).trans
      (totalDegree_map_le _ _)
    rintro (_ | i) <;> simp [g]
  have : Finite E := Nat.finite_of_card_ne_zero (ne_zero_of_lt hcard)
  let := Fintype.ofFinite E
  let F (e : E) := Polynomial.X * Polynomial.C (φ e)
  have hi : Function.Injective F := fun _ _ h =>
    φ.injective (Polynomial.C_injective (mul_left_cancel₀ Polynomial.X_ne_zero h))
  have hs : (Finset.univ.image F).card = Nat.card E := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Nat.card_eq_fintype_card]
  obtain ⟨z, hz, hx⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card
    ((map_ne_zero_iff _ (optionEquivRight k I).injective).mpr hq)
    (S := Finset.univ.image F) (hs.symm ▸ hd.trans_lt hcard)
  choose v _ hv using fun i => Finset.mem_image.mp (hz i)
  refine ⟨v, ?_⟩
  have he : ((aeval z).restrictScalars k).comp (optionEquivRight k I).toAlgHom =
      aeval (R := k) (fun i : Option I => i.elim Polynomial.X (F ∘ v)) := by
    apply algHom_ext
    rintro (_ | i) <;> simp [hv]
  change aeval (R := k) (fun i : Option I => i.elim Polynomial.X (F ∘ v)) q ≠ 0
  rw [← he]
  exact hx

omit [IsDomain k] in
/-- A displacement avoiding the relation of a hypersurface also avoids that
hypersurface on any shifted prime component where time is transcendental. -/
private theorem not_mem_of_displacement_relation (t : R) (f : I → R) {b : R}
    (q : MvPolynomial (Option I) k)
    (hrel : aeval (fun i => i.elim t f) q ∈ (span {b}).radical) (v : I → k)
    (hv : aeval (fun i => i.elim (Polynomial.X : Polynomial k)
      (fun j => Polynomial.X * Polynomial.C (v j))) q ≠ 0)
    (p : Ideal R) (hp : p.IsPrime) (ht : Transcendental k (Ideal.Quotient.mk p t))
    (hf : ∀ i, f i - t * algebraMap k R (v i) ∈ p) : b ∉ p := by
  intro hb'
  have hzero : Ideal.Quotient.mk p (aeval (fun i : Option I => i.elim t f) q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr <|
      (hp.radical_le_iff.mpr ((p.span_singleton_le_iff_mem).mpr hb')) hrel
  have he : (Ideal.Quotient.mkₐ k p).comp (aeval (fun i : Option I => i.elim t f)) =
      (Polynomial.aeval (Ideal.Quotient.mk p t)).comp
        (aeval (fun i : Option I => i.elim (Polynomial.X : Polynomial k)
          (fun j => Polynomial.X * Polynomial.C (v j)))) := by
    apply algHom_ext
    rintro (_ | i)
    · simp
    · have hf' := Ideal.Quotient.eq_zero_iff_mem.mpr (hf i)
      have hval : Ideal.Quotient.mk p (f i) =
          Ideal.Quotient.mk p t * algebraMap k (R ⧸ p) (v i) := by
        simpa only [map_sub, map_mul, Ideal.Quotient.mk_algebraMap, sub_eq_zero] using hf'
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C]
      exact hval
  apply ht
  refine ⟨_, hv, ?_⟩
  rw [← AlgHom.comp_apply, ← he]
  exact hzero

/-- A grid larger than the degree of the relation supplies one displacement
avoiding the hypersurface on every time-dominant prime. -/
theorem exists_displacement_avoiding_of_card [Finite I] {E : Type*}
    (φ : E ↪ k) (t : R) (f : I → R) {b : R} (q : MvPolynomial (Option I) k) (hq : q ≠ 0)
    (hcard : q.totalDegree < Nat.card E)
    (hrel : aeval (fun i => i.elim t f) q ∈ (span {b}).radical) :
    ∃ v : I → E, ∀ p : Ideal R, p.IsPrime →
      Transcendental k (Ideal.Quotient.mk p t) →
      (∀ i, f i - t * algebraMap k R (φ (v i)) ∈ p) → b ∉ p := by
  obtain ⟨v, hv⟩ := exists_aeval_time_mul_ne_zero_of_card φ hq hcard
  exact ⟨v, not_mem_of_displacement_relation t f q hrel (φ ∘ v) hv⟩

end Grid

variable (k : Type*) [Field k] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] [Fintype I]

/-- If time and the unshifted deformed functions are regular on an affine domain,
one choice of constant displacement avoids the prescribed hypersurface on every
prime component of the shifted equations where time is transcendental. -/
theorem exists_displacement_avoiding [Infinite k]
    (hR : ringKrullDim R ≤ Fintype.card (Option I)) (t : R) (f : I → R)
    {b : R} (hb : b ≠ 0) :
    ∃ v : I → k, ∀ p : Ideal R, p.IsPrime →
      Transcendental k (Ideal.Quotient.mk p t) →
      (∀ i, f i - t * algebraMap k R (v i) ∈ p) → b ∉ p := by
  obtain ⟨q, hq, hrel⟩ := exists_ne_zero_aeval_mem_span_singleton
    k hR (fun i : Option I => i.elim t f) hb
  let φ := (Fin.valEmbedding (n := q.totalDegree + 1)).trans (Infinite.natEmbedding k)
  obtain ⟨v, hv⟩ := exists_displacement_avoiding_of_card φ t f q hq (by simp) (le_radical hrel)
  exact ⟨φ ∘ v, hv⟩

end Cslib.ForMathlib.MvPolynomial
