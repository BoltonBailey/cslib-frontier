/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean`)

public import CslibFrontier.Init
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Height
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import CslibFrontier.Foundations.RingTheory.CutIntersection
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# A component through a point with a finite special fiber is a dominant curve

Let `R` be a finitely generated `k`-algebra, `m` a prime ideal of `R` and `f₁, …, fᵣ, t ∈ m`
such that `R ⧸ (f₁, …, fᵣ, t)` has dimension zero (the special fiber `t = 0` of `V(f)` is finite)
and `r < ht m`. The finite fiber makes `m` maximal. Krull's height theorem gives a minimal prime
`p` of `(f₁, …, fᵣ)` strictly inside `m`. Since the special fiber is finite, `t ∉ p`, so `t` is
transcendental on `V(p)`, and Krull's principal ideal theorem on `V(p)` at `m` shows that `V(p)`
is a curve.

## Main definitions

* `Polynomial.HasDominantCurve`: some component of `V(f) ⊆ Spec R[X]` through the point `(m, 0)`
  is a curve on which `X` is transcendental.

## Main results

* `Ideal.exists_dominant_component`: some component of `V(f)` through `m` is a curve on which `t`
  is transcendental.
* `Polynomial.exists_dominant_component_of_finite_fiber`: the same for a family `f(x, t)` of
  polynomials over `R` in the parameter `t`, at the point `(m, 0)`, when there are at most `ht m`
  equations and the fiber `f(x, 0) = 0` is finite.

## References

In the paper below, the deformation `(17.1)` has local dimension at least one at `(P, 0)` by
Krull's theorem, and a positive-dimensional component through that point dominates the `t`-line
because the special fiber is finite; the paper then chooses one such component. This module
proves that step. The paper shows that the component is a curve through its generic fiber, using
an invertible Jacobian. Here that follows instead from the finite special fiber, by Krull's
principal ideal theorem.

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 17.2, proof of
  Proposition 17.2, p. 70][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Ideal

variable {k R ι : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

/-- A prime `p` below a maximal ideal `m` containing `t`, such that `t` is transcendental modulo
`p` and `R ⧸ (I + (t))` is zero-dimensional for some `I ≤ p`, has `trdeg k (R ⧸ p) = 1`. -/
private theorem trdeg_eq_one_of_krullDimLE_zero {I p m : Ideal R} {t : R} [p.IsPrime]
    [m.IsMaximal] (hIp : I ≤ p) (hpm : p ≤ m) (ht : t ∈ m)
    [Ring.KrullDimLE 0 (R ⧸ (I ⊔ span {t}))] (htr : Transcendental k (Quotient.mk p t)) :
    Algebra.trdeg k (R ⧸ p) = 1 := by
  let π := Quotient.mk p
  let M := m.map π
  have : M.IsMaximal := .map_of_surjective_of_ker_le Quotient.mk_surjective (by simpa [π])
  have hJ : I ⊔ span {t} ≤ (span {π t}).comap π := sup_le
    (fun a ha => by simp [π, Quotient.eq_zero_iff_mem.mpr (hIp ha)])
    (span_le.mpr (by simp [π]))
  have hdim := (ringKrullDim_le_of_surjective _ (quotientMap_surjective (H := hJ)
    Quotient.mk_surjective)).trans (Ring.krullDimLE_iff.mp ‹_›)
  have := Algebra.FiniteType.isNoetherianRing k (R ⧸ p)
  have hM := (height_le_ringKrullDim_quotient_add_one (mem_map_of_mem π ht)).trans
    (add_le_add_left hdim 1)
  obtain ⟨s, hs, -, hMs⟩ := Cslib.ForMathlib.Ideal.exists_trdeg_eq_height k M
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact htr ((trdeg_eq_zero_iff.mp (by exact_mod_cast hs)).isAlgebraic _)
  have hs1 : s ≤ 1 := by exact_mod_cast hMs ▸ hM
  rw [hs, show s = 1 by omega, Nat.cast_one]

variable (k) in
/-- Let `f i, t` lie in a prime ideal `m` of a finitely generated `k`-algebra, with fewer
`f i` than the height of `m` and `R ⧸ (f, t)` zero-dimensional, so that `m` is maximal. Then
some minimal prime `p` of `(f)` lies strictly below `m`, `t` is transcendental modulo `p`, and
`R ⧸ p` has transcendence degree one: a component of `V(f)` through `m` is a curve dominating
the `t`-line. -/
theorem exists_dominant_component (f : ι → R) (t : R) (m : Ideal R) [m.IsPrime]
    (hf : ∀ i, f i ∈ m) (ht : t ∈ m) (hdim : ENat.card ι < m.height)
    [Ring.KrullDimLE 0 (R ⧸ (span (Set.range f) ⊔ span {t}))] :
    ∃ p ∈ (span (Set.range f)).minimalPrimes, p < m ∧ Transcendental k (Quotient.mk p t) ∧
      Algebra.trdeg k (R ⧸ p) = 1 := by
  have := Algebra.FiniteType.isNoetherianRing k R
  have hfm := span_le.mpr (Set.range_subset_iff.mpr hf)
  have : m.IsMaximal := isMaximal_of_le_of_krullDimLE_zero
    (sup_le hfm ((span_singleton_le_iff_mem m).mpr ht))
  obtain ⟨p, hp, hpm⟩ := exists_minimalPrimes_le hfm
  have := hp.isPrime
  have hcard : (Set.range f).encard ≤ ENat.card ι := by simpa using Set.encard_image_le f .univ
  have hne : p ≠ m := fun he => ((height_le_encard_of_mem_minimalPrimes_span hp).trans
    hcard |>.trans_lt hdim).ne (congrArg height he)
  have hnon : t ∉ p := fun htp => hne <|
    (isMaximal_of_le_of_krullDimLE_zero (sup_le hp.le ((span_singleton_le_iff_mem p).mpr htp))
      ).eq_of_le IsPrime.ne_top' hpm
  have htr : Transcendental k (Quotient.mk p t) := .of_mem_ne_top (I := m.map (Quotient.mk p))
    (IsMaximal.map_of_surjective_of_ker_le Quotient.mk_surjective (by simpa)).ne_top
    (fun h => hnon (Quotient.eq_zero_iff_mem.mp h)) (mem_map_of_mem _ ht)
  exact ⟨p, hp, hpm.lt_of_ne hne, htr, trdeg_eq_one_of_krullDimLE_zero hp.le hpm ht htr⟩

end Ideal

namespace Polynomial

open Ideal

variable {k R ι : Type*} [Field k] [CommRing R] [Algebra k R]

variable (k) in
/-- Some minimal prime `p` of `(f)` lies strictly below the point `(m, X = 0)`, `X` is
transcendental modulo `p`, and `R[X] ⧸ p` has transcendence degree one over `k`: a component of
`V(f)` through that point is a curve dominating the `X`-line. -/
@[expose] def HasDominantCurve (f : ι → R[X]) (m : Ideal R) : Prop :=
  ∃ p ∈ (span (Set.range f)).minimalPrimes, p < m.comap constantCoeff ∧
    Transcendental k (Ideal.Quotient.mk p X) ∧ Algebra.trdeg k (R[X] ⧸ p) = 1

variable [Algebra.FiniteType k R]

variable (k) in
/-- Let `f i` be polynomials over a finitely generated `k`-algebra `R` in the parameter `t = X`,
at most as many as the height of a prime ideal `m`, whose constant coefficients lie in `m` and
cut out a finite fiber, so that `m` is maximal. Then some minimal prime `p` of `(f)` lies
strictly below the point `(m, t = 0)`, `X` is transcendental modulo `p`, and `R[X] ⧸ p` has
transcendence degree one. -/
theorem exists_dominant_component_of_finite_fiber (f : ι → R[X]) (m : Ideal R) [m.IsPrime]
    (hm : ∀ i, constantCoeff (f i) ∈ m) (hdim : ENat.card ι ≤ m.height)
    [Module.Finite k (R ⧸ span (Set.range fun i => constantCoeff (f i)))] :
    HasDominantCurve k f m := by
  let ev : R[X] →+* R := constantCoeff
  have hev : Function.Surjective ev := fun r => ⟨C r, by simp [ev]⟩
  let J := span (Set.range fun i => constantCoeff (f i))
  let φ := (Ideal.Quotient.mk J).comp ev
  have hker : RingHom.ker φ = span (Set.range f) ⊔ span {X} := by
    rw [← RingHom.comap_ker, mk_ker, show J = (span (Set.range f)).map ev by
      rw [map_span, ← Set.range_comp]; rfl, comap_map_of_surjective _ hev,
      ← RingHom.ker_eq_comap_bot, ker_constantCoeff]
  have := (Module.finite_iff_krullDimLE_zero k (R ⧸ J)).mp ‹_›
  have : Ring.KrullDimLE 0 (R[X] ⧸ (span (Set.range f) ⊔ span {X})) := by
    rw [← hker, Ring.krullDimLE_iff, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (Quotient.mk_surjective.comp hev))]
    exact Ring.krullDimLE_iff.mp ‹_›
  have := Algebra.FiniteType.isNoetherianRing k R
  have : m.IsMaximal := isMaximal_of_le_of_krullDimLE_zero (I := J)
    (span_le.mpr (Set.range_subset_iff.mpr hm))
  let M := m.comap ev
  have : M.IsMaximal := comap_isMaximal_of_surjective _ hev
  have : M.LiesOver m := ⟨by ext a; simp [M, ev]⟩
  have hh : ENat.card ι < M.height := by
    rw [height_eq_height_add_one m M]
    exact hdim.trans_lt (ENat.lt_add_one_iff (height_ne_top IsPrime.ne_top') |>.mpr le_rfl)
  exact exists_dominant_component k f X M hm (by simp [M, ev]) hh

end Polynomial
