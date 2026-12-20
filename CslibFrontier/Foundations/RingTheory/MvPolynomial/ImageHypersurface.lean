/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Ideal.UFD

/-!
# Degree of a parametrized hypersurface

Let `Y` be `h + 1` polynomials of total degree at most `d` in `h` variables over a field `K`. If a
nonzero polynomial `F` divides every algebraic relation of `Y`, then `F` has total degree at most
`d ^ h` (`Cslib.ForMathlib.MvPolynomial.totalDegree_le_pow_of_dvd_relations`). The proof compares
dimensions: substitution maps the polynomials of degree at most `N + deg F` in `h + 1` variables
into those of degree at most `(N + deg F) * d` in `h` variables, and its kernel lies in `F` times
the polynomials of degree at most `N`. Letting `N` grow bounds the ratio of the two leading
coefficients.

Over an infinite field, a height-one relation ideal is principal, so the Zariski closure of the
image of `Y` is the zero set of one equation of degree at most `d ^ h`
(`Cslib.ForMathlib.MvPolynomial.exists_image_hypersurface_of_height_one`). Composing with an affine
projection gives an equation of no greater degree that vanishes on the image and separates the given
point (`Cslib.ForMathlib.MvPolynomial.exists_separator_of_hypersurface_projection`).

## Main results

* `Cslib.ForMathlib.MvPolynomial.degree_mul_choose_le_finrank_of_dvd_ker`: if `F` divides every
  kernel element then the target has dimension at least `deg F * (N + h).choose h`.
* `Cslib.ForMathlib.MvPolynomial.le_pow_of_shifted_choose_bound`: comparison of leading coefficients
  of the two degree filtrations.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_le_pow_of_dvd_relations`: a common divisor of the
  relations has degree at most `d ^ h`.
* `Cslib.ForMathlib.MvPolynomial.ker_aeval_eq_vanishingIdeal_range`: over an infinite field the
  relations are the vanishing ideal of the image.
* `Cslib.ForMathlib.MvPolynomial.exists_image_hypersurface_of_height_one`: the image closure is a
  hypersurface of degree at most `d ^ h`.
* `Cslib.ForMathlib.MvPolynomial.exists_separator_of_hypersurface_projection`: a separating equation
  of degree at most `d ^ h` from a hypersurface projection.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17.1, p. 68][OpenAI2026HamiltonianPermanent]: the degree estimates before the proof of
  Lemma 17.1 (the image closure of a degree-`e` map on `A^h` has degree at most `e ^ h`, and a
  point outside a set of degree `D` is separated by an equation of degree at most `D` through a
  hypersurface projection), used in that proof with `D = d ^ h`. The source argues by Bézout's
  theorem and Heintz's degree inequalities; the dimension count here is this library's own and
  covers the hypersurface (height-one) case.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Module

variable {K : Type*} [Field K]

/-- A common divisor of the kernel bounds how many independent equations a linear map
on truncated polynomials can impose. -/
private theorem choose_le_finrank_add_of_dvd_ker {h N : ℕ} {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] (F : MvPolynomial (Fin (h + 1)) K)
    (φ : restrictTotalDegree (Fin (h + 1)) K (N + F.totalDegree) →ₗ[K] V)
    (hrel : ∀ P, φ P = 0 → F ∣ P.val) :
    (N + F.totalDegree + (h + 1)).choose (h + 1) ≤
      finrank K V + (N + (h + 1)).choose (h + 1) := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  let T := N + F.totalDegree
  let μ : restrictTotalDegree (Fin (h + 1)) K N →ₗ[K] restrictTotalDegree (Fin (h + 1)) K T :=
    (LinearMap.mulLeft K F).restrict fun P hP => (mem_restrictTotalDegree _ _ _).2
      ((totalDegree_mul F P).trans (by
        have := (mem_restrictTotalDegree _ _ _).1 hP
        dsimp [T]
        omega))
  have hker : LinearMap.ker φ ≤ LinearMap.range μ := by
    intro P hP
    obtain ⟨Q, hQ⟩ := hrel P (LinearMap.mem_ker.mp hP)
    have hdeg : Q.totalDegree ≤ N := by
      by_cases h0 : Q = 0
      · simp [h0]
      · have hp := (mem_restrictTotalDegree _ _ _).1 P.property
        rw [hQ, totalDegree_mul_of_isDomain hF h0] at hp
        omega
    exact ⟨⟨Q, (mem_restrictTotalDegree _ _ _).2 hdeg⟩, Subtype.ext hQ.symm⟩
  have h := φ.finrank_range_add_finrank_ker
  have h₁ := (LinearMap.range φ).finrank_le
  have h₂ := (Submodule.finrank_mono hker).trans μ.finrank_range_le
  simpa only [finrank_restrictTotalDegree, Fintype.card_fin] using
    h.symm.le.trans (Nat.add_le_add h₁ h₂)

private theorem choose_shift_lower (h N q : ℕ) :
    q * (N + h).choose h + (N + (h + 1)).choose (h + 1) ≤
      (N + q + (h + 1)).choose (h + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, show N + (q + 1) + (h + 1) = (N + q + (h + 1)) + 1 by omega,
      Nat.choose_succ_succ']
    have := Nat.choose_le_choose h (show N + h ≤ N + q + (h + 1) by omega)
    omega

/-- If `F` divides every element of the kernel of a linear map on the polynomials in `h + 1`
variables of total degree at most `N + deg F`, then the target has dimension at least
`deg F * (N + h).choose h`. -/
theorem degree_mul_choose_le_finrank_of_dvd_ker {h N : ℕ} {V : Type*} [AddCommGroup V]
    [Module K V] [Module.Finite K V] (F : MvPolynomial (Fin (h + 1)) K)
    (φ : restrictTotalDegree (Fin (h + 1)) K (N + F.totalDegree) →ₗ[K] V)
    (hrel : ∀ P, φ P = 0 → F ∣ P.val) : F.totalDegree * (N + h).choose h ≤ finrank K V :=
  Nat.le_of_add_le_add_right ((choose_shift_lower h N F.totalDegree).trans
    (choose_le_finrank_add_of_dvd_ker F φ hrel))

/-- Comparing two degree filtrations at arbitrarily large cutoffs bounds the ratio of
their leading coefficients independently of the constant shift. -/
theorem le_pow_of_shifted_choose_bound (h d q b : ℕ) (H : ∀ N,
    q * (N + h).choose h ≤ (N * d + b + h).choose h) : q ≤ d ^ h := by
  have hp (N : ℕ) : q * N ^ h ≤ (N * d + b + h) ^ h := by
    calc
      q * N ^ h ≤ q * (N + 1).ascFactorial h := Nat.mul_le_mul_left _ <|
        (Nat.pow_le_pow_left (Nat.le_succ N) h).trans (Nat.pow_succ_le_ascFactorial _ _)
      _ = h.factorial * (q * (N + h).choose h) := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose]
        ring
      _ ≤ h.factorial * (N * d + b + h).choose h := Nat.mul_le_mul_left _ (H N)
      _ ≤ (N * d + b + h) ^ h := by
        rw [← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.ascFactorial_le_pow_add _ _
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat ((b : ℝ) + h)).const_add (d : ℝ)).pow h
  have bound : (q : ℝ) ≤ (d : ℝ) ^ h := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hlim)
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hp' : (q : ℝ) * N ^ h ≤ ((N : ℝ) * d + b + h) ^ h := by exact_mod_cast hp N
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    rw [← le_div_iff₀ (pow_pos hn h), ← div_pow] at hp'
    convert hp' using 2
    field_simp
    ring
  exact_mod_cast bound

/-- A common divisor of the relations of `h + 1` polynomial functions in `h`
parameters of degrees at most `d` has degree at most `d ^ h`. In particular,
this bounds the equation when the relation ideal is principal. -/
theorem totalDegree_le_pow_of_dvd_relations {h d : ℕ}
    (Y : Fin (h + 1) → MvPolynomial (Fin h) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (F : MvPolynomial (Fin (h + 1)) K) (hrel : ∀ P, aeval Y P = 0 → F ∣ P) :
    F.totalDegree ≤ d ^ h := by
  refine le_pow_of_shifted_choose_bound h d _ (F.totalDegree * d) fun N => ?_
  let φ : restrictTotalDegree (Fin (h + 1)) K (N + F.totalDegree) →ₗ[K]
      restrictTotalDegree (Fin h) K ((N + F.totalDegree) * d) :=
    (aeval Y).toLinearMap.restrict fun P hP => (mem_restrictTotalDegree _ _ _).2
      ((totalDegree_aeval_le_mul hY P).trans (Nat.mul_le_mul_right d
        ((mem_restrictTotalDegree _ _ _).1 hP)))
  have hq := degree_mul_choose_le_finrank_of_dvd_ker F φ
    (fun P hP => hrel P.val (congrArg Subtype.val hP))
  rwa [finrank_restrictTotalDegree, Fintype.card_fin, Nat.add_mul] at hq

/-- Over an infinite field the algebraic relations of the coordinate polynomials
are precisely the vanishing ideal of the pointwise polynomial image. -/
theorem ker_aeval_eq_vanishingIdeal_range {ι σ : Type*} [Infinite K]
    (Y : ι → MvPolynomial σ K) : RingHom.ker (aeval Y).toRingHom =
      vanishingIdeal K (Set.range fun x : σ → K => fun i => eval x (Y i)) := by
  have he (P : MvPolynomial ι K) (x : σ → K) :
      eval x (aeval Y P) = eval (fun i => eval x (Y i)) P :=
    comp_aeval_apply Y (aeval x) P
  ext P
  constructor
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    change aeval Y P = 0 at hp
    change eval (fun i => eval x (Y i)) P = 0
    rw [← he, hp, map_zero]
  · intro hp
    apply MvPolynomial.funext
    intro x
    change eval x (aeval Y P) = eval x 0
    rw [map_zero, he]
    exact hp _ ⟨x, rfl⟩

/-- The closure of a polynomial image with a height-one relation ideal in
`h + 1` coordinates has a single defining equation of degree at most `d ^ h`. -/
theorem exists_image_hypersurface_of_height_one [Infinite K] {h d : ℕ}
    (Y : Fin (h + 1) → MvPolynomial (Fin h) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hcodim : (RingHom.ker (aeval (R := K) Y).toRingHom).height = 1) :
    ∃ F : MvPolynomial (Fin (h + 1)) K, F ≠ 0 ∧ F.totalDegree ≤ d ^ h ∧ aeval Y F = 0 ∧
      ∀ c, c ∈ zeroLocus K (vanishingIdeal K (Set.range
        fun x : Fin h → K => fun i => eval x (Y i))) ↔ eval c F = 0 := by
  let I : Ideal (MvPolynomial (Fin (h + 1)) K) := RingHom.ker (aeval Y).toRingHom
  have : I.IsPrime := RingHom.ker_isPrime (aeval (R := K) Y).toRingHom
  have : I.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hcodim
  let F := Submodule.IsPrincipal.generator I
  have hF : F ≠ 0 := fun hz => I.ne_bot_of_height_eq_one hcodim
    ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).2 hz)
  have hdiv {P : MvPolynomial (Fin (h + 1)) K} (hP : P ∈ I) : F ∣ P := by
    rw [← I.span_singleton_generator, Ideal.mem_span_singleton] at hP
    exact hP
  have hmem : F ∈ I := Submodule.IsPrincipal.generator_mem I
  refine ⟨F, hF, totalDegree_le_pow_of_dvd_relations Y hY F (fun _ hp => hdiv hp),
    hmem, fun c => ?_⟩
  rw [← ker_aeval_eq_vanishingIdeal_range]
  constructor
  · exact fun hc => hc F hmem
  · intro hc P hP
    obtain ⟨Q, rfl⟩ := hdiv hP
    simp [hc]

/-- An affine projection to a hypersurface that misses the projected test point
gives an equation of degree at most `d ^ h` that vanishes on the image and not at the
original point. -/
theorem exists_separator_of_hypersurface_projection [Infinite K] {ι : Type*} {h d : ℕ}
    (Y : ι → MvPolynomial (Fin h) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (L : Fin (h + 1) → MvPolynomial ι K) (hL : ∀ i, (L i).totalDegree ≤ 1) (c : ι → K)
    (hcodim : (RingHom.ker (aeval (R := K) fun i => aeval Y (L i)).toRingHom).height = 1)
    (hc : (fun i => eval c (L i)) ∉ zeroLocus K (vanishingIdeal K (Set.range
      fun x : Fin h → K => fun i => eval x (aeval Y (L i))))) :
    ∃ P : MvPolynomial ι K, P.totalDegree ≤ d ^ h ∧ aeval Y P = 0 ∧ eval c P ≠ 0 := by
  have hdeg (i) : (aeval Y (L i)).totalDegree ≤ d := (totalDegree_aeval_le_mul hY _).trans
    (by simpa using Nat.mul_le_mul_right d (hL i))
  obtain ⟨F, _, hF, hrel, hzero⟩ := exists_image_hypersurface_of_height_one _ hdeg hcodim
  refine ⟨aeval L F, (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hL F).trans hF, ?_, ?_⟩
  · exact (comp_aeval_apply L (aeval Y) F).trans hrel
  · change aeval c (aeval L F) ≠ 0
    rw [comp_aeval_apply]
    exact fun he => hc ((hzero _).2 he)

end Cslib.ForMathlib.MvPolynomial
