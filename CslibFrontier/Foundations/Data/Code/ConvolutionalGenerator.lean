/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Non-catastrophic polynomial convolutional encoders

A matrix of formal power series encodes a row vector by right multiplication. For finite
input and output index sets, a vector has finite Hamming weight precisely when every
coordinate is a polynomial. Thus delays preserve non-catastrophicity even when they cause
rank loss at zero.

## Main definitions

* `Cslib.Code.NonCatastrophic` requires every input with polynomial output to be polynomial.

## Main results

* `Cslib.Code.nonCatastrophic_iff_gcd_eq_X_pow` characterizes non-catastrophic polynomial
  matrices by the monic gcd of their full-size minors.
* `Cslib.Code.nonCatastrophic_iff_fullRank_eval` tests the same property by evaluating at
  nonzero elements of finite extension fields.

## Proof

For a common irreducible factor other than an associate of `X`, reduce the matrix modulo
this factor. Lift a nonzero left null vector and divide by the factor in the power series
ring to obtain an infinite-weight input with polynomial output. Conversely, if the output
is polynomial, multiplying its restriction to a square minor by the adjugate shows that
the minor's determinant clears every input coordinate. These clearing polynomials form
an ideal, so the gcd clears the input as well. A power of `X` only shifts coefficients.

[Roth2006], p. 520, credits the maximal-minor criterion to Massey and Sain.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §14.8, pp. 497–500 and
  Problem 14.34, p. 518][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial Matrix

universe u

variable {F : Type u} {κ ι : Type*} [Fintype κ]

/-- A polynomial output sequence must have arisen from a polynomial input sequence.
For finite input and output index sets, finite Hamming weight is equivalent
to having a polynomial in each coordinate. This is the negation of (14.44)
in [Roth2006, §14.8, p. 497]. -/
@[expose] def NonCatastrophic [Semiring F] (G : Matrix κ ι (PowerSeries F)) : Prop :=
  ∀ u : κ → PowerSeries F, (∀ j, ∃ p : F[X], (p : PowerSeries F) = (u ᵥ* G) j) →
    ∀ i, ∃ p : F[X], (p : PowerSeries F) = u i

variable [Field F]

private theorem polynomial_of_X_pow_mul (u : PowerSeries F) (n : ℕ) (p : F[X])
    (hp : (p : PowerSeries F) = PowerSeries.X ^ n * u) :
    ∃ q : F[X], (q : PowerSeries F) = u := by
  have hd : (X : F[X]) ^ n ∣ p := by
    rw [X_pow_dvd_iff]
    simpa only [coeff_coe] using PowerSeries.X_pow_dvd_iff.mp
      (show PowerSeries.X ^ n ∣ (p : PowerSeries F) from ⟨u, hp⟩)
  obtain ⟨q, rfl⟩ := hd
  rw [coe_mul, coe_pow, coe_X] at hp
  exact ⟨q, mul_left_cancel₀ (pow_ne_zero n PowerSeries.X_ne_zero) hp⟩

private def polynomialMultipliers (u : PowerSeries F) : Ideal F[X] where
  carrier := {p | ∃ q : F[X], (q : PowerSeries F) = (p : PowerSeries F) * u}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, by rw [coe_add, hp, hq, coe_add, add_mul]⟩
  smul_mem' := by
    rintro c x ⟨p, hp⟩
    exact ⟨c * p, by rw [smul_eq_mul, coe_mul, hp, coe_mul, mul_assoc]⟩

variable [DecidableEq κ]

private theorem minor_mem_polynomialMultipliers (G : Matrix κ ι F[X]) (u : κ → PowerSeries F)
    (hu : ∀ j, ∃ p : F[X], (p : PowerSeries F) =
      (u ᵥ* G.map (coeToPowerSeries.ringHom : F[X] →+* PowerSeries F)) j)
    (i : κ) (f : κ → ι) :
    (G.submatrix id f).det ∈ polynomialMultipliers (u i) := by
  choose v hv using hu
  let φ : F[X] →+* PowerSeries F := coeToPowerSeries.ringHom
  let A := G.submatrix id f
  have he : φ ∘ (v ∘ f) = u ᵥ* A.map φ := funext fun j => hv (f j)
  refine ⟨((v ∘ f) ᵥ* A.adjugate) i, ?_⟩
  change φ _ = φ A.det * u i
  rw [RingHom.map_vecMul, he, vecMul_vecMul, ← Matrix.map_mul, mul_adjugate,
    Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ φ.map_zero φ.map_one,
    vecMul_smul, vecMul_one]
  rfl

private theorem nonCatastrophic_of_minors (G : Matrix κ ι F[X])
    (h : ∃ t : ℕ, ∀ p : F[X], (∀ f : κ → ι, p ∣ (G.submatrix id f).det) → p ∣ X ^ t) :
    NonCatastrophic (G.map coeToPowerSeries.ringHom) := by
  intro u hu i
  obtain ⟨t, ht⟩ := h
  have hmem : (X : F[X]) ^ t ∈ polynomialMultipliers (u i) := by
    rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
    exact ht _ fun f => (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp
      (minor_mem_polynomialMultipliers G u hu i f)
  obtain ⟨p, hp⟩ := hmem
  rw [coe_pow, coe_X] at hp
  exact polynomial_of_X_pow_mul (u i) t p hp

section

variable [Finite ι]

private theorem fullRank_iff_exists_minor (G : Matrix κ ι F) :
    G.rank = Fintype.card κ ↔ ∃ f : κ → ι, (G.submatrix id f).det ≠ 0 := by
  let := Fintype.ofFinite ι
  constructor
  · intro hG
    obtain ⟨r, c, hr, _, hdet⟩ := G.exists_submatrix_det_ne_zero
    let e := Equiv.ofBijective r ⟨hr, hr.surjective_of_finite
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hG]))⟩
    refine ⟨c ∘ e.symm, ?_⟩
    rw [← det_submatrix_equiv_self e.symm, submatrix_submatrix] at hdet
    rwa [show r ∘ e.symm = id from e.self_comp_symm] at hdet
  · rintro ⟨f, hf⟩
    exact le_antisymm G.rank_le_card_height
      ((rank_of_det_ne_zero hf).symm.trans_le (G.rank_submatrix_le_of_finite_width id f))

/-- If every square minor using all the rows is singular, there is a nontrivial linear
relation among the rows. -/
private theorem exists_vecMul_eq_zero_of_minors (G : Matrix κ ι F)
    (h : ∀ f : κ → ι, (G.submatrix id f).det = 0) :
    ∃ u : κ → F, u ≠ 0 ∧ u ᵥ* G = 0 := by
  apply G.exists_vecMul_eq_zero_of_rank_lt
  refine lt_of_le_of_ne G.rank_le_card_height fun he => ?_
  obtain ⟨f, hf⟩ := (fullRank_iff_exists_minor G).mp he
  exact hf (h f)

open UniqueFactorizationMonoid in
/-- If every common irreducible factor divides `X`, all common divisors divide a single
power of `X`. This expresses the gcd condition independently of normalization. -/
private theorem exists_pow_of_dvd_minors (G : Matrix κ ι F[X])
    (h : ∀ a : F[X], Irreducible a → ¬ a ∣ X → ¬ ∀ f : κ → ι, a ∣ (G.submatrix id f).det) :
    ∃ t : ℕ, ∀ p : F[X], (∀ f : κ → ι, p ∣ (G.submatrix id f).det) → p ∣ X ^ t := by
  let := Fintype.ofFinite ι
  let := Classical.arbitrary (NormalizedGCDMonoid F[X])
  let minor := fun f : κ → ι => (G.submatrix id f).det
  let d := Finset.univ.gcd minor
  have hd (f : κ → ι) : d ∣ minor f := Finset.gcd_dvd (f := minor) (Finset.mem_univ f)
  have hd0 : d ≠ 0 := by
    intro hz
    apply h _ (irreducible_X_sub_C 1) (by rw [dvd_iff_isRoot]; simp [IsRoot])
    intro f
    exact (show X - C (1 : F) ∣ d by simp [hz]).trans (hd f)
  have pow : ∃ t : ℕ, d ∣ X ^ t := by
    rw [exists_dvd_pow_iff_radical_dvd hd0, radical_dvd_iff_primeFactors_subset X_ne_zero]
    intro a ha
    obtain ⟨hi, hn, had⟩ := (mem_normalizedFactors_iff' hd0).mp (mem_primeFactors.mp ha)
    rw [mem_primeFactors, mem_normalizedFactors_iff' X_ne_zero]
    exact ⟨hi, hn, by_contra fun hax => h a hi hax fun f => had.trans (hd f)⟩
  obtain ⟨t, ht⟩ := pow
  exact ⟨t, fun _ hp => (Finset.dvd_gcd fun f _ => hp f).trans ht⟩

private theorem no_common_irreducible (G : Matrix κ ι F[X])
    (hG : NonCatastrophic (G.map coeToPowerSeries.ringHom))
    (a : F[X]) (ha : Irreducible a) (haX : ¬a ∣ X) :
    ¬ ∀ f : κ → ι, a ∣ (G.submatrix id f).det := by
  intro h
  let : Fact (Irreducible a) := ⟨ha⟩
  let ρ := AdjoinRoot.mk a
  have hzero : ∀ f : κ → ι, ((G.map ρ).submatrix id f).det = 0 := by
    intro f
    change (ρ.mapMatrix (G.submatrix id f)).det = 0
    rw [← RingHom.map_det]
    exact AdjoinRoot.mk_eq_zero.mpr (h f)
  obtain ⟨v, hv, hvg⟩ := exists_vecMul_eq_zero_of_minors (G.map ρ) hzero
  choose w hw using fun i => AdjoinRoot.mk_surjective (v i)
  have hdiv (j : ι) : a ∣ (w ᵥ* G) j := by
    rw [← AdjoinRoot.mk_eq_zero, RingHom.map_vecMul, show ρ ∘ w = v from funext hw, hvg]
    rfl
  have ha0 : IsUnit (a : PowerSeries F) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe, isUnit_iff_ne_zero,
      ne_eq, ← Polynomial.X_dvd_iff]
    exact fun hx => haX ((irreducible_X.dvd_irreducible_iff_associated ha).mp hx).symm.dvd
  obtain ⟨b, hb⟩ := ha0.exists_left_inv
  let φ : F[X] →+* PowerSeries F := coeToPowerSeries.ringHom
  have hpol (j : ι) : ∃ p : F[X], (p : PowerSeries F) =
      ((b • (φ ∘ w)) ᵥ* G.map φ) j := by
    obtain ⟨p, hp⟩ := hdiv j
    refine ⟨p, ?_⟩
    rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, ← RingHom.map_vecMul, hp,
      map_mul, ← mul_assoc, show b * φ a = 1 from hb, one_mul]
    rfl
  apply hv
  funext i
  obtain ⟨p, hp⟩ := hG _ hpol i
  have he : a * p = w i := by
    apply Polynomial.coe_injective F
    rw [coe_mul, hp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ b, hb, one_mul]
    rfl
  exact (hw i).symm.trans (AdjoinRoot.mk_eq_zero.mpr ⟨p, he.symm⟩)

/-- The finite-output criterion holds exactly when all common divisors of the full-size
minors divide a single power of `X`. This form avoids computing the gcd. -/
private theorem nonCatastrophic_iff_minors (G : Matrix κ ι F[X]) :
    NonCatastrophic (G.map coeToPowerSeries.ringHom) ↔
      ∃ t : ℕ, ∀ p : F[X], (∀ f : κ → ι, p ∣ (G.submatrix id f).det) → p ∣ X ^ t :=
  ⟨fun h => exists_pow_of_dvd_minors G (no_common_irreducible G h),
    nonCatastrophic_of_minors G⟩

omit [DecidableEq κ] in
/-- The polynomial-matrix step of [Roth2006], Theorem 14.7(iii), p. 500, following the hint
to Problem 14.34. For a polynomial generator of finite width,
non-catastrophicity is equivalent to full row rank away from zero.
This does not by itself assert any property of a machine.
The extension has finite degree over `F` and can be represented in the universe of `F`. -/
theorem nonCatastrophic_iff_fullRank_eval (G : Matrix κ ι F[X]) :
    NonCatastrophic (G.map coeToPowerSeries.ringHom) ↔
      ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] (x : K), x ≠ 0 →
        (G.map (aeval x)).rank = Fintype.card κ := by
  classical
  rw [nonCatastrophic_iff_minors, iff_comm]
  constructor
  · intro h
    apply exists_pow_of_dvd_minors G
    intro a ha hax hd
    let : Fact (Irreducible a) := ⟨ha⟩
    let : FiniteDimensional F (AdjoinRoot a) := (AdjoinRoot.powerBasis ha.ne_zero).finite
    have hx : AdjoinRoot.root a ≠ 0 := by
      rwa [← AdjoinRoot.mk_X, Ne, AdjoinRoot.mk_eq_zero]
    obtain ⟨f, hf⟩ := (fullRank_iff_exists_minor _).mp (h _ _ hx)
    apply hf
    change ((aeval (AdjoinRoot.root a)).mapMatrix (G.submatrix id f)).det = 0
    rw [← AlgHom.map_det, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd f
  · rintro ⟨t, ht⟩ K _ _ _ x hx
    rw [fullRank_iff_exists_minor]
    by_contra! h
    have hd : minpoly F x ∣ X ^ t := by
      apply ht
      intro f
      apply minpoly.dvd
      rw [AlgHom.map_det]
      exact h f
    have he := map_dvd (aeval x) hd
    rw [minpoly.aeval, map_pow, aeval_X, zero_dvd_iff] at he
    exact pow_ne_zero t hx he

end

/-- Roth [Roth2006], Proposition 14.5, p. 498. The monic gcd of all full-size minors is a
power of `X` exactly when no infinite-weight input has polynomial output. Column embeddings
include every ordering of each choice of columns, changing the determinant only by a sign.
This holds over any field, without assuming full row rank. -/
theorem nonCatastrophic_iff_gcd_eq_X_pow [Fintype ι] [DecidableEq F] (G : Matrix κ ι F[X]) :
    NonCatastrophic (G.map coeToPowerSeries.ringHom) ↔
      ∃ t : ℕ, (Finset.univ.gcd fun f : κ ↪ ι => (G.submatrix id f).det) = X ^ t := by
  rw [nonCatastrophic_iff_minors]
  constructor
  · rintro ⟨t, ht⟩
    let d := Finset.univ.gcd fun f : κ ↪ ι => (G.submatrix id f).det
    have hd : d ∣ X ^ t := by
      apply ht
      intro f
      by_cases hf : Function.Injective f
      · exact Finset.gcd_dvd (Finset.mem_univ (⟨f, hf⟩ : κ ↪ ι))
      · obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hf
        rw [det_zero_of_column_eq hne (fun k => by simp [he])]
        exact dvd_zero _
    obtain ⟨i, _, hi⟩ := (dvd_prime_pow prime_X t).mp hd
    exact ⟨i, hi.eq_of_normalized Finset.normalize_gcd (monic_X_pow i).normalize_eq_self⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, fun p hp => ?_⟩
    rw [← ht]
    exact Finset.dvd_gcd fun f _ => hp f

-- A one-symbol delay is non-catastrophic even though its constant coefficient is zero.
private example :
    NonCatastrophic ((Matrix.of fun (_ _ : Fin 1) => (X : F[X])).map
      coeToPowerSeries.ringHom) := by
  rw [nonCatastrophic_iff_minors]
  exact ⟨1, fun _ hp => by simpa [Matrix.det_fin_one] using hp id⟩

-- Multiplication by X - 1 maps the infinite all-ones input to a constant.
private example :
    ¬ NonCatastrophic ((Matrix.of fun (_ _ : Fin 1) => (X - 1 : F[X])).map
      coeToPowerSeries.ringHom) := by
  rw [nonCatastrophic_iff_minors]
  rintro ⟨t, ht⟩
  have hd := ht (X - 1) (fun _ => by simp)
  have h := map_dvd (evalRingHom 1) hd
  simp at h

end Cslib.Code
