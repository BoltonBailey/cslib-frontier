/-
Copyright (c) 2026 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent polynomials as Laurent series and base change

A Laurent polynomial in `T` is read as a Laurent series in `X` with the same coefficients over any
semiring (`Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial`), every Laurent series agrees with a
Laurent polynomial below any given power
(`Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt`), any ring homomorphism lifts
coefficientwise to formal Laurent series while preserving injectivity
(`Cslib.RingTheory.LaurentSeries.mapHom`, `Cslib.RingTheory.LaurentSeries.mapHom_injective`), and
any `R`-linear map lifts coefficientwise to an `R`-linear map on formal Laurent series
(`Cslib.RingTheory.LaurentSeries.mapLinear`).

## Main definitions

* `Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial`: the canonical ring homomorphism
  `R[T;T⁻¹] →+* R⸨X⸩` over any semiring.
* `Cslib.RingTheory.LaurentSeries.mapHom`: the coefficientwise ring homomorphism `K⸨X⸩ →+* L⸨X⸩`.
* `Cslib.RingTheory.LaurentSeries.mapLinear`: the coefficientwise `R`-linear map `A⸨X⸩ →ₗ[R] B⸨X⸩`.

## Main results

* `Cslib.RingTheory.LaurentSeries.coeff_ofLaurentPolynomial`: `ofLaurentPolynomial` preserves
  coefficients.
* `Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt`: truncation of a Laurent
  series below any integer cutoff.
* `Cslib.RingTheory.LaurentSeries.coeff_mapHom`,
  `Cslib.RingTheory.LaurentSeries.mapHom_injective`,
  `Cslib.RingTheory.LaurentSeries.coeff_mapLinear`.
-/

public section

open scoped LaurentPolynomial LaurentSeries

namespace Cslib.RingTheory.LaurentSeries

/-- The canonical ring homomorphism embedding Laurent polynomials `R[T;T⁻¹]` into formal Laurent
series `R⸨X⸩`, mapping each monomial `C r * T n` to `HahnSeries.single n r`. -/
noncomputable def ofLaurentPolynomial {R : Type*} [Semiring R] :
    R[T;T⁻¹] →+* R⸨X⸩ :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C
    { toFun := fun n => HahnSeries.single (Multiplicative.toAdd n) 1
      map_one' := rfl
      map_mul' := fun m n => by
        simp [HahnSeries.single_mul_single] }
    fun r n => show Commute _ _ by
      simp [Commute, SemiconjBy, HahnSeries.C_apply, HahnSeries.single_mul_single]

/-- The `i`-th coefficient of `ofLaurentPolynomial x` equals the `i`-th coefficient of `x`. -/
@[simp] theorem coeff_ofLaurentPolynomial {R : Type*} [Semiring R]
    (x : R[T;T⁻¹]) (i : ℤ) :
    (ofLaurentPolynomial x).coeff i = x.coeff i := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n r =>
    rw [ofLaurentPolynomial, AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.coeff_single]
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.coeff_single,
      Finsupp.single_apply]

/-- Every formal Laurent series agrees with some Laurent polynomial on all exponents strictly
below any integer cutoff `n : ℤ`. -/
theorem exists_laurentPolynomial_agree_lt {R : Type*} [Semiring R]
    (c : R⸨X⸩) (n : ℤ) :
    ∃ p : R[T;T⁻¹], ∀ i < n, (ofLaurentPolynomial p).coeff i = c.coeff i := by
  refine ⟨∑ k ∈ Finset.Ico c.order n, AddMonoidAlgebra.single k (c.coeff k), fun i hi => ?_⟩
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [coeff_ofLaurentPolynomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_Ico]
  split_ifs with h
  · rfl
  · exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm

/-- The ring homomorphism `K⸨X⸩ →+* L⸨X⸩` induced by applying a ring homomorphism `φ : K →+* L`
coefficientwise. -/
@[expose] noncomputable def mapHom {K L : Type*} [Semiring K] [Semiring L]
    (φ : K →+* L) : K⸨X⸩ →+* L⸨X⸩ where
  toFun s := s.map φ
  map_one' := HahnSeries.map_one (φ : K →*₀ L)
  map_mul' _ _ := HahnSeries.map_mul (φ : K →ₙ+* L)
  map_zero' := HahnSeries.map_zero (φ : ZeroHom K L)
  map_add' _ _ := HahnSeries.map_add (φ : K →+ L)

/-- The `i`-th coefficient of `mapHom φ s` equals `φ (s.coeff i)`. -/
@[simp] theorem coeff_mapHom {K L : Type*} [Semiring K] [Semiring L]
    (φ : K →+* L) (s : K⸨X⸩) (i : ℤ) :
    (mapHom φ s).coeff i = φ (s.coeff i) :=
  rfl

/-- Base change along an injective ring homomorphism induces an injective map on formal Laurent
series. -/
theorem mapHom_injective {K L : Type*} [Semiring K] [Semiring L]
    {φ : K →+* L} (hφ : Function.Injective φ) :
    Function.Injective (mapHom φ) := fun _ _ h =>
  HahnSeries.ext <| funext fun i => hφ <| congrArg (fun f : L⸨X⸩ => f.coeff i) h

/-- The `R`-linear map `A⸨X⸩ →ₗ[R] B⸨X⸩` induced by applying an `R`-linear map `f : A →ₗ[R] B`
coefficientwise. -/
@[expose] noncomputable def mapLinear {R A B : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid B] [Module R A] [Module R B] (f : A →ₗ[R] B) : A⸨X⸩ →ₗ[R] B⸨X⸩ where
  toFun s := s.map (f : ZeroHom A B)
  map_add' _ _ := HahnSeries.map_add (f : A →+ B)
  map_smul' _ _ := HahnSeries.map_smul f

/-- The `i`-th coefficient of `mapLinear f s` equals `f (s.coeff i)`. -/
@[simp] theorem coeff_mapLinear {R A B : Type*} [Semiring R] [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) (s : A⸨X⸩) (i : ℤ) :
    (mapLinear f s).coeff i = f (s.coeff i) :=
  rfl

/-- Applying `mapLinear f` to `1` yields the constant Laurent series `HahnSeries.C (f 1)`. -/
@[simp] theorem mapLinear_one {R A B : Type*} [Semiring R] [Semiring A] [Semiring B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) :
    mapLinear f (1 : A⸨X⸩) = HahnSeries.C (f 1) := by
  ext i
  rw [coeff_mapLinear, HahnSeries.coeff_one, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

end Cslib.RingTheory.LaurentSeries
