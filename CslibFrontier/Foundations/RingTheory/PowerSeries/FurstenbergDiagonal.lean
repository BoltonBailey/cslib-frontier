/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate (Mathlib, bivariate diagonal and Hasse-derivative identities)

public import CslibFrontier.Init
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bivariate Diagonal Operators, Hasse Derivatives, and Diagonal Extraction Identities

This module develops a standalone bivariate formal power-series API (multi-indices, diagonal and
blowup operators, iterated Laurent embedding, and Hasse derivatives in $y$) and proves diagonal
extraction identities for factored bivariate formal power series $P(t, y) = (y - \varphi(t))^m Q(t,
y)$ in arbitrary and positive characteristic inside `namespace Cslib.RingTheory.PowerSeries`.

## Main definitions

* `Cslib.RingTheory.PowerSeries.bivarIdx`: bivariate multi-index constructor $(a, b) \in
  \operatorname{Fin} 2 \to_0 \mathbb{N}$ (variable `0` for $t$, variable `1` for $y$).
* `Cslib.RingTheory.PowerSeries.bivarDiag`, `Cslib.RingTheory.PowerSeries.bivarBlowup`,
  `Cslib.RingTheory.PowerSeries.bivarToLaurent`, `Cslib.RingTheory.PowerSeries.laurentDiag`:
  the diagonal operator, the blowup algebra endomorphism $F(t y, y)$, and the iterated Laurent
  embedding and diagonal.
* `Cslib.RingTheory.PowerSeries.bivarHasseDerivY`: the $i$-th formal Hasse derivative with respect
  to $y$.

## Main results

* `Cslib.RingTheory.PowerSeries.bivarHasseDerivY_mul`: Leibniz product rule for bivariate Hasse
  derivatives over arbitrary commutative semirings.
* `Cslib.RingTheory.PowerSeries.bivarDiag_pow_char_pow`: Frobenius compatibility of `bivarDiag`
  over arbitrary commutative semirings of exponential characteristic $p$.
* `Cslib.RingTheory.PowerSeries.furstenberg_diagonal`: diagonal extraction identity
  $\mathcal{D}(y^2 (\partial_y P)(t y, y) / (e P(t y, y))) = \varphi(t)$ for a factored formal
  power series $P = (y - \varphi)^e Q$ with invertible multiplicity $e$ over any field.
* `Cslib.RingTheory.PowerSeries.furstenberg_diagonal_charP`: positive-characteristic Hasse
  derivative analogue extracting $\varphi(t)^{p^\ell}$ when $P = (y - \varphi)^{p^\ell e} Q$ with
  $\gcd(p, e) = 1$.

## References

* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967] (background for the
  rational-diagonal representation of algebraic power series; the theorems below formalize the
  factored power-series diagonal extraction step taking the factorization $P = (y - \varphi)^m Q$ as
  a hypothesis).
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset Polynomial
open scoped _root_.PowerSeries

/-! ### Bivariate `MvPowerSeries` substitution and multi-index helpers -/

/-- A pair `![a₀, a₁]` of substitutable multivariate power series satisfies
`MvPowerSeries.HasSubst`. -/
theorem hasSubst_finTwo {τ R : Type*} [CommRing R] {a₀ a₁ : MvPowerSeries τ R}
    (h₀ : _root_.PowerSeries.HasSubst a₀) (h₁ : _root_.PowerSeries.HasSubst a₁) :
    MvPowerSeries.HasSubst ![a₀, a₁] where
  const_coeff := Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  coeff_zero _ := Set.toFinite _

/-- The bivariate multi-index `(a, b)` in `Fin 2 →₀ ℕ`, with variable `0` for `t` and `1` for
`y`. -/
noncomputable def bivarIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
theorem bivarIdx_zero_zero : bivarIdx 0 0 = 0 := by
  simp [bivarIdx]

@[simp]
theorem bivarIdx_apply_zero (a b : ℕ) : bivarIdx a b 0 = a := by
  simp [bivarIdx]

@[simp]
theorem bivarIdx_apply_one (a b : ℕ) : bivarIdx a b 1 = b := by
  simp [bivarIdx]

/-- Every `d : Fin 2 →₀ ℕ` decomposes as `bivarIdx (d 0) (d 1)`. -/
theorem eq_bivarIdx (d : Fin 2 →₀ ℕ) : d = bivarIdx (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp

/-- Addition of bivariate multi-indices is coordinatewise. -/
theorem bivarIdx_add (a₁ b₁ a₂ b₂ : ℕ) :
    bivarIdx (a₁ + a₂) (b₁ + b₂) = bivarIdx a₁ b₁ + bivarIdx a₂ b₂ := by
  ext i
  fin_cases i <;> simp [bivarIdx]

/-- Injectivity of `bivarIdx` in both coordinates. -/
theorem bivarIdx_inj {a₁ b₁ a₂ b₂ : ℕ} :
    bivarIdx a₁ b₁ = bivarIdx a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h

/-- Embedding `φ : R⟦X⟧` in variable `0` (`t`) has `(a, b)`-coefficient `coeff a φ` when `b = 0`
and `0` otherwise. -/
theorem coeff_toMvPowerSeries_zero {R : Type*} [CommRing R] (φ : R⟦X⟧) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b) (φ.toMvPowerSeries (0 : Fin 2)) =
      if b = 0 then PowerSeries.coeff a φ else 0 := by
  rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.coeff_subst_single]
  have heq : bivarIdx a b = Finsupp.single (0 : Fin 2) a ↔ b = 0 := by
    rw [show Finsupp.single (0 : Fin 2) a = bivarIdx a 0 by simp [bivarIdx], bivarIdx_inj]
    simp
  simp [heq]

/-! ### Bivariate diagonal and iterated Laurent embedding -/

section Diagonal

variable {R : Type*} [Semiring R]

/-- The diagonal operator `𝒟(F)(t) = ∑_{n ≥ 0} F_{n, n} t ^ n` on bivariate formal power series. -/
noncomputable def bivarDiag (F : MvPowerSeries (Fin 2) R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ MvPowerSeries.coeff (bivarIdx n n) F

/-- The `n`-th coefficient of `bivarDiag F` is the `(n, n)`-coefficient of `F`. -/
@[simp]
theorem coeff_bivarDiag (F : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (bivarDiag F) = MvPowerSeries.coeff (bivarIdx n n) F :=
  PowerSeries.coeff_mk n _

@[simp]
theorem bivarDiag_zero : bivarDiag (0 : MvPowerSeries (Fin 2) R) = 0 := by
  ext n
  simp

theorem bivarDiag_add (F G : MvPowerSeries (Fin 2) R) :
    bivarDiag (F + G) = bivarDiag F + bivarDiag G := by
  ext n
  simp

theorem bivarDiag_smul (c : R) (F : MvPowerSeries (Fin 2) R) :
    bivarDiag (c • F) = c • bivarDiag F := by
  ext n
  simp

end Diagonal

section Laurent

open scoped LaurentSeries

private noncomputable def bivarToIterated {R : Type*} [CommSemiring R] :
    MvPowerSeries (Fin 2) R →+* (R⟦X⟧)⟦X⟧ :=
  (PowerSeries.map ((PowerSeries.map (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingHom).comp
    (MvPowerSeries.finSuccEquiv R 0).toRingHom)).comp
    (MvPowerSeries.finSuccEquiv R 1).toRingHom

private theorem coeff_coeff_bivarToIterated {R : Type*} [CommSemiring R]
    (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    PowerSeries.coeff b (PowerSeries.coeff a (bivarToIterated F)) =
      MvPowerSeries.coeff (bivarIdx a b) F := by
  unfold bivarToIterated
  simp only [RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map]
  change (MvPowerSeries.isEmptyEquiv (Fin 0) R)
      (PowerSeries.coeff b ((MvPowerSeries.finSuccEquiv R 0)
        (PowerSeries.coeff a ((MvPowerSeries.finSuccEquiv R 1) F)))) =
      MvPowerSeries.coeff (bivarIdx a b) F
  rw [MvPowerSeries.isEmptyEquiv_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_coeff_finSuccEquiv, MvPowerSeries.coeff_coeff_finSuccEquiv]
  congr 2
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [bivarIdx], ?_⟩)
  change (Finsupp.cons a (Finsupp.cons b 0)) (Fin.succ 0) = (bivarIdx a b) 1
  rw [Finsupp.cons_succ, Finsupp.cons_zero, bivarIdx_apply_one]

/-- Canonical ring homomorphism embedding `MvPowerSeries (Fin 2) R` into the iterated Laurent series
ring `(R⸨X⸩)⸨X⸩` (`R⸨y⸩⸨t⸩`). Over a field `F`, `(F⸨X⸩)⸨X⸩` is a field. -/
noncomputable def bivarToLaurent {R : Type*} [CommSemiring R] :
    MvPowerSeries (Fin 2) R →+* (R⸨X⸩)⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ (R⸨X⸩)).comp
    ((PowerSeries.map (HahnSeries.ofPowerSeries ℤ R)).comp bivarToIterated)

/-- Nonnegative `(a, b)`-coefficients of `bivarToLaurent F` match `MvPowerSeries.coeff`. -/
@[simp]
theorem coeff_coeff_bivarToLaurent_nat {R : Type*} [CommSemiring R]
    (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    ((bivarToLaurent F).coeff (a : ℤ)).coeff (b : ℤ) =
      MvPowerSeries.coeff (bivarIdx a b) F := by
  simp [bivarToLaurent, HahnSeries.ofPowerSeries_apply_coeff, coeff_coeff_bivarToIterated]

/-- The diagonal operator `𝒟(H)(t) = ∑_{n ≥ 0} H_{n, n} t ^ n` on iterated Laurent series
`H : (R⸨X⸩)⸨X⸩`. -/
noncomputable def laurentDiag {R : Type*} [Semiring R] (H : (R⸨X⸩)⸨X⸩) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (H.coeff (n : ℤ)).coeff (n : ℤ)

/-- The `n`-th coefficient of `laurentDiag H` is the `(n, n)`-coefficient of `H`. -/
@[simp]
theorem coeff_laurentDiag {R : Type*} [Semiring R] (H : (R⸨X⸩)⸨X⸩) (n : ℕ) :
    PowerSeries.coeff n (laurentDiag H) = (H.coeff (n : ℤ)).coeff (n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- `laurentDiag` agrees with `bivarDiag` on embedded bivariate formal power series. -/
@[simp]
theorem laurentDiag_bivarToLaurent {R : Type*} [CommSemiring R] (F : MvPowerSeries (Fin 2) R) :
    laurentDiag (bivarToLaurent F) = bivarDiag F := by
  ext n
  simp

end Laurent

/-! ### Blowup algebra endomorphism `F(t y, y)` and Hasse derivatives in `y` -/

section BlowupAndHasse

private theorem hasSubst_blowupVec {R : Type*} [CommRing R] :
    MvPowerSeries.HasSubst
      ![(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R), MvPowerSeries.X 1] :=
  hasSubst_finTwo ((_root_.PowerSeries.HasSubst.X 0).mul_left) (_root_.PowerSeries.HasSubst.X 1)

/-- The blowup substitution `F ↦ F(t y, y)` as an `R`-algebra endomorphism of
`MvPowerSeries (Fin 2) R`. -/
noncomputable def bivarBlowup {R : Type*} [CommRing R] :
    MvPowerSeries (Fin 2) R →ₐ[R] MvPowerSeries (Fin 2) R :=
  MvPowerSeries.substAlgHom hasSubst_blowupVec

@[simp]
theorem bivarBlowup_X_zero {R : Type*} [CommRing R] :
    bivarBlowup (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  simpa [bivarBlowup] using
    MvPowerSeries.subst_X (a := ![MvPowerSeries.X 0 * MvPowerSeries.X 1, MvPowerSeries.X 1])
      hasSubst_blowupVec (0 : Fin 2)

@[simp]
theorem bivarBlowup_X_one {R : Type*} [CommRing R] :
    bivarBlowup (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = MvPowerSeries.X 1 := by
  simpa [bivarBlowup] using
    MvPowerSeries.subst_X (a := ![MvPowerSeries.X 0 * MvPowerSeries.X 1, MvPowerSeries.X 1])
      hasSubst_blowupVec (1 : Fin 2)

/-- Exact coefficient formula for `bivarBlowup F`: `[t ^ a y ^ b] F(t y, y)` equals
`[t ^ a y ^ (b - a)] F(t, y)` if `a ≤ b`, and `0` if `b < a`. -/
theorem coeff_bivarBlowup {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b) (bivarBlowup F) =
      if a ≤ b then MvPowerSeries.coeff (bivarIdx a (b - a)) F else 0 := by
  rw [bivarBlowup, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hasSubst_blowupVec]
  have hprod (d : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff (bivarIdx a b)
          (d.prod fun s k ↦ (![(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R),
            MvPowerSeries.X 1] s) ^ k) =
        if d 0 = a ∧ d 0 + d 1 = b then 1 else 0 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, mul_assoc, ← pow_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, one_mul, MvPowerSeries.coeff_monomial,
      show Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 0 + d 1) =
        bivarIdx (d 0) (d 0 + d 1) from rfl]
    simp only [bivarIdx_inj]
    exact if_congr (by tauto) rfl rfl
  simp_rw [smul_eq_mul, hprod, mul_boole]
  split_ifs with hab
  · rw [finsum_eq_single _ (bivarIdx a (b - a))]
    · simp [Nat.add_sub_of_le hab]
    · intro d hd
      rw [ite_eq_right]
      rintro ⟨hd0, hd1⟩
      exact hd (by rw [eq_bivarIdx d, hd0]; congr 1; omega)
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [ite_eq_right]
    omega

/-- Constant coefficient of `bivarBlowup F` equals that of `F`. -/
@[simp]
theorem constantCoeff_bivarBlowup {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.constantCoeff (bivarBlowup F) = MvPowerSeries.constantCoeff F := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← bivarIdx_zero_zero, coeff_bivarBlowup]
  simp

private theorem bivarDiag_X_one_pow_mul_bivarBlowup {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 2) R) {m : ℕ} (hm : 1 ≤ m) :
    bivarDiag (MvPowerSeries.X 1 ^ m * bivarBlowup F) = 0 := by
  ext n
  rw [coeff_bivarDiag, map_zero (PowerSeries.coeff n), MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hpq
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
  split_ifs with hp1
  · have hq0 : pq.2 0 = n := by
      simpa [hp1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hpq
    have hq1 : m + pq.2 1 = n := by
      simpa [hp1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hpq
    rw [eq_bivarIdx pq.2, hq0, coeff_bivarBlowup, ite_eq_right (by omega), mul_zero]
  · exact zero_mul _

/-- The `i`-th formal Hasse derivative with respect to `y` (variable `1`) on bivariate formal power
series `F(t, y)`, defined coefficientwise by `(d 1 + i).choose i * coeff (d + single 1 i) F`. -/
noncomputable def bivarHasseDerivY {R : Type*} [Semiring R] (i : ℕ)
    (F : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ (d 1 + i).choose i * MvPowerSeries.coeff (d + Finsupp.single 1 i) F

/-- Coefficient formula for `bivarHasseDerivY`. -/
@[simp]
theorem coeff_bivarHasseDerivY {R : Type*} [Semiring R] (i : ℕ)
    (F : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bivarHasseDerivY i F) =
      (d 1 + i).choose i * MvPowerSeries.coeff (d + Finsupp.single 1 i) F := by
  rfl

@[simp]
theorem bivarHasseDerivY_zero {R : Type*} [Semiring R] (F : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY 0 F = F := by
  ext d
  simp

/-- The first Hasse derivative in `y` equals `MvPowerSeries.pderiv 1`. -/
theorem bivarHasseDerivY_one {R : Type*} [CommSemiring R] (F : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY 1 F = MvPowerSeries.pderiv 1 F := by
  ext d
  rw [coeff_bivarHasseDerivY, MvPowerSeries.coeff_pderiv, Nat.choose_one_right]
  push_cast
  exact mul_comm _ _

theorem bivarHasseDerivY_add {R : Type*} [Semiring R] (i : ℕ)
    (F G : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY i (F + G) = bivarHasseDerivY i F + bivarHasseDerivY i G := by
  ext d
  simp [mul_add]

theorem bivarHasseDerivY_smul {R : Type*} [CommSemiring R] (i : ℕ) (c : R)
    (F : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY i (c • F) = c • bivarHasseDerivY i F := by
  ext d
  simp [mul_left_comm]

/-- **Product rule for bivariate Hasse derivatives** over any commutative semiring (proved via
Vandermonde's identity `Nat.add_choose_eq`). -/
theorem bivarHasseDerivY_mul {R : Type*} [CommSemiring R] (k : ℕ)
    (G H : MvPowerSeries (Fin 2) R) :
    bivarHasseDerivY k (G * H) =
      ∑ ij ∈ antidiagonal k, bivarHasseDerivY ij.1 G * bivarHasseDerivY ij.2 H := by
  ext d
  rw [coeff_bivarHasseDerivY, MvPowerSeries.coeff_mul, Finset.mul_sum, map_sum]
  simp_rw [MvPowerSeries.coeff_mul, coeff_bivarHasseDerivY]
  have hvand (uv : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) (huv : uv ∈ antidiagonal (d + Finsupp.single 1 k)) :
      ((d 1 + k).choose k : R) =
        ∑ ij ∈ (antidiagonal k).filter fun ij ↦ ij.1 ≤ uv.1 1 ∧ ij.2 ≤ uv.2 1,
          ((uv.1 1).choose ij.1 : R) * ((uv.2 1).choose ij.2 : R) := by
    have hsum1 : uv.1 1 + uv.2 1 = d 1 + k := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) (HasAntidiagonal.mem_antidiagonal.mp huv)
    rw [← hsum1, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    split_ifs with hle
    · push_cast; rfl
    · push Not at hle
      rcases lt_or_ge (uv.1 1) ij.1 with h1 | h1
      · simp [Nat.choose_eq_zero_of_lt h1]
      · simp [Nat.choose_eq_zero_of_lt (hle h1)]
  let S := (antidiagonal (d + Finsupp.single 1 k) : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)))
  calc ∑ uv ∈ S,
        ((d 1 + k).choose k : R) * (MvPowerSeries.coeff uv.1 G * MvPowerSeries.coeff uv.2 H)
      = ∑ uv ∈ S,
          ∑ ij ∈ (antidiagonal k).filter fun ij ↦ ij.1 ≤ uv.1 1 ∧ ij.2 ≤ uv.2 1,
            ((uv.1 1).choose ij.1 : R) * MvPowerSeries.coeff uv.1 G *
              (((uv.2 1).choose ij.2 : R) * MvPowerSeries.coeff uv.2 H) := by
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        rw [hvand uv huv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij _ ↦ by ring
    _ = ∑ ij ∈ antidiagonal k, ∑ pq ∈ antidiagonal d,
          (((pq.1 1 + ij.1).choose ij.1 : R) *
              MvPowerSeries.coeff (pq.1 + Finsupp.single 1 ij.1) G) *
            (((pq.2 1 + ij.2).choose ij.2 : R) *
              MvPowerSeries.coeff (pq.2 + Finsupp.single 1 ij.2) H) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij'
          (fun x _ ↦ ⟨x.2, (bivarIdx (x.1.1 0) (x.1.1 1 - x.2.1),
            bivarIdx (x.1.2 0) (x.1.2 1 - x.2.2))⟩)
          (fun y _ ↦ ⟨(y.2.1 + Finsupp.single 1 y.1.1, y.2.2 + Finsupp.single 1 y.1.2), y.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨⟨u, v⟩, ⟨i, j⟩⟩ hx
          simp only [S, mem_sigma, mem_filter, HasAntidiagonal.mem_antidiagonal] at hx ⊢
          refine ⟨hx.2.1, ?_⟩
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hx.1
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hx.1
          simp only [add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero] at h0 h1
          ext s; fin_cases s
          · simpa [bivarIdx] using h0
          · simp only [add_apply]; dsimp only [bivarIdx]; simp; omega
        · rintro ⟨⟨i, j⟩, ⟨p, q⟩⟩ hy
          simp only [S, mem_sigma, mem_filter, HasAntidiagonal.mem_antidiagonal] at hy ⊢
          refine ⟨?_, hy.1, by simp, by simp⟩
          calc p + Finsupp.single 1 i + (q + Finsupp.single 1 j)
              = (p + q) + Finsupp.single 1 (i + j) := by rw [Finsupp.single_add]; abel
            _ = d + Finsupp.single 1 k := by rw [hy.2, hy.1]
        · rintro ⟨⟨u, v⟩, ⟨i, j⟩⟩ hx
          simp only [S, mem_sigma, mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
          refine Sigma.ext (Prod.ext (Finsupp.ext fun s ↦ ?_) (Finsupp.ext fun s ↦ ?_)) HEq.rfl <;>
            fin_cases s <;> simp [bivarIdx] <;> omega
        · rintro ⟨⟨i, j⟩, ⟨p, q⟩⟩ _
          refine Sigma.ext rfl (heq_of_eq (Prod.ext (Finsupp.ext fun s ↦ ?_)
            (Finsupp.ext fun s ↦ ?_))) <;>
            fin_cases s <;> simp [bivarIdx]
        · rintro ⟨⟨u, v⟩, ⟨i, j⟩⟩ hx
          simp only [S, mem_sigma, mem_filter, HasAntidiagonal.mem_antidiagonal] at hx
          have hu : bivarIdx (u 0) (u 1 - i) + Finsupp.single 1 i = u := by
            ext s; fin_cases s <;> simp [bivarIdx]; omega
          have hv : bivarIdx (v 0) (v 1 - j) + Finsupp.single 1 j = v := by
            ext s; fin_cases s <;> simp [bivarIdx]; omega
          simp [hu, hv, Nat.sub_add_cancel hx.2.2.1, Nat.sub_add_cancel hx.2.2.2]

end BlowupAndHasse

/-! ### Diagonal extraction identities (arbitrary and positive characteristic) -/

section DiagonalExtraction

private theorem bivarBlowup_toMvPowerSeries_zero_eq {R : Type*} [CommRing R] {φ ψ : R⟦X⟧}
    (hφ : φ = PowerSeries.X * ψ) :
    bivarBlowup (φ.toMvPowerSeries (0 : Fin 2)) =
      MvPowerSeries.X 1 *
        (MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)) := by
  have hsub : PowerSeries.HasSubst
      (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) :=
    (_root_.PowerSeries.HasSubst.X 0).mul_left
  rw [bivarBlowup, MvPowerSeries.substAlgHom_apply,
    PowerSeries.subst_toMvPowerSeries hasSubst_blowupVec,
    Matrix.cons_val_zero, hφ, PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub]
  ring

private lemma coeff_X_zero_mul_subst_mul {R : Type*} [CommRing R] (ψ : R⟦X⟧) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b)
      (MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)) =
      if a = b + 1 then PowerSeries.coeff b ψ else 0 := by
  have hcomp : ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1) =
      bivarBlowup (ψ.toMvPowerSeries (0 : Fin 2)) := by
    rw [bivarBlowup, MvPowerSeries.substAlgHom_apply,
      PowerSeries.subst_toMvPowerSeries hasSubst_blowupVec]
    rfl
  rw [hcomp]
  cases a with
  | zero =>
    rw [ite_eq_right (Nat.succ_ne_zero b).symm, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hu0 : uv.1 0 = 0 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) (HasAntidiagonal.mem_antidiagonal.mp huv)
      simp at this; omega
    rw [MvPowerSeries.coeff_X, ite_eq_right (fun h ↦ by simp [h] at hu0), zero_mul]
  | succ a' =>
    have hidx : bivarIdx (a' + 1) b = Finsupp.single 0 1 + bivarIdx a' b := by
      ext i; fin_cases i <;> simp [bivarIdx, add_comm]
    rw [hidx, MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul,
      coeff_bivarBlowup, coeff_toMvPowerSeries_zero]
    by_cases hab : a' ≤ b
    · by_cases hba : b - a' = 0
      · have heq : a' = b := by omega
        simp [heq]
      · simp [hab, hba, show a' ≠ b by omega]
    · simp [hab, show a' ≠ b by omega]

private theorem bivarDiag_X_one_mul_inv_one_sub {R : Type*} [CommRing R] (ψ : R⟦X⟧) :
    let W : MvPowerSeries (Fin 2) R :=
      MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
    ∀ V : MvPowerSeries (Fin 2) R, (1 - W) * V = 1 →
      bivarDiag (MvPowerSeries.X 1 * V) = PowerSeries.X * ψ := by
  intro W V hUV
  have hV_rec : V = 1 + W * V := eq_add_of_sub_eq (by simpa [sub_mul] using hUV)
  have hgeom (N : ℕ) : V = (∑ m ∈ range N, W ^ m) + W ^ N * V := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      conv_lhs => rw [ih, hV_rec, mul_add, mul_one, ← mul_assoc, ← pow_succ]
  have hW_pow (m : ℕ) : ∀ a b, a ≠ b + m → MvPowerSeries.coeff (bivarIdx a b) (W ^ m) = 0 := by
    induction m with
    | zero =>
      intro a b hab
      rw [pow_zero, MvPowerSeries.coeff_one, ite_eq_right]
      intro h0
      rw [← bivarIdx_zero_zero, bivarIdx_inj] at h0
      omega
    | succ m ih =>
      intro a b hab
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) (HasAntidiagonal.mem_antidiagonal.mp hpq)
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) (HasAntidiagonal.mem_antidiagonal.mp hpq)
      simp only [add_apply, bivarIdx_apply_zero, bivarIdx_apply_one] at h0 h1
      rw [eq_bivarIdx pq.1, eq_bivarIdx pq.2]
      by_cases h2 : pq.2 0 = pq.2 1 + 1
      · rw [ih (pq.1 0) (pq.1 1) (by omega), zero_mul]
      · rw [coeff_X_zero_mul_subst_mul, ite_eq_right h2, mul_zero]
  have hrem (b : ℕ) : MvPowerSeries.coeff (bivarIdx (b + 1) b) (W ^ (b + 2) * V) = 0 := by
    rw [show W ^ (b + 2) * V = MvPowerSeries.X 0 ^ (b + 2) *
        (ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ (b + 2) * V) from by
      rw [mul_pow, mul_assoc], MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) (HasAntidiagonal.mem_antidiagonal.mp hpq)
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, ite_eq_right, zero_mul]
    intro h
    simp [h] at h0
    omega
  ext n
  rw [coeff_bivarDiag]
  cases n with
  | zero =>
    simp [bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ b =>
    have hsucc : bivarIdx (b + 1) (b + 1) = Finsupp.single 1 1 + bivarIdx (b + 1) b := by
      ext i
      fin_cases i <;> simp [bivarIdx, add_comm]
    rw [hsucc, MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul,
      PowerSeries.coeff_succ_X_mul, hgeom (b + 2), map_add, hrem b, add_zero, map_sum,
      Finset.sum_eq_single 1]
    · rw [pow_one, coeff_X_zero_mul_subst_mul, ite_eq_left rfl]
    · exact fun m _ hm1 ↦ hW_pow m (b + 1) b (by omega)
    · exact fun hmem ↦ (hmem (Finset.mem_range.mpr (by omega))).elim

/-- Frobenius compatibility of `bivarDiag` over any commutative semiring of exponential
characteristic `p`: `bivarDiag (F ^ (p ^ ℓ)) = (bivarDiag F) ^ (p ^ ℓ)`. -/
theorem bivarDiag_pow_char_pow {R : Type*} [CommSemiring R] (p : ℕ) [ExpChar R p]
    (F : MvPowerSeries (Fin 2) R) (ℓ : ℕ) :
    bivarDiag (F ^ (p ^ ℓ)) = (bivarDiag F) ^ (p ^ ℓ) := by
  have hpℓ_pos : 0 < p ^ ℓ := pow_pos (Nat.pos_of_ne_zero (expChar_ne_zero R p)) ℓ
  have htrunc_pow {σ : Type} [DecidableEq σ] (φ : MvPowerSeries σ R) (m : σ →₀ ℕ) :
      MvPowerSeries.coeff m (φ ^ (p ^ ℓ)) =
        iterateFrobenius R p ℓ
          ((MvPolynomial.expand (p ^ ℓ) (MvPowerSeries.trunc' R m φ)).coeff m) := by
    have h1 := congrArg (fun q : MvPolynomial σ R ↦ q.coeff m)
      (MvPowerSeries.trunc'_trunc'_pow (n := m) (k := p ^ ℓ) φ)
    rw [MvPowerSeries.coeff_trunc', ite_eq_left le_rfl, MvPowerSeries.coeff_trunc',
      ite_eq_left le_rfl, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe,
      ← MvPolynomial.map_iterateFrobenius_expand p _ ℓ, MvPolynomial.coeff_map] at h1
    exact h1.symm
  ext n
  rw [coeff_bivarDiag, htrunc_pow F (bivarIdx n n)]
  change _ = MvPowerSeries.coeff (Finsupp.single () n) ((bivarDiag F) ^ (p ^ ℓ))
  rw [htrunc_pow (bivarDiag F) (Finsupp.single () n)]
  by_cases hdvd : p ^ ℓ ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hsmul2 : bivarIdx (p ^ ℓ * k) (p ^ ℓ * k) = p ^ ℓ • bivarIdx k k := by
      ext i; fin_cases i <;> simp
    have hsmul1 : Finsupp.single () (p ^ ℓ * k) = p ^ ℓ • Finsupp.single () k := by
      ext; simp
    have hle2 : bivarIdx k k ≤ p ^ ℓ • bivarIdx k k := le_self_nsmul bot_le hpℓ_pos.ne'
    have hle1 : Finsupp.single () k ≤ p ^ ℓ • Finsupp.single () k :=
      le_self_nsmul bot_le hpℓ_pos.ne'
    rw [hsmul2, MvPolynomial.coeff_expand_smul _ hpℓ_pos.ne', MvPowerSeries.coeff_trunc',
      ite_eq_left hle2, hsmul1, MvPolynomial.coeff_expand_smul _ hpℓ_pos.ne',
      MvPowerSeries.coeff_trunc', ite_eq_left hle1]
    exact congrArg (iterateFrobenius R p ℓ) (coeff_bivarDiag F k).symm
  · rw [MvPolynomial.coeff_expand_of_not_dvd (i := (0 : Fin 2)) _ (by simpa using hdvd),
      MvPolynomial.coeff_expand_of_not_dvd (i := ()) _ (by simpa using hdvd)]

open scoped LaurentSeries in
private theorem bivarToLaurent_C_mul_bivarBlowup_ne_zero {F : Type*} [CommRing F] [NoZeroDivisors F]
    {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {m : ℕ} {c : F}
    (hc : c ≠ 0) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ m * Q) :
    bivarToLaurent (MvPowerSeries.C c * bivarBlowup P) ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun H : (F⸨X⸩)⸨X⸩ ↦ (H.coeff (0 : ℕ)).coeff (m : ℕ)) hzero
  simp only [HahnSeries.coeff_zero] at hcoeff
  rw [coeff_coeff_bivarToLaurent_nat, MvPowerSeries.coeff_C_mul, coeff_bivarBlowup,
    ite_eq_left (Nat.zero_le m), Nat.sub_zero, hfac] at hcoeff
  obtain ⟨ψ, hψ⟩ := PowerSeries.X_dvd_iff.mpr hφ0
  have hsub0 : MvPowerSeries.coeff (bivarIdx 0 m)
      ((MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ m * Q) =
      MvPowerSeries.constantCoeff Q := by
    let hsub_z : MvPowerSeries.HasSubst ![(0 : F⟦X⟧), PowerSeries.X] :=
      hasSubst_finTwo _root_.PowerSeries.HasSubst.zero' _root_.PowerSeries.HasSubst.X'
    let ev0 : MvPowerSeries (Fin 2) F →ₐ[F] F⟦X⟧ := MvPowerSeries.substAlgHom hsub_z
    have hev (G : MvPowerSeries (Fin 2) F) (k : ℕ) :
        PowerSeries.coeff k (ev0 G) = MvPowerSeries.coeff (bivarIdx 0 k) G := by
      rw [show ev0 G = G.subst ![(0 : F⟦X⟧), PowerSeries.X] from
        MvPowerSeries.substAlgHom_apply hsub_z G]
      change MvPowerSeries.coeff (Finsupp.single () k) _ = _
      rw [MvPowerSeries.coeff_subst hsub_z, finsum_eq_single _ (bivarIdx 0 k)]
      · rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        simp [bivarIdx, _root_.PowerSeries.X, MvPowerSeries.X_pow_eq]
      · intro d hd
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        rcases eq_or_ne (d 0) 0 with hd0 | hd0
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hd0, pow_zero, one_mul,
            _root_.PowerSeries.X, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
          have hne : k ≠ d 1 := fun h ↦ hd (by rw [eq_bivarIdx d, hd0, h])
          rw [ite_eq_right (fun heq ↦ hne (by simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) heq)),
            smul_zero]
        · simp [zero_pow hd0]
    rw [← hev _ m, map_mul, map_pow, map_sub]
    have hx1 : ev0 (MvPowerSeries.X 1) = PowerSeries.X := by
      simpa [ev0] using MvPowerSeries.subst_X hsub_z (1 : Fin 2)
    have hφev : ev0 (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
      rw [show ev0 (φ.toMvPowerSeries (0 : Fin 2)) = φ.subst (0 : F⟦X⟧) by
        rw [MvPowerSeries.substAlgHom_apply, PowerSeries.subst_toMvPowerSeries hsub_z]
        rfl, hψ, PowerSeries.subst_mul _root_.PowerSeries.HasSubst.zero',
        PowerSeries.subst_X _root_.PowerSeries.HasSubst.zero', zero_mul]
    rw [hx1, hφev, sub_zero, show PowerSeries.coeff m (PowerSeries.X ^ m * ev0 Q) =
      PowerSeries.coeff 0 (ev0 Q) by simpa using PowerSeries.coeff_X_pow_mul (ev0 Q) m 0, hev Q 0,
      bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hsub0] at hcoeff
  exact mul_ne_zero hc hQ0 hcoeff

private theorem bivarBlowup_linear_factor_unit {R : Type*} [CommRing R] {φ ψ : R⟦X⟧}
    (hψ : φ = PowerSeries.X * ψ) :
    let U : MvPowerSeries (Fin 2) R :=
      1 - MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
    let V : MvPowerSeries (Fin 2) R := MvPowerSeries.invOfUnit U 1
    bivarBlowup (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) = MvPowerSeries.X 1 * U ∧
      MvPowerSeries.constantCoeff U = 1 ∧ U * V = 1 := by
  intro U V
  have hblow : bivarBlowup (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) =
      MvPowerSeries.X 1 * U := by
    rw [map_sub, bivarBlowup_X_one, bivarBlowup_toMvPowerSeries_zero_eq hψ]
    dsimp only [U]
    ring
  have hU1 : MvPowerSeries.constantCoeff U = 1 := by simp [U]
  exact ⟨hblow, hU1, MvPowerSeries.mul_invOfUnit U 1 (by simp [hU1])⟩

/-- Unified blowup quotient factorization underlying the arbitrary- and positive-characteristic
diagonal extraction identities: given `P = (y - φ(t)) ^ (q * e) * Q` with `φ(0) = 0`,
`Q(0, 0) = α ≠ 0`, `c ≠ 0`, `1 ≤ q`, `1 ≤ e`, and a derivative `DP` satisfying
`DP = C c * (y - φ(t)) ^ (q * (e - 1)) * Q + (y - φ(t)) ^ (q * e) * DQ`, produces the blowup unit
factor `U_P` (with inverse `V_P`) and quotient power series `S` such that
`bivarBlowup P = y ^ (q * e) * U_P`, `y ^ (2 * q) * bivarBlowup DP = S * (C c * bivarBlowup P)`,
and `bivarDiag S = bivarDiag ((y * V) ^ q)`. -/
theorem exists_bivarBlowup_quotient_of_leibniz {F : Type*} [Field F]
    {P Q DP DQ : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {q e : ℕ} {c α : F}
    (hq : 1 ≤ q) (he1 : 1 ≤ e) (hc : c ≠ 0) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (q * e) * Q)
    (hDP : DP =
      MvPowerSeries.C c * (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (q * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (q * e) * DQ) :
    ∃ (V U_P V_P S : MvPowerSeries (Fin 2) F),
      bivarBlowup P = MvPowerSeries.X 1 ^ (q * e) * U_P ∧
      MvPowerSeries.constantCoeff U_P = α ∧
      U_P * V_P = 1 ∧
      MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup DP = S * (MvPowerSeries.C c * bivarBlowup P) ∧
      bivarDiag (MvPowerSeries.X 1 * V) = φ ∧
      bivarDiag S = bivarDiag ((MvPowerSeries.X 1 * V) ^ q) := by
  obtain ⟨ψ, hψ⟩ := PowerSeries.X_dvd_iff.mpr hφ0
  set U : MvPowerSeries (Fin 2) F :=
    1 - MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
  let V : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U 1
  obtain ⟨hblowA, _, hUV⟩ := bivarBlowup_linear_factor_unit hψ
  have hVU : V * U = 1 := mul_comm V U ▸ hUV
  set U_P : MvPowerSeries (Fin 2) F := U ^ (q * e) * bivarBlowup Q
  have hUP : bivarBlowup P = MvPowerSeries.X 1 ^ (q * e) * U_P := by
    rw [hfac, map_mul, map_pow, hblowA, mul_pow, mul_assoc]
  have hUP0 : MvPowerSeries.constantCoeff U_P = α := by
    simp [U_P, U, constantCoeff_bivarBlowup, hQ0]
  let V_P : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U_P (Units.mk0 α hα)
  have hUV_P : U_P * V_P = 1 := MvPowerSeries.mul_invOfUnit U_P (Units.mk0 α hα) (by simp [hUP0])
  let Qinv : MvPowerSeries (Fin 2) F := Q.invOfUnit (Units.mk0 α hα)
  set S : MvPowerSeries (Fin 2) F :=
    (MvPowerSeries.X 1 * V) ^ q +
      MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup (DQ * Qinv))
  refine ⟨V, U_P, V_P, S, hUP, hUP0, hUV_P, ?_,
    (bivarDiag_X_one_mul_inv_one_sub ψ V hUV).trans hψ.symm, ?_⟩
  · have he_add : q * (e - 1) + q = q * e := by
      rw [← mul_add_one, Nat.sub_add_cancel he1]
    have hQQinv : bivarBlowup Q * bivarBlowup Qinv = 1 := by
      rw [← map_mul, MvPowerSeries.mul_invOfUnit Q (Units.mk0 α hα) (by simp [hQ0]), map_one]
    have hU_pow : V ^ q * U ^ (q * e) = U ^ (q * (e - 1)) := by
      rw [← he_add, add_comm, pow_add, ← mul_assoc, ← mul_pow, hVU, one_pow, one_mul]
    have hX_pow : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) F) ^ q *
        MvPowerSeries.X 1 ^ (q * e) =
        MvPowerSeries.X 1 ^ (2 * q) * MvPowerSeries.X 1 ^ (q * (e - 1)) := by
      rw [← pow_add, ← pow_add, ← he_add, two_mul, add_assoc, add_comm (q * (e - 1))]
    have hc_inv : (MvPowerSeries.C c⁻¹ : MvPowerSeries (Fin 2) F) * MvPowerSeries.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [hDP, map_add, map_mul, map_mul,
      show bivarBlowup (MvPowerSeries.C c) = MvPowerSeries.C c from bivarBlowup.commutes c,
      map_pow, map_mul, map_pow, hblowA, mul_pow, mul_pow, hUP]
    simp only [S, U_P, mul_pow, map_mul]
    calc _ = MvPowerSeries.C c * (MvPowerSeries.X 1 ^ (2 * q) * MvPowerSeries.X 1 ^ (q * (e - 1))) *
            U ^ (q * (e - 1)) * bivarBlowup Q +
          (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c) * MvPowerSeries.X 1 ^ (2 * q) *
            MvPowerSeries.X 1 ^ (q * e) * U ^ (q * e) * bivarBlowup DQ *
            (bivarBlowup Qinv * bivarBlowup Q) := by
          rw [hc_inv, mul_comm (bivarBlowup Qinv), hQQinv]
          ring
      _ = _ := by
          rw [← hX_pow, ← hU_pow]
          ring
  · rw [bivarDiag_add, ← MvPowerSeries.smul_eq_C_mul, bivarDiag_smul,
      bivarDiag_X_one_pow_mul_bivarBlowup _ (by omega : 1 ≤ 2 * q), smul_zero, add_zero]

/-- The `y`-partial derivative of `y - φ(t)` is `1`. -/
theorem pderiv_one_X_one_sub_toMvPowerSeries {R : Type*} [CommRing R] (φ : R⟦X⟧) :
    MvPowerSeries.pderiv 1 (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) = 1 := by
  have hφpderiv : MvPowerSeries.pderiv 1 (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    ext d
    rw [MvPowerSeries.coeff_pderiv, eq_bivarIdx (d + Finsupp.single 1 1),
      coeff_toMvPowerSeries_zero]
    simp
  simp [map_sub, hφpderiv]

open scoped LaurentSeries in
/-- **Diagonal extraction identity for a factored bivariate power series** over an arbitrary field
`F` at invertible multiplicity `e` (the factored power-series step underlying Furstenberg's diagonal
formula [Furstenberg1967]). Given `P(t, y) = (y - φ(t)) ^ e * Q(t, y)` in `F⟦t, y⟧` with `φ(0) = 0`,
`Q(0, 0) ≠ 0`, and `(e : F) ≠ 0`, we have
`𝒟(y ^ 2 * (∂_y P)(t y, y) / (e * P(t y, y))) = φ`. -/
theorem furstenberg_diagonal {F : Type*} [Field F]
    {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {e : ℕ}
    (he : (e : F) ≠ 0) (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ e * Q) :
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ 2 * bivarBlowup (MvPowerSeries.pderiv 1 P)) /
        bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P)) = φ := by
  have he1 : 1 ≤ e := by
    rcases eq_or_ne e 0 with rfl | he0
    · simp at he
    · omega
  have hpderivP : MvPowerSeries.pderiv 1 P =
      MvPowerSeries.C (e : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * e) *
          MvPowerSeries.pderiv 1 Q := by
    rw [hfac, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_pow,
      pderiv_one_X_one_sub_toMvPowerSeries, mul_one, one_mul, one_mul]
    rw [show (e : MvPowerSeries (Fin 2) F) = MvPowerSeries.C (e : F) by simp]
    ring
  obtain ⟨V, _, _, S, _, _, _, hident, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz le_rfl he1 he hφ0 rfl hQ0
      (by simpa [one_mul] using hfac) hpderivP
  have hden_ne : bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) ≠ 0 :=
    bivarToLaurent_C_mul_bivarBlowup_ne_zero he hφ0 hQ0 hfac
  have hdiv : bivarToLaurent (MvPowerSeries.X 1 ^ 2 * bivarBlowup (MvPowerSeries.pderiv 1 P)) /
      bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) = bivarToLaurent S := by
    rw [mul_one] at hident
    rw [hident, map_mul, mul_div_cancel_right₀ _ hden_ne]
  rw [hdiv, laurentDiag_bivarToLaurent, hdiag, pow_one, hVdiag]

private theorem bivarHasseDerivY_X_one_sub_pow_charP {R : Type*} [CommRing R]
    (p : ℕ) [ExpChar R p] (φ : R⟦X⟧) (ℓ e : ℕ) :
    (∀ j, 0 < j → j < p ^ ℓ →
      bivarHasseDerivY j ((MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e)) = 0) ∧
    bivarHasseDerivY (p ^ ℓ)
        ((MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e)) =
      MvPowerSeries.C (e : R) *
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * (e - 1)) := by
  set A : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)
  have hpℓ_pos : 0 < p ^ ℓ := pow_pos (Nat.pos_of_ne_zero (expChar_ne_zero R p)) ℓ
  have hψ_zero (ψ : R⟦X⟧) (j : ℕ) (hj : 0 < j) :
      bivarHasseDerivY j (ψ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    ext d
    rw [coeff_bivarHasseDerivY, eq_bivarIdx (d + Finsupp.single 1 j), coeff_toMvPowerSeries_zero]
    simp [hj.ne']
  have hA1 : (∀ j, 0 < j → j < p ^ ℓ → bivarHasseDerivY j (A ^ (p ^ ℓ)) = 0) ∧
      bivarHasseDerivY (p ^ ℓ) (A ^ (p ^ ℓ)) = 1 := by
    have hpow_A : A ^ (p ^ ℓ) =
        MvPowerSeries.X 1 ^ (p ^ ℓ) - (φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2) := by
      have : ExpChar (MvPowerSeries (Fin 2) R) p :=
        expChar_of_injective_ringHom MvPowerSeries.C_injective p
      rw [map_pow, sub_pow_expChar_pow]
    have hA_eq_X (j : ℕ) (hj : 0 < j) (d : Fin 2 →₀ ℕ) :
        MvPowerSeries.coeff d (bivarHasseDerivY j (A ^ (p ^ ℓ))) =
          if d + Finsupp.single 1 j = Finsupp.single 1 (p ^ ℓ) then
            ((p ^ ℓ).choose j : R) else 0 := by
      have h0 := congrArg (MvPowerSeries.coeff d) (hψ_zero (φ ^ (p ^ ℓ)) j hj)
      rw [coeff_bivarHasseDerivY, map_zero] at h0
      rw [hpow_A, coeff_bivarHasseDerivY, map_sub, mul_sub, h0, sub_zero, MvPowerSeries.X_pow_eq,
        MvPowerSeries.coeff_monomial, mul_ite, mul_one, mul_zero]
      split_ifs with h
      · rw [show d 1 + j = p ^ ℓ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h]
      · rfl
    refine ⟨fun j hj0 hjlt ↦ ?_, ?_⟩
    · ext d
      rw [hA_eq_X j hj0, map_zero]
      split_ifs
      · rcases ‹ExpChar R p› with _ | hp_prime
        · simp at hjlt
          omega
        · exact (CharP.cast_eq_zero_iff R p _).mpr (hp_prime.dvd_choose_pow hj0.ne' hjlt.ne)
      · rfl
    · ext d
      rw [hA_eq_X (p ^ ℓ) hpℓ_pos, Nat.choose_self, Nat.cast_one, MvPowerSeries.coeff_one]
      exact if_congr (by simp) rfl rfl
  induction e with
  | zero =>
    refine ⟨fun j hj0 _ ↦ ?_, ?_⟩
    · simpa [map_one] using hψ_zero 1 j hj0
    · simpa [map_one] using hψ_zero 1 (p ^ ℓ) hpℓ_pos
  | succ e ih =>
    have hsplit : A ^ (p ^ ℓ * (e + 1)) = A ^ (p ^ ℓ * e) * A ^ (p ^ ℓ) := by
      rw [Nat.mul_succ, pow_add]
    refine ⟨fun j hj0 hjlt ↦ ?_, ?_⟩
    · rw [hsplit, bivarHasseDerivY_mul]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
      rcases eq_or_ne ij.2 0 with h2 | h2
      · rw [ih.1 ij.1 (by omega) (by omega), zero_mul]
      · rw [hA1.1 ij.2 (by omega) (by omega), mul_zero]
    · rw [hsplit, bivarHasseDerivY_mul, Finset.sum_eq_add (p ^ ℓ, 0) (0, p ^ ℓ)]
      · rw [ih.2, bivarHasseDerivY_zero, bivarHasseDerivY_zero, hA1.2, mul_one,
          show (e + 1 - 1 : ℕ) = e by omega, Nat.cast_add, Nat.cast_one, map_add, map_one,
          add_mul, one_mul]
        rcases eq_or_ne e 0 with rfl | he0
        · simp
        · rw [mul_assoc, ← pow_add, show p ^ ℓ * (e - 1) + p ^ ℓ = p ^ ℓ * e by
            cases e with | zero => omega | succ e' => exact (Nat.mul_succ _ e').symm]
      · exact fun h ↦ hpℓ_pos.ne' (congrArg Prod.fst h)
      · rintro ij hij ⟨h1, h2⟩
        have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
        have hpos : 0 < ij.2 := by
          by_contra h0
          exact h1 (Prod.ext (by omega) (by omega))
        have hlt : ij.2 < p ^ ℓ := by
          by_contra hge
          exact h2 (Prod.ext (by omega) (by omega))
        rw [hA1.1 ij.2 hpos hlt, mul_zero]
      · exact fun h ↦ (h (HasAntidiagonal.mem_antidiagonal.mpr (add_zero _))).elim
      · exact fun h ↦ (h (HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))).elim

/-- Over any commutative ring of exponential characteristic `p`, the `p ^ ℓ`-th Hasse derivative in
`y` of `(y - φ(t)) ^ (p ^ ℓ * e) * Q` equals
`e * (y - φ(t)) ^ (p ^ ℓ * (e - 1)) * Q + (y - φ(t)) ^ (p ^ ℓ * e) * D_y^(p ^ ℓ) Q`. -/
theorem bivarHasseDerivY_pow_charP_mul {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (φ : R⟦X⟧) (Q : MvPowerSeries (Fin 2) R) (ℓ e : ℕ) :
    let A : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)
    bivarHasseDerivY (p ^ ℓ) (A ^ (p ^ ℓ * e) * Q) =
      MvPowerSeries.C (e : R) * A ^ (p ^ ℓ * (e - 1)) * Q +
        A ^ (p ^ ℓ * e) * bivarHasseDerivY (p ^ ℓ) Q := by
  intro A
  have hpℓ_pos : 0 < p ^ ℓ := pow_pos (Nat.pos_of_ne_zero (expChar_ne_zero R p)) ℓ
  obtain ⟨hA_low, hA_top⟩ := bivarHasseDerivY_X_one_sub_pow_charP p φ ℓ e
  rw [bivarHasseDerivY_mul, Finset.sum_eq_add (p ^ ℓ, 0) (0, p ^ ℓ)]
  · rw [hA_top, bivarHasseDerivY_zero, bivarHasseDerivY_zero]
  · intro h; exact hpℓ_pos.ne' (congrArg Prod.fst h)
  · rintro ij hij ⟨h1, h2⟩
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hij
    have hx1_pos : 0 < ij.1 := by
      by_contra h0; exact h2 (Prod.ext (by omega) (by omega))
    have hx1_lt : ij.1 < p ^ ℓ := by
      by_contra hge; exact h1 (Prod.ext (by omega) (by omega))
    rw [hA_low ij.1 hx1_pos hx1_lt, zero_mul]
  · exact fun h ↦ (h (HasAntidiagonal.mem_antidiagonal.mpr (add_zero _))).elim
  · exact fun h ↦ (h (HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))).elim

open scoped LaurentSeries in
/-- **Positive-characteristic Hasse-derivative diagonal extraction identity** (`CharP F p`,
`0 < p`) for a factored bivariate power series `P(t, y) = (y - φ(t)) ^ (p ^ ℓ * e) * Q(t, y)` in
`F⟦t, y⟧` with `Nat.Coprime p e`, `φ(0) = 0`, and `Q(0, 0) ≠ 0`:
`𝒟(y ^ (2 * p ^ ℓ) * D_y^{(p ^ ℓ)}(P)(t y, y) / (e * P(t y, y))) = φ ^ (p ^ ℓ)`. -/
theorem furstenberg_diagonal_charP {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) :
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ (2 * p ^ ℓ) *
          bivarBlowup (bivarHasseDerivY (p ^ ℓ) P)) /
        bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P)) = φ ^ (p ^ ℓ) := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp.ne'
  have : ExpChar F p := ExpChar.prime hp_prime
  have he : (e : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    intro hdvd
    have hg := Nat.dvd_gcd dvd_rfl hdvd
    rw [hpe.gcd_eq_one] at hg
    exact hp_prime.ne_one (Nat.dvd_one.mp hg)
  have he1 : 1 ≤ e := by
    rcases eq_or_ne e 0 with rfl | he0
    · simp at he
    · omega
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp
  have hDP : bivarHasseDerivY (p ^ ℓ) P =
      MvPowerSeries.C (e : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) *
          bivarHasseDerivY (p ^ ℓ) Q :=
    hfac ▸ bivarHasseDerivY_pow_charP_mul p φ Q ℓ e
  obtain ⟨V, _, _, S, _, _, _, hident, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz hpℓ_pos he1 he hφ0 rfl hQ0 hfac hDP
  have hden_ne : bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) ≠ 0 :=
    bivarToLaurent_C_mul_bivarBlowup_ne_zero he hφ0 hQ0 hfac
  have hdiv : bivarToLaurent (MvPowerSeries.X 1 ^ (2 * p ^ ℓ) *
      bivarBlowup (bivarHasseDerivY (p ^ ℓ) P)) /
        bivarToLaurent (MvPowerSeries.C (e : F) * bivarBlowup P) = bivarToLaurent S := by
    rw [hident, map_mul, mul_div_cancel_right₀ _ hden_ne]
  rw [hdiv, laurentDiag_bivarToLaurent, hdiag, bivarDiag_pow_char_pow p (MvPowerSeries.X 1 * V) ℓ,
    hVdiag]

/-- Concrete check over the non-ring commutative semiring `ℕ`: `bivarHasseDerivY_mul` and
`bivarDiag_pow_char_pow` apply without ring negation. -/
private example (G H : MvPowerSeries (Fin 2) ℕ) :
    bivarHasseDerivY 2 (G * H) =
      ∑ ij ∈ antidiagonal 2, bivarHasseDerivY ij.1 G * bivarHasseDerivY ij.2 H ∧
    bivarDiag (G ^ (1 ^ 1)) = (bivarDiag G) ^ (1 ^ 1) :=
  ⟨bivarHasseDerivY_mul 2 G H, bivarDiag_pow_char_pow 1 G 1⟩

/-- Non-degenerate concrete check: diagonal extraction over `ℚ` on the quadratic
`P(t, y) = (y - t) * (1 + y)` (`φ = X`, non-constant unit cofactor `Q = 1 + y`, `e = 1`). -/
private example :
    let P : MvPowerSeries (Fin 2) ℚ :=
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1)
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ 2 * bivarBlowup (MvPowerSeries.pderiv 1 P)) /
        bivarToLaurent (MvPowerSeries.C (1 : ℚ) * bivarBlowup P)) =
      (_root_.PowerSeries.X : ℚ⟦X⟧) := by
  intro P
  have hfac : P = (MvPowerSeries.X 1 -
      (_root_.PowerSeries.X : ℚ⟦X⟧).toMvPowerSeries (0 : Fin 2)) ^ 1 *
      (1 + MvPowerSeries.X 1) := by
    simp [P, _root_.PowerSeries.toMvPowerSeries_X]
  exact furstenberg_diagonal (e := 1) (Q := 1 + MvPowerSeries.X 1) one_ne_zero
    _root_.PowerSeries.constantCoeff_X (by simp) hfac

/-- Non-degenerate concrete check: positive-characteristic diagonal extraction over any field of
characteristic `2` on `P(t, y) = (y - t) ^ 2 * (1 + y)` (`φ = X`, non-constant unit cofactor
`Q = 1 + y`, `p = 2`, `ℓ = 1`, `e = 1`). -/
private example (F : Type*) [Field F] [CharP F 2] :
    let P : MvPowerSeries (Fin 2) F :=
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) ^ 2 * (1 + MvPowerSeries.X 1)
    laurentDiag
      (bivarToLaurent (MvPowerSeries.X 1 ^ (2 * 2 ^ 1) * bivarBlowup (bivarHasseDerivY (2 ^ 1) P)) /
        bivarToLaurent (MvPowerSeries.C ((1 : ℕ) : F) * bivarBlowup P)) =
      (_root_.PowerSeries.X : F⟦X⟧) ^ (2 ^ 1) := by
  intro P
  have hfac : P = (MvPowerSeries.X 1 -
      (_root_.PowerSeries.X : F⟦X⟧).toMvPowerSeries (0 : Fin 2)) ^ (2 ^ 1 * 1) *
      (1 + MvPowerSeries.X 1) := by
    simp [P, _root_.PowerSeries.toMvPowerSeries_X]
  exact furstenberg_diagonal_charP (p := 2) (ℓ := 1) (e := 1) (Q := 1 + MvPowerSeries.X 1)
    (by decide) (by decide) _root_.PowerSeries.constantCoeff_X (by simp) hfac

end DiagonalExtraction

end Cslib.RingTheory.PowerSeries
