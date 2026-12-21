/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.LinearCombination

/-!
# Flat polynomial extensions of the Boolean product

Over any commutative ring `K`, the product `∏ k : Fin m, c k` of `m` Boolean values is realized on
`{0, 1} ^ m` by the monomial `∏ k, X k`, whose Taylor expansion around a Boolean point `c` has
linear and higher-order noise terms. Following Section 3.4 (Lemma 7 and Equations (15)–(19),
pp. 15–16) of Ball, Podolskii, and Prior [BallPodolskiiPrior2026], this module constructs a
symmetric multivariate polynomial `flatProductPoly K d m` of total degree at most `m + 2 * d` that
agrees with the product on `{0, 1} ^ m` and is flat to order `d` around every Boolean point: all
shifted monomial coefficients of total degree `1, …, d` vanish.

The construction reuses the complementary integer parity-amplifying polynomial
`1 - Polynomial.parityAmplifier (d + 1)` and its `(X ^ 2 - X)`-adic base digits
`Polynomial.baseDigitByH` (`CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier`) to define
the univariate step polynomial `stepPoly`, forms the truncated product over exponent tuples summing
to at most `d` (`flatProductPoly`), shifts it via `MvPolynomial.shift`
(`CslibFrontier.Foundations.Data.MvPolynomial.Shift`), and homogenizes it to degree `m + 2 * d`
(`homogFlatProductPoly`).

## Main definitions

* `Cslib.Polynomial.FlatProductExtension.stepPoly`: the univariate degree-`(2 * d + 1)` flat step
  polynomial `(1 - Polynomial.parityAmplifier (d + 1)).map (Int.castRingHom K)`.
* `Cslib.Polynomial.FlatProductExtension.boundedExponents`: exponent tuples `Fin m → Fin (d + 1)`
  whose coordinate sum is at most `d`.
* `Cslib.Polynomial.FlatProductExtension.highDegreeExponents`: exponent vectors `ν : Fin m →₀ ℕ`
  with `d < |ν| ≤ D`.
* `Cslib.Polynomial.FlatProductExtension.flatProductPoly`: the symmetric flat product extension
  `P_m` of Equation (15).
* `Cslib.Polynomial.FlatProductExtension.homogFlatProductPoly`: the degree-`(m + 2 * d)`
  homogenization `P_m^h(z; y_1, …, y_m)` of Equation (18).

## Main results

* `Cslib.Polynomial.FlatProductExtension.X_pow_dvd_stepPoly`,
  `Cslib.Polynomial.FlatProductExtension.one_sub_X_pow_dvd_one_sub_stepPoly`,
  `Cslib.Polynomial.FlatProductExtension.eval_stepPoly_zero`,
  `Cslib.Polynomial.FlatProductExtension.eval_stepPoly_one`,
  `Cslib.Polynomial.FlatProductExtension.natDegree_stepPoly_le`,
  `Cslib.Polynomial.FlatProductExtension.coeff_stepPoly_comp_shift`: divisibility, endpoints,
  degree bound, and order-`d` flatness of `stepPoly` around `0` and `1` (Equation (17)).
* `Cslib.Polynomial.FlatProductExtension.stepPoly_eq_sum_baseDigit`: exact `(X ^ 2 - X)`-adic
  expansion of `stepPoly` via `Polynomial.baseDigitByH`.
* `Cslib.Polynomial.FlatProductExtension.totalDegree_flatProductPoly_le`,
  `Cslib.Polynomial.FlatProductExtension.rename_flatProductPoly`,
  `Cslib.Polynomial.FlatProductExtension.flatProductPoly_shift_coeff`: **Lemma 7** (Equation (16)),
  establishing degree bound `m + 2 * d`, permutation symmetry, and order-`d` flatness at every
  Boolean point under `MvPolynomial.shift`.
* `Cslib.Polynomial.FlatProductExtension.homogFlatProductPoly_isHomogeneous`,
  `Cslib.Polynomial.FlatProductExtension.homogFlatProductPoly_shift_eq`: homogeneity of degree
  `m + 2 * d` and the exact shifted homogenization identity (**Equation (19)**).

## References

* [M. Ball, V. Podolskii, M. Prior, *Quasipolynomial-size Private Simultaneous Messages, Improved
  PIR and LDC*][BallPodolskiiPrior2026], Section 3.4, Lemma 7 and Equations (15)–(19) (pp. 15–16).
-/

@[expose] public section

open scoped Polynomial

namespace Cslib.Polynomial.FlatProductExtension

open Finset Cslib.BitString

/-! ### Univariate flat step polynomial via `Polynomial.parityAmplifier` -/

section Univariate

variable (K : Type*) [CommRing K]

/-- The univariate step polynomial of order `d` over `K`, defined via the complementary
parity-amplifying polynomial `(1 - Polynomial.parityAmplifier (d + 1)).map (Int.castRingHom K)`
(Section 3.4, Equation (17), p. 15). -/
noncomputable def stepPoly (d : ℕ) : K[X] :=
  (1 - Polynomial.parityAmplifier (d + 1)).map (Int.castRingHom K)

variable {K}

/-- `stepPoly K 0 = X`. -/
@[simp, scoped grind =] theorem stepPoly_zero : stepPoly K 0 = Polynomial.X := by
  simp [stepPoly, Polynomial.parityAmplifier_one]

/-- `X ^ (d + 1)` divides `stepPoly K d`. -/
theorem X_pow_dvd_stepPoly (d : ℕ) : Polynomial.X ^ (d + 1) ∣ stepPoly K d := by
  simpa [stepPoly] using
    map_dvd (Polynomial.mapRingHom (Int.castRingHom K))
      (Polynomial.X_pow_dvd_one_sub_parityAmplifier (Nat.succ_pos d))

/-- `(1 - X) ^ (d + 1)` divides `1 - stepPoly K d`. -/
theorem one_sub_X_pow_dvd_one_sub_stepPoly (d : ℕ) :
    (1 - Polynomial.X) ^ (d + 1) ∣ (1 - stepPoly K d) := by
  have h1 : 1 - stepPoly K d = (Polynomial.parityAmplifier (d + 1)).map (Int.castRingHom K) := by
    simp [stepPoly]
  rw [h1]
  simpa using map_dvd (Polynomial.mapRingHom (Int.castRingHom K))
    (Polynomial.one_sub_X_pow_dvd_parityAmplifier (d + 1))

/-- `(stepPoly K d).eval 0 = 0`. -/
@[simp, scoped grind =] theorem eval_stepPoly_zero (d : ℕ) : (stepPoly K d).eval 0 = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_stepPoly (K := K) d
  simp [hq]

/-- `(stepPoly K d).eval 1 = 1`. -/
@[simp, scoped grind =] theorem eval_stepPoly_one (d : ℕ) : (stepPoly K d).eval 1 = 1 := by
  obtain ⟨q, hq⟩ := one_sub_X_pow_dvd_one_sub_stepPoly (K := K) d
  have h := congrArg (Polynomial.eval (1 : K)) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, sub_self, zero_pow (Nat.succ_ne_zero d), zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- The degree of `stepPoly K d` is at most `2 * d + 1`. -/
theorem natDegree_stepPoly_le (d : ℕ) : (stepPoly K d).natDegree ≤ 2 * d + 1 := by
  have h1 : (1 - Polynomial.parityAmplifier (d + 1)).natDegree ≤ 2 * d + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans <|
      max_le (by simp) ((Polynomial.natDegree_parityAmplifier_le (d + 1)).trans (by omega))
  exact Polynomial.natDegree_map_le.trans h1

/-- Equation (17) in divisibility form: for every Boolean `c`,
`X ^ (d + 1)` divides `(stepPoly K d).comp (X + C (bitVal K c)) - C (bitVal K c)`. -/
private theorem X_pow_dvd_stepPoly_comp_shift_sub (d : ℕ) (c : Bool) :
    Polynomial.X ^ (d + 1) ∣
      (stepPoly K d).comp (Polynomial.X + Polynomial.C (bitVal K c)) -
        Polynomial.C (bitVal K c) := by
  cases c with
  | false =>
    simpa [bitVal] using X_pow_dvd_stepPoly (K := K) d
  | true =>
    obtain ⟨q, hq⟩ := one_sub_X_pow_dvd_one_sub_stepPoly (K := K) d
    have hcomp := congrArg (fun p : K[X] => p.comp (Polynomial.X + 1)) hq
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.X_comp, sub_add_cancel_right] at hcomp
    refine ⟨-((-1 : K[X]) ^ (d + 1) * q.comp (Polynomial.X + 1)), ?_⟩
    have hneg : (-Polynomial.X : K[X]) ^ (d + 1) =
        (-1 : K[X]) ^ (d + 1) * Polynomial.X ^ (d + 1) := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg] at hcomp
    have hsub : (stepPoly K d).comp (Polynomial.X + Polynomial.C (bitVal K true)) -
        Polynomial.C (bitVal K true) = -(1 - (stepPoly K d).comp (Polynomial.X + 1)) := by
      simp only [bitVal_true, map_one]
      ring
    rw [hsub, hcomp]
    ring

/-- Equation (17) in coefficient form: `(stepPoly K d).comp (X + C (bitVal K c))` has constant
term `bitVal K c` and zero coefficients in degrees `1, …, d`. -/
theorem coeff_stepPoly_comp_shift (d : ℕ) (c : Bool) :
    ((stepPoly K d).comp (Polynomial.X + Polynomial.C (bitVal K c))).coeff 0 = bitVal K c ∧
      ∀ k : ℕ, 0 < k → k ≤ d →
        ((stepPoly K d).comp (Polynomial.X + Polynomial.C (bitVal K c))).coeff k = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_stepPoly_comp_shift_sub (K := K) d c
  have h0 : ((stepPoly K d).comp (Polynomial.X + Polynomial.C (bitVal K c)) -
      Polynomial.C (bitVal K c)).coeff 0 = 0 := by
    rw [hq, Polynomial.coeff_X_pow_mul']
    simp
  refine ⟨?_, fun k hk0 hkd => ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero] at h0
    exact sub_eq_zero.mp h0
  · have hk : ((stepPoly K d).comp (Polynomial.X + Polynomial.C (bitVal K c)) -
        Polynomial.C (bitVal K c)).coeff k = 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [show ¬ (d + 1 ≤ k) by omega]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (fun h => (hk0.ne' h).elim),
      sub_zero] at hk
    exact hk

/-- Exact `(X ^ 2 - X)`-adic expansion of `stepPoly K d` via `Polynomial.baseDigitByH`
(Section 3.4, p. 15). -/
theorem stepPoly_eq_sum_baseDigit (d : ℕ) :
    stepPoly K d = ∑ e : Fin (d + 1),
      (Polynomial.C
          ((Polynomial.baseDigitByH (1 - Polynomial.parityAmplifier (d + 1)) e).coeff 0 : K) +
        Polynomial.C
          ((Polynomial.baseDigitByH (1 - Polynomial.parityAmplifier (d + 1)) e).coeff 1 : K) *
          Polynomial.X) * (Polynomial.X ^ 2 - Polynomial.X) ^ (e : ℕ) := by
  set P : ℤ[X] := 1 - Polynomial.parityAmplifier (d + 1)
  have hdeg : P.natDegree < 2 * (d + 1) := by
    have h1 : P.natDegree ≤ 2 * d + 1 :=
      (Polynomial.natDegree_sub_le _ _).trans <|
        max_le (by simp) ((Polynomial.natDegree_parityAmplifier_le (d + 1)).trans (by omega))
    omega
  have hZ : P = ∑ e ∈ Finset.range (d + 1),
      (Polynomial.C ((Polynomial.baseDigitByH P e).coeff 0) +
        Polynomial.C ((Polynomial.baseDigitByH P e).coeff 1) * Polynomial.X) *
        Polynomial.hPoly ^ e := by
    have hdiv := Polynomial.eq_sum_baseDigitByH_add_iterDivByH P (d + 1)
    rw [Polynomial.iterDivByH_eq_zero_of_natDegree_lt (Or.inr hdeg), zero_mul, add_zero] at hdiv
    refine hdiv.trans (Finset.sum_congr rfl fun e _ => ?_)
    have hlin :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (Polynomial.natDegree_baseDigitByH_le P e)
    rw [add_comm] at hlin
    conv_lhs => rw [hlin]
  rw [stepPoly]
  change Polynomial.map (Int.castRingHom K) P = _
  conv_lhs => rw [hZ]
  rw [Fin.sum_univ_eq_sum_range (fun e : ℕ =>
    (Polynomial.C ((Polynomial.baseDigitByH P e).coeff 0 : K) +
      Polynomial.C ((Polynomial.baseDigitByH P e).coeff 1 : K) * Polynomial.X) *
      (Polynomial.X ^ 2 - Polynomial.X) ^ e) (d + 1)]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.hPoly, Int.coe_castRingHom]

end Univariate

/-! ### Multivariate flat product extension (Lemma 7, Equations (15)–(16)) -/

section Multivariate

/-- Exponent tuples `e : Fin m → Fin (d + 1)` whose coordinate sum is at most `d`. -/
def boundedExponents (m d : ℕ) : Finset (Fin m → Fin (d + 1)) :=
  Finset.univ.filter fun e => ∑ k : Fin m, (e k : ℕ) ≤ d

/-- Exponent vectors `ν : Fin m →₀ ℕ` with `d < |ν| ≤ D`. -/
noncomputable def highDegreeExponents (m d D : ℕ) : Finset (Fin m →₀ ℕ) :=
  ((Finset.univ : Finset (Fin m → Fin (D + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun k => (f k : ℕ)).filter
    fun ν => d < ν.sum (fun _ e => e) ∧ ν.sum (fun _ e => e) ≤ D

/-- Membership characterization of `boundedExponents`. -/
@[simp, scoped grind =] theorem mem_boundedExponents {m d : ℕ} {e : Fin m → Fin (d + 1)} :
    e ∈ boundedExponents m d ↔ ∑ k : Fin m, (e k : ℕ) ≤ d := by
  simp [boundedExponents]

/-- Membership characterization of `highDegreeExponents`. -/
@[simp, scoped grind =] theorem mem_highDegreeExponents {m d D : ℕ} {ν : Fin m →₀ ℕ} :
    ν ∈ highDegreeExponents m d D ↔
      d < ν.sum (fun _ e => e) ∧ ν.sum (fun _ e => e) ≤ D := by
  simp only [highDegreeExponents, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro ⟨_, hle⟩
  refine ⟨fun k => ⟨ν k, Nat.lt_succ_of_le ?_⟩, ?_⟩
  · by_cases hk : k ∈ ν.support
    · exact (Finset.single_le_sum (f := fun i => ν i) (fun _ _ => Nat.zero_le _) hk).trans hle
    · simp [Finsupp.notMem_support_iff.mp hk]
  · ext k
    rfl

variable (K : Type*) [CommRing K]

/-- The symmetric flat product extension `P_m(X_1, …, X_m)` of Equation (15) (Lemma 7, p. 15). -/
noncomputable def flatProductPoly (d m : ℕ) : MvPolynomial (Fin m) K :=
  ∑ e ∈ boundedExponents m d,
    ∏ k : Fin m,
      (MvPolynomial.C
          ((Polynomial.baseDigitByH
            (1 - Polynomial.parityAmplifier (d + 1)) (e k)).coeff 0 : K) +
        MvPolynomial.C
          ((Polynomial.baseDigitByH
            (1 - Polynomial.parityAmplifier (d + 1)) (e k)).coeff 1 : K) *
          MvPolynomial.X k) *
        (MvPolynomial.X k ^ 2 - MvPolynomial.X k) ^ (e k : ℕ)

variable {K}

/-- A multivariate polynomial has minimum monomial degree at least `r` when every coefficient at
an exponent vector of total degree `< r` vanishes. -/
private def MinDegreeGe {σ : Type*} (r : ℕ) (p : MvPolynomial σ K) : Prop :=
  ∀ ν : σ →₀ ℕ, ν.sum (fun _ e => e) < r → p.coeff ν = 0

private theorem minDegreeGe_of_zero {σ : Type*} (p : MvPolynomial σ K) :
    MinDegreeGe 0 p := fun _ h => (Nat.not_lt_zero _ h).elim

private theorem minDegreeGe_mono {σ : Type*} {r s : ℕ} {p : MvPolynomial σ K}
    (hrs : r ≤ s) (hp : MinDegreeGe s p) : MinDegreeGe r p :=
  fun ν hν => hp ν (lt_of_lt_of_le hν hrs)

private theorem coeff_sub_apply {σ : Type*} (p q : MvPolynomial σ K) (ν : σ →₀ ℕ) :
    (p - q).coeff ν = p.coeff ν - q.coeff ν := by
  simp [AddMonoidAlgebra.coeff_sub]

private theorem minDegreeGe_sub {σ : Type*} {r : ℕ} {p q : MvPolynomial σ K}
    (hp : MinDegreeGe r p) (hq : MinDegreeGe r q) : MinDegreeGe r (p - q) :=
  fun ν hν => by rw [coeff_sub_apply, hp ν hν, hq ν hν, sub_zero]

private theorem minDegreeGe_sum {σ α : Type*} {s : Finset α} {r : ℕ} {f : α → MvPolynomial σ K}
    (hf : ∀ a ∈ s, MinDegreeGe r (f a)) : MinDegreeGe r (∑ a ∈ s, f a) :=
  fun ν hν => by
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun a ha => hf a ha ν hν

private theorem minDegreeGe_mul {σ : Type*} {r s : ℕ} {p q : MvPolynomial σ K}
    (hp : MinDegreeGe r p) (hq : MinDegreeGe s q) : MinDegreeGe (r + s) (p * q) := by
  classical
  intro ν hν
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) = ν.sum (fun _ e => e) := by
    rw [← Finset.mem_antidiagonal.mp hx]
    exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
  by_cases h1 : x.1.sum (fun _ e => e) < r
  · rw [hp x.1 h1, zero_mul]
  · have h2 : x.2.sum (fun _ e => e) < s := by omega
    rw [hq x.2 h2, mul_zero]

private theorem minDegreeGe_X {σ : Type*} (i : σ) :
    MinDegreeGe (K := K) 1 (MvPolynomial.X i) := by
  intro ν hν
  have hν0 : ν = 0 := by
    ext j
    by_contra hj
    have hle : ν j ≤ ν.sum (fun _ e => e) :=
      Finset.single_le_sum (f := fun a => ν a) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hj)
    have hpos : 0 < ν j := Nat.pos_of_ne_zero hj
    omega
  subst hν0
  have hne : Finsupp.single i 1 ≠ (0 : σ →₀ ℕ) := fun h => by
    have := DFunLike.congr_fun h i; simp at this
  classical
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right fun h => (hne h.symm).elim]

private theorem minDegreeGe_pow {σ : Type*} {r : ℕ} {p : MvPolynomial σ K}
    (hp : MinDegreeGe r p) (n : ℕ) : MinDegreeGe (n * r) (p ^ n) := by
  induction n with
  | zero => simpa using minDegreeGe_of_zero (1 : MvPolynomial σ K)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact minDegreeGe_mul ih hp

private theorem minDegreeGe_prod {σ α : Type*} (s : Finset α) {r : α → ℕ}
    {f : α → MvPolynomial σ K} (hf : ∀ a ∈ s, MinDegreeGe (r a) (f a)) :
    MinDegreeGe (∑ a ∈ s, r a) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using minDegreeGe_of_zero (1 : MvPolynomial σ K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact minDegreeGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Helper bound: each factor `(C a + C b * X k) * (X k ^ 2 - X k) ^ e` has degree at most
`1 + 2 * e`. -/
private theorem totalDegree_factor_le {σ : Type*} (a b : K) (k : σ) (e : ℕ) :
    ((MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X k) *
      (MvPolynomial.X k ^ 2 - MvPolynomial.X k) ^ e).totalDegree ≤ 1 + 2 * e := by
  have hlin : (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X k).totalDegree ≤ 1 := by
    total_degree
  have hq : ((MvPolynomial.X k ^ 2 - MvPolynomial.X k : MvPolynomial σ K) ^ e).totalDegree ≤
      2 * e := by
    total_degree
    rw [max_eq_left (by decide), mul_comm]
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hlin hq)

/-- **Lemma 7 (degree bound)**: `(flatProductPoly K d m).totalDegree ≤ m + 2 * d`. -/
theorem totalDegree_flatProductPoly_le (d m : ℕ) :
    (flatProductPoly K d m).totalDegree ≤ m + 2 * d := by
  unfold flatProductPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  have hsum : ∑ k : Fin m, (e k : ℕ) ≤ d := mem_boundedExponents.mp he
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => totalDegree_factor_le _ _ k (e k : ℕ)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.mul_sum]
  omega

/-- **Lemma 7 (symmetry)**: `flatProductPoly K d m` is invariant under every permutation of its
variables. -/
theorem rename_flatProductPoly (d m : ℕ) (σ : Equiv.Perm (Fin m)) :
    MvPolynomial.rename σ (flatProductPoly K d m) = flatProductPoly K d m := by
  unfold flatProductPoly
  rw [map_sum]
  refine Finset.sum_bij (fun e _ => fun k => e (σ.symm k)) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_boundedExponents] at he ⊢
    rwa [Equiv.sum_comp σ.symm (fun k => (e k : ℕ))]
  · intro e₁ _ e₂ _ h
    funext k
    have := congrFun h (σ k)
    simpa using this
  · intro e he
    refine ⟨fun k => e (σ k), ?_, ?_⟩
    · rw [mem_boundedExponents] at he ⊢
      rwa [Equiv.sum_comp σ (fun k => (e k : ℕ))]
    · funext k
      simp
  · intro e _
    rw [map_prod]
    refine (Equiv.prod_comp σ.symm _).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [map_pow, map_sub, map_add, map_mul]

/-- The shifted quadratic `(Z_k + c)^2 - (Z_k + c)` for a Boolean `c` has minimum degree `1`. -/
private theorem minDegreeGe_one_shift_quad {m : ℕ} (c : Bool) (k : Fin m) :
    MinDegreeGe (K := K) 1
      ((MvPolynomial.X k + MvPolynomial.C (bitVal K c)) ^ 2 -
        (MvPolynomial.X k + MvPolynomial.C (bitVal K c))) := by
  have hC : (MvPolynomial.C (bitVal K c) : MvPolynomial (Fin m) K) ^ 2 =
      MvPolynomial.C (bitVal K c) := by
    rw [← map_pow, bitVal_pow c (by decide)]
  have heq :
      (MvPolynomial.X k + MvPolynomial.C (bitVal K c) : MvPolynomial (Fin m) K) ^ 2 -
        (MvPolynomial.X k + MvPolynomial.C (bitVal K c)) =
      MvPolynomial.X k * (MvPolynomial.X k + 2 * MvPolynomial.C (bitVal K c) - 1) := by
    linear_combination hC
  rw [heq]
  simpa using minDegreeGe_mul (minDegreeGe_X (K := K) k) (minDegreeGe_of_zero _)

/-- The shifted step polynomial `φ(Z_k + c_k)` minus `c_k` has minimum degree `d + 1`. -/
private theorem minDegreeGe_stepPoly_shift_sub {d m : ℕ} (c : Bool) (k : Fin m) :
    MinDegreeGe (K := K) (d + 1)
      (Polynomial.aeval (MvPolynomial.X k + MvPolynomial.C (bitVal K c)) (stepPoly K d) -
        MvPolynomial.C (bitVal K c)) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_stepPoly_comp_shift_sub (K := K) d c
  have ha := congrArg (Polynomial.aeval (MvPolynomial.X k : MvPolynomial (Fin m) K)) hq
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_comp, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at ha
  rw [ha]
  simpa using minDegreeGe_mul (minDegreeGe_pow (minDegreeGe_X (K := K) k) (d + 1))
    (minDegreeGe_of_zero _)

/-- The full shifted product `∏ k, φ(Z_k + c_k)` minus `∏ k, c_k` has minimum degree `d + 1`. -/
private theorem minDegreeGe_prod_stepPoly_shift_sub (d m : ℕ) (c : Fin m → Bool) :
    MinDegreeGe (K := K) (d + 1)
      ((∏ k : Fin m,
          Polynomial.aeval (MvPolynomial.X k + MvPolynomial.C (bitVal K (c k))) (stepPoly K d)) -
        MvPolynomial.C (∏ k : Fin m, bitVal K (c k))) := by
  let a : Fin m → MvPolynomial (Fin m) K := fun k => MvPolynomial.C (bitVal K (c k))
  let δ : Fin m → MvPolynomial (Fin m) K := fun k =>
    Polynomial.aeval (MvPolynomial.X k + a k) (stepPoly K d) - a k
  have hprod : (∏ k : Fin m, Polynomial.aeval (MvPolynomial.X k + a k) (stepPoly K d)) =
      ∏ k : Fin m, (a k + δ k) := Finset.prod_congr rfl fun k _ => by dsimp only [δ]; ring
  have hsub : (∏ k : Fin m, (a k + δ k)) - MvPolynomial.C (∏ k : Fin m, bitVal K (c k)) =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset.erase Finset.univ,
        (∏ k ∈ t, a k) * ∏ k ∈ Finset.univ \ t, δ k := by
    rw [Finset.prod_add, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl)]
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, a, map_prod]
    ring
  change MinDegreeGe (d + 1) ((∏ k : Fin m, Polynomial.aeval (MvPolynomial.X k + a k)
    (stepPoly K d)) - MvPolynomial.C (∏ k : Fin m, bitVal K (c k)))
  rw [hprod, hsub]
  refine minDegreeGe_sum fun t ht => ?_
  have hnonempty : (Finset.univ \ t).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    (Finset.mem_erase.mp ht).1 (Finset.eq_univ_of_forall fun k => hsub (Finset.mem_univ k))
  have hge : d + 1 ≤ ∑ _k ∈ Finset.univ \ t, (d + 1) := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr hnonempty)
  simpa using minDegreeGe_mul (minDegreeGe_of_zero _)
    (minDegreeGe_mono hge (minDegreeGe_prod _ fun k _ => minDegreeGe_stepPoly_shift_sub (c k) k))

/-- Shifted flat product minus the Boolean product has minimum degree `d + 1`. -/
private theorem shift_flatProductPoly_sub_const_coeff_eq_zero (d m : ℕ) (c : Fin m → Bool)
    {ν : Fin m →₀ ℕ} (hν : ν.sum (fun _ e => e) ≤ d) :
    (MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m) -
        MvPolynomial.C (∏ k : Fin m, bitVal K (c k))).coeff ν = 0 := by
  let z : Fin m → MvPolynomial (Fin m) K :=
    fun k => MvPolynomial.X k + MvPolynomial.C (bitVal K (c k))
  let term : Fin m → Fin (d + 1) → MvPolynomial (Fin m) K := fun k e =>
    (MvPolynomial.C
        ((Polynomial.baseDigitByH (1 - Polynomial.parityAmplifier (d + 1)) e).coeff 0 : K) +
      MvPolynomial.C
        ((Polynomial.baseDigitByH (1 - Polynomial.parityAmplifier (d + 1)) e).coeff 1 : K) *
        z k) * (z k ^ 2 - z k) ^ (e : ℕ)
  have hfull : (∏ k : Fin m, Polynomial.aeval (z k) (stepPoly K d)) =
      ∑ e : Fin m → Fin (d + 1), ∏ k : Fin m, term k (e k) := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [stepPoly_eq_sum_baseDigit (K := K) d, map_sum]
    refine Finset.sum_congr rfl fun e _ => by
      simp [term, map_add, map_mul, map_sub, map_pow]
  have hshift : MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m) =
      ∑ e ∈ boundedExponents m d, ∏ k : Fin m, term k (e k) := by
    unfold MvPolynomial.shift flatProductPoly
    simp [term, z, map_sum, map_prod, map_add, map_mul, map_sub, map_pow]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m → Fin (d + 1)))
    (fun e => ∑ k : Fin m, (e k : ℕ) ≤ d) (fun e => ∏ k : Fin m, term k (e k))
  have htail : MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m) -
        MvPolynomial.C (∏ k : Fin m, bitVal K (c k)) =
      ((∏ k : Fin m, Polynomial.aeval (z k) (stepPoly K d)) -
        MvPolynomial.C (∏ k : Fin m, bitVal K (c k))) -
      ∑ e ∈ Finset.univ.filter (fun e : Fin m → Fin (d + 1) => ¬ ∑ k : Fin m, (e k : ℕ) ≤ d),
        ∏ k : Fin m, term k (e k) := by
    rw [hfull, hshift]
    change (∑ e ∈ boundedExponents m d, ∏ k : Fin m, term k (e k)) + _ = _ at hpart
    linear_combination hpart
  have hdel : MinDegreeGe (K := K) (d + 1)
      (∑ e ∈ Finset.univ.filter (fun e : Fin m → Fin (d + 1) => ¬ ∑ k : Fin m, (e k : ℕ) ≤ d),
        ∏ k : Fin m, term k (e k)) :=
    minDegreeGe_sum fun e he => by
      have hgt : d + 1 ≤ ∑ k : Fin m, (e k : ℕ) := by
        have := (Finset.mem_filter.mp he).2; omega
      exact minDegreeGe_mono hgt (minDegreeGe_prod Finset.univ fun k _ => by
        simpa [term, z, Nat.mul_one] using minDegreeGe_mul (minDegreeGe_of_zero _)
          (minDegreeGe_pow (minDegreeGe_one_shift_quad (K := K) (c k) k) (e k : ℕ)))
  rw [htail]
  exact minDegreeGe_sub (minDegreeGe_prod_stepPoly_shift_sub d m c) hdel ν (Nat.lt_succ_of_le hν)

/-- **Lemma 7 (flatness at every Boolean point, Equation (16))**: for every `c : Fin m → Bool`,
`Q := MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m)` has constant term
`∏ k, bitVal K (c k)`, vanishes on all monomials of degree `1, …, d`, and has total degree at most
`m + 2 * d`. -/
theorem flatProductPoly_shift_coeff (d m : ℕ) (c : Fin m → Bool) :
    (MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m)).coeff 0 =
        ∏ k : Fin m, bitVal K (c k) ∧
      (∀ ν : Fin m →₀ ℕ, 0 < ν.sum (fun _ e => e) → ν.sum (fun _ e => e) ≤ d →
        (MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m)).coeff ν = 0) ∧
      (MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m)).totalDegree ≤
        m + 2 * d := by
  refine ⟨?_, fun ν hpos hle => ?_, ?_⟩
  · have h0 := shift_flatProductPoly_sub_const_coeff_eq_zero (K := K) d m c (ν := 0) (by simp)
    rw [coeff_sub_apply, MvPolynomial.coeff_zero_C] at h0
    exact sub_eq_zero.mp h0
  · have h := shift_flatProductPoly_sub_const_coeff_eq_zero (K := K) d m c hle
    have hne : ν ≠ 0 := fun h0 => by subst h0; simp at hpos
    rw [coeff_sub_apply, MvPolynomial.coeff_C, ite_eq_right fun h0 => (hne h0).elim,
      sub_zero] at h
    exact h
  · exact (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun k => by total_degree)
      (flatProductPoly K d m)).trans (totalDegree_flatProductPoly_le d m)

end Multivariate

/-! ### Homogenization (Equations (18)–(19)) -/

section Homogenization

variable (K : Type*) [CommRing K]

/-- The degree-`(m + 2 * d)` homogenized flat product extension `P_m^h(z; y_1, …, y_m)` of
Equation (18) (p. 16), with `none` representing `z` and `some k` representing `y_k`. -/
noncomputable def homogFlatProductPoly (d m : ℕ) : MvPolynomial (Option (Fin m)) K :=
  ∑ e ∈ boundedExponents m d,
    MvPolynomial.X none ^ (2 * (d - ∑ k : Fin m, (e k : ℕ))) *
      ∏ k : Fin m,
        (MvPolynomial.C
            ((Polynomial.baseDigitByH
              (1 - Polynomial.parityAmplifier (d + 1)) (e k)).coeff 0 : K) *
            MvPolynomial.X none +
          MvPolynomial.C
            ((Polynomial.baseDigitByH
              (1 - Polynomial.parityAmplifier (d + 1)) (e k)).coeff 1 : K) *
            MvPolynomial.X (some k)) *
        (MvPolynomial.X (some k) ^ 2 - MvPolynomial.X none * MvPolynomial.X (some k)) ^ (e k : ℕ)

variable {K}

/-- **Equation (18) homogeneity**: `homogFlatProductPoly K d m` is homogeneous of degree
`m + 2 * d`. -/
theorem homogFlatProductPoly_isHomogeneous (d m : ℕ) :
    (homogFlatProductPoly K d m).IsHomogeneous (m + 2 * d) := by
  unfold homogFlatProductPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hsum : ∑ k : Fin m, (e k : ℕ) ≤ d := mem_boundedExponents.mp he
  have hdeg : 2 * (d - ∑ k : Fin m, (e k : ℕ)) + ∑ k : Fin m, (1 + 2 * (e k : ℕ)) = m + 2 * d := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ← Finset.mul_sum]
    omega
  rw [← hdeg]
  refine MvPolynomial.IsHomogeneous.mul ?_ ?_
  · simpa using (MvPolynomial.isHomogeneous_X K (none : Option (Fin m))).pow
      (2 * (d - ∑ k : Fin m, (e k : ℕ)))
  · refine MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun k => 1 + 2 * (e k : ℕ)) fun k _ => ?_
    refine MvPolynomial.IsHomogeneous.mul ?_ ?_
    · refine MvPolynomial.IsHomogeneous.add ?_ ?_
      · simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K none)
      · simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X K (some k))
    · have hq : (MvPolynomial.X (some k) ^ 2 -
          MvPolynomial.X none * MvPolynomial.X (some k) :
          MvPolynomial (Option (Fin m)) K).IsHomogeneous 2 := by
        refine MvPolynomial.IsHomogeneous.sub ?_ ?_
        · simpa using (MvPolynomial.isHomogeneous_X K (some k)).pow 2
        · simpa using (MvPolynomial.isHomogeneous_X K none).mul
            (MvPolynomial.isHomogeneous_X K (some k))
      simpa [Nat.mul_comm] using hq.pow (e k : ℕ)

/-- Two degree-`D` homogeneous polynomials in `MvPolynomial (Option (Fin m)) K` that agree after
setting `X none ↦ 1` are equal. -/
private theorem eq_of_isHomogeneous_of_aeval_one {m D : ℕ} {P Q : MvPolynomial (Option (Fin m)) K}
    (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous D)
    (heq : MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X) P =
      MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X) Q) :
    P = Q := by
  let proj : (Option (Fin m) →₀ ℕ) → (Fin m →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm fun k => e (some k)
  have hwt : ∀ {R : MvPolynomial (Option (Fin m)) K} {e},
      R.IsHomogeneous D → R.coeff e ≠ 0 → e.sum (fun _ r => r) = D := fun hR hne => by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hR hne
  have hcoeff : ∀ (R : MvPolynomial (Option (Fin m)) K), R.IsHomogeneous D →
      ∀ d : Option (Fin m) →₀ ℕ, d.sum (fun _ r => r) = D →
        (MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X) R).coeff
          (proj d) = R.coeff d := by
    intro R hR d hd
    conv_lhs => rw [R.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ e ∈ R.support,
        (MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X)
          (MvPolynomial.monomial e (R.coeff e))).coeff (proj d) =
          if d = e then R.coeff e else 0 := fun e he => by
      have hmon : MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin m) K) MvPolynomial.X)
          (MvPolynomial.monomial e (R.coeff e)) = MvPolynomial.monomial (proj e) (R.coeff e) := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option,
          Option.elim'_none, one_pow, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rfl
      rw [hmon, MvPolynomial.coeff_monomial]
      refine if_congr ⟨fun hp => Finsupp.ext fun x => ?_, fun h => h ▸ rfl⟩ rfl rfl
      have heD := hwt hR (MvPolynomial.mem_support_iff.mp he)
      have hsome : ∀ k : Fin m, d (some k) = e (some k) := fun k => by
        simpa [proj] using congrArg (fun f : Fin m →₀ ℕ => f k) hp
      cases x with
      | some k => exact hsome k
      | none =>
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at heD hd
        have : ∑ k : Fin m, d (some k) = ∑ k : Fin m, e (some k) :=
          Finset.sum_congr rfl fun k _ => hsome k
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    exact ite_eq_left_iff.mpr fun h => (MvPolynomial.notMem_support_iff.mp h).symm
  ext d
  by_cases hd : d.sum (fun _ r => r) = D
  · rw [← hcoeff P hP d hd, ← hcoeff Q hQ d hd, heq]
  · rw [of_not_not (mt (hwt hP) hd), of_not_not (mt (hwt hQ) hd)]

/-- **Equation (19)**: substituting `z ↦ X none` and
`y_k ↦ X none * C (bitVal K (c k)) + X (some k)` into `homogFlatProductPoly K d m` yields
`z ^ (m + 2 * d) * ∏ k, c k` plus noise terms of `b`-degree strictly greater than `d` and at most
`m + 2 * d`, with coefficients given explicitly by
`(MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m)).coeff ν`. -/
theorem homogFlatProductPoly_shift_eq (d m : ℕ) (c : Fin m → Bool) :
    MvPolynomial.aeval
      (Option.elim' (MvPolynomial.X none)
        (fun k : Fin m => MvPolynomial.X none * MvPolynomial.C (bitVal K (c k)) +
          MvPolynomial.X (some k)))
      (homogFlatProductPoly K d m) =
    MvPolynomial.X none ^ (m + 2 * d) * MvPolynomial.C (∏ k : Fin m, bitVal K (c k)) +
      ∑ ν ∈ highDegreeExponents m d (m + 2 * d),
        MvPolynomial.C
          ((MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m)).coeff ν) *
          (∏ k : Fin m, MvPolynomial.X (some k) ^ ν k) *
          MvPolynomial.X none ^ (m + 2 * d - ν.sum (fun _ e => e)) := by
  let f : Option (Fin m) → MvPolynomial (Option (Fin m)) K :=
    Option.elim' (MvPolynomial.X none)
      (fun k => MvPolynomial.X none * MvPolynomial.C (bitVal K (c k)) + MvPolynomial.X (some k))
  let dehom : MvPolynomial (Option (Fin m)) K →ₐ[K] MvPolynomial (Fin m) K :=
    MvPolynomial.aeval (Option.elim' 1 MvPolynomial.X)
  set Q := MvPolynomial.shift (fun k => bitVal K (c k)) (flatProductPoly K d m)
  refine eq_of_isHomogeneous_of_aeval_one (D := m + 2 * d) ?_ ?_ (Eq.trans (b := Q) ?_ (Eq.symm ?_))
  · simpa only [one_mul] using (homogFlatProductPoly_isHomogeneous (K := K) d m).aeval f fun
      | none => MvPolynomial.isHomogeneous_X K none
      | some k => ((MvPolynomial.isHomogeneous_X K none).mul (MvPolynomial.isHomogeneous_C _ _)).add
          (MvPolynomial.isHomogeneous_X K (some k))
  · refine .add ?_ (.sum _ _ _ fun ν hν => ?_)
    · simpa only [add_zero, one_mul] using
        ((MvPolynomial.isHomogeneous_X K none).pow (m + 2 * d)).mul
          (MvPolynomial.isHomogeneous_C _ (∏ k : Fin m, bitVal K (c k)))
    · have hprod : (∏ k : Fin m, (MvPolynomial.X (some k) :
          MvPolynomial (Option (Fin m)) K) ^ ν k).IsHomogeneous (ν.sum (fun _ e => e)) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact .prod _ _ _ fun k _ => by simpa using (MvPolynomial.isHomogeneous_X K (some k)).pow _
      simpa only [zero_add, one_mul, Nat.add_sub_of_le (mem_highDegreeExponents.mp hν).2] using
        ((MvPolynomial.isHomogeneous_C _ (Q.coeff ν)).mul hprod).mul
          ((MvPolynomial.isHomogeneous_X K none).pow (m + 2 * d - ν.sum (fun _ e => e)))
  · change (dehom.comp (MvPolynomial.aeval f)) (homogFlatProductPoly K d m) = Q
    rw [show dehom.comp (MvPolynomial.aeval f) = MvPolynomial.aeval (fun x => dehom (f x)) from
      MvPolynomial.algHom_ext fun _ => by simp]
    simp [Q, MvPolynomial.shift, flatProductPoly, homogFlatProductPoly, dehom, f,
      MvPolynomial.algebraMap_eq, add_comm]
  · obtain ⟨h0, hflat, hdeg⟩ := flatProductPoly_shift_coeff (K := K) d m c
    have hsub : Q.support ⊆ insert 0 (highDegreeExponents m d (m + 2 * d)) := fun ν hν => by
      rw [Finset.mem_insert, mem_highDegreeExponents]
      by_cases hν0 : ν = 0
      · exact Or.inl hν0
      · refine Or.inr ⟨lt_of_not_ge fun hle => MvPolynomial.mem_support_iff.mp hν (hflat ν ?_ hle),
          (MvPolynomial.le_totalDegree hν).trans hdeg⟩
        refine Nat.pos_of_ne_zero fun h => hν0 (Finsupp.ext fun k => ?_)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_eq_zero_iff] at h
        exact h k (Finset.mem_univ k)
    have hnotmem : (0 : Fin m →₀ ℕ) ∉ highDegreeExponents m d (m + 2 * d) := by
      grind [Finsupp.sum_zero_index]
    have hsum : Q = ∑ ν ∈ insert 0 (highDegreeExponents m d (m + 2 * d)),
        MvPolynomial.monomial ν (Q.coeff ν) := by
      conv_lhs => rw [Q.as_sum]
      exact Finset.sum_subset hsub fun ν _ hν => by
        rw [MvPolynomial.notMem_support_iff.mp hν, map_zero]
    conv_rhs => rw [hsum, Finset.sum_insert hnotmem, h0]
    simp only [map_add, map_mul, map_pow, map_sum, map_prod, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Option.elim'_none, Option.elim'_some,
      one_pow, one_mul, mul_one, MvPolynomial.monomial_zero']
    congr 1
    exact Finset.sum_congr rfl fun ν _ => by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

end Homogenization

section Witnesses

-- Concrete non-vacuous witnesses over `ℤ` and `ZMod 17` exercising `stepPoly`, `flatProductPoly`,
-- `homogFlatProductPoly`, Lemma 7 (Eqs. (15)–(16)), Eqs. (18)–(19), and all `scoped grind` tags.
private example :
    stepPoly ℤ 1 = 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 ∧
      (Polynomial.X ^ 2 : ℤ[X]) ∣ stepPoly ℤ 1 ∧
      ((1 - Polynomial.X : ℤ[X]) ^ 2) ∣ (1 - stepPoly ℤ 1) := by
  refine ⟨?_, X_pow_dvd_stepPoly 1, one_sub_X_pow_dvd_one_sub_stepPoly 1⟩
  simp [stepPoly, Polynomial.parityAmplifier_two]
  ring

private example :
    (flatProductPoly ℤ 1 2).totalDegree ≤ 4 ∧
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (flatProductPoly ℤ 1 2) =
        flatProductPoly ℤ 1 2 ∧
      (MvPolynomial.shift (fun k => bitVal ℤ (![true, true] k))
        (flatProductPoly ℤ 1 2)).coeff 0 = 1 ∧
      (MvPolynomial.shift (fun k => bitVal ℤ (![true, false] k))
        (flatProductPoly ℤ 1 2)).coeff 0 = 0 ∧
      (MvPolynomial.shift (fun k => bitVal ℤ (![true, true] k))
        (flatProductPoly ℤ 1 2)).coeff (Finsupp.single 0 1) = 0 ∧
      (homogFlatProductPoly ℤ 1 2).IsHomogeneous 4 := by
  obtain ⟨h0_tt, hflat_tt, _⟩ := flatProductPoly_shift_coeff (K := ℤ) 1 2 ![true, true]
  obtain ⟨h0_tf, _, _⟩ := flatProductPoly_shift_coeff (K := ℤ) 1 2 ![true, false]
  refine ⟨totalDegree_flatProductPoly_le 1 2, rename_flatProductPoly 1 2 _, ?_, ?_, ?_,
    homogFlatProductPoly_isHomogeneous 1 2⟩
  · simpa [Fin.prod_univ_two, bitVal] using h0_tt
  · simpa [Fin.prod_univ_two, bitVal] using h0_tf
  · exact hflat_tt (Finsupp.single 0 1) (by simp) (by simp)

private example :
    let c : Fin 2 → Bool := ![true, true]
    (flatProductPoly (ZMod 17) 2 2).totalDegree ≤ 6 ∧
      (MvPolynomial.shift (fun k => bitVal (ZMod 17) (c k))
        (flatProductPoly (ZMod 17) 2 2)).coeff 0 = 1 ∧
      (MvPolynomial.shift (fun k => bitVal (ZMod 17) (c k))
        (flatProductPoly (ZMod 17) 2 2)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 ∧
      (homogFlatProductPoly (ZMod 17) 2 2).IsHomogeneous 6 ∧
      MvPolynomial.aeval
        (Option.elim' (MvPolynomial.X none)
          (fun k : Fin 2 =>
            MvPolynomial.X none * MvPolynomial.C (bitVal (ZMod 17) (c k)) +
              MvPolynomial.X (some k)))
        (homogFlatProductPoly (ZMod 17) 2 2) =
      MvPolynomial.X none ^ 6 * MvPolynomial.C 1 +
        ∑ ν ∈ highDegreeExponents 2 2 6,
          MvPolynomial.C
            ((MvPolynomial.shift (fun k => bitVal (ZMod 17) (c k))
              (flatProductPoly (ZMod 17) 2 2)).coeff ν) *
            (∏ k : Fin 2, MvPolynomial.X (some k) ^ ν k) *
            MvPolynomial.X none ^ (6 - ν.sum (fun _ e => e)) := by
  dsimp only
  obtain ⟨h0, hflat, _⟩ := flatProductPoly_shift_coeff (K := ZMod 17) 2 2 ![true, true]
  have h19 := homogFlatProductPoly_shift_eq (K := ZMod 17) 2 2 ![true, true]
  have hprod : (∏ k : Fin 2, bitVal (ZMod 17) (![true, true] k)) = 1 := by
    simp [Fin.prod_univ_two, bitVal]
  refine ⟨totalDegree_flatProductPoly_le 2 2, by simpa [hprod] using h0, ?_,
    homogFlatProductPoly_isHomogeneous 2 2, by simpa [hprod] using h19⟩
  exact hflat (Finsupp.single 0 1 + Finsupp.single 1 1)
    (by simp [Finsupp.sum_add_index']) (by simp [Finsupp.sum_add_index'])

private example {K : Type*} [CommRing K] (d : ℕ) (e : Fin 2 → Fin 2) (ν : Fin 2 →₀ ℕ) :
    stepPoly K 0 = Polynomial.X ∧
      (stepPoly K d).eval 0 = 0 ∧
      (stepPoly K d).eval 1 = 1 ∧
      (e ∈ boundedExponents 2 1 ↔ ∑ k : Fin 2, (e k : ℕ) ≤ 1) ∧
      (ν ∈ highDegreeExponents 2 1 4 ↔
        1 < ν.sum (fun _ r => r) ∧ ν.sum (fun _ r => r) ≤ 4) := by
  grind

private example (d : ℕ) : (stepPoly ℤ d).eval 0 = 0 ∧ (stepPoly ℤ d).eval 1 = 1 := by
  simp

end Witnesses

end Cslib.Polynomial.FlatProductExtension
