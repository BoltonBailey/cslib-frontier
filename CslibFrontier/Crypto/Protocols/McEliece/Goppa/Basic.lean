/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.ZMod.Two

/-!
# Binary Goppa Codes: Algebraic Definition and Syndrome-Derivative Identity

This module defines classical binary Goppa codes `Γ(L, g)` over an arbitrary field `F` of
characteristic `2` (`[Field F] [CharP F 2]`) with evaluation support `L : Fin n ↪ F` disjoint from
the roots of a nonzero Goppa polynomial `g ∈ F[X]` [MacWilliamsSloane1977].

Rather than passing through rational functions, we define the modular inverse of each linear factor
`X - C (L i)` modulo `g` explicitly as
`invLinearMod P i := -C (g.eval (L i))⁻¹ * (g /ₘ (X - C (L i)))`.
By the polynomial remainder theorem (`g = (X - C α) * (g /ₘ (X - C α)) + C (g.eval α)`), this
polynomial satisfies `(X - C (L i)) * invLinearMod P i ≡ 1 (mod g)` and has degree strictly less
than `g.degree`. Consequently, the Goppa syndrome polynomial
`goppaSyndrome P c := ∑ i, C (zmodTwoHom F (c i)) * invLinearMod P i`
already has degree strictly less than `g.degree`, so the parity-check congruence
`g ∣ goppaSyndrome P c` is equivalent to exact polynomial vanishing `goppaSyndrome P c = 0`, and
`goppaCode P` is a `ZMod 2`-submodule of `Fin n → ZMod 2`.

For any binary word `c : Fin n → ZMod 2`, its error/codeword locator polynomial
`errorLocator P c := ∏_{c i ≠ 0} (X - C (L i))` is monic of degree `hammingNorm c`, has nonzero
formal derivative whenever `c ≠ 0` (by injectivity of `L`), and satisfies the key Goppa congruence
`g ∣ errorLocator P c * goppaSyndrome P c - derivative (errorLocator P c)`.

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.Goppa.GoppaParams`: evaluation support `L : Fin n ↪ F` and
  nonzero Goppa polynomial `g ∈ F[X]` avoiding `L`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.invLinearMod`: explicit inverse of `X - C (L i)` mod `g`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaSyndrome`: polynomial syndrome `∑ c_i / (X - L_i)`
  modulo `g`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.goppaCode`: the binary Goppa code `Γ(L, g)` as a
  `Submodule (ZMod 2) (Fin n → ZMod 2)`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.errorLocator`: monic locator polynomial
  `∏_{c i ≠ 0} (X - C (L i))`.

## Main results

* `Cslib.Crypto.Protocols.McEliece.Goppa.mul_invLinearMod_sub_one_dvd`:
  `(X - C (L i)) * invLinearMod P i ≡ 1 (mod g)`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.degree_goppaSyndrome_lt`,
  `Cslib.Crypto.Protocols.McEliece.Goppa.poly_dvd_goppaSyndrome_iff`: exact equivalence between
  congruence modulo `g` and vanishing of `goppaSyndrome P c`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.poly_dvd_errorLocator_mul_syndrome_sub_derivative`:
  `g ∣ errorLocator P c * goppaSyndrome P c - derivative (errorLocator P c)`.
* `Cslib.Crypto.Protocols.McEliece.Goppa.poly_dvd_derivative_errorLocator`:
  every codeword `c ∈ goppaCode P` satisfies `g ∣ derivative (errorLocator P c)`.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Ch. 12, §3 (Goppa codes; internal page locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.McEliece.Goppa

open Polynomial Finset

/-! ### Goppa parameters and canonical `𝔽₂` embedding -/

/-- Parameters of a binary Goppa code `Γ(L, g)` of length `n` over a field `F`: distinct
evaluation points `L : Fin n ↪ F` and a nonzero Goppa polynomial `g ∈ F[X]` with no roots in `L`. -/
structure GoppaParams (F : Type*) [Field F] (n : ℕ) where
  /-- Distinct evaluation support `α₀, …, α_{n-1} ∈ F`. -/
  support : Fin n ↪ F
  /-- Nonzero Goppa polynomial `g ∈ F[X]`. -/
  poly : F[X]
  /-- The Goppa polynomial is nonzero. -/
  poly_ne_zero : poly ≠ 0
  /-- No evaluation point in `support` is a root of `poly`. -/
  eval_ne_zero : ∀ i : Fin n, poly.eval (support i) ≠ 0

/-- Canonical ring homomorphism embedding `ZMod 2` into any field `F` of characteristic `2`. -/
@[expose] def zmodTwoHom (F : Type*) [Field F] [CharP F 2] : ZMod 2 →+* F :=
  ZMod.castHom (dvd_refl 2) F

@[simp, scoped grind =]
theorem zmodTwoHom_zero (F : Type*) [Field F] [CharP F 2] : zmodTwoHom F 0 = 0 :=
  map_zero _

@[simp, scoped grind =]
theorem zmodTwoHom_one (F : Type*) [Field F] [CharP F 2] : zmodTwoHom F 1 = 1 :=
  map_one _

/-! ### Modular inverse of `(X - C (L i))` modulo `g` -/

section ModularInverse

variable {F : Type*} [Field F] {n : ℕ}

/-- Explicit canonical representative of `(X - C (P.support i))⁻¹ (mod P.poly)` of degree strictly
less than `P.poly.degree`. -/
@[expose] noncomputable def invLinearMod (P : GoppaParams F n) (i : Fin n) : F[X] :=
  -C (P.poly.eval (P.support i))⁻¹ * (P.poly /ₘ (X - C (P.support i)))

/-- `(X - C (L i)) * invLinearMod P i ≡ 1 (mod P.poly)`. -/
theorem mul_invLinearMod_sub_one_dvd (P : GoppaParams F n) (i : Fin n) :
    P.poly ∣ (X - C (P.support i)) * invLinearMod P i - 1 := by
  have hmod := Polynomial.modByMonic_add_div P.poly (X - C (P.support i))
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hmod
  have hlin : (X - C (P.support i)) * (P.poly /ₘ (X - C (P.support i))) =
      P.poly - C (P.poly.eval (P.support i)) := eq_sub_of_add_eq' hmod
  have hinv : C (P.poly.eval (P.support i))⁻¹ * C (P.poly.eval (P.support i)) = (1 : F[X]) := by
    rw [← map_mul, inv_mul_cancel₀ (P.eval_ne_zero i), map_one]
  refine ⟨-C (P.poly.eval (P.support i))⁻¹, ?_⟩
  unfold invLinearMod
  calc
    (X - C (P.support i)) * (-C (P.poly.eval (P.support i))⁻¹ *
        (P.poly /ₘ (X - C (P.support i)))) - 1
        = -C (P.poly.eval (P.support i))⁻¹ *
            ((X - C (P.support i)) * (P.poly /ₘ (X - C (P.support i)))) - 1 := by ring
    _ = -C (P.poly.eval (P.support i))⁻¹ * (P.poly - C (P.poly.eval (P.support i))) - 1 := by
          rw [hlin]
    _ = -C (P.poly.eval (P.support i))⁻¹ * P.poly +
          (C (P.poly.eval (P.support i))⁻¹ * C (P.poly.eval (P.support i)) - 1) := by ring
    _ = P.poly * -C (P.poly.eval (P.support i))⁻¹ := by
          rw [hinv]
          ring

/-- Every modular inverse representative `invLinearMod P i` has degree strictly less than
`P.poly.degree`. -/
theorem degree_invLinearMod_lt (P : GoppaParams F n) (i : Fin n) :
    (invLinearMod P i).degree < P.poly.degree := by
  set q := P.poly /ₘ (X - C (P.support i))
  by_cases hq : q = 0
  · simp only [invLinearMod, q, hq, mul_zero, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_eq_bot.not.mpr P.poly_ne_zero)
  · have hdeg_c : (-C (P.poly.eval (P.support i))⁻¹).degree = 0 := by
      rw [degree_neg, degree_C (inv_ne_zero (P.eval_ne_zero i))]
    have hdeg_inv : (invLinearMod P i).degree = q.degree := by
      unfold invLinearMod
      rw [degree_mul, hdeg_c, zero_add]
    have hmod := Polynomial.modByMonic_add_div P.poly (X - C (P.support i))
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hmod
    have hdeg_lin : ((X - C (P.support i)) * q).degree = 1 + q.degree := by
      rw [degree_mul, degree_X_sub_C]
    have hdeg_q_nonneg : (0 : WithBot ℕ) ≤ q.degree :=
      Polynomial.zero_le_degree_iff.mpr hq
    have hlt_add : (C (P.poly.eval (P.support i))).degree < ((X - C (P.support i)) * q).degree := by
      rw [degree_C (P.eval_ne_zero i), hdeg_lin]
      have h01 : (0 : WithBot ℕ) < 1 := by decide
      exact lt_of_lt_of_le h01 (le_add_of_nonneg_right hdeg_q_nonneg)
    have hdeg_poly : P.poly.degree = 1 + q.degree := by
      rw [← hmod, degree_add_eq_right_of_degree_lt hlt_add, hdeg_lin]
    rw [hdeg_inv, hdeg_poly]
    cases hqd : q.degree with
    | bot => exact absurd (Polynomial.degree_eq_bot.mp hqd) hq
    | coe d =>
      change (d : WithBot ℕ) < (1 : WithBot ℕ) + (d : WithBot ℕ)
      exact_mod_cast (show d < 1 + d by omega)

end ModularInverse

/-! ### Goppa syndrome polynomial and binary Goppa code `Γ(L, g)` -/

section GoppaCodeDef

variable {F : Type*} [Field F] [CharP F 2] {n : ℕ}

/-- The Goppa syndrome polynomial `∑ c_i / (X - α_i) (mod g)` represented directly in degree
`< g.degree`. -/
@[expose] noncomputable def goppaSyndrome (P : GoppaParams F n) (c : Fin n → ZMod 2) : F[X] :=
  ∑ i : Fin n, C (zmodTwoHom F (c i)) * invLinearMod P i

@[simp, scoped grind =]
theorem goppaSyndrome_zero (P : GoppaParams F n) : goppaSyndrome P 0 = 0 := by
  simp only [goppaSyndrome, Pi.zero_apply, map_zero, zero_mul, sum_const_zero]

@[simp, scoped grind =]
theorem goppaSyndrome_add (P : GoppaParams F n) (c₁ c₂ : Fin n → ZMod 2) :
    goppaSyndrome P (c₁ + c₂) = goppaSyndrome P c₁ + goppaSyndrome P c₂ := by
  simp only [goppaSyndrome, Pi.add_apply, map_add, add_mul, sum_add_distrib]

theorem goppaSyndrome_smul (P : GoppaParams F n) (a : ZMod 2) (c : Fin n → ZMod 2) :
    goppaSyndrome P (a • c) = C (zmodTwoHom F a) * goppaSyndrome P c := by
  simp only [goppaSyndrome, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

/-- Every Goppa syndrome polynomial has degree strictly less than `P.poly.degree`. -/
theorem degree_goppaSyndrome_lt (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    (goppaSyndrome P c).degree < P.poly.degree := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (Polynomial.degree_eq_bot.not.mpr P.poly_ne_zero))]
  intro i _
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  have hle : (C (zmodTwoHom F (c i))).degree + (invLinearMod P i).degree ≤
      (invLinearMod P i).degree := by
    have hc : (C (zmodTwoHom F (c i))).degree ≤ 0 := Polynomial.degree_C_le
    simpa only [zero_add] using add_le_add hc (le_refl (invLinearMod P i).degree)
  exact hle.trans_lt (degree_invLinearMod_lt P i)

/-- Because `(goppaSyndrome P c).degree < P.poly.degree`, divisibility by `P.poly` is equivalent
to exact vanishing of `goppaSyndrome P c`. -/
theorem poly_dvd_goppaSyndrome_iff (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    P.poly ∣ goppaSyndrome P c ↔ goppaSyndrome P c = 0 := by
  constructor
  · intro hdvd
    by_contra hne
    have hle := Polynomial.degree_le_of_dvd hdvd hne
    exact not_lt_of_ge hle (degree_goppaSyndrome_lt P c)
  · intro hzero
    rw [hzero]
    exact dvd_zero _

/-- The binary Goppa code `Γ(L, g)` as a `ZMod 2`-submodule of `Fin n → ZMod 2`. -/
@[expose] noncomputable def goppaCode (P : GoppaParams F n) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {c | goppaSyndrome P c = 0}
  add_mem' {c₁ c₂} h₁ h₂ := by
    change goppaSyndrome P (c₁ + c₂) = 0
    rw [goppaSyndrome_add, h₁, h₂, add_zero]
  zero_mem' := goppaSyndrome_zero P
  smul_mem' a {c} hc := by
    change goppaSyndrome P (a • c) = 0
    rw [goppaSyndrome_smul, hc, mul_zero]

/-- Membership in `goppaCode P` is exact vanishing of `goppaSyndrome P c`. -/
@[simp, scoped grind =]
theorem mem_goppaCode (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    c ∈ goppaCode P ↔ goppaSyndrome P c = 0 := Iff.rfl

/-- Membership in `goppaCode P` is equivalent to `P.poly ∣ goppaSyndrome P c`. -/
theorem mem_goppaCode_iff_dvd (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    c ∈ goppaCode P ↔ P.poly ∣ goppaSyndrome P c :=
  (poly_dvd_goppaSyndrome_iff P c).symm

private theorem goppaSyndrome_eq_sum_filter (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    goppaSyndrome P c =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0), invLinearMod P i := by
  unfold goppaSyndrome
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => c i ≠ 0)]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ c i ≠ 0),
        C (zmodTwoHom F (c i)) * invLinearMod P i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hci : c i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
    rw [hci, zmodTwoHom_zero, map_zero, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hci : c i = 1 := ZMod.eq_one_of_ne_zero (Finset.mem_filter.mp hi).2
  rw [hci, zmodTwoHom_one, map_one, one_mul]

/-! ### Locator polynomial and the Goppa syndrome-derivative congruence -/

/-- Support-locator polynomial `σ_c(X) = ∏_{c i ≠ 0} (X - C (L i))` of a binary word `c`. -/
@[expose] noncomputable def errorLocator (P : GoppaParams F n) (c : Fin n → ZMod 2) : F[X] :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0), (X - C (P.support i))

omit [CharP F 2] in
/-- The locator polynomial is monic for every word `c`. -/
theorem errorLocator_monic (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    (errorLocator P c).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (P.support i)

omit [CharP F 2] in
/-- The locator polynomial is nonzero for every word `c`. -/
theorem errorLocator_ne_zero (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    errorLocator P c ≠ 0 :=
  (errorLocator_monic P c).ne_zero

omit [CharP F 2] in
private theorem natDegree_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → F) :
    (∏ i ∈ s, (X - C (f i))).natDegree = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Polynomial.natDegree_one, Finset.card_empty]
  | @insert a s ha ih =>
    have h1 : (X - C (f a) : F[X]) ≠ 0 := (Polynomial.monic_X_sub_C (f a)).ne_zero
    have h2 : (∏ i ∈ s, (X - C (f i))) ≠ 0 :=
      (Polynomial.monic_prod_of_monic s _ fun i _ => Polynomial.monic_X_sub_C (f i)).ne_zero
    rw [Finset.prod_insert ha, Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_sub_C, ih,
      Finset.card_insert_of_notMem ha, add_comm]

omit [CharP F 2] in
/-- The degree of the locator polynomial equals the Hamming weight `hammingNorm c`. -/
@[simp, scoped grind =]
theorem natDegree_errorLocator (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    (errorLocator P c).natDegree = hammingNorm c := by
  unfold errorLocator
  rw [natDegree_prod_X_sub_C]
  rfl

omit [CharP F 2] in
private theorem derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F) :
    derivative (∏ i ∈ s, (X - C (f i))) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (f j)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Polynomial.derivative_one, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha']

omit [CharP F 2] in
private theorem derivative_errorLocator_eq_sum (P : GoppaParams F n) (c : Fin n → ZMod 2) :
    derivative (errorLocator P c) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => c i ≠ 0),
        ∏ j ∈ (Finset.univ.filter (fun i : Fin n => c i ≠ 0)).erase i, (X - C (P.support j)) :=
  derivative_prod_X_sub_C _ _

omit [CharP F 2] in
private theorem eval_derivative_errorLocator_ne_zero (P : GoppaParams F n) {c : Fin n → ZMod 2}
    {i : Fin n} (hi : c i ≠ 0) :
    (derivative (errorLocator P c)).eval (P.support i) ≠ 0 := by
  set S := Finset.univ.filter (fun k : Fin n => c k ≠ 0)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [derivative_errorLocator_eq_sum]
  change (Polynomial.evalRingHom (P.support i))
      (∑ k ∈ S, ∏ j ∈ S.erase k, (X - C (P.support j))) ≠ 0
  rw [map_sum, Finset.sum_eq_single i]
  · change (∏ j ∈ S.erase i, (X - C (P.support j))).eval (P.support i) ≠ 0
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr fun heq => hne (P.support.injective heq.symm)
  · intro k hk hki
    change (∏ j ∈ S.erase k, (X - C (P.support j))).eval (P.support i) = 0
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, hiS⟩) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  · intro hnot
    exact absurd hiS hnot

omit [CharP F 2] in
/-- The formal derivative of `errorLocator P c` is nonzero for every nonzero binary word `c`. -/
theorem derivative_errorLocator_ne_zero (P : GoppaParams F n) {c : Fin n → ZMod 2} (hc : c ≠ 0) :
    derivative (errorLocator P c) ≠ 0 := by
  have hex : ∃ i : Fin n, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  obtain ⟨i, hi⟩ := hex
  intro hzero
  have hev := eval_derivative_errorLocator_ne_zero P hi
  rw [hzero, Polynomial.eval_zero] at hev
  exact hev rfl

/-- **Key Goppa syndrome-derivative congruence**:
`P.poly ∣ errorLocator P c * goppaSyndrome P c - derivative (errorLocator P c)`. -/
theorem poly_dvd_errorLocator_mul_syndrome_sub_derivative (P : GoppaParams F n)
    (c : Fin n → ZMod 2) :
    P.poly ∣ errorLocator P c * goppaSyndrome P c - derivative (errorLocator P c) := by
  set S := Finset.univ.filter (fun k : Fin n => c k ≠ 0)
  rw [goppaSyndrome_eq_sum_filter, derivative_errorLocator_eq_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have hprod : errorLocator P c =
      (∏ j ∈ S.erase i, (X - C (P.support j))) * (X - C (P.support i)) := by
    unfold errorLocator
    rw [mul_comm, Finset.mul_prod_erase S (fun j => X - C (P.support j)) hi]
  rw [hprod]
  have hfac :
      (∏ j ∈ S.erase i, (X - C (P.support j))) * (X - C (P.support i)) * invLinearMod P i -
          ∏ j ∈ S.erase i, (X - C (P.support j)) =
        (∏ j ∈ S.erase i, (X - C (P.support j))) *
          ((X - C (P.support i)) * invLinearMod P i - 1) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_right (mul_invLinearMod_sub_one_dvd P i) _

/-- Every codeword `c ∈ goppaCode P` satisfies `P.poly ∣ derivative (errorLocator P c)`. -/
theorem poly_dvd_derivative_errorLocator (P : GoppaParams F n) {c : Fin n → ZMod 2}
    (hc : c ∈ goppaCode P) :
    P.poly ∣ derivative (errorLocator P c) := by
  have h := poly_dvd_errorLocator_mul_syndrome_sub_derivative P c
  rw [(mem_goppaCode P c).mp hc, mul_zero, zero_sub] at h
  exact dvd_neg.mp h

end GoppaCodeDef

end Cslib.Crypto.Protocols.McEliece.Goppa
