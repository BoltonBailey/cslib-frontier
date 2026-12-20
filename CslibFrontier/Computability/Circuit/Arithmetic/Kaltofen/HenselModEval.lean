/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.BivarSeries
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselPrep
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.PolyMulTransfer

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Arithmetic Circuit Evaluation in `(R[t]/(t^M))[Y] / (B)`

This module establishes the bivariate modular congruence relation $A_1 \equiv A_2 \pmod{(t^M, B)}$
in $(R[t])[Y]$, monic uniqueness and cancellation lemmas modulo $(t^M, B)$, the first-order
binomial expansion $(g + \delta)^e \equiv g^e + e g^{e-1}\delta \pmod{t^{2r}}$ for
$\delta \equiv 0 \pmod{t^r}$, and straight-line evaluation of an arbitrary arithmetic circuit
modulo $(t^M, B)$ using fast truncated bivariate multiplication and Barrett division.

## Main definitions

* `Cslib.Circuits.Arithmetic.BivarModEq`: congruence modulo the ideal $(t^M, B)$ in $(A[t])[Y]$.

## Main results

* `Cslib.Circuits.Arithmetic.bivarModEq_zero_of_deg_lt`: if $B$ is monic of $Y$-degree $D$ modulo
  $t^M$, $X$ has $Y$-degree $< D$ modulo $t^M$, and $X \equiv 0 \pmod{(t^M, B)}$, then
  $X \equiv 0 \pmod{t^M}$.
* `Cslib.Circuits.Arithmetic.coeff_eq_zero_of_mul_monic_eq_zero`: monic right-cancellation modulo
  $t^M$.
* `Cslib.Circuits.Arithmetic.pow_add_mod_two_mul`: first-order binomial expansion modulo $t^{2r}$.
* `Cslib.Circuits.Arithmetic.bivarModEq_of_mod_t_eq`: transports `BivarModEq` along moduli congruent
  modulo $t^M$.
* `Cslib.Circuits.Arithmetic.bivarMulMod_inSLP`: truncated bivariate multiplication followed by
  Barrett reduction modulo $(t^M, B)$ in an arithmetic SLP.
* `Cslib.Circuits.Arithmetic.evalCircuitMod_inSLP`: modular evaluation of `bivarHomLift α β f`
  modulo $(t^M, B)$ along a straight-line program of length $s$ in
  $O((s + m) \cdot M(D) \cdot M(M))$ arithmetic operations.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits
open scoped BigOperators

/-! ### Congruence modulo `(t^M, B)` in `(R[t])[Y]` and monic uniqueness -/

/-- Congruence `A₁ ≡ A₂ (mod (t^M, B))` in `Polynomial (Polynomial A)`. -/
@[expose] def BivarModEq {A : Type*} [Ring A] (M : ℕ)
    (B A₁ A₂ : Polynomial (Polynomial A)) : Prop :=
  ∃ Q : Polynomial (Polynomial A),
    ∀ j i, i < M → ((A₁ - A₂ - Q * B).coeff j).coeff i = 0

/-- Reflexivity of `BivarModEq`. -/
lemma bivarModEq_refl {A : Type*} [Ring A] (M : ℕ)
    (B P : Polynomial (Polynomial A)) : BivarModEq M B P P :=
  ⟨0, fun j i _ ↦ by simp⟩

/-- Symmetry of `BivarModEq`. -/
lemma bivarModEq_symm {A : Type*} [Ring A] {M : ℕ}
    {B P Q : Polynomial (Polynomial A)} (h : BivarModEq M B P Q) : BivarModEq M B Q P :=
  let ⟨W, hW⟩ := h
  ⟨-W, fun j i hi ↦ by
    rw [show Q - P - (-W) * B = -(P - Q - W * B) by
      rw [neg_mul W B]
      abel, Polynomial.coeff_neg, Polynomial.coeff_neg, hW j i hi, neg_zero]⟩

/-- Transitivity of `BivarModEq`. -/
lemma bivarModEq_trans {A : Type*} [Ring A] {M : ℕ}
    {B P Q R : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P Q) (h2 : BivarModEq M B Q R) : BivarModEq M B P R :=
  let ⟨W₁, hW₁⟩ := h1
  let ⟨W₂, hW₂⟩ := h2
  ⟨W₁ + W₂, fun j i hi ↦ by
    rw [show P - R - (W₁ + W₂) * B = (P - Q - W₁ * B) + (Q - R - W₂ * B) by
      rw [add_mul]
      abel, Polynomial.coeff_add, Polynomial.coeff_add, hW₁ j i hi, hW₂ j i hi, add_zero]⟩

/-- Agreement modulo `t^M` implies `BivarModEq M B`. -/
lemma bivarModEq_of_t_eq {A : Type*} [Ring A] {M : ℕ}
    {B P Q : Polynomial (Polynomial A)}
    (h : ∀ j i, i < M → (P.coeff j).coeff i = (Q.coeff j).coeff i) : BivarModEq M B P Q :=
  ⟨0, fun j i hi ↦ by simp [h j i hi]⟩

/-- Compatibility of `BivarModEq` with addition. -/
lemma bivarModEq_add {A : Type*} [Ring A] {M : ℕ}
    {B P₁ P₂ Q₁ Q₂ : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P₁ Q₁) (h2 : BivarModEq M B P₂ Q₂) :
    BivarModEq M B (P₁ + P₂) (Q₁ + Q₂) :=
  let ⟨W₁, hW₁⟩ := h1
  let ⟨W₂, hW₂⟩ := h2
  ⟨W₁ + W₂, fun j i hi ↦ by
    rw [show P₁ + P₂ - (Q₁ + Q₂) - (W₁ + W₂) * B = (P₁ - Q₁ - W₁ * B) + (P₂ - Q₂ - W₂ * B) by
      rw [add_mul]
      abel, Polynomial.coeff_add, Polynomial.coeff_add, hW₁ j i hi, hW₂ j i hi, add_zero]⟩

/-- Product of polynomials vanishing modulo `t^{M₁}` and `t^{M₂}` vanishes modulo `t^{M₁ + M₂}`. -/
lemma coeff_mul_t_eq_zero_add {A : Type*} [Semiring A] {M₁ M₂ : ℕ}
    {P Q : Polynomial (Polynomial A)}
    (hP : ∀ j i, i < M₁ → (P.coeff j).coeff i = 0)
    (hQ : ∀ j i, i < M₂ → (Q.coeff j).coeff i = 0)
    (j i : ℕ) (hi : i < M₁ + M₂) : ((P * Q).coeff j).coeff i = 0 := by
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, ← Finset.sum_product']
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have := Finset.mem_antidiagonal.mp (Finset.mem_product.mp hx).2
  by_cases h1 : x.2.1 < M₁
  · simp [hP x.1.1 x.2.1 h1]
  · simp [hQ x.1.2 x.2.2 (by omega)]

/-- Left vanishing modulo `t^M` is preserved under multiplication. -/
lemma coeff_mul_t_eq_zero_of_left {A : Type*} [Semiring A] {M : ℕ}
    {P Q : Polynomial (Polynomial A)} (hP : ∀ j i, i < M → (P.coeff j).coeff i = 0)
    (j i : ℕ) (hi : i < M) : ((P * Q).coeff j).coeff i = 0 :=
  coeff_mul_t_eq_zero_add hP (fun _ _ h ↦ absurd h (Nat.not_lt_zero _)) j i (by simpa using hi)

/-- Right vanishing modulo `t^M` is preserved under multiplication. -/
lemma coeff_mul_t_eq_zero_of_right {A : Type*} [Semiring A] {M : ℕ}
    {P Q : Polynomial (Polynomial A)} (hQ : ∀ j i, i < M → (Q.coeff j).coeff i = 0)
    (j i : ℕ) (hi : i < M) : ((P * Q).coeff j).coeff i = 0 :=
  coeff_mul_t_eq_zero_add (fun _ _ h ↦ absurd h (Nat.not_lt_zero _)) hQ j i (by simpa using hi)

/-- Compatibility of `BivarModEq` with multiplication. -/
lemma bivarModEq_mul {A : Type*} [CommRing A] {M : ℕ}
    {B P₁ P₂ Q₁ Q₂ : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P₁ Q₁) (h2 : BivarModEq M B P₂ Q₂) :
    BivarModEq M B (P₁ * P₂) (Q₁ * Q₂) :=
  let ⟨W₁, hW₁⟩ := h1
  let ⟨W₂, hW₂⟩ := h2
  ⟨W₁ * P₂ + Q₁ * W₂, fun j i hi ↦ by
    rw [show P₁ * P₂ - Q₁ * Q₂ - (W₁ * P₂ + Q₁ * W₂) * B =
      (P₁ - Q₁ - W₁ * B) * P₂ + Q₁ * (P₂ - Q₂ - W₂ * B) by ring]
    simp [coeff_mul_t_eq_zero_of_left hW₁ j i hi, coeff_mul_t_eq_zero_of_right hW₂ j i hi]⟩

private theorem coeff_eq_zero_of_mul_monic_eq_zero_of_ge {A : Type*} [CommRing A] {M D : ℕ}
    {B X : Polynomial (Polynomial A)}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB_mon : ∀ i < M, (B.coeff D).coeff i = if i = 0 then 1 else 0)
    (hXB : ∀ j ≥ D, ∀ i < M, ((X * B).coeff j).coeff i = 0) :
    ∀ j i, i < M → (X.coeff j).coeff i = 0 := by
  intro j i hi
  revert j
  induction i using Nat.strongRecOn with | ind i ih_i =>
  suffices ∀ d j, X.natDegree < j + d → (X.coeff j).coeff i = 0 from
    fun j ↦ this (X.natDegree + 1) j (by omega)
  intro d
  induction d with
  | zero =>
    exact fun j hj ↦ by simp [Polynomial.coeff_eq_zero_of_natDegree_lt (p := X) (n := j) (by omega)]
  | succ d ih_d =>
    intro j hj
    have h0 := hXB (j + D) (by omega) i hi
    simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, ← Finset.sum_product'] at h0
    rw [Finset.sum_eq_single ((j, D), (i, 0))] at h0
    · simpa [hB_mon 0 (by omega)] using h0
    · rintro ⟨⟨p, q⟩, ⟨u, v⟩⟩ hmem hne
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hmem
      by_cases hu : u < i
      · rw [ih_i u hu (by omega), zero_mul]
      · by_cases hq : q > D
        · rw [hB_deg q hq, Polynomial.coeff_zero, mul_zero]
        · rw [show u = i by omega, ih_d p (by grind), zero_mul]
    · simp

/-- If `B` is monic of `Y`-degree `D` mod `t^M`, `X` has `Y`-degree `< D` mod `t^M`, and
`X ≡ 0 (mod (t^M, B))`, then `X ≡ 0 (mod t^M)`. -/
theorem bivarModEq_zero_of_deg_lt {A : Type*} [CommRing A] {M D : ℕ}
    {B X : Polynomial (Polynomial A)}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB_mon : ∀ i < M, (B.coeff D).coeff i = if i = 0 then 1 else 0)
    (hX_deg : ∀ j ≥ D, ∀ i < M, (X.coeff j).coeff i = 0)
    (hmod : BivarModEq M B X 0) :
    ∀ j i, i < M → (X.coeff j).coeff i = 0 := by
  obtain ⟨Q, hQ⟩ := hmod
  have hQ_zero := coeff_eq_zero_of_mul_monic_eq_zero_of_ge hB_deg hB_mon fun j hj i hi ↦ by
    simpa [hX_deg j hj i hi] using hQ j i hi
  intro j i hi
  simpa [coeff_mul_t_eq_zero_of_left hQ_zero j i hi] using hQ j i hi

/-- Monic right-cancellation modulo `t^M`: if `B` is monic of `Y`-degree `D` mod `t^M` and
`X * B ≡ 0 (mod t^M)`, then `X ≡ 0 (mod t^M)`. -/
theorem coeff_eq_zero_of_mul_monic_eq_zero {A : Type*} [CommRing A] {M D : ℕ}
    {B X : Polynomial (Polynomial A)}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB_mon : ∀ i < M, (B.coeff D).coeff i = if i = 0 then 1 else 0)
    (hXB : ∀ j i, i < M → ((X * B).coeff j).coeff i = 0) :
    ∀ j i, i < M → (X.coeff j).coeff i = 0 :=
  coeff_eq_zero_of_mul_monic_eq_zero_of_ge hB_deg hB_mon fun j _ i hi ↦ hXB j i hi

/-- Congruence modulo `(t^M, B₁)` transports to `(t^M, B₂)` whenever `B₁ ≡ B₂ (mod t^M)`. -/
theorem bivarModEq_of_mod_t_eq {A : Type*} [CommRing A] {M : ℕ}
    {B₁ B₂ X Y : Polynomial (Polynomial A)}
    (hB : ∀ j i, i < M → ((B₁ - B₂).coeff j).coeff i = 0)
    (h : BivarModEq M B₁ X Y) : BivarModEq M B₂ X Y :=
  let ⟨W, hW⟩ := h
  ⟨W, fun j i hi ↦ by
    rw [show X - Y - W * B₂ = (X - Y - W * B₁) + W * (B₁ - B₂) by ring,
      Polynomial.coeff_add, Polynomial.coeff_add, hW j i hi,
      coeff_mul_t_eq_zero_of_right hB j i hi, add_zero]⟩

/-- First-order binomial expansion modulo `t^{2r}`: if `δ` vanishes modulo `t^r`, then for every
`e : ℕ`, `(g + δ)^e ≡ g^e + e * g^{e-1} * δ (mod t^{2r})`. -/
theorem pow_add_mod_two_mul {A : Type*} [CommRing A] {r : ℕ}
    (g δ : Polynomial (Polynomial A))
    (hδ : ∀ j i, i < r → (δ.coeff j).coeff i = 0) :
    ∀ e : ℕ, ∀ j i, i < 2 * r →
      (((g + δ) ^ e -
        (g ^ e + (e : Polynomial (Polynomial A)) * g ^ (e - 1) * δ)).coeff j).coeff i = 0
  | 0, _, _, _ => by simp
  | 1, _, _, _ => by simp
  | k + 2, j, i, hi => by
    have ih := pow_add_mod_two_mul g δ hδ (k + 1)
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl] at ih ⊢
    rw [show (g + δ) ^ (k + 2) -
          (g ^ (k + 2) + ((k + 2 : ℕ) : Polynomial (Polynomial A)) * g ^ (k + 1) * δ) =
        ((g + δ) ^ (k + 1) -
          (g ^ (k + 1) + ((k + 1 : ℕ) : Polynomial (Polynomial A)) * g ^ k * δ)) * (g + δ) +
          ((k + 1 : ℕ) : Polynomial (Polynomial A)) * g ^ k * (δ * δ) by
        push_cast
        ring,
      Polynomial.coeff_add, Polynomial.coeff_add, coeff_mul_t_eq_zero_of_left ih j i hi,
      coeff_mul_t_eq_zero_of_right (fun j' i' hi' ↦
        coeff_mul_t_eq_zero_add hδ hδ j' i' (by omega)) j i hi, add_zero]

/-- If `truncBivar M D P = P`, then `P.coeff j = 0` for all `j ≥ D`. -/
lemma coeff_eq_zero_of_truncBivar_eq {A : Type*} [Semiring A] {M D : ℕ}
    {P : Polynomial (Polynomial A)} (hP : truncBivar M D P = P) {j : ℕ} (hj : D ≤ j) :
    P.coeff j = 0 := by
  rw [← hP, coeff_truncBivar]
  simp [show ¬ j < D by omega]

/-- If `P` vanishes at `Y`-degrees `≥ D`, then `P - truncBivar M D P` vanishes modulo `t^M`. -/
lemma coeff_sub_truncBivar_eq_zero {A : Type*} [Ring A] {M D : ℕ}
    {P : Polynomial (Polynomial A)} (hP : ∀ j ≥ D, P.coeff j = 0) :
    ∀ j i, i < M → ((P - truncBivar M D P).coeff j).coeff i = 0 := fun j i hi ↦ by
  by_cases hj : j < D
  · simp [hj, hi]
  · simp [hj, hP j (by omega)]

/-- If `P` vanishes at degrees `≥ D₁` and `Q` vanishes at degrees `> D₂`, then `P * Q` vanishes
at degrees `≥ D₁ + D₂`. -/
lemma coeff_mul_eq_zero_of_ge_gt {A : Type*} [Semiring A] {D₁ D₂ : ℕ}
    {P Q : Polynomial A} (hP : ∀ j ≥ D₁, P.coeff j = 0) (hQ : ∀ j > D₂, Q.coeff j = 0)
    {j : ℕ} (hj : D₁ + D₂ ≤ j) : (P * Q).coeff j = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have := Finset.mem_antidiagonal.mp hpq
  by_cases h1 : pq.1 < D₁
  · rw [hQ pq.2 (by omega), mul_zero]
  · rw [hP pq.1 (by omega), zero_mul]

/-- Bridge from `barrettDivRem_inSLP` to `BivarModEq`: if `Q * B + Rem` agrees with `X` on
`Y`-degrees `< D + D` and `t`-degrees `< M`, with `deg_Y B ≤ D`, `deg_Y Q < D`, `deg_Y Rem < D`,
and `deg_Y X < D + D`, then `X ≡ Rem (mod (t^M, B))`. -/
private theorem bivarModEq_of_barrettDivRem {A : Type*} [CommRing A] {M D : ℕ}
    {B Q Rem X : Polynomial (Polynomial A)}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hQ_tr : truncBivar M D Q = Q)
    (hRem_tr : truncBivar M D Rem = Rem)
    (hX_deg : ∀ j ≥ D + D, X.coeff j = 0)
    (hdiv : truncBivar M (D + D) (Q * B + Rem) = truncBivar M (D + D) X) :
    BivarModEq M B X Rem := by
  refine ⟨Q, fun j i hi ↦ ?_⟩
  by_cases hj : j < D + D
  · have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hdiv
    simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_add] at hEq
    simp only [Polynomial.coeff_sub, ← hEq]
    ring
  · simp [hX_deg j (by omega), coeff_eq_zero_of_truncBivar_eq hRem_tr (j := j) (by omega),
      coeff_mul_eq_zero_of_ge_gt (fun _ hk ↦ coeff_eq_zero_of_truncBivar_eq hQ_tr hk) hB_deg
        (j := j) (by omega)]

private lemma bivarModEq_truncBivar {A : Type*} [Ring A] {M D : ℕ}
    {B P : Polynomial (Polynomial A)} (hP : ∀ j ≥ D, P.coeff j = 0) :
    BivarModEq M B P (truncBivar M D P) :=
  bivarModEq_of_t_eq fun j i hi ↦
    sub_eq_zero.mp (by simpa using coeff_sub_truncBivar_eq_zero hP j i hi)

/-- Multiply two bivariate series `X`, `Y` of `Y`-degree `< D` and reduce modulo `(t^M, B)` in an
arithmetic SLP via `bivarMul_inSLP` and `barrettDivRem_inSLP`. -/
theorem bivarMulMod_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F]
    {m M D : ℕ} {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    {B W X Y : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB_in : BivarInSLP M (D + 1) L B) (hW_in : BivarInSLP M D L W)
    (hW_inv : truncBivar M D (W * Polynomial.reflect D B) = truncBivar M D 1)
    (hX_deg : ∀ j ≥ D, X.coeff j = 0) (hX_in : BivarInSLP M D L X)
    (hY_deg : ∀ j ≥ D, Y.coeff j = 0) (hY_in : BivarInSLP M D L Y) :
    ∃ (Rem : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        (1 + polyMulComplexity F D * (1 + polyMulComplexity F M)) +
        (4 + 2 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) + 2 * (M * (D + D))) ∧
      BivarInSLP M D L' Rem ∧ truncBivar M D Rem = Rem ∧
      BivarModEq M B Rem (X * Y) := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hxy_mem⟩ := bivarMul_inSLP (D := D) hL hX_in hY_in
  obtain ⟨Q, Rem, L₂, hL₂, hp₂, hl₂, _, hRem_mem, hQ_tr, hRem_tr, hdiv⟩ :=
    barrettDivRem_inSLP (D := D) (K := D) hL₁ hB_deg (hB_in.mono_list hp₁)
      (hW_in.mono_list hp₁) (hxy_mem.mono_deg le_rfl (by omega)) hW_inv
  rw [max_eq_left (by omega : D ≤ D + 1)] at hl₂
  refine ⟨Rem, L₂, hL₂, hp₁.trans hp₂, by omega, hRem_mem, hRem_tr,
    bivarModEq_symm (bivarModEq_trans
      (bivarModEq_mul (bivarModEq_truncBivar hX_deg) (bivarModEq_truncBivar hY_deg))
      (bivarModEq_of_barrettDivRem hB_deg hQ_tr hRem_tr ?_ hdiv))⟩
  exact fun _ hj ↦ coeff_mul_eq_zero_of_ge_gt
    (fun _ hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem M D _) hk)
    (fun _ hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem M D _) (by omega)) hj

private theorem extend_bivar_family {F : Type*} [CommRing F] {m M D stepCost : ℕ}
    {B : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (target : ℕ → Polynomial (Polynomial (MvPolynomial (Fin m) F))) (n : ℕ)
    (hstep : ∀ r < n, ∀ (La : List (MvPolynomial (Fin m) F))
      (Pa : Fin r → Polynomial (Polynomial (MvPolynomial (Fin m) F))),
      IsArithSLPFrom m id La → L <+: La →
      (∀ k : Fin r, BivarInSLP M D La (Pa k) ∧ truncBivar M D (Pa k) = Pa k ∧
        BivarModEq M B (target k.val) (Pa k)) →
      ∃ (Lb : List (MvPolynomial (Fin m) F))
        (pNew : Polynomial (Polynomial (MvPolynomial (Fin m) F))),
        IsArithSLPFrom m id Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + stepCost ∧
        BivarInSLP M D Lb pNew ∧ truncBivar M D pNew = pNew ∧
        BivarModEq M B (target r) pNew) :
    ∃ (L' : List (MvPolynomial (Fin m) F))
      (P : Fin n → Polynomial (Polynomial (MvPolynomial (Fin m) F))),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧ L'.length ≤ L.length + n * stepCost ∧
      ∀ k : Fin n, BivarInSLP M D L' (P k) ∧ truncBivar M D (P k) = P k ∧
        BivarModEq M B (target k.val) (P k) := by
  induction n with
  | zero => exact ⟨L, Fin.elim0, hL, List.prefix_refl L, by simp, fun k ↦ k.elim0⟩
  | succ n ih =>
    obtain ⟨La, Pa, hLa, hpa, hla, hPa⟩ := ih fun r hr ↦ hstep r (by omega)
    obtain ⟨Lb, pNew, hLb, hpb, hlb, hmNew, htrNew, hmodNew⟩ :=
      hstep n (by omega) La Pa hLa hpa hPa
    refine ⟨Lb, Fin.snoc Pa pNew, hLb, hpa.trans hpb, by rw [Nat.succ_mul]; omega,
      Fin.lastCases ?_ fun k ↦ ?_⟩
    · simpa using ⟨hmNew, htrNew, hmodNew⟩
    · simpa using ⟨(hPa k).1.mono_list hpb, (hPa k).2⟩

/-! ### Modular evaluation of an arithmetic circuit in `(R[t]/(t^M))[Y] / (B)` -/

/-- Precompute reduced bivariate images modulo `(t^M, B)` for all `m + 1` lifted variables
`bivarHomLift α β (MvPolynomial.X k)` in an arithmetic SLP. -/
private theorem bivarHomLiftVars_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F]
    {m M D : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hD : 1 ≤ D) (α β : Fin m → F)
    {B W : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB : BivarInSLP M (D + 1) L B) (hW : BivarInSLP M D L W)
    (hW_inv : truncBivar M D (W * Polynomial.reflect D B) = truncBivar M D 1) :
    ∃ (Vvar : Fin (m + 1) → Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧ (0 : MvPolynomial (Fin m) F) ∈ L' ∧
      L'.length ≤ L.length +
        (m + 2) *
          (6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
            8 * (M * (D + 1))) ∧
      ∀ k : Fin (m + 1),
        BivarInSLP M D L' (Vvar k) ∧ truncBivar M D (Vvar k) = Vvar k ∧
        BivarModEq M B (bivarHomLift α β (MvPolynomial.X k)) (Vvar k) := by
  classical
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  obtain ⟨L₁, hL₁, hp₁, hl₁, h1⟩ := hL₀.extend_const (1 : F)
  have h0' : (0 : MvPolynomial (Fin m) F) ∈ L₁ := hp₁.subset (by simpa using h0)
  obtain ⟨QY, Ymod, L₂, hL₂, hp₂, hl₂, _, hYmod_mem, hQY_tr, hYmod_tr, hY_div⟩ :=
    barrettDivRem_inSLP (D := D) (K := D)
      (P := (Polynomial.X : Polynomial (Polynomial _))) hL₁ hB_deg
      (hB.mono_list (hp₀.trans hp₁)) (hW.mono_list (hp₀.trans hp₁))
      (fun j _ i _ ↦ by
        by_cases hj1 : j = 1 <;> by_cases hi0 : i = 0 <;>
          simp [hj1, hi0, Polynomial.coeff_X, Polynomial.coeff_one, h0',
            show (1 : MvPolynomial (Fin m) F) ∈ L₁ by simpa using h1]) hW_inv
  have hY_mod : BivarModEq M B (Polynomial.X : Polynomial (Polynomial _)) Ymod :=
    bivarModEq_of_barrettDivRem hB_deg hQY_tr hYmod_tr
      (fun j hj ↦ by simp [Polynomial.coeff_X, show j ≠ 1 by lia]) hY_div
  obtain ⟨L₃, Vsucc, hL₃, hp₃, hl₃, hVsucc⟩ := extend_bivar_family (M := M) (D := D)
      (stepCost := 6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
        8 * (M * (D + 1))) (B := B) hL₂
      (fun r ↦ if hr : r < m then bivarHomLift α β (MvPolynomial.X (⟨r, hr⟩ : Fin m).succ) else 0)
      m fun r hr La _ hLa hpa _ ↦ by
    obtain ⟨Lb, hLb, hpb, hlb, hSc⟩ :=
      bivarScale_inSLP (D := D) hLa (α ⟨r, hr⟩) (hYmod_mem.mono_list hpa)
    obtain ⟨Lc, hLc, hpc, hlc, hβ⟩ := hLb.extend_const (β ⟨r, hr⟩)
    obtain ⟨Ld, hLd, hpd, hld, hSum⟩ := bivarAdd_inSLP (D := D) hLc
      (P := Polynomial.C (Polynomial.C (MvPolynomial.C (β ⟨r, hr⟩)) +
        Polynomial.monomial 1 (MvPolynomial.X ⟨r, hr⟩)))
      (fun j _ i _ ↦ by
        rcases j with _ | j <;> rcases i with _ | _ | i <;>
          simp [hβ, hpc.subset (hpb.subset (hpa.subset (hp₂.subset h0'))),
            show MvPolynomial.X ⟨r, hr⟩ ∈ Lc by
              simpa using mem_of_isArithSLPFrom_input hLc ⟨r, hr⟩])
      (hSc.mono_list hpc)
    refine ⟨Ld, _, hLd, hpb.trans (hpc.trans hpd), by nlinarith,
      hSum.of_truncBivar_eq (truncBivar_idem M D _).symm, truncBivar_idem M D _, ?_⟩
    simp only [hr, ↓reduceDIte, bivarHomLift_X_succ]
    refine bivarModEq_trans
      (bivarModEq_add (bivarModEq_refl M B _) (bivarModEq_mul (bivarModEq_refl M B _) hY_mod))
      (bivarModEq_truncBivar fun j hj ↦ by
        simp [coeff_eq_zero_of_truncBivar_eq hYmod_tr hj, Polynomial.coeff_C, show j ≠ 0 by omega])
  rw [max_eq_left (by omega : D ≤ D + 1)] at hl₂
  exact ⟨Fin.cases Ymod Vsucc, L₃, hL₃, hp₀.trans (hp₁.trans (hp₂.trans hp₃)),
    hp₃.subset (hp₂.subset h0'), by nlinarith,
    Fin.cases ⟨hYmod_mem.mono_list hp₃, hYmod_tr, by simpa using hY_mod⟩ fun j ↦ by
      simpa only [Fin.cases_succ, j.isLt, ↓reduceDIte] using hVsucc j⟩

/-- Evaluate `bivarHomLift α β f` modulo `(t^M, B)` along a `ComputedWithin f s` straight-line
program, where `B` has `Y`-degree `≤ D` (`1 ≤ D`) with precomputed reciprocal `W` of
`Polynomial.reflect D B` modulo `(t^M, Y^D)`. -/
theorem evalCircuitMod_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {m M D s : ℕ}
    {L : List (MvPolynomial (Fin m) F)} (hL : IsArithSLPFrom m id L)
    (hD : 1 ≤ D) (hM : 1 ≤ M) (α β : Fin m → F)
    {B W : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB : BivarInSLP M (D + 1) L B) (hW : BivarInSLP M D L W)
    (hW_inv : truncBivar M D (W * Polynomial.reflect D B) = truncBivar M D 1)
    {f : MvPolynomial (Fin (m + 1)) F} (hf : ComputedWithin f s) :
    ∃ (Rem : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (L' : List (MvPolynomial (Fin m) F)),
      IsArithSLPFrom m id L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        (s + m + 2) *
          (6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
            8 * (M * (D + 1))) ∧
      BivarInSLP M D L' Rem ∧
      truncBivar M D Rem = Rem ∧
      BivarModEq M B (bivarHomLift α β f) Rem := by
  classical
  obtain ⟨Vvar, L₃, hL₃, hp₃, h0_L₃, hl₃, hVvar⟩ :=
    bivarHomLiftVars_inSLP hL hD α β hB_deg hB hW hW_inv
  obtain ⟨l, hl_steps, k₀, hk₀, hlk₀⟩ := hf.exists_steps
  obtain ⟨L₄, P, hL₄, hp₄, hl₄, hP⟩ := extend_bivar_family (M := M) (D := D)
      (stepCost := 6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
        8 * (M * (D + 1))) (B := B) hL₃ (fun t ↦ bivarHomLift α β (l t)) s
      fun t ht La Pa hLa hpa hPa ↦ by
    rcases hl_steps t ht with ⟨idx, hidx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · exact ⟨La, Vvar idx, hLa, List.prefix_refl La, by omega,
        (hVvar idx).1.mono_list hpa, (hVvar idx).2.1, hidx ▸ (hVvar idx).2.2⟩
    · obtain ⟨Lb, hLb, hpb, hlb, ha_mem⟩ := hLa.extend_const a
      refine ⟨Lb, truncBivar M D (Polynomial.C (Polynomial.C (MvPolynomial.C a))), hLb, hpb,
        by omega,
        fun j' hj' i' hi' ↦ by
          rcases j' with _ | j' <;> rcases i' with _ | i' <;>
            simp [hj', hi', ha_mem, hpb.subset (hpa.subset h0_L₃)],
        truncBivar_idem M D _, ?_⟩
      rw [ha, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact bivarModEq_truncBivar fun j hj ↦ by simp [show j ≠ 0 by omega]
    · obtain ⟨Lb, hLb, hpb, hlb, hsum⟩ :=
        bivarAdd_inSLP (D := D) hLa (hPa ⟨i, hi⟩).1 (hPa ⟨j, hj⟩).1
      refine ⟨Lb, _, hLb, hpb, by nlinarith,
        hsum.of_truncBivar_eq (truncBivar_idem M D _).symm, truncBivar_idem M D _, ?_⟩
      rw [hij, map_add, truncBivar_add, (hPa ⟨i, hi⟩).2.1, (hPa ⟨j, hj⟩).2.1]
      exact bivarModEq_add (hPa ⟨i, hi⟩).2.2 (hPa ⟨j, hj⟩).2.2
    · obtain ⟨RemMul, Lc, hLc, hpc, hlc, hRem_mem, hRem_tr, hRem_mod⟩ :=
        bivarMulMod_inSLP hLa hB_deg (hB.mono_list (hp₃.trans hpa))
          (hW.mono_list (hp₃.trans hpa)) hW_inv
          (fun _ hk ↦ coeff_eq_zero_of_truncBivar_eq (hPa ⟨i, hi⟩).2.1 hk) (hPa ⟨i, hi⟩).1
          (fun _ hk ↦ coeff_eq_zero_of_truncBivar_eq (hPa ⟨j, hj⟩).2.1 hk) (hPa ⟨j, hj⟩).1
      have := polyMulComplexity_le_add_one F (show D ≤ D + 1 by omega)
      have := two_mul_add_one_le_polyMulComplexity F (D + 1)
      refine ⟨Lc, RemMul, hLc, hpc, by nlinarith, hRem_mem, hRem_tr, ?_⟩
      rw [hij, map_mul]
      exact bivarModEq_trans (bivarModEq_mul (hPa ⟨i, hi⟩).2.2 (hPa ⟨j, hj⟩).2.2)
        (bivarModEq_symm hRem_mod)
  exact ⟨P ⟨k₀, hk₀⟩, L₄, hL₄, hp₃.trans hp₄, by nlinarith,
    (hP ⟨k₀, hk₀⟩).1, (hP ⟨k₀, hk₀⟩).2.1, hlk₀ ▸ (hP ⟨k₀, hk₀⟩).2.2⟩

end Cslib.Circuits.Arithmetic
