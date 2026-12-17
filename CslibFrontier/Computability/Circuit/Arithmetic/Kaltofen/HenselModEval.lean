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
    {B P Q : Polynomial (Polynomial A)} (h : BivarModEq M B P Q) : BivarModEq M B Q P := by
  obtain ⟨W, hW⟩ := h
  refine ⟨-W, fun j i hi ↦ ?_⟩
  have h1 : Q - P - (-W) * B = -(P - Q - W * B) := by rw [neg_mul W B]; abel
  rw [h1, Polynomial.coeff_neg, Polynomial.coeff_neg, hW j i hi, neg_zero]

/-- Transitivity of `BivarModEq`. -/
lemma bivarModEq_trans {A : Type*} [Ring A] {M : ℕ}
    {B P Q R : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P Q) (h2 : BivarModEq M B Q R) : BivarModEq M B P R := by
  obtain ⟨W₁, hW₁⟩ := h1
  obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁ + W₂, fun j i hi ↦ ?_⟩
  have heq : P - R - (W₁ + W₂) * B = (P - Q - W₁ * B) + (Q - R - W₂ * B) := by rw [add_mul]; abel
  rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, hW₁ j i hi, hW₂ j i hi, add_zero]

/-- Agreement modulo `t^M` implies `BivarModEq M B`. -/
lemma bivarModEq_of_t_eq {A : Type*} [Ring A] {M : ℕ}
    {B P Q : Polynomial (Polynomial A)}
    (h : ∀ j i, i < M → (P.coeff j).coeff i = (Q.coeff j).coeff i) : BivarModEq M B P Q :=
  ⟨0, fun j i hi ↦ by simp [h j i hi]⟩

/-- Compatibility of `BivarModEq` with addition. -/
lemma bivarModEq_add {A : Type*} [Ring A] {M : ℕ}
    {B P₁ P₂ Q₁ Q₂ : Polynomial (Polynomial A)}
    (h1 : BivarModEq M B P₁ Q₁) (h2 : BivarModEq M B P₂ Q₂) :
    BivarModEq M B (P₁ + P₂) (Q₁ + Q₂) := by
  obtain ⟨W₁, hW₁⟩ := h1; obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁ + W₂, fun j i hi ↦ ?_⟩
  have heq : P₁ + P₂ - (Q₁ + Q₂) - (W₁ + W₂) * B =
      (P₁ - Q₁ - W₁ * B) + (P₂ - Q₂ - W₂ * B) := by rw [add_mul]; abel
  rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, hW₁ j i hi, hW₂ j i hi, add_zero]

/-- Product of polynomials vanishing modulo `t^{M₁}` and `t^{M₂}` vanishes modulo `t^{M₁ + M₂}`. -/
lemma coeff_mul_t_eq_zero_add {A : Type*} [Semiring A] {M₁ M₂ : ℕ}
    {P Q : Polynomial (Polynomial A)}
    (hP : ∀ j i, i < M₁ → (P.coeff j).coeff i = 0)
    (hQ : ∀ j i, i < M₂ → (Q.coeff j).coeff i = 0)
    (j i : ℕ) (hi : i < M₁ + M₂) : ((P * Q).coeff j).coeff i = 0 := by
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun pq _ ↦ ?_
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hs := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 < M₁
  · rw [hP pq.1 ab.1 h1, zero_mul]
  · rw [hQ pq.2 ab.2 (by omega), mul_zero]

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
    BivarModEq M B (P₁ * P₂) (Q₁ * Q₂) := by
  obtain ⟨W₁, hW₁⟩ := h1; obtain ⟨W₂, hW₂⟩ := h2
  refine ⟨W₁ * P₂ + Q₁ * W₂, fun j i hi ↦ ?_⟩
  have heq : P₁ * P₂ - Q₁ * Q₂ - (W₁ * P₂ + Q₁ * W₂) * B =
      (P₁ - Q₁ - W₁ * B) * P₂ + Q₁ * (P₂ - Q₂ - W₂ * B) := by ring
  rw [heq, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_mul_t_eq_zero_of_left hW₁ j i hi, coeff_mul_t_eq_zero_of_right hW₂ j i hi, add_zero]

private theorem coeff_eq_zero_of_mul_monic_eq_zero_of_ge {A : Type*} [CommRing A] {M D : ℕ}
    {B X : Polynomial (Polynomial A)}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB_mon : ∀ i < M, (B.coeff D).coeff i = if i = 0 then 1 else 0)
    (hXB : ∀ j ≥ D, ∀ i < M, ((X * B).coeff j).coeff i = 0) :
    ∀ j i, i < M → (X.coeff j).coeff i = 0 := by
  classical
  have hQ_zero : ∀ i < M, ∀ j, (X.coeff j).coeff i = 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_contra hne
      push Not at hne
      let S : Finset ℕ :=
        (Finset.range (X.natDegree + 1)).filter fun j ↦ (X.coeff j).coeff i ≠ 0
      have hmem_S : ∀ j, (X.coeff j).coeff i ≠ 0 → j ∈ S := fun j hj ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hj⟩
        by_contra hgt
        exact hj (by simp [Polynomial.coeff_eq_zero_of_natDegree_lt (p := X) (n := j) (by omega)])
      have hSne : S.Nonempty := let ⟨j, hj⟩ := hne; ⟨j, hmem_S j hj⟩
      set j₀ := S.max' hSne
      have hj₀_ne : (X.coeff j₀).coeff i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hj₀_max : ∀ j > j₀, (X.coeff j).coeff i = 0 := fun j hj ↦ by
        by_contra hnz
        have := Finset.le_max' S j (hmem_S j hnz)
        omega
      have h0 := hXB (j₀ + D) (by omega) i hi
      have hXB_eq : ((X * B).coeff (j₀ + D)).coeff i = (X.coeff j₀).coeff i := by
        rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single (j₀, D)]
        · rw [Polynomial.coeff_mul, Finset.sum_eq_single (i, 0)]
          · rw [hB_mon 0 (by omega)]
            simp
          · intro uv huv hne_uv
            have hs := Finset.mem_antidiagonal.mp huv
            have hu_lt : uv.1 < i := by
              by_contra hge
              exact hne_uv (Prod.ext (by omega) (by omega))
            rw [ih uv.1 hu_lt (by omega) j₀, zero_mul]
          · simp
        · intro pq hpq hne_pq
          have hspq := Finset.mem_antidiagonal.mp hpq
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun uv huv ↦ ?_
          have hsuv := Finset.mem_antidiagonal.mp huv
          by_cases hu : uv.1 < i
          · rw [ih uv.1 hu (by omega) pq.1, zero_mul]
          · rw [show uv.1 = i by omega]
            by_cases hb : pq.2 > D
            · rw [hB_deg pq.2 hb, Polynomial.coeff_zero, mul_zero]
            · have ha_gt : pq.1 > j₀ := by
                by_contra hle
                exact hne_pq (Prod.ext (by omega) (by omega))
              rw [hj₀_max pq.1 ha_gt, zero_mul]
        · simp
      exact hj₀_ne (hXB_eq ▸ h0)
  exact fun j i hi ↦ hQ_zero i hi j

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
  have hQ_zero : ∀ j i, i < M → (Q.coeff j).coeff i = 0 :=
    coeff_eq_zero_of_mul_monic_eq_zero_of_ge hB_deg hB_mon fun j hj i hi ↦ by
      have h0 := hQ j i hi
      simpa only [sub_zero, Polynomial.coeff_sub, hX_deg j hj i hi, zero_sub, neg_eq_zero] using h0
  intro j i hi
  have h0 := hQ j i hi
  simp only [sub_zero, Polynomial.coeff_sub] at h0
  rw [coeff_mul_t_eq_zero_of_left hQ_zero j i hi, sub_zero] at h0
  exact h0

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
    (h : BivarModEq M B₁ X Y) : BivarModEq M B₂ X Y := by
  obtain ⟨W, hW⟩ := h
  refine ⟨W, fun j i hi ↦ ?_⟩
  rw [show X - Y - W * B₂ = (X - Y - W * B₁) + W * (B₁ - B₂) by ring,
    Polynomial.coeff_add, Polynomial.coeff_add, hW j i hi,
    coeff_mul_t_eq_zero_of_right hB j i hi, add_zero]

/-- First-order binomial expansion modulo `t^{2r}`: if `δ` vanishes modulo `t^r`, then for every
`e : ℕ`, `(g + δ)^e ≡ g^e + e * g^{e-1} * δ (mod t^{2r})`. -/
theorem pow_add_mod_two_mul {A : Type*} [CommRing A] {r : ℕ}
    (g δ : Polynomial (Polynomial A))
    (hδ : ∀ j i, i < r → (δ.coeff j).coeff i = 0) :
    ∀ e : ℕ, ∀ j i, i < 2 * r →
      (((g + δ) ^ e -
        (g ^ e + (e : Polynomial (Polynomial A)) * g ^ (e - 1) * δ)).coeff j).coeff i = 0 := by
  intro e
  induction e with
  | zero =>
    intro j i _
    simp
  | succ k ih =>
    intro j i hi
    cases k with
    | zero =>
      have h0 :
          (g + δ) ^ 1 - (g ^ 1 + ((1 : ℕ) : Polynomial (Polynomial A)) * g ^ 0 * δ) = 0 := by
        simp
      rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero]
    | succ k =>
      have ih' := ih
      simp only [Nat.add_sub_cancel] at ih'
      set E := (g + δ) ^ (k + 1) -
        (g ^ (k + 1) + ((k + 1 : ℕ) : Polynomial (Polynomial A)) * g ^ k * δ)
      have hexp :
          (g + δ) ^ (k + 2) -
            (g ^ (k + 2) + ((k + 2 : ℕ) : Polynomial (Polynomial A)) * g ^ (k + 1) * δ) =
          E * (g + δ) + ((k + 1 : ℕ) : Polynomial (Polynomial A)) * g ^ k * (δ * δ) := by
        dsimp only [E]
        push_cast
        ring
      simp only [Nat.add_sub_cancel]
      rw [show k + 1 + 1 = k + 2 from rfl, hexp, Polynomial.coeff_add, Polynomial.coeff_add,
        coeff_mul_t_eq_zero_of_left ih' j i hi,
        coeff_mul_t_eq_zero_of_right (fun j' i' hi' ↦
          coeff_mul_t_eq_zero_add hδ hδ j' i' (by omega)) j i hi,
        add_zero]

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
    simp only [Polynomial.coeff_sub]
    rw [← hEq]
    ring
  · have h1 : X.coeff j = 0 := hX_deg j (by omega)
    have h2 : Rem.coeff j = 0 := by
      rw [← hRem_tr, coeff_truncBivar]
      simp [show ¬ j < D by omega]
    have h3 : (Q * B).coeff j = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hs := Finset.mem_antidiagonal.mp hpq
      by_cases hp1 : pq.1 < D
      · rw [hB_deg pq.2 (by omega), mul_zero]
      · have hQ0 : Q.coeff pq.1 = 0 := by
          rw [← hQ_tr, coeff_truncBivar]
          simp [hp1]
        rw [hQ0, zero_mul]
    simp [h1, h2, h3]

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
  have hs := Finset.mem_antidiagonal.mp hpq
  by_cases h1 : pq.1 < D₁
  · rw [hQ pq.2 (by omega), mul_zero]
  · rw [hP pq.1 (by omega), zero_mul]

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
  let xy := truncBivar M D X * truncBivar M D Y
  have hxy_deg : ∀ j ≥ D + D, xy.coeff j = 0 := fun j hj ↦
    coeff_mul_eq_zero_of_ge_gt
      (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem M D _) hk)
      (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (truncBivar_idem M D _) (by omega)) hj
  obtain ⟨Q, Rem, L₂, hL₂, hp₂, hl₂, _, hRem_mem, hQ_tr, hRem_tr, hdiv⟩ :=
    barrettDivRem_inSLP (D := D) (K := D) hL₁ hB_deg (hB_in.mono_list hp₁)
      (hW_in.mono_list hp₁) (hxy_mem.mono_deg le_rfl (by omega)) hW_inv
  rw [max_eq_left (by omega : D ≤ D + 1)] at hl₂
  have h1 : BivarModEq M B xy Rem :=
    bivarModEq_of_barrettDivRem hB_deg hQ_tr hRem_tr hxy_deg hdiv
  have h2 : BivarModEq M B (X * Y) xy := bivarModEq_of_t_eq fun j i hi ↦ by
    have hdiff : X * Y - xy =
        (X - truncBivar M D X) * Y + truncBivar M D X * (Y - truncBivar M D Y) := by
      dsimp only [xy]
      ring
    have hz : ((X * Y - xy).coeff j).coeff i = 0 := by
      rw [hdiff, Polynomial.coeff_add, Polynomial.coeff_add,
        coeff_mul_t_eq_zero_of_left (coeff_sub_truncBivar_eq_zero hX_deg) j i hi,
        coeff_mul_t_eq_zero_of_right (coeff_sub_truncBivar_eq_zero hY_deg) j i hi, add_zero]
    rwa [Polynomial.coeff_sub, Polynomial.coeff_sub, sub_eq_zero] at hz
  exact ⟨Rem, L₂, hL₂, hp₁.trans hp₂, by omega, hRem_mem, hRem_tr,
    bivarModEq_symm (bivarModEq_trans h2 h1)⟩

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
  have hrec : ∀ r ≤ n, ∃ (Lr : List (MvPolynomial (Fin m) F))
      (Pr : Fin r → Polynomial (Polynomial (MvPolynomial (Fin m) F))),
      IsArithSLPFrom m id Lr ∧ L <+: Lr ∧ Lr.length ≤ L.length + r * stepCost ∧
      ∀ k : Fin r, BivarInSLP M D Lr (Pr k) ∧ truncBivar M D (Pr k) = Pr k ∧
        BivarModEq M B (target k.val) (Pr k) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨L, Fin.elim0, hL, List.prefix_refl L, by simp, fun k ↦ k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨La, Pa, hLa, hpa, hla, hPa⟩ := ih (by omega)
      obtain ⟨Lb, pNew, hLb, hpb, hlb, hmNew, htrNew, hmodNew⟩ :=
        hstep r (by omega) La Pa hLa hpa hPa
      refine ⟨Lb, fun k ↦ if hk : k.val < r then Pa ⟨k.val, hk⟩ else pNew, hLb, hpa.trans hpb,
        by rw [Nat.succ_mul]; omega, fun k ↦ ?_⟩
      by_cases hk : k.val < r
      · simp only [hk, ↓reduceDIte]
        have hk' := hPa ⟨k.val, hk⟩
        exact ⟨hk'.1.mono_list hpb, hk'.2.1, hk'.2.2⟩
      · have hkr : k.val = r := by omega
        simp only [hk, ↓reduceDIte]
        exact ⟨hmNew, htrNew, by rw [hkr]; exact hmodNew⟩
  exact hrec n le_rfl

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
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let stepCost := 6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
    8 * (M * (D + 1))
  have hMD_cost : 1 + 2 * (M * D) + 1 + M * D ≤ stepCost := by
    have : M * D ≤ M * (D + 1) := Nat.mul_le_mul_left M (by omega)
    dsimp only [stepCost]
    omega
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have h0' : (0 : R) ∈ L₀ := by simpa using h0
  obtain ⟨L₁, hL₁, hp₁, hl₁, h1⟩ := hL₀.extend_const (1 : F)
  have h1' : (1 : R) ∈ L₁ := by simpa using h1
  have hY_mem : BivarInSLP M (D + D) L₁ (Polynomial.X : Polynomial RT) := fun j _ i _ ↦ by
    by_cases hj1 : j = 1 <;> by_cases hi0 : i = 0 <;>
      simp [hj1, hi0, Polynomial.coeff_X, Polynomial.coeff_one, hp₁.subset h0', h1']
  obtain ⟨QY, Ymod, L₂, hL₂, hp₂, hl₂, _, hYmod_mem, hQY_tr, hYmod_tr, hY_div⟩ :=
    barrettDivRem_inSLP (D := D) (K := D) hL₁ hB_deg
      (hB.mono_list (hp₀.trans hp₁)) (hW.mono_list (hp₀.trans hp₁)) hY_mem hW_inv
  have hY_mod : BivarModEq M B (Polynomial.X : Polynomial RT) Ymod :=
    bivarModEq_of_barrettDivRem hB_deg hQY_tr hYmod_tr
      (fun j hj ↦ by simp [Polynomial.coeff_X, show j ≠ 1 by lia]) hY_div
  let varTarget : ℕ → Polynomial RT := fun r ↦
    if hr : r < m then bivarHomLift α β (MvPolynomial.X (⟨r, hr⟩ : Fin m).succ) else 0
  obtain ⟨L₃, Vsucc, hL₃, hp₃, hl₃, hVsucc⟩ := extend_bivar_family (M := M) (D := D)
      (stepCost := stepCost) (B := B) hL₂ varTarget m fun r hr La _ hLa hpa _ ↦ by
    let iFin : Fin m := ⟨r, hr⟩
    obtain ⟨Lb, hLb, hpb, hlb, hSc⟩ :=
      bivarScale_inSLP (D := D) hLa (α iFin) (hYmod_mem.mono_list hpa)
    let linT : Polynomial RT :=
      Polynomial.C (Polynomial.C (MvPolynomial.C (β iFin)) +
        Polynomial.monomial 1 (MvPolynomial.X iFin))
    obtain ⟨Lc, hLc, hpc, hlc, hβ⟩ := hLb.extend_const (β iFin)
    have h0_Lc : (0 : R) ∈ Lc := hpc.subset (hpb.subset (hpa.subset (hp₂.subset (hp₁.subset h0'))))
    have hX_Lc : MvPolynomial.X iFin ∈ Lc := by simpa using mem_of_isArithSLPFrom_input hLc iFin
    have hlinT_mem : BivarInSLP M D Lc linT := fun j _ i _ ↦ by
      by_cases hj0 : j = 0 <;> rcases i with _ | _ | i <;>
        simp [linT, Polynomial.coeff_C, hj0, hβ, h0_Lc, hX_Lc]
    obtain ⟨Ld, hLd, hpd, hld, hSum⟩ :=
      bivarAdd_inSLP (D := D) hLc hlinT_mem (hSc.mono_list hpc)
    let vNew : Polynomial RT :=
      truncBivar M D (linT + Polynomial.C (Polynomial.C (MvPolynomial.C (α iFin))) * Ymod)
    refine ⟨Ld, vNew, hLd, hpb.trans (hpc.trans hpd), by omega,
      hSum.of_truncBivar_eq (truncBivar_idem M D _).symm, truncBivar_idem M D _, ?_⟩
    simp only [varTarget, hr, ↓reduceDIte, bivarHomLift_X_succ]
    refine bivarModEq_trans
      (bivarModEq_add (bivarModEq_refl M B _) (bivarModEq_mul (bivarModEq_refl M B _) hY_mod))
      (bivarModEq_of_t_eq fun j i hi ↦ ?_)
    by_cases hj : j < D
    · simp [vNew, linT, iFin, hj, hi, map_add]
    · simp [vNew, linT, hj, coeff_eq_zero_of_truncBivar_eq hYmod_tr (Nat.le_of_not_lt hj),
        Polynomial.coeff_C, show j ≠ 0 by omega]
  have hL₂_le : L₂.length ≤ L.length + 2 * stepCost := by
    rw [max_eq_left (by omega : D ≤ D + 1)] at hl₂
    dsimp only [stepCost]
    nlinarith
  refine ⟨Fin.cases Ymod Vsucc, L₃, hL₃, hp₀.trans (hp₁.trans (hp₂.trans hp₃)),
    hp₃.subset (hp₂.subset (hp₁.subset h0')), ?_,
    Fin.cases ⟨hYmod_mem.mono_list hp₃, hYmod_tr, by simpa using hY_mod⟩ fun j ↦ by
      simpa only [Fin.cases_succ, varTarget, j.isLt, ↓reduceDIte] using hVsucc j⟩
  have hmul : (m + 2) * stepCost = 2 * stepCost + m * stepCost := by ring
  dsimp only [stepCost] at hl₃ hL₂_le hmul ⊢
  omega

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
  let R := MvPolynomial (Fin m) F
  let RT := Polynomial R
  let stepCost := 6 + 4 * polyMulComplexity F (D + 1) * (1 + polyMulComplexity F M) +
    8 * (M * (D + 1))
  obtain ⟨Vvar, L₃, hL₃, hp₃, h0_L₃, hl₃, hVvar⟩ :=
    bivarHomLiftVars_inSLP hL hD α β hB_deg hB hW hW_inv
  obtain ⟨l, hl_steps, k₀, hk₀, hlk₀⟩ := hf.exists_steps
  obtain ⟨L₄, P, hL₄, hp₄, hl₄, hP⟩ := extend_bivar_family (M := M) (D := D)
      (stepCost := stepCost) (B := B) hL₃ (fun t ↦ bivarHomLift α β (l t)) s
      fun t ht La Pa hLa hpa hPa ↦ by
    rcases hl_steps t ht with ⟨idx, hidx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · exact ⟨La, Vvar idx, hLa, List.prefix_refl La, by omega,
        (hVvar idx).1.mono_list hpa, (hVvar idx).2.1, hidx ▸ (hVvar idx).2.2⟩
    · obtain ⟨Lb, hLb, hpb, hlb, ha_mem⟩ := hLa.extend_const a
      let cPoly : Polynomial RT := Polynomial.C (Polynomial.C (MvPolynomial.C a))
      have h0_Lb : (0 : R) ∈ Lb := hpb.subset (hpa.subset h0_L₃)
      have hc_tr : truncBivar M D cPoly = cPoly := by
        ext j' i'
        rw [coeff_truncBivar]
        split_ifs with hj'
        · rw [coeff_truncPoly]
          split_ifs with hi'
          · rfl
          · by_cases hj0 : j' = 0 <;> simp [cPoly, Polynomial.coeff_C, hj0, show i' ≠ 0 by omega]
        · simp [cPoly, Polynomial.coeff_C, show j' ≠ 0 by omega]
      have hc_mem : BivarInSLP M D Lb cPoly := fun j' _ i' _ ↦ by
        by_cases hj0 : j' = 0 <;> by_cases hi0 : i' = 0 <;>
          simp [cPoly, Polynomial.coeff_C, hj0, hi0, ha_mem, h0_Lb]
      refine ⟨Lb, cPoly, hLb, hpb, by
        dsimp only [stepCost]
        omega, hc_mem, hc_tr, ?_⟩
      rw [ha, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact bivarModEq_refl M B _
    · obtain ⟨Lb, hLb, hpb, hlb, hsum⟩ :=
        bivarAdd_inSLP (D := D) hLa (hPa ⟨i, hi⟩).1 (hPa ⟨j, hj⟩).1
      have hp_eq : truncBivar M D (Pa ⟨i, hi⟩ + Pa ⟨j, hj⟩) = Pa ⟨i, hi⟩ + Pa ⟨j, hj⟩ := by
        rw [truncBivar_add, (hPa ⟨i, hi⟩).2.1, (hPa ⟨j, hj⟩).2.1]
      have hMD : M * D ≤ stepCost := by
        have := Nat.mul_le_mul_left M (show D ≤ D + 1 by omega)
        dsimp only [stepCost]
        omega
      refine ⟨Lb, _, hLb, hpb, by omega, hp_eq ▸ hsum, truncBivar_idem M D _, ?_⟩
      rw [hij, map_add, hp_eq]
      exact bivarModEq_add (hPa ⟨i, hi⟩).2.2 (hPa ⟨j, hj⟩).2.2
    · obtain ⟨RemMul, Lc, hLc, hpc, hlc, hRem_mem, hRem_tr, hRem_mod⟩ :=
        bivarMulMod_inSLP hLa hB_deg (hB.mono_list (hp₃.trans hpa))
          (hW.mono_list (hp₃.trans hpa)) hW_inv
          (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (hPa ⟨i, hi⟩).2.1 hk) (hPa ⟨i, hi⟩).1
          (fun k hk ↦ coeff_eq_zero_of_truncBivar_eq (hPa ⟨j, hj⟩).2.1 hk) (hPa ⟨j, hj⟩).1
      have hMD_le := polyMulComplexity_le_add_one F (show D ≤ D + 1 by omega)
      have h1D := two_mul_add_one_le_polyMulComplexity F (D + 1)
      refine ⟨Lc, RemMul, hLc, hpc, by
        dsimp only [stepCost] at *
        nlinarith, hRem_mem, hRem_tr, ?_⟩
      rw [hij, map_mul]
      exact bivarModEq_trans (bivarModEq_mul (hPa ⟨i, hi⟩).2.2 (hPa ⟨j, hj⟩).2.2)
        (bivarModEq_symm hRem_mod)
  refine ⟨P ⟨k₀, hk₀⟩, L₄, hL₄, hp₃.trans hp₄, ?_,
    (hP ⟨k₀, hk₀⟩).1, (hP ⟨k₀, hk₀⟩).2.1, hlk₀ ▸ (hP ⟨k₀, hk₀⟩).2.2⟩
  have hmul : (s + m + 2) * stepCost = (m + 2) * stepCost + s * stepCost := by ring
  dsimp only [stepCost] at hl₃ hl₄ hmul ⊢
  omega

end Cslib.Circuits.Arithmetic
