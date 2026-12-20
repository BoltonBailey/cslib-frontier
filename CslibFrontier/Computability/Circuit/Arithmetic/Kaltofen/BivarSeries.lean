/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.PolyMulTransfer

import Mathlib.Tactic.Ring

/-!
# Truncated Bivariate Power-Series Arithmetic and Barrett Division Circuits

This module builds straight-line programs (`Cslib.Circuits.Arithmetic.IsArithSLPFrom`) for truncated
univariate and bivariate polynomial arithmetic over $(R[t]/(t^M))[Y]$, where
$R = F[X_1, \dots, X_n]$ over an infinite integral domain $F$:

1. Truncation operators `Cslib.Circuits.Arithmetic.truncPoly` and
   `Cslib.Circuits.Arithmetic.truncBivar` and the straight-line membership predicate
   `Cslib.Circuits.Arithmetic.BivarInSLP`.
2. Fast truncated univariate and bivariate multiplication (`polyTruncMul_inSLP`, `bivarMul_inSLP`)
   using optimal multiplication circuits transferred from $F$ via
   `Cslib.Circuits.Arithmetic.exists_circuit_polyMulTarget_algebra`.
3. Quadratic Newton inversion modulo $(t^M, Y^K)$ (`newtonInv_inSLP`), Barrett Euclidean division
   and remainder modulo a monic polynomial via `Polynomial.reflect` (`barrettDivRem_inSLP`), and
   binary powering (`bivarPow_inSLP`).

## Main definitions

* `Cslib.Circuits.Arithmetic.truncPoly`, `Cslib.Circuits.Arithmetic.truncBivar`: univariate and
  bivariate degree truncation operators.
* `Cslib.Circuits.Arithmetic.BivarInSLP`: membership of all $(t, Y)$-coefficients of a truncated
  bivariate polynomial in a straight-line list.

## Main results

* `Cslib.Circuits.Arithmetic.bivarMul_inSLP`: truncated bivariate multiplication in
  $O(M(D) M(M))$ arithmetic gates.
* `Cslib.Circuits.Arithmetic.newtonInv_inSLP`: quadratic Newton reciprocal modulo $(t^M, Y^K)$ in
  $O((\log_2 K + 1) M(K) M(M))$ gates.
* `Cslib.Circuits.Arithmetic.barrettDivRem_inSLP`: Barrett Euclidean division and remainder modulo a
  monic polynomial of degree $D$ in $O(M(\max(D+1, K)) M(M))$ gates.
* `Cslib.Circuits.Arithmetic.bivarPow_inSLP`: binary powering modulo $t^M$ in
  $O((\log_2 e + 1) M(de + 1) M(M))$ gates.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits
open scoped BigOperators

/-! ### Truncated univariate and bivariate polynomials in `IsArithSLPFrom` -/

/-- Degree-`< N` truncation of a univariate polynomial `p : Polynomial A`. -/
noncomputable def truncPoly {A : Type*} [Semiring A] (N : ℕ) (p : Polynomial A) : Polynomial A :=
  ∑ k ∈ Finset.range N, Polynomial.monomial k (p.coeff k)

@[simp]
theorem coeff_truncPoly {A : Type*} [Semiring A] (N : ℕ) (p : Polynomial A) (k : ℕ) :
    (truncPoly N p).coeff k = if k < N then p.coeff k else 0 := by
  classical
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_range]

theorem truncPoly_mul_truncPoly {A : Type*} [Semiring A] (N : ℕ) (p q : Polynomial A) :
    truncPoly N (truncPoly N p * truncPoly N q) = truncPoly N (p * q) := by
  ext k
  simp only [coeff_truncPoly]
  split_ifs with hk
  · simp only [Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have := Finset.mem_antidiagonal.mp hij
    simp [show ij.1 < N by omega, show ij.2 < N by omega]
  · rfl

/-- Truncation of a bivariate polynomial `P : Polynomial (Polynomial A)` to `t`-degree `< M` and
`Y`-degree `< D`. -/
noncomputable def truncBivar {A : Type*} [Semiring A] (M D : ℕ)
    (P : Polynomial (Polynomial A)) : Polynomial (Polynomial A) :=
  ∑ j ∈ Finset.range D, Polynomial.monomial j (truncPoly M (P.coeff j))

@[simp]
theorem coeff_truncBivar {A : Type*} [Semiring A] (M D : ℕ)
    (P : Polynomial (Polynomial A)) (j : ℕ) :
    (truncBivar M D P).coeff j = if j < D then truncPoly M (P.coeff j) else 0 := by
  classical
  simp only [truncBivar, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]

theorem truncBivar_eq_of_coeff_eq {A : Type*} [Semiring A] {M D : ℕ}
    {P Q : Polynomial (Polynomial A)}
    (h : ∀ j < D, ∀ i < M, (P.coeff j).coeff i = (Q.coeff j).coeff i) :
    truncBivar M D P = truncBivar M D Q := by
  ext j i
  by_cases hj : j < D <;> by_cases hi : i < M <;> simp [*]

theorem truncBivar_add {A : Type*} [Semiring A] (M D : ℕ)
    (P Q : Polynomial (Polynomial A)) :
    truncBivar M D (P + Q) = truncBivar M D P + truncBivar M D Q := by
  ext j i
  by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi]

theorem truncBivar_sub {A : Type*} [Ring A] (M D : ℕ)
    (P Q : Polynomial (Polynomial A)) :
    truncBivar M D (P - Q) = truncBivar M D P - truncBivar M D Q := by
  ext j i
  by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi]

theorem truncBivar_mul_truncBivar {A : Type*} [Semiring A] (M D : ℕ)
    (P Q : Polynomial (Polynomial A)) :
    truncBivar M D (truncBivar M D P * truncBivar M D Q) = truncBivar M D (P * Q) := by
  ext j i
  by_cases hj : j < D <;> by_cases hi : i < M <;> simp only [coeff_truncBivar, hj, ↓reduceIte,
    coeff_truncPoly, hi, Polynomial.coeff_zero, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have := Finset.mem_antidiagonal.mp hpq
  simp only [show pq.1 < D by omega, show pq.2 < D by omega, ↓reduceIte]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have := Finset.mem_antidiagonal.mp hab
  simp [show ab.1 < M by omega, show ab.2 < M by omega]

private lemma truncBivar_mul_congr {A : Type*} [Semiring A] {M D : ℕ}
    {P₁ P₂ Q₁ Q₂ : Polynomial (Polynomial A)}
    (hP : truncBivar M D P₁ = truncBivar M D P₂)
    (hQ : truncBivar M D Q₁ = truncBivar M D Q₂) :
    truncBivar M D (P₁ * Q₁) = truncBivar M D (P₂ * Q₂) := by
  rw [← truncBivar_mul_truncBivar, hP, hQ, truncBivar_mul_truncBivar]

/-- Truncating twice at the same precision `(M, D)` is idempotent. -/
theorem truncBivar_idem {A : Type*} [Semiring A] (M D : ℕ)
    (P : Polynomial (Polynomial A)) :
    truncBivar M D (truncBivar M D P) = truncBivar M D P := by
  ext j i
  by_cases hj : j < D <;> by_cases hi : i < M <;> simp [hj, hi]

private lemma truncBivar_truncBivar_of_le {A : Type*} [Semiring A] {M D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    (P : Polynomial (Polynomial A)) :
    truncBivar M D₁ (truncBivar M D₂ P) = truncBivar M D₁ P := by
  ext j i
  by_cases hj : j < D₁ <;> by_cases hi : i < M <;> simp [hj, hi, show j < D₁ → j < D₂ by omega]

/-- All coefficients `((P.coeff j).coeff i)` for `j < D`, `i < M` appear in the SLP `L`. -/
@[expose] def BivarInSLP {F : Type*} [CommSemiring F] {σ : Type*} (M D : ℕ)
    (L : List (MvPolynomial σ F)) (P : Polynomial (Polynomial (MvPolynomial σ F))) : Prop :=
  ∀ j < D, ∀ i < M, (P.coeff j).coeff i ∈ L

theorem BivarInSLP.mono_list {F : Type*} [CommSemiring F] {σ : Type*} {M D : ℕ}
    {L L' : List (MvPolynomial σ F)} {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hp : L <+: L') (h : BivarInSLP M D L P) : BivarInSLP M D L' P :=
  fun j hj i hi ↦ hp.subset (h j hj i hi)

theorem BivarInSLP.of_truncBivar_eq {F : Type*} [CommSemiring F] {σ : Type*} {M D : ℕ}
    {L : List (MvPolynomial σ F)} {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (heq : truncBivar M D P = truncBivar M D Q) (h : BivarInSLP M D L P) : BivarInSLP M D L Q := by
  intro j hj i hi
  have hc := congrArg (fun R ↦ (R.coeff j).coeff i) heq
  simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi] at hc
  rw [← hc]
  exact h j hj i hi

theorem BivarInSLP.mono_deg {F : Type*} [CommSemiring F] {σ : Type*} {M₁ M₂ D₁ D₂ : ℕ}
    (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) {L : List (MvPolynomial σ F)}
    {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (h : BivarInSLP M₂ D₂ L P) : BivarInSLP M₁ D₁ L P :=
  fun j hj i hi ↦ h j (lt_of_lt_of_le hj hD) i (lt_of_lt_of_le hi hM)

private lemma bivarPointwise_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D c : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (R : Polynomial (Polynomial (MvPolynomial σ F)))
    (hstep : ∀ j < D, ∀ i < M, ∀ La, IsArithSLPFrom n x La → L <+: La →
      ∃ Lb, IsArithSLPFrom n x Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + c ∧
        (R.coeff j).coeff i ∈ Lb) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + c * (M * D) ∧
      BivarInSLP M D L' R := by
  classical
  have hfin : ∀ s : Finset (ℕ × ℕ), s ⊆ Finset.range D ×ˢ Finset.range M →
      ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + c * s.card ∧
        ∀ p ∈ s, (R.coeff p.1).coeff p.2 ∈ L' := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨L, hL, List.prefix_refl L, by simp, fun _ h ↦ absurd h (by simp)⟩
    | @insert p s hp ih =>
      intro hs
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih ((Finset.subset_insert p s).trans hs)
      have hp' := Finset.mem_product.mp (hs (Finset.mem_insert_self p s))
      obtain ⟨L₂, hL₂, hp₂, hl₂, hmp⟩ :=
        hstep p.1 (Finset.mem_range.mp hp'.1) p.2 (Finset.mem_range.mp hp'.2) L₁ hL₁ hp₁
      refine ⟨L₂, hL₂, hp₁.trans hp₂, ?_, fun q hq ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hp, Nat.mul_succ]
        omega
      · rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact hmp
        · exact hp₂.subset (hm₁ q hqs)
  obtain ⟨L', hL', hp', hl', hm'⟩ := hfin (Finset.range D ×ˢ Finset.range M) Finset.Subset.rfl
  refine ⟨L', hL', hp', ?_, fun j hj i hi ↦
    hm' (j, i) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩)⟩
  simpa [Finset.card_product, mul_comm] using hl'

/-- Every constant bivariate polynomial `P` (whose `(t, Y)` coefficients all lie in `F`) can be
materialized into `L` in at most `M * D` constant gates. -/
theorem bivarConst_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (P : Polynomial (Polynomial F)) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + M * D ∧
      BivarInSLP M D L' (P.map (Polynomial.mapRingHom MvPolynomial.C)) := by
  obtain ⟨L', hL', hp', hl', hm'⟩ :=
    bivarPointwise_inSLP (c := 1) hL (P.map (Polynomial.mapRingHom MvPolynomial.C))
      fun j _ i _ La hLa _ ↦ by
        obtain ⟨Lb, hLb, hpb, hlb, hca⟩ := hLa.extend_const ((P.coeff j).coeff i)
        exact ⟨Lb, hLb, hpb, by omega, by simpa [Polynomial.coeff_map] using hca⟩
  exact ⟨L', hL', hp', by simpa using hl', hm'⟩

/-- Helper to add two truncated bivariate polynomials in `M * D` gates. -/
theorem bivarAdd_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP : BivarInSLP M D L P) (hQ : BivarInSLP M D L Q) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + M * D ∧
      BivarInSLP M D L' (P + Q) := by
  obtain ⟨L', hL', hp', hl', hm'⟩ := bivarPointwise_inSLP (c := 1) hL (P + Q)
    fun j hj i hi La hLa hpa ↦ by
      obtain ⟨Lb, hLb, hpb, hlb, hadd⟩ :=
        hLa.extend_add (hpa.subset (hP j hj i hi)) (hpa.subset (hQ j hj i hi))
      exact ⟨Lb, hLb, hpb, by omega, by simpa using hadd⟩
  exact ⟨L', hL', hp', by simpa using hl', hm'⟩

/-- Scale a truncated bivariate polynomial by a field scalar `a : F` in `1 + M * D` gates. -/
theorem bivarScale_inSLP {F : Type*} [CommSemiring F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (a : F)
    {P : Polynomial (Polynomial (MvPolynomial σ F))} (hP : BivarInSLP M D L P) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + 1 + M * D ∧
      BivarInSLP M D L' (Polynomial.C (Polynomial.C (MvPolynomial.C a)) * P) := by
  obtain ⟨L₀, hL₀, hp₀, hl₀, hca⟩ := hL.extend_const a
  obtain ⟨L', hL', hp', hl', hm'⟩ := bivarPointwise_inSLP (c := 1) hL₀
    (Polynomial.C (Polynomial.C (MvPolynomial.C a)) * P) fun j hj i hi La hLa hpa ↦ by
      obtain ⟨Lb, hLb, hpb, hlb, hmul⟩ :=
        hLa.extend_mul (hpa.subset hca) (hpa.subset (hp₀.subset (hP j hj i hi)))
      exact ⟨Lb, hLb, hpb, by omega, by simpa [Polynomial.coeff_C_mul] using hmul⟩
  exact ⟨L', hL', hp₀.trans hp', by omega, hm'⟩

/-- Helper to subtract two truncated bivariate polynomials in `1 + 2 * (M * D)` gates by emitting
`C (-1)` once, scaling `Q`, and adding to `P`. -/
theorem bivarSub_inSLP {F : Type*} [CommRing F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP : BivarInSLP M D L P) (hQ : BivarInSLP M D L Q) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + 1 + 2 * (M * D) ∧
      BivarInSLP M D L' (P - Q) := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hneg⟩ := bivarScale_inSLP hL (-1 : F) hQ
  obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := bivarAdd_inSLP hL₁ (hP.mono_list hp₁) hneg
  refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, hadd.of_truncBivar_eq ?_⟩
  congr 1
  rw [map_neg, map_one, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_neg, Polynomial.C_1]
  ring

private lemma polyMulTarget_truncPoly_inp {A : Type*} [CommSemiring A] (N : ℕ)
    (p q : Polynomial A) (k : Fin (2 * N + 1)) :
    polyMulTarget A N
      (fun j : Fin (2 * (N + 1)) ↦
        if j.val < N then p.coeff j.val
        else if N + 1 ≤ j.val ∧ j.val < N + 1 + N then q.coeff (j.val - (N + 1))
        else 0) k =
      (truncPoly N p * truncPoly N q).coeff k.val := by
  rw [polyMulTarget_eq_coeff_mul]
  refine congrArg (fun r : Polynomial A ↦ r.coeff k.val) (congrArg₂ (· * ·) ?_ ?_)
  · ext d
    rw [coeff_sum_monomial_fin, coeff_truncPoly]
    dsimp only
    split_ifs <;> first | rfl | omega
  · ext d
    rw [coeff_sum_monomial_fin, coeff_truncPoly]
    dsimp only
    split_ifs <;> first | rfl | omega | exact congrArg q.coeff (by omega)

/-- Truncated univariate polynomial multiplication in `R[t]/(t^M)` (where `R = MvPolynomial σ F`):
appends at most `1 + polyMulComplexity F M` entries to `L`. -/
theorem polyTruncMul_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*} {n M : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {p q : Polynomial (MvPolynomial σ F)}
    (hp : ∀ i < M, p.coeff i ∈ L) (hq : ∀ i < M, q.coeff i ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + 1 + polyMulComplexity F M ∧
      ∀ i < M, (p * q).coeff i ∈ L' := by
  classical
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  obtain ⟨ct, hct_sz, hct_alg⟩ := exists_circuit_polyMulTarget_algebra F M
  let ab : Fin (2 * (M + 1)) → MvPolynomial σ F := fun i ↦
    if i.val < M then p.coeff i.val
    else if M + 1 ≤ i.val ∧ i.val < M + 1 + M then q.coeff (i.val - (M + 1))
    else 0
  have hab : ∀ i, ab i ∈ L₀ := fun i ↦ by
    dsimp only [ab]
    split_ifs with h1 h2
    · exact hp₀.subset (hp i.val h1)
    · exact hp₀.subset (hq (i.val - (M + 1)) (by omega))
    · simpa using h0
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := hL₀.extend_circuit ct ab hab
  refine ⟨L₁, hL₁, hp₀.trans hp₁, by omega, fun i hi ↦ ?_⟩
  have hev := hm₁ ⟨i, by omega⟩
  rw [show ct.eval (arithInterpretationWith F MvPolynomial.C) ab ⟨i, by omega⟩ =
      polyMulTarget (MvPolynomial σ F) M ab ⟨i, by omega⟩ from
        congrFun (hct_alg (A := MvPolynomial σ F) ab) ⟨i, by omega⟩,
    polyMulTarget_truncPoly_inp M p q ⟨i, by omega⟩] at hev
  have htr := congrArg (fun r : Polynomial (MvPolynomial σ F) ↦ r.coeff i)
    (truncPoly_mul_truncPoly M p q)
  simp only [coeff_truncPoly, hi, ↓reduceIte] at htr
  exact htr ▸ hev

/-- Truncated bivariate multiplication in `(R[t]/(t^M))[Y]`: given `P` and `Q` of `Y`-degree `< D`
present in `L`, computes `truncBivar M (2 * D) (P * Q)` (in fact all `Y`-coefficients `< 2 * D + 1`
of `truncBivar M D P * truncBivar M D Q`) in at most
`1 + polyMulComplexity F D * (1 + polyMulComplexity F M)` gates. -/
theorem bivarMul_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*} {n M D : ℕ}
    {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP : BivarInSLP M D L P) (hQ : BivarInSLP M D L Q) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length + 1 + polyMulComplexity F D * (1 + polyMulComplexity F M) ∧
      BivarInSLP M (2 * D + 1) L' (truncBivar M D P * truncBivar M D Q) := by
  classical
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  obtain ⟨cY, hcY_sz, hcY_alg⟩ := exists_circuit_polyMulTarget_algebra F D
  let RT := Polynomial (MvPolynomial σ F)
  let inp : Fin (2 * (D + 1)) → RT := fun j ↦
    if j.val < D then (truncBivar M D P).coeff j.val
    else if D + 1 ≤ j.val ∧ j.val < D + 1 + D then
      (truncBivar M D Q).coeff (j.val - (D + 1))
    else 0
  have hinp_mem : ∀ j (i : ℕ), i < M → (inp j).coeff i ∈ L₀ := fun j i hi ↦ by
    dsimp only [inp]
    split_ifs with h1 h2
    · simpa [h1, hi] using hp₀.subset (hP j.val h1 i hi)
    · simpa [show j.val - (D + 1) < D by omega, hi] using
        hp₀.subset (hQ (j.val - (D + 1)) (by omega) i hi)
    · simpa using h0
  have hsim : ∀ {g : ℕ} (prog : Program (arithSignature F) (2 * (D + 1)) g),
      ∃ L', IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧
        L'.length ≤ L₀.length + g * (1 + polyMulComplexity F M) ∧
        ∀ w : Wire (2 * (D + 1)) g, ∀ i < M,
          (prog.trace (arithInterpretationWith F (algebraMap F RT)) inp w).coeff i ∈ L' := by
    intro g prog
    induction prog with
    | empty =>
      exact ⟨L₀, hL₀, List.prefix_refl L₀, by simp, fun
        | .input j, i, hi => by simpa using hinp_mem j i hi
        | .gate j, _, _ => j.elim0⟩
    | @gate g prog line ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, htr₁⟩ := ih
      rcases line with ⟨op, wires⟩
      obtain ⟨L₂, hL₂, hp₂, hl₂, hlast⟩ : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧
          L₂.length ≤ L₁.length + (1 + polyMulComplexity F M) ∧
          ∀ i < M, ((Program.gate prog ⟨op, wires⟩).trace
            (arithInterpretationWith F (algebraMap F RT)) inp
              (.gate (Fin.last g))).coeff i ∈ L₂ := by
        cases op with
        | const a =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          refine ⟨L₂, hL₂, hp₂, by omega, fun i _ ↦ ?_⟩
          rw [Program.trace_gate_last]
          change (Polynomial.C (MvPolynomial.C a)).coeff i ∈ L₂
          cases i with
          | zero => simpa using hca
          | succ _ => simpa using hp₂.subset (hp₁.subset h0)
        | add =>
          let tr := prog.trace (arithInterpretationWith F (algebraMap F RT)) inp
          obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ := hL₁.extend_add_family
            (fun i : Fin M ↦ (tr (wires 0)).coeff i.val)
            (fun i : Fin M ↦ (tr (wires 1)).coeff i.val)
            (fun i ↦ htr₁ (wires 0) i.val i.isLt) (fun i ↦ htr₁ (wires 1) i.val i.isLt)
          have := two_mul_add_one_le_polyMulComplexity F M
          refine ⟨L₂, hL₂, hp₂, by omega, fun i hi ↦ ?_⟩
          rw [Program.trace_gate_last]
          simpa [Line.eval, Program.trace, arithInterpretationWith, tr, RT, Polynomial.coeff_add]
            using hm₂ ⟨i, hi⟩
        | mul =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hm₂⟩ :=
            polyTruncMul_inSLP hL₁ (htr₁ (wires 0)) (htr₁ (wires 1))
          refine ⟨L₂, hL₂, hp₂, by omega, fun i hi ↦ ?_⟩
          rw [Program.trace_gate_last]
          exact hm₂ i hi
      refine ⟨L₂, hL₂, hp₁.trans hp₂, ?_, fun w i hi ↦ ?_⟩
      · rw [Nat.succ_mul]
        omega
      · cases w using Wire.lastCases with
        | castSucc w' =>
          rw [Program.trace_gate_castSucc]
          exact hp₂.subset (htr₁ w' i hi)
        | last => exact hlast i hi
  obtain ⟨L', hL', hp', hl', htr'⟩ := hsim cY.program
  have htr_id (Z : Polynomial RT) : truncPoly D (truncBivar M D Z) = truncBivar M D Z := by
    ext j
    simp only [coeff_truncPoly, coeff_truncBivar]
    split_ifs <;> rfl
  refine ⟨L', hL', hp₀.trans hp', ?_, fun j hj i hi ↦ ?_⟩
  · rw [hcY_sz] at hl'
    omega
  · have hev := htr' (cY.outputs ⟨j, hj⟩) i hi
    change (cY.eval (arithInterpretationWith F (algebraMap F RT)) inp ⟨j, hj⟩).coeff i ∈ L' at hev
    rw [hcY_alg, polyMulTarget_truncPoly_inp, htr_id P, htr_id Q] at hev
    exact hev

/-! ### Polynomial reflection, Newton reciprocals, Barrett division, and binary powering -/

/-- Polynomial reflection `Polynomial.reflect N` preserves `BivarInSLP` without adding gates. -/
theorem bivarInSLP_reflect {F : Type*} [CommSemiring F] {σ : Type*} {M N K : ℕ}
    {L : List (MvPolynomial σ F)} {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hKN : K ≤ N + 1) (hP : BivarInSLP M (N + 1) L P) :
    BivarInSLP M K L (Polynomial.reflect N P) := by
  intro j hj i hi
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : j ≤ N)]
  exact hP (N - j) (by omega) i hi

private lemma bivarInSLP_pad_zero {F : Type*} [CommSemiring F] {σ : Type*} {M D₁ D₂ : ℕ}
    {L : List (MvPolynomial σ F)} {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (h0 : (0 : MvPolynomial σ F) ∈ L) (hP : BivarInSLP M D₁ L P)
    (hP_deg : ∀ j ≥ D₁, P.coeff j = 0) : BivarInSLP M D₂ L P := fun j _ i hi ↦ by
  by_cases hj : j < D₁
  · exact hP j hj i hi
  · rw [hP_deg j (by omega), Polynomial.coeff_zero]
    simpa using h0

private lemma truncBivar_eq_of_coeff_zero {A : Type*} [Semiring A] {M D₀ D₁ D₂ : ℕ}
    (h₁ : D₀ ≤ D₁) (h₂ : D₀ ≤ D₂) {P : Polynomial (Polynomial A)}
    (hP_deg : ∀ j ≥ D₀, P.coeff j = 0) :
    truncBivar M D₁ P = truncBivar M D₂ P := by
  ext j i
  by_cases hj : j < D₀
  · by_cases hi : i < M <;> simp [hi, show j < D₁ by omega, show j < D₂ by omega]
  · by_cases h1 : j < D₁ <;> by_cases h2 : j < D₂ <;> simp [h1, h2, hP_deg j (by omega)]

/-- Pure ring-level quadratic Newton step modulo `(t^M, Y^K)`: if
`W * U ≡ 1 (mod t^M, Y^{min r K})`, then
`W' = truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U))` satisfies
`W' * U ≡ 1 (mod t^M, Y^{min (2 * r) K})`. -/
theorem truncBivar_newton_step {A : Type*} [CommRing A] {M r K : ℕ}
    {W U : Polynomial (Polynomial A)}
    (hinv : truncBivar M (min r K) (W * U) = truncBivar M (min r K) 1) :
    truncBivar M (min (2 * r) K)
      (truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U)) * U) =
      truncBivar M (min (2 * r) K) 1 := by
  have hmin : min (2 * r) K ≤ K := min_le_right _ _
  have hinner : truncBivar M (min (2 * r) K)
      (truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U))) =
      truncBivar M (min (2 * r) K) (W * (2 - W * U)) := by
    rw [truncBivar_truncBivar_of_le hmin]
    refine truncBivar_mul_congr rfl ?_
    rw [truncBivar_sub, truncBivar_sub]
    congr 1
    exact truncBivar_mul_congr (truncBivar_truncBivar_of_le hmin W)
      (truncBivar_truncBivar_of_le hmin U)
  rw [truncBivar_mul_congr hinner rfl]
  suffices hzero : truncBivar M (min (2 * r) K) (1 - W * (2 - W * U) * U) = 0 by
    rw [truncBivar_sub] at hzero
    exact (sub_eq_zero.mp hzero).symm
  rw [show 1 - W * (2 - W * U) * U = (1 - W * U) * (1 - W * U) by ring]
  ext j i
  by_cases hj : j < min (2 * r) K <;> by_cases hi : i < M <;>
    simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_zero,
      Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun pq hpq ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
  have := Finset.mem_antidiagonal.mp hpq
  have := Finset.mem_antidiagonal.mp hab
  have hlow (d : ℕ) (hd : d < min r K) (c : ℕ) (hc : c < M) :
      ((1 - W * U).coeff d).coeff c = 0 := by
    have hEq := congrArg (fun Z ↦ (Z.coeff d).coeff c) hinv
    simp only [coeff_truncBivar, hd, ↓reduceIte, coeff_truncPoly, hc] at hEq
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hEq, sub_self]
  by_cases h1 : pq.1 < min r K
  · rw [hlow pq.1 h1 ab.1 (by omega), zero_mul]
  · rw [hlow pq.2 (by omega) ab.2 (by omega), mul_zero]

/-- Quadratic Newton reciprocal in `(R[t]/(t^M))[Y]`: given `U` with `U.coeff 0 ≡ 1 (mod t^M)`
and `BivarInSLP M K L U`, computes `W` (`Y`-degree `< K`) with
`truncBivar M K (W * U) = truncBivar M K 1` in `O((Nat.log 2 K + 1) * M(M) * M(K))` gates. -/
theorem newtonInv_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*}
    {n M K : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {U : Polynomial (Polynomial (MvPolynomial σ F))} (hU : BivarInSLP M K L U)
    (hU0 : ∀ i < M, (U.coeff 0).coeff i = if i = 0 then 1 else 0) :
    ∃ (W : Polynomial (Polynomial (MvPolynomial σ F))) (L' : List (MvPolynomial σ F)),
      IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        (Nat.log 2 K + 2) * (3 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) +
          3 * (M * K)) ∧
      BivarInSLP M K L' W ∧
      truncBivar M K W = W ∧
      truncBivar M K (W * U) = truncBivar M K 1 := by
  classical
  let R := MvPolynomial σ F
  let RT := Polynomial R
  let stepCost := 3 + 2 * polyMulComplexity F K * (1 + polyMulComplexity F M) + 3 * (M * K)
  have hstep : ∀ (r : ℕ) (W : Polynomial RT) (La : List R),
      IsArithSLPFrom n x La → L <+: La → BivarInSLP M K La W →
      truncBivar M (min r K) (W * U) = truncBivar M (min r K) 1 →
      ∃ (W' : Polynomial RT) (Lb : List R),
        IsArithSLPFrom n x Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + stepCost ∧
        BivarInSLP M K Lb W' ∧ truncBivar M K W' = W' ∧
        truncBivar M (min (2 * r) K) (W' * U) = truncBivar M (min (2 * r) K) 1 := by
    intro r W La hLa hpa hW hWinv
    obtain ⟨L₁, hL₁, hp₁, hl₁, hWU⟩ := bivarMul_inSLP hLa hW (hU.mono_list hpa)
    obtain ⟨L₂, hL₂, hp₂, hl₂, htwo⟩ :=
      bivarConst_inSLP (D := K) hL₁ (2 : Polynomial (Polynomial F))
    obtain ⟨L₃, hL₃, hp₃, hl₃, hdiff⟩ :=
      bivarSub_inSLP hL₂ htwo ((hWU.mono_list hp₂).mono_deg le_rfl (by omega))
    obtain ⟨L₄, hL₄, hp₄, hl₄, hW'⟩ :=
      bivarMul_inSLP hL₃ (hW.mono_list (hp₁.trans (hp₂.trans hp₃))) hdiff
    refine ⟨truncBivar M K (W * (2 - truncBivar M K W * truncBivar M K U)), L₄, hL₄,
      hp₁.trans (hp₂.trans (hp₃.trans hp₄)), ?_,
      (hW'.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
        rw [Polynomial.map_ofNat, truncBivar_mul_truncBivar, truncBivar_idem]),
      truncBivar_idem M K _, truncBivar_newton_step hWinv⟩
    dsimp only [stepCost]
    rw [two_mul, add_mul]
    omega
  obtain ⟨L₀, hL₀, hp₀, hl₀, hW₀⟩ := bivarConst_inSLP hL (1 : Polynomial (Polynomial F))
  let W₀ : Polynomial RT := truncBivar M K 1
  have hW₀_inv : truncBivar M (min 1 K) (W₀ * U) = truncBivar M (min 1 K) 1 := by
    rw [truncBivar_mul_congr (truncBivar_truncBivar_of_le (min_le_right 1 K) 1) rfl, one_mul]
    refine truncBivar_eq_of_coeff_eq fun j hj i hi ↦ ?_
    obtain rfl : j = 0 := by omega
    rw [hU0 i hi, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_one]
  have hiter : ∀ s : ℕ, ∃ (W : Polynomial RT) (L' : List R),
      IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧ L'.length ≤ L₀.length + s * stepCost ∧
      BivarInSLP M K L' W ∧ truncBivar M K W = W ∧
      truncBivar M (min (2 ^ s) K) (W * U) = truncBivar M (min (2 ^ s) K) 1 := by
    intro s
    induction s with
    | zero =>
      exact ⟨W₀, L₀, hL₀, List.prefix_refl L₀, by simp,
        hW₀.of_truncBivar_eq (by rw [Polynomial.map_one, truncBivar_idem]),
        truncBivar_idem M K 1, hW₀_inv⟩
    | succ s ih =>
      obtain ⟨W, La, hLa, hpa, hla, hWm, _, hWi⟩ := ih
      obtain ⟨W', Lb, hLb, hpb, hlb, hW'm, hW'tr, hW'i⟩ :=
        hstep (2 ^ s) W La hLa (hp₀.trans hpa) hWm hWi
      refine ⟨W', Lb, hLb, hpa.trans hpb, ?_,
        hW'm, hW'tr, by simpa [pow_succ'] using hW'i⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨W, L', hL', hp', hl', hWm, hWtr, hWi⟩ := hiter (Nat.log 2 K + 1)
  rw [min_eq_right (Nat.lt_pow_succ_log_self (by decide) K).le] at hWi
  refine ⟨W, L', hL', hp₀.trans hp', ?_, hWm, hWtr, hWi⟩
  rw [show Nat.log 2 K + 2 = Nat.log 2 K + 1 + 1 by omega, add_mul, one_mul]
  dsimp only [stepCost] at hl' ⊢
  omega

/-- Pure ring-level Barrett division-remainder identity modulo `(t^M, Y^{D+K})`: given `B` of
`Y`-degree `≤ D` and a reciprocal `W` of `Polynomial.reflect D B` modulo `(t^M, Y^K)`, the quotient
`Q = Polynomial.reflect (K - 1) (truncBivar M K (Polynomial.reflect (D + K - 1) P * W))` and
remainder `Rem = truncBivar M D (P - Q * B)` satisfy
`truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P`. -/
theorem truncBivar_barrett_divRem {A : Type*} [CommRing A] {M D K : ℕ} (hK : 1 ≤ K)
    {B W P : Polynomial (Polynomial A)} (hB_deg : ∀ j > D, B.coeff j = 0)
    (hW_inv : truncBivar M K (W * Polynomial.reflect D B) = truncBivar M K 1) :
    let Q := Polynomial.reflect (K - 1) (truncBivar M K (Polynomial.reflect (D + K - 1) P * W))
    let Rem := truncBivar M D (P - Q * B)
    truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P := by
  intro Q Rem
  have hQ_deg : Q.natDegree ≤ K - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt (by omega : K - 1 < j)]
    simp [show ¬ j < K by omega]
  have hrev_zero : truncBivar M K (Polynomial.reflect (D + K - 1) (P - Q * B)) = 0 := by
    have hmul : Polynomial.reflect (D + K - 1) (Q * B) =
        Polynomial.reflect (K - 1) Q * Polynomial.reflect D B := by
      rw [show D + K - 1 = (K - 1) + D by omega]
      exact Polynomial.reflect_mul Q B hQ_deg (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hB_deg)
    rw [Polynomial.reflect_sub, hmul, Polynomial.reflect_reflect, truncBivar_sub,
      truncBivar_mul_congr (truncBivar_idem M K _) rfl, mul_assoc,
      truncBivar_mul_congr rfl hW_inv, mul_one, sub_self]
  ext j i
  by_cases hj : j < D + K <;> by_cases hi : i < M <;>
    simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hi, Polynomial.coeff_zero,
      Polynomial.coeff_add]
  by_cases hjD : j < D
  · simp [Rem, hjD, hi]
  · have hEq := congrArg (fun Z ↦ (Z.coeff (D + K - 1 - j)).coeff i) hrev_zero
    simp only [coeff_truncBivar, show D + K - 1 - j < K by omega, ↓reduceIte, coeff_truncPoly, hi,
      Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : D + K - 1 - j ≤ D + K - 1),
      Polynomial.coeff_zero, show D + K - 1 - (D + K - 1 - j) = j by omega,
      Polynomial.coeff_sub, sub_eq_zero] at hEq
    simp [Rem, hjD, hEq]

/-- Barrett Euclidean division and remainder in `(R[t]/(t^M))[Y]`: given `B` of `Y`-deg `≤ D`,
a precomputed reciprocal `W` of `Polynomial.reflect D B` modulo `(t^M, Y^K)`, and `P`,
computes `Q` (`Y`-degree `< K`) and `Rem` (`Y`-degree `< D`) with
`truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P` in
`O(M(M) * M(max (D + 1) K))` gates. -/
theorem barrettDivRem_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*}
    {n M D K : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {B W P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hB_deg : ∀ j > D, B.coeff j = 0)
    (hB : BivarInSLP M (D + 1) L B) (hW : BivarInSLP M K L W) (hP : BivarInSLP M (D + K) L P)
    (hW_inv : truncBivar M K (W * Polynomial.reflect D B) = truncBivar M K 1) :
    ∃ (Q Rem : Polynomial (Polynomial (MvPolynomial σ F))) (L' : List (MvPolynomial σ F)),
      IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length +
        4 + 2 * polyMulComplexity F (max (D + 1) K) * (1 + polyMulComplexity F M) +
          2 * (M * (D + K)) ∧
      BivarInSLP M K L' Q ∧ BivarInSLP M D L' Rem ∧
      truncBivar M K Q = Q ∧ truncBivar M D Rem = Rem ∧
      truncBivar M (D + K) (Q * B + Rem) = truncBivar M (D + K) P := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨0, truncBivar M D P, L, hL, List.prefix_refl _, by omega,
      fun _ hj _ _ ↦ absurd hj (Nat.not_lt_zero _),
      hP.of_truncBivar_eq (truncBivar_idem M D P).symm, by simp [truncBivar],
      truncBivar_idem M D P, by simp [truncBivar_idem]⟩
  let RT := Polynomial (MvPolynomial σ F)
  let S := max (D + 1) K
  have hrevP : BivarInSLP M K L (Polynomial.reflect (D + K - 1) P) :=
    bivarInSLP_reflect (by omega) (by simpa [show D + K - 1 + 1 = D + K by omega] using hP)
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have h0' : (0 : MvPolynomial σ F) ∈ L₀ := by simpa using h0
  have hpad_S (Z : Polynomial RT) (hZ : BivarInSLP M K L Z) :
      BivarInSLP M S L₀ (truncBivar M K Z) :=
    bivarInSLP_pad_zero h0' ((hZ.mono_list hp₀).of_truncBivar_eq (truncBivar_idem M K Z).symm)
      fun j hj ↦ by simp [show ¬ j < K by omega]
  obtain ⟨L₁, hL₁, hp₁, hl₁, hQW_mem⟩ :=
    bivarMul_inSLP (D := S) hL₀ (hpad_S _ hrevP) (hpad_S _ hW)
  let Qrev : Polynomial RT := truncBivar M K (Polynomial.reflect (D + K - 1) P * W)
  let Q : Polynomial RT := Polynomial.reflect (K - 1) Qrev
  have hQ_deg : ∀ j ≥ K, Q.coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt (by omega : K - 1 < j)]
    simp [Qrev, RT, show ¬ j < K by omega]
  have hQ_tr : truncBivar M K Q = Q := by
    ext j i
    by_cases hj : j < K
    · by_cases hi : i < M <;>
        simp [Q, Qrev, hj, hi, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : j ≤ K - 1),
          show K - 1 - j < K by omega]
    · simp [hj, hQ_deg j (by omega)]
  have hQ_mem : BivarInSLP M K L₁ Q :=
    bivarInSLP_reflect (by omega) <| by
      simpa [show K - 1 + 1 = K by omega] using
        (hQW_mem.mono_deg le_rfl (by omega)).of_truncBivar_eq
          (by rw [truncBivar_mul_congr
                (truncBivar_truncBivar_of_le (by omega : K ≤ S) _ |>.trans (truncBivar_idem M K _))
                (truncBivar_truncBivar_of_le (by omega : K ≤ S) _ |>.trans (truncBivar_idem M K _)),
              truncBivar_idem])
  obtain ⟨L₂, hL₂, hp₂, hl₂, hQB_mem⟩ := bivarMul_inSLP (D := S) hL₁
    (bivarInSLP_pad_zero (hp₁.subset h0') hQ_mem hQ_deg)
    (bivarInSLP_pad_zero (hp₁.subset h0') (hB.mono_list (hp₀.trans hp₁))
      fun j hj ↦ hB_deg j (by omega))
  have hQB_DK : BivarInSLP M (D + K) L₂ (Q * B) :=
    (hQB_mem.mono_deg le_rfl (by omega)).of_truncBivar_eq (by
      rw [truncBivar_eq_of_coeff_zero (D₀ := K) (D₁ := S) (D₂ := D + K)
            (by omega) (by omega) hQ_deg,
        truncBivar_eq_of_coeff_zero (D₀ := D + 1) (D₁ := S) (D₂ := D + K) (by omega) (by omega)
          (fun j hj ↦ hB_deg j (by omega)),
        truncBivar_mul_truncBivar])
  obtain ⟨L₃, hL₃, hp₃, hl₃, hRem_DK⟩ :=
    bivarSub_inSLP (D := D + K) hL₂ (hP.mono_list (hp₀.trans (hp₁.trans hp₂))) hQB_DK
  refine ⟨Q, truncBivar M D (P - Q * B), L₃, hL₃, hp₀.trans (hp₁.trans (hp₂.trans hp₃)), ?_,
    hQ_mem.mono_list (hp₂.trans hp₃),
    (hRem_DK.mono_deg (M₁ := M) (D₁ := D) le_rfl (by omega)).of_truncBivar_eq
      (truncBivar_idem M D _).symm,
    hQ_tr, truncBivar_idem M D _, truncBivar_barrett_divRem hK hB_deg hW_inv⟩
  dsimp only [S] at hl₁ hl₂
  rw [two_mul, add_mul]
  omega

/-- Binary powering in `(R[t]/(t^M))[Y]`: given `P` of `Y`-degree `≤ d` present in `L` and `1 ≤ e`,
computes `truncBivar M (d * e + 1) (P ^ e)` in
`O((Nat.log 2 e + 1) * M(M) * M(d * e + 1))` gates. -/
theorem bivarPow_inSLP {F : Type*} [CommRing F] [IsDomain F] [Infinite F] {σ : Type*}
    {n M d e : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (he : 1 ≤ e) {P : Polynomial (Polynomial (MvPolynomial σ F))}
    (hP_deg : ∀ j > d, P.coeff j = 0) (hP : BivarInSLP M (d + 1) L P) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧
      L'.length ≤ L.length + 1 +
        (2 * Nat.log 2 e) * (1 + polyMulComplexity F (d * e + 1) * (1 + polyMulComplexity F M)) ∧
      BivarInSLP M (d * e + 1) L' (P ^ e) := by
  classical
  let D := d * e + 1
  obtain ⟨L₀, hL₀, hp₀, hl₀, h0⟩ := hL.extend_const (0 : F)
  have hP_D : BivarInSLP M D L₀ P :=
    bivarInSLP_pad_zero (by simpa using h0) (hP.mono_list hp₀) (fun j hj ↦ hP_deg j (by omega))
  let mulCost := 1 + polyMulComplexity F D * (1 + polyMulComplexity F M)
  have hmul_pow (a b : ℕ) (La : List (MvPolynomial σ F))
      (hLa : IsArithSLPFrom n x La) (hPa : BivarInSLP M D La (P ^ a))
      (hPb : BivarInSLP M D La (P ^ b)) :
      ∃ Lb, IsArithSLPFrom n x Lb ∧ La <+: Lb ∧ Lb.length ≤ La.length + mulCost ∧
        BivarInSLP M D Lb (P ^ (a + b)) := by
    obtain ⟨Lb, hLb, hpb, hlb, hm⟩ := bivarMul_inSLP (D := D) hLa hPa hPb
    refine ⟨Lb, hLb, hpb, ?_,
      (hm.mono_deg le_rfl (by omega)).of_truncBivar_eq (by rw [pow_add, truncBivar_mul_truncBivar])⟩
    dsimp only [mulCost]
    omega
  have hrec : ∀ k : ℕ, 1 ≤ k →
      ∃ L', IsArithSLPFrom n x L' ∧ L₀ <+: L' ∧
        L'.length ≤ L₀.length + (2 * Nat.log 2 k) * mulCost ∧
        BivarInSLP M D L' (P ^ k) := by
    intro k
    induction k using Nat.binaryRecFromOne with
    | zero => exact fun h ↦ by omega
    | one => exact fun _ ↦ ⟨L₀, hL₀, List.prefix_refl L₀, by simp, by simpa using hP_D⟩
    | bit b k hk ih =>
      intro _
      obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := ih (Nat.pos_of_ne_zero hk)
      obtain ⟨L₂, hL₂, hp₂, hl₂, hsq⟩ := hmul_pow k k L₁ hL₁ hm₁ hm₁
      have hcost : (2 * Nat.log 2 k) * mulCost + mulCost + mulCost =
          (2 * Nat.log 2 (Nat.bit b k)) * mulCost := by
        rw [Nat.log_two_bit hk]
        ring
      cases b with
      | false =>
        exact ⟨L₂, hL₂, hp₁.trans hp₂, by omega,
          (show Nat.bit false k = k + k by simp [Nat.bit_val, two_mul]) ▸ hsq⟩
      | true =>
        obtain ⟨L₃, hL₃, hp₃, hl₃, hm₃⟩ := hmul_pow (k + k) 1 L₂ hL₂ hsq
          (by simpa using hP_D.mono_list (hp₁.trans hp₂))
        exact ⟨L₃, hL₃, hp₁.trans (hp₂.trans hp₃), by omega,
          (show Nat.bit true k = (k + k) + 1 by simp [Nat.bit_val, two_mul]) ▸ hm₃⟩
  obtain ⟨L', hL', hp', hl', hm'⟩ := hrec e he
  refine ⟨L', hL', hp₀.trans hp', ?_, hm'⟩
  dsimp only [mulCost, D] at hl' ⊢
  omega

/-- Non-vacuity check over the non-field infinite integral domain `ℤ`: quadratic Newton inversion on
the non-constant, `t`-dependent unit `U = 1 + (1 + t) * Y` modulo `(t^2, Y^2)` produces a
reciprocal SLP with `(W.coeff 1).coeff 1 = -1`. -/
private example :
    let U : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)) :=
      1 + Polynomial.C (1 + Polynomial.X) * Polynomial.X
    ∃ (W : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)))
      (L' : List (MvPolynomial (Fin 1) ℤ)),
      IsArithSLPFrom 1 id L' ∧ BivarInSLP 2 2 L' W ∧
      truncBivar 2 2 (W * U) = truncBivar 2 2 1 ∧ (W.coeff 1).coeff 1 = -1 := by
  intro U
  let U₀ : Polynomial (Polynomial ℤ) := 1 + Polynomial.C (1 + Polynomial.X) * Polynomial.X
  obtain ⟨L₁, hL₁, _, _, hU₁⟩ := bivarConst_inSLP (M := 2) (D := 2) (isArithSLPFrom_inputs 1 id) U₀
  rw [show U₀.map (Polynomial.mapRingHom (MvPolynomial.C : ℤ →+* _)) = U by simp [U₀, U]] at hU₁
  have hU0 : ∀ i < 2, (U.coeff 0).coeff i = if i = 0 then 1 else 0 := fun i _ ↦ by
    simp [U, Polynomial.coeff_one]
  obtain ⟨W, L₂, hL₂, _, _, hWm, _, hWinv⟩ :=
    newtonInv_inSLP (M := 2) (K := 2) hL₁ hU₁ hU0
  let V : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)) :=
    1 - Polynomial.C (1 + Polynomial.X) * Polynomial.X
  have hUV : truncBivar 2 2 (U * V) = truncBivar 2 2 1 := by
    rw [show U * V = 1 - Polynomial.C ((1 + Polynomial.X) ^ 2) * Polynomial.X ^ 2 by
      dsimp only [U, V]
      rw [map_pow]
      ring]
    refine truncBivar_eq_of_coeff_eq fun j hj i _ ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [Polynomial.coeff_mul_X_pow']
  have hW_eq : truncBivar 2 2 W = truncBivar 2 2 V := by
    calc truncBivar 2 2 W = truncBivar 2 2 (W * 1) := by rw [mul_one]
      _ = truncBivar 2 2 (W * (U * V)) := by
          rw [← truncBivar_mul_truncBivar, ← hUV, truncBivar_mul_truncBivar]
      _ = truncBivar 2 2 (W * U * V) := by rw [mul_assoc]
      _ = truncBivar 2 2 V := by
          rw [← truncBivar_mul_truncBivar, hWinv, truncBivar_mul_truncBivar, one_mul]
  refine ⟨W, L₂, hL₂, hWm, hWinv, ?_⟩
  simpa [V, Polynomial.coeff_one, Polynomial.coeff_mul_X _ 0] using
    congrArg (fun Z ↦ (Z.coeff 1).coeff 1) hW_eq

/-- Non-vacuity check over `ℤ`: Barrett Euclidean division of `P = Y^2 + Y + 1` by `B = Y + t`
modulo `(t^2, Y^3)` yields a remainder with `(Rem.coeff 0).coeff 0 = 1` and
`(Rem.coeff 0).coeff 1 = -1` (`Rem ≡ 1 - t (mod t^2)`). -/
private example :
    let B : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)) :=
      Polynomial.X + Polynomial.C Polynomial.X
    let P : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)) :=
      Polynomial.X ^ 2 + Polynomial.X + 1
    ∃ (Q Rem : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)))
      (L' : List (MvPolynomial (Fin 1) ℤ)),
      IsArithSLPFrom 1 id L' ∧ BivarInSLP 2 2 L' Q ∧ BivarInSLP 2 1 L' Rem ∧
      truncBivar 2 3 (Q * B + Rem) = truncBivar 2 3 P ∧
      (Rem.coeff 0).coeff 0 = 1 ∧ (Rem.coeff 0).coeff 1 = -1 := by
  intro B P
  let B₀ : Polynomial (Polynomial ℤ) := Polynomial.X + Polynomial.C Polynomial.X
  let W₀ : Polynomial (Polynomial ℤ) := 1 - Polynomial.C Polynomial.X * Polynomial.X
  let P₀ : Polynomial (Polynomial ℤ) := Polynomial.X ^ 2 + Polynomial.X + 1
  let W : Polynomial (Polynomial (MvPolynomial (Fin 1) ℤ)) :=
    1 - Polynomial.C Polynomial.X * Polynomial.X
  obtain ⟨L₁, hL₁, _, _, hB₁⟩ := bivarConst_inSLP (M := 2) (D := 2) (isArithSLPFrom_inputs 1 id) B₀
  obtain ⟨L₂, hL₂, hp₂, _, hW₂⟩ := bivarConst_inSLP (M := 2) (D := 2) hL₁ W₀
  obtain ⟨L₃, hL₃, hp₃, _, hP₃⟩ := bivarConst_inSLP (M := 2) (D := 3) hL₂ P₀
  rw [show B₀.map (Polynomial.mapRingHom (MvPolynomial.C : ℤ →+* _)) = B by simp [B₀, B]] at hB₁
  rw [show W₀.map (Polynomial.mapRingHom (MvPolynomial.C : ℤ →+* _)) = W by simp [W₀, W]] at hW₂
  rw [show P₀.map (Polynomial.mapRingHom (MvPolynomial.C : ℤ →+* _)) = P by simp [P₀, P]] at hP₃
  have hB_deg : ∀ j > 1, B.coeff j = 0 := fun j hj ↦ by
    simp [B, Polynomial.coeff_X_of_ne_one (by omega : j ≠ 1),
      Polynomial.coeff_C_of_ne_zero (by omega : j ≠ 0)]
  have hW_inv : truncBivar 2 2 (W * Polynomial.reflect 1 B) = truncBivar 2 2 1 := by
    have hrevB : Polynomial.reflect 1 B = 1 + Polynomial.C Polynomial.X * Polynomial.X := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rw [Polynomial.coeff_reflect]
      match j with
      | 0 => simp [B, Polynomial.revAt_le]
      | 1 => simp [B, Polynomial.revAt_le, Polynomial.coeff_one, Polynomial.coeff_mul_X]
      | j + 2 =>
        rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < j + 2)]
        simp [B, Polynomial.coeff_X_of_ne_one (by omega : j + 2 ≠ 1),
          Polynomial.coeff_C_of_ne_zero (by omega : j + 2 ≠ 0), Polynomial.coeff_one,
          Polynomial.coeff_mul_X]
    have hmul : W * (1 + Polynomial.C Polynomial.X * Polynomial.X) =
        1 - Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 := by
      dsimp only [W]
      rw [map_pow]
      ring
    rw [hrevB, hmul]
    refine truncBivar_eq_of_coeff_eq fun j hj i _ ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [Polynomial.coeff_mul_X_pow']
  obtain ⟨Q, Rem, L₄, hL₄, _, _, hQm, hRm, _, hRtr, hdiv⟩ :=
    barrettDivRem_inSLP (M := 2) (D := 1) (K := 2) hL₃ hB_deg
      (hB₁.mono_list (hp₂.trans hp₃)) (hW₂.mono_list hp₃) hP₃ hW_inv
  rw [show (1 + 2 : ℕ) = 3 by decide] at hdiv
  have hR1 : Rem.coeff 1 = 0 := by simpa using congrArg (fun Z ↦ Z.coeff 1) hRtr.symm
  have hc0 : (Q * B + Rem).coeff 0 = Q.coeff 0 * Polynomial.X + Rem.coeff 0 := by
    simp [Polynomial.coeff_mul, B]
  have hc1 : (Q * B + Rem).coeff 1 = Q.coeff 0 + Q.coeff 1 * Polynomial.X := by
    simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hR1, B]
  have hQ00 : (Q.coeff 0).coeff 0 = 1 := by
    have h := congrArg (fun Z ↦ (Z.coeff 1).coeff 0) hdiv
    simp only [coeff_truncBivar, coeff_truncPoly, show 1 < 3 by decide, show 0 < 2 by decide,
      ↓reduceIte, hc1] at h
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_one] using h
  refine ⟨Q, Rem, L₄, hL₄, hQm, hRm, hdiv, ?_, ?_⟩
  · have h := congrArg (fun Z ↦ (Z.coeff 0).coeff 0) hdiv
    simp only [coeff_truncBivar, coeff_truncPoly, show 0 < 3 by decide, show 0 < 2 by decide,
      ↓reduceIte, hc0] at h
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_one] using h
  · have h := congrArg (fun Z ↦ (Z.coeff 0).coeff 1) hdiv
    simp only [coeff_truncBivar, coeff_truncPoly, show 0 < 3 by decide, show 1 < 2 by decide,
      ↓reduceIte, hc0, Polynomial.coeff_add, Polynomial.coeff_mul_X, hQ00] at h
    have hP01 : (P.coeff 0).coeff 1 = 0 := by simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rw [hP01] at h
    exact eq_neg_of_add_eq_zero_right h

end Cslib.Circuits.Arithmetic
