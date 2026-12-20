/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic

import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-!
# Polynomial Multiplication Circuit Transfer and Straight-Line Composition

This module develops the core algebraic-complexity transfer lemmas for univariate polynomial
multiplication `Cslib.Circuits.Arithmetic.polyMulComplexity` and sets up straight-line polynomial
lists (`Cslib.Circuits.Arithmetic.IsArithSLPFrom`) bridging
`Cslib.Circuits.Arithmetic.ComputedWithin` and multi-output arithmetic circuits.

## Main definitions

* `Cslib.Circuits.Arithmetic.polyMulTarget`, `Cslib.Circuits.Arithmetic.polyMulComplexity`:
  univariate degree-`m` polynomial multiplication target map and its minimal gate count `M(m)`.
* `Cslib.Circuits.Arithmetic.IsArithSLPFrom`: straight-line list of multivariate polynomials
  starting from `n` input variables.

## Main results

* `Cslib.Circuits.Arithmetic.two_mul_add_one_le_polyMulComplexity`: linear lower bound
  $2m + 1 \le M(m)$ over any nontrivial commutative semiring.
* `Cslib.Circuits.Arithmetic.exists_circuit_polyMulTarget_algebra`: algebra transfer of optimal
  degree-$m$ multiplication circuits over an infinite integral domain $F$ to every commutative
  $F$-algebra.
* `Cslib.Circuits.Arithmetic.IsArithSLPFrom.extend_circuit`,
  `Cslib.Circuits.Arithmetic.IsArithSLPFrom.toCircuit`,
  `Cslib.Circuits.Arithmetic.IsArithSLPFrom.extend_aeval_computedWithin`: prefix-preserving circuit
  composition and affine-evaluation transfer for straight-line polynomial lists.
* `Cslib.Circuits.Arithmetic.polyMulComplexity_le_add_one`,
  `Cslib.Circuits.Arithmetic.polyMulComplexity_two_mul_add_one`,
  `Cslib.Circuits.Arithmetic.polyMulComplexity_two_mul`: monotonicity and doubling bounds
  $M(m_1) \le M(m_2) + 1$, $M(2m + 1) \le 6 M(m)$, and $M(2m) \le 6 M(m)$ over any commutative
  semiring.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits
open scoped BigOperators

/-! ### Univariate polynomial multiplication complexity -/

/-- Bilinear coefficient map multiplying two degree-`≤ m` univariate polynomials over `F`. -/
@[expose] def polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → F) : Fin (2 * m + 1) → F :=
  fun k ↦ ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      (fun p ↦ p.1.val + p.2.val = k.val),
    ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩

private theorem polyMulTarget_eq_sum (F : Type*) [CommSemiring F] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → F) (k : Fin (2 * m + 1)) : polyMulTarget F m ab k =
      ∑ ij ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p ↦ p.1.val + p.2.val = k.val),
      ab ⟨ij.1.val, by omega⟩ * ab ⟨m + 1 + ij.2.val, by omega⟩ := rfl

private lemma exists_computes_polyMulTarget (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size ≤ 2 * (m + 1) ^ 2 := by
  classical
  let S (k : Fin (2 * m + 1)) : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter fun p ↦ p.1.val + p.2.val = k.val
  let prodF (p : Fin (m + 1) × Fin (m + 1)) (ab : Fin (2 * (m + 1)) → F) : F :=
    ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩
  let z0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  have hS0 : S z0 = {(⟨0, by omega⟩, ⟨0, by omega⟩)} := by
    ext ⟨i, j⟩
    simp only [S, z0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, Fin.ext_iff]
    omega
  let b0 := (Synthesis.Builder.start (arithInterpretation F) (inputs (2 * (m + 1)))).add
    (Synthesis.arith_const (constant := id) (0 : F))
  have hprod (p : Fin (m + 1) × Fin (m + 1)) :
      Synthesis (arithInterpretation F) b0.wires {prodF p} 1 :=
    Synthesis.arith_mul (Or.inl ⟨⟨p.1.val, by omega⟩, rfl⟩)
      (Or.inl ⟨⟨m + 1 + p.2.val, by omega⟩, rfl⟩)
  let cost (k : Fin (2 * m + 1)) : ℕ := if k = z0 then 1 else 2 * (S k).card
  have hout (k : Fin (2 * m + 1)) :
      Synthesis (arithInterpretation F) b0.wires {fun ab ↦ polyMulTarget F m ab k} (cost k) := by
    by_cases hk : k = z0
    · subst hk
      simpa [cost, polyMulTarget, S, hS0, prodF] using hprod (⟨0, by omega⟩, ⟨0, by omega⟩)
    · simpa [cost, hk, polyMulTarget, S, prodF, Finset.sum_const, mul_comm, arithInterpretation]
        using Synthesis.arith_sum (S k) prodF (fun _ ↦ 1) (Or.inr rfl) (fun p _ ↦ hprod p)
  have hsum : ∑ k : Fin (2 * m + 1), (S k).card = (m + 1) ^ 2 := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))))
      (t := (Finset.univ : Finset (Fin (2 * m + 1))))
      (f := fun p ↦ (⟨p.1.val + p.2.val, by omega⟩ : Fin (2 * m + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [S, Fin.ext_iff, sq] using hcard.symm
  have hbudget : 1 + ∑ k, cost k ≤ 2 * (m + 1) ^ 2 := by
    have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦
      (show cost k + (if k = z0 then 1 else 0) = 2 * (S k).card by
        by_cases hk : k = z0 <;> simp [cost, hk, hS0])
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hsum] at htot
    omega
  exact ((b0.add (Synthesis.family _ cost hout)).finish Set.subset_union_right
    (by simpa [b0, Synthesis.Builder.add, Synthesis.Builder.start] using
      hbudget)).exists_circuit_outputs

/-- Univariate degree-$m$ polynomial multiplication complexity $M(m)$ over `F`: the minimum gate
count of an arithmetic circuit over `F` computing `polyMulTarget F m`. -/
@[expose] noncomputable def polyMulComplexity (F : Type*) [CommSemiring F] (m : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}

private lemma exists_polyMulTarget_min (F : Type*) [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.Computes (arithInterpretation F) (polyMulTarget F m) ∧
      c.size = polyMulComplexity F m := by
  obtain ⟨c₀, hc₀, _⟩ := exists_computes_polyMulTarget F m
  exact Nat.sInf_mem (s := {s : ℕ | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}) ⟨c₀.size, c₀, hc₀, rfl⟩

/-- Schoolbook multiplication bounds `polyMulComplexity F m` by `2 * (m + 1) ^ 2 = O(m^2)`. -/
theorem polyMulComplexity_le (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F m ≤ 2 * (m + 1) ^ 2 := by
  obtain ⟨c, hc, hs⟩ := exists_computes_polyMulTarget F m
  exact (Nat.sInf_le (s := {s | ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
    c.Computes (arithInterpretation F) (polyMulTarget F m) ∧ c.size = s}) ⟨c, hc, rfl⟩).trans hs

/-! ### Linear lower bound and algebra transfer for `polyMulComplexity` -/

private lemma circuit_eval_eq {σ : Signature} {n q : ℕ} {U : Type*}
    (c : Circuit σ n q) (i : Interpretation σ U) (x : Fin n → U) (k : Fin q) :
    c.eval i x k = c.program.trace i x (c.outputs k) := rfl

/-- `polyMulTarget A m ab k` is the `k`-th coefficient of the product of the two degree-`≤ m`
polynomials encoded by `ab`. -/
theorem polyMulTarget_eq_coeff_mul {A : Type*} [CommSemiring A] (m : ℕ)
    (ab : Fin (2 * (m + 1)) → A) (k : Fin (2 * m + 1)) :
    polyMulTarget A m ab k =
      ((∑ i : Fin (m + 1), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩)) *
       (∑ j : Fin (m + 1), Polynomial.monomial j.val (ab ⟨m + 1 + j.val, by omega⟩))).coeff
         k.val := by
  classical
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Polynomial.monomial_mul_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [← Finset.sum_product', polyMulTarget_eq_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> first | rfl | omega

/-- Over any nontrivial commutative semiring `F`, multiplying two degree-`m` polynomials requires at
least `2 * m + 1` arithmetic gates (`2 * m + 1 ≤ polyMulComplexity F m`). -/
theorem two_mul_add_one_le_polyMulComplexity (F : Type*) [CommSemiring F] [Nontrivial F] (m : ℕ) :
    2 * m + 1 ≤ polyMulComplexity F m := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  rw [← hsize]
  have hgate (k : Fin (2 * m + 1)) : ∃ j : Fin c.size, c.outputs k = .gate j := by
    rcases hout : c.outputs k with r | j
    · exfalso
      have hbad (ab : Fin (2 * (m + 1)) → F) (h1 : ab r = 1)
          (h0 : ∀ p : Fin (m + 1) × Fin (m + 1),
            ab ⟨p.1.val, by omega⟩ * ab ⟨m + 1 + p.2.val, by omega⟩ = 0) : False := by
        have hev := congrFun (hc ab) k
        rw [circuit_eval_eq, hout, Program.trace_input, h1, polyMulTarget_eq_sum,
          Finset.sum_eq_zero fun p _ ↦ h0 p] at hev
        exact one_ne_zero hev
      by_cases hr : r.val < m + 1
      · exact hbad (fun i ↦ if i.val < m + 1 then 1 else 0) (by simp [hr]) fun p ↦ by
          simp [show ¬ m + 1 + p.2.val < m + 1 by omega]
      · exact hbad (fun i ↦ if i.val < m + 1 then 0 else 1) (by simp [hr]) fun p ↦ by
          simp [p.1.isLt]
    · exact ⟨j, rfl⟩
  choose f hf using hgate
  have hinj : Function.Injective f := fun k₁ k₂ hEq ↦ by
    by_contra hne
    let aIdx : ℕ := min k₁.val m
    let bIdx : ℕ := k₁.val - aIdx
    let ab : Fin (2 * (m + 1)) → F := fun i ↦
      if i.val = aIdx ∨ i.val = m + 1 + bIdx then 1 else 0
    have hpoly (k : Fin (2 * m + 1)) :
        polyMulTarget F m ab k = (Polynomial.monomial k₁.val (1 : F)).coeff k.val := by
      rw [polyMulTarget_eq_coeff_mul,
        Finset.sum_eq_single (⟨aIdx, by omega⟩ : Fin (m + 1))
          (fun i _ hi ↦ by simp [ab, show i.val ≠ aIdx from fun h ↦ hi (Fin.ext h),
            show i.val ≠ m + 1 + bIdx by omega])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (⟨bIdx, by omega⟩ : Fin (m + 1))
          (fun j _ hj ↦ by simp [ab, show m + 1 + j.val ≠ aIdx by omega,
            show j.val ≠ bIdx from fun h ↦ hj (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [ab, Polynomial.monomial_mul_monomial, show aIdx + bIdx = k₁.val by omega]
    have heq_val : polyMulTarget F m ab k₁ = polyMulTarget F m ab k₂ := by
      rw [← congrFun (hc ab) k₁, ← congrFun (hc ab) k₂, circuit_eval_eq, circuit_eval_eq,
        hf k₁, hf k₂, hEq]
    rw [hpoly k₁, hpoly k₂, Polynomial.coeff_monomial] at heq_val
    simp [show k₁.val ≠ k₂.val from fun h ↦ hne (Fin.ext h)] at heq_val
  simpa using Fintype.card_le_of_injective f hinj

/-- Over an infinite integral domain `F`, an optimal degree-`m` polynomial multiplication circuit
computes formal polynomial multiplication over every commutative `F`-algebra `A`. -/
theorem exists_circuit_polyMulTarget_algebra (F : Type*) [CommRing F] [IsDomain F] [Infinite F]
    (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (2 * (m + 1)) (2 * m + 1),
      c.size = polyMulComplexity F m ∧
      ∀ {A : Type*} [CommSemiring A] [Algebra F A] (ab : Fin (2 * (m + 1)) → A),
        c.eval (arithInterpretationWith F (algebraMap F A)) ab = polyMulTarget A m ab := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m
  have hpoly (k : Fin (2 * m + 1)) :
      c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k =
        polyMulTarget (MvPolynomial (Fin (2 * (m + 1))) F) m MvPolynomial.X k :=
    MvPolynomial.funext fun ab ↦ by
      have hP : MvPolynomial.eval ab
          (c.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X k) =
          c.eval (arithInterpretation F) ab k := by
        simpa [arithInterpretation] using c.eval_arithInterpretationWith_mvPolynomial id ab k
      rw [hP, congrFun (hc ab) k]
      simp [polyMulTarget_eq_sum]
  refine ⟨c, hsize, fun {A} _ _ ab ↦ funext fun k ↦ ?_⟩
  have hmap := c.map_eval_arith (MvPolynomial.aeval ab).toRingHom MvPolynomial.C MvPolynomial.X k
  simp only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X] at hmap
  rw [← hmap, hpoly k]
  simp [polyMulTarget_eq_sum]

/-! ### Straight-line polynomial list builder (`IsArithSLPFrom`) -/

/-- `IsArithSLPFrom n x L` asserts that `L` is a straight-line list of polynomials in
`MvPolynomial σ F` whose first `n` entries are the input variables `X (x i)` and every subsequent
entry is a constant, sum, or product of two earlier entries. -/
@[expose] def IsArithSLPFrom {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) (L : List (MvPolynomial σ F)) : Prop :=
  n ≤ L.length ∧
  (∀ (i : Fin n) (hi : i.val < L.length), L[i.val] = MvPolynomial.X (x i)) ∧
  ∀ k (hk : k < L.length), n ≤ k →
    (∃ a : F, L[k] = MvPolynomial.C a) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) + L[j]'(hj.trans hk)) ∨
    (∃ i : ℕ, ∃ hi : i < k, ∃ j : ℕ, ∃ hj : j < k, L[k] = L[i]'(hi.trans hk) * L[j]'(hj.trans hk))

/-- Every prefix of input variables `(List.finRange n).map (fun i ↦ X (x i))` is a valid
`IsArithSLPFrom n x` of length `n`. -/
theorem isArithSLPFrom_inputs {F : Type*} [CommSemiring F] {σ : Type*}
    (n : ℕ) (x : Fin n → σ) :
    IsArithSLPFrom n x
      ((List.finRange n).map fun i ↦ (MvPolynomial.X (x i) : MvPolynomial σ F)) := by
  refine ⟨by simp, fun i _ ↦ by simp, fun k hk hge ↦ ?_⟩
  simp only [List.length_map, List.length_finRange] at hk
  omega

/-- Every variable `X (x i)` belongs to any `IsArithSLPFrom n x L`. -/
theorem mem_of_isArithSLPFrom_input {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (i : Fin n) :
    MvPolynomial.X (x i) ∈ L := by
  have hi : i.val < L.length := lt_of_lt_of_le i.isLt hL.1
  rw [← hL.2.1 i hi]
  exact List.getElem_mem hi

private lemma isArithSLPFrom_append_singleton {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (P : MvPolynomial σ F)
    (hP : (∃ a : F, P = MvPolynomial.C a) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] + L[j]) ∨
      (∃ i : ℕ, ∃ hi : i < L.length, ∃ j : ℕ, ∃ hj : j < L.length, P = L[i] * L[j])) :
    IsArithSLPFrom n x (L ++ [P]) := by
  have hlen := hL.1
  refine ⟨hlen.trans (by simp), fun i _ ↦ ?_, fun k hk hge ↦ ?_⟩
  · have hi : i.val < L.length := lt_of_lt_of_le i.isLt hlen
    rw [List.getElem_append_left hi]
    exact hL.2.1 i hi
  · simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [List.getElem_append_left hlt]
      rcases hL.2.2 k hlt hge with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · exact Or.inr (Or.inl ⟨i, hi, j, hj, by
          simpa only [List.getElem_append_left (hi.trans hlt),
            List.getElem_append_left (hj.trans hlt)] using hij⟩)
      · exact Or.inr (Or.inr ⟨i, hi, j, hj, by
          simpa only [List.getElem_append_left (hi.trans hlt),
            List.getElem_append_left (hj.trans hlt)] using hij⟩)
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      rcases hP with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨a, ha⟩
      · exact Or.inr (Or.inl ⟨i, hi, j, hj, by
          simpa only [List.getElem_append_left hi, List.getElem_append_left hj] using hij⟩)
      · exact Or.inr (Or.inr ⟨i, hi, j, hj, by
          simpa only [List.getElem_append_left hi, List.getElem_append_left hj] using hij⟩)

/-- Append a constant `C a` to an `IsArithSLPFrom`. -/
theorem IsArithSLPFrom.extend_const {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L) (a : F) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧
      MvPolynomial.C a ∈ L' :=
  ⟨L ++ [MvPolynomial.C a], isArithSLPFrom_append_singleton hL _ (Or.inl ⟨a, rfl⟩),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the sum `P + Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_add {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P + Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] + L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the product `P * Q` of two elements already in `L`. -/
theorem IsArithSLPFrom.extend_mul {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 1 ∧ P * Q ∈ L' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hQ
  exact ⟨L ++ [L[i] * L[j]],
    isArithSLPFrom_append_singleton hL _ (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩)),
    List.prefix_append L _, by simp, by simp⟩

/-- Append the difference `P - Q` of two elements already in `L` (`3` gates over a ring). -/
theorem IsArithSLPFrom.extend_sub {F : Type*} [CommRing F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P Q : MvPolynomial σ F} (hP : P ∈ L) (hQ : Q ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + 3 ∧ P - Q ∈ L' := by
  obtain ⟨L₁, hL₁, hp₁, hl₁, hm₁⟩ := hL.extend_const (-1 : F)
  obtain ⟨L₂, hL₂, hp₂, hl₂, hneg⟩ := hL₁.extend_mul hm₁ (hp₁.subset hQ)
  obtain ⟨L₃, hL₃, hp₃, hl₃, hsum⟩ := hL₂.extend_add (hp₂.subset (hp₁.subset hP)) hneg
  have heq : P + MvPolynomial.C (-1 : F) * Q = P - Q := by simp [sub_eq_add_neg]
  exact ⟨L₃, hL₃, hp₁.trans (hp₂.trans hp₃), by omega, heq ▸ hsum⟩

/-- Append a family of `k` pointwise sums `a j + b j` to an SLP `L` in at most `k` gates. -/
theorem IsArithSLPFrom.extend_add_family {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {k : ℕ} (a b : Fin k → MvPolynomial σ F) (ha : ∀ j, a j ∈ L) (hb : ∀ j, b j ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + k ∧
      ∀ j : Fin k, a j + b j ∈ L' := by
  induction k with
  | zero => exact ⟨L, hL, List.prefix_refl L, by omega, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)
      (fun j ↦ ha j.castSucc) (fun j ↦ hb j.castSucc)
    obtain ⟨Lb, hLb, hpb, hlb, hmb⟩ :=
      hLa.extend_add (hpa.subset (ha (Fin.last k))) (hpa.subset (hb (Fin.last k)))
    refine ⟨Lb, hLb, hpa.trans hpb, by omega, Fin.lastCases hmb fun j ↦ hpb.subset (hma j)⟩

/-- Execute an arbitrary arithmetic circuit `c : Circuit (arithSignature F) p q` on inputs
`inp : Fin p → MvPolynomial σ F` already present in `L`, appending exactly `c.size` entries. -/
theorem IsArithSLPFrom.extend_circuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n p q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (c : Circuit (arithSignature F) p q) (inp : Fin p → MvPolynomial σ F)
    (hinp : ∀ i, inp i ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + c.size ∧
      ∀ j : Fin q, c.eval (arithInterpretationWith F MvPolynomial.C) inp j ∈ L' := by
  have hprog : ∀ {g : ℕ} (prog : Program (arithSignature F) p g),
      ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length = L.length + g ∧
        ∀ w : Wire p g, prog.trace (arithInterpretationWith F MvPolynomial.C) inp w ∈ L' := by
    intro g prog
    induction prog with
    | empty =>
      refine ⟨L, hL, List.prefix_refl L, by simp, fun
        | .input i => by simpa using hinp i
        | .gate j => j.elim0⟩
    | @gate g prog line ih =>
      obtain ⟨L₁, hL₁, hp₁, hl₁, htr₁⟩ := ih
      rcases line with ⟨op, wires⟩
      obtain ⟨L₂, hL₂, hp₂, hl₂, hlast⟩ : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧
          L₂.length = L₁.length + 1 ∧
          (Program.gate prog ⟨op, wires⟩).trace (arithInterpretationWith F MvPolynomial.C) inp
            (.gate (Fin.last g)) ∈ L₂ := by
        cases op with
        | const a =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          exact ⟨L₂, hL₂, hp₂, hl₂,
            by simpa [Program.trace_gate_last, Line.eval, arithInterpretationWith] using hca⟩
        | add =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (htr₁ (wires 0)) (htr₁ (wires 1))
          exact ⟨L₂, hL₂, hp₂, hl₂,
            by simpa [Program.trace_gate_last, Line.eval, Program.trace, arithInterpretationWith]
              using hadd⟩
        | mul =>
          obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (htr₁ (wires 0)) (htr₁ (wires 1))
          exact ⟨L₂, hL₂, hp₂, hl₂,
            by simpa [Program.trace_gate_last, Line.eval, Program.trace, arithInterpretationWith]
              using hmul⟩
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun w ↦ ?_⟩
      cases w using Wire.lastCases with
      | castSucc w' =>
        rw [Program.trace_gate_castSucc]
        exact hp₂.subset (htr₁ w')
      | last => exact hlast
  obtain ⟨L', hL', hp, hl, htr⟩ := hprog c.program
  exact ⟨L', hL', hp, hl, fun j ↦ htr (c.outputs j)⟩

/-- Convert an `IsArithSLPFrom n x L` into a multi-output `Circuit (arithSignature F) n q` of
exact gate count `L.length - n` computing any `q` target polynomials in `L`. -/
theorem IsArithSLPFrom.toCircuit {F : Type*} [CommSemiring F] {σ : Type*}
    {n q : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    (out : Fin q → MvPolynomial σ F) (hout : ∀ j, out j ∈ L) :
    ∃ c : Circuit (arithSignature F) n q,
      c.size = L.length - n ∧
      ∀ j : Fin q, MvPolynomial.rename x (c.polynomial j) = out j := by
  classical
  have hL_len := hL.1
  let mkWire (g t : ℕ) (ht : t < n + g) : Wire n g :=
    if h : t < n then .input ⟨t, h⟩ else .gate ⟨t - n, by omega⟩
  have hbuild : ∀ (g : ℕ) (hg : n + g ≤ L.length),
      ∃ prog : Program (arithSignature F) n g,
        ∀ (k : ℕ) (hk : k < n + g),
          MvPolynomial.rename x (prog.trace (arithInterpretationWith F MvPolynomial.C)
            MvPolynomial.X (mkWire g k hk)) = L[k]'(lt_of_lt_of_le hk hg) := by
    intro g
    induction g with
    | zero =>
      intro hg
      refine ⟨Program.empty, fun k hk ↦ ?_⟩
      have hkn : k < n := by omega
      simp only [mkWire, hkn, ↓reduceDIte, Program.trace_input, MvPolynomial.rename_X]
      exact (hL.2.1 ⟨k, hkn⟩ (lt_of_lt_of_le hk hg)).symm
    | succ g ih =>
      intro hg
      obtain ⟨prog, htr⟩ := ih (by omega)
      have hk_lt : n + g < L.length := by omega
      have htr' (k : ℕ) (hk : k < n + g) :
          MvPolynomial.rename x (Wire.elim MvPolynomial.X
            (prog.eval (arithInterpretationWith F MvPolynomial.C) MvPolynomial.X)
            (mkWire g k hk)) = L[k]'(by omega) := htr k hk
      obtain ⟨line, hline_eq⟩ : ∃ line : Line (arithSignature F) n g,
          MvPolynomial.rename x
            ((Program.gate prog line).trace (arithInterpretationWith F MvPolynomial.C)
              MvPolynomial.X (.gate (Fin.last g))) = L[n + g]'hk_lt := by
        rcases hL.2.2 (n + g) hk_lt (by omega) with ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
            ⟨i, hi, j, hj, hij⟩
        · exact ⟨⟨.const a, Fin.elim0⟩, by
            simpa [Program.trace_gate_last, Line.eval, arithInterpretationWith] using ha.symm⟩
        · exact ⟨⟨.add, ![mkWire g i hi, mkWire g j hj]⟩, by
            simpa [Program.trace_gate_last, Line.eval, arithInterpretationWith,
              htr' i hi, htr' j hj] using hij.symm⟩
        · exact ⟨⟨.mul, ![mkWire g i hi, mkWire g j hj]⟩, by
            simpa [Program.trace_gate_last, Line.eval, arithInterpretationWith,
              htr' i hi, htr' j hj] using hij.symm⟩
      refine ⟨Program.gate prog line, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < (n + g) + 1 by omega) with hlt | rfl
      · have hcast : mkWire (g + 1) k hk = (mkWire g k hlt).castSucc := by
          dsimp only [mkWire]
          split_ifs <;> rfl
        rw [hcast, Program.trace_gate_castSucc]
        exact htr k hlt
      · simpa [mkWire, Fin.last] using hline_eq
  obtain ⟨prog, htr⟩ := hbuild (L.length - n) (by omega)
  choose idx hidx_lt hidx_eq using fun j ↦ List.getElem_of_mem (hout j)
  have hlt (j : Fin q) : idx j < n + (L.length - n) :=
    Nat.lt_of_lt_of_eq (hidx_lt j) (Nat.add_sub_cancel' hL_len).symm
  refine ⟨⟨prog, fun j ↦ mkWire (L.length - n) (idx j) (hlt j)⟩, rfl, fun j ↦ ?_⟩
  simpa [Circuit.polynomial, circuit_eval_eq, hidx_eq j] using htr (idx j) (hlt j)

/-- Every polynomial `P ∈ L` in an `IsArithSLPFrom n x L` satisfies `ComputedWithin P L.length`. -/
theorem IsArithSLPFrom.computedWithin {F : Type*} [CommSemiring F] {σ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial σ F} (hP : P ∈ L) :
    ComputedWithin P L.length := by
  obtain ⟨c, hsz, hc⟩ := hL.toCircuit (fun _ : Fin 1 ↦ P) (fun _ ↦ hP)
  have := hL.1
  exact ⟨n, x, c, by omega, hc 0⟩

/-- Substituting polynomials already present in `L` into a `ComputedWithin P s` polynomial
on any variable type `τ` appends at most `s` entries to `L`. -/
theorem IsArithSLPFrom.extend_aeval_computedWithin {F : Type*} [CommSemiring F] {σ τ : Type*}
    {n : ℕ} {x : Fin n → σ} {L : List (MvPolynomial σ F)} (hL : IsArithSLPFrom n x L)
    {P : MvPolynomial τ F} {s : ℕ} (hP : ComputedWithin P s)
    (sub : τ → MvPolynomial σ F) (hsub : ∀ j, sub j ∈ L) :
    ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + s ∧
      MvPolynomial.aeval sub P ∈ L' := by
  obtain ⟨l, hl_steps, k₀, hk₀, hlk₀⟩ := hP.exists_steps
  have hrec : ∀ t ≤ s, ∃ L', IsArithSLPFrom n x L' ∧ L <+: L' ∧ L'.length ≤ L.length + t ∧
      ∀ k < t, MvPolynomial.aeval sub (l k) ∈ L' := by
    intro t
    induction t with
    | zero => exact fun _ ↦ ⟨L, hL, List.prefix_refl L, le_rfl, fun _ h ↦ by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨L₁, hL₁, hp₁, hl₁, hmem₁⟩ := ih (by omega)
      obtain ⟨L₂, hL₂, hp₂, hl₂, hmt⟩ : ∃ L₂, IsArithSLPFrom n x L₂ ∧ L₁ <+: L₂ ∧
          L₂.length ≤ L₁.length + 1 ∧ MvPolynomial.aeval sub (l t) ∈ L₂ := by
        rcases hl_steps t (by omega) with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ |
            ⟨i, hi, j, hj, hij⟩
        · exact ⟨L₁, hL₁, List.prefix_refl L₁, by omega,
            by simpa [hi] using hp₁.subset (hsub i)⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hca⟩ := hL₁.extend_const a
          exact ⟨L₂, hL₂, hp₂, by omega, by simpa [ha] using hca⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hadd⟩ := hL₁.extend_add (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by simpa [hij] using hadd⟩
        · obtain ⟨L₂, hL₂, hp₂, hl₂, hmul⟩ := hL₁.extend_mul (hmem₁ i hi) (hmem₁ j hj)
          exact ⟨L₂, hL₂, hp₂, by omega, by simpa [hij] using hmul⟩
      refine ⟨L₂, hL₂, hp₁.trans hp₂, by omega, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hp₂.subset (hmem₁ k hlt)
      · exact hmt
  obtain ⟨L', hL', hp', hl', hmem'⟩ := hrec s le_rfl
  exact ⟨L', hL', hp', hl', hlk₀ ▸ hmem' k₀ hk₀⟩

/-! ### Monotonicity and doubling bounds for `polyMulComplexity` -/

/-- Coefficient extraction for a `Fin N`-indexed sum of monomials. -/
theorem coeff_sum_monomial_fin {A : Type*} [Semiring A] {N : ℕ} (f : Fin N → A) (d : ℕ) :
    (∑ i : Fin N, Polynomial.monomial i.val (f i)).coeff d =
      if hd : d < N then f ⟨d, hd⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hd
  · simpa [Fin.ext_iff] using Finset.sum_ite_eq Finset.univ (⟨d, hd⟩ : Fin N) f
  · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)

/-- Monotonicity of `polyMulComplexity` up to one constant-zero gate:
`polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1` whenever `m₁ ≤ m₂`. -/
theorem polyMulComplexity_le_add_one (F : Type*) [CommSemiring F] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    polyMulComplexity F m₁ ≤ polyMulComplexity F m₂ + 1 := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_polyMulTarget_min F m₂
  let I := arithInterpretation F
  let padF (j : Fin (2 * (m₂ + 1))) (ab : Fin (2 * (m₁ + 1)) → F) : F :=
    if h1 : j.val < m₁ + 1 then ab ⟨j.val, by omega⟩
    else if h2 : m₂ + 1 ≤ j.val ∧ j.val < m₂ + 1 + (m₁ + 1) then
      ab ⟨m₁ + 1 + (j.val - (m₂ + 1)), by omega⟩
    else 0
  let b := ((Synthesis.Builder.start I (inputs (2 * (m₁ + 1)))).add
      (Synthesis.arith_const (constant := id) (0 : F))).add
    (Synthesis.circuit c padF fun j ↦ by
      dsimp only [padF, Synthesis.Builder.add, Synthesis.Builder.start]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr rfl)
  have hsub : Set.range (fun k ab ↦ polyMulTarget F m₁ ab k) ⊆ b.wires := by
    rintro _ ⟨k, rfl⟩
    refine Or.inr ⟨⟨k.val, by omega⟩, funext fun ab ↦ ?_⟩
    dsimp only
    rw [congrFun (hc (fun j ↦ padF j ab)) ⟨k.val, by omega⟩,
      polyMulTarget_eq_coeff_mul, polyMulTarget_eq_coeff_mul]
    have hsum (f₂ : Fin (m₂ + 1) → F) (f₁ : Fin (m₁ + 1) → F)
        (heq : ∀ i : Fin (m₂ + 1), f₂ i = if hi : i.val < m₁ + 1 then f₁ ⟨i.val, hi⟩ else 0) :
        (∑ i : Fin (m₂ + 1), Polynomial.monomial i.val (f₂ i)) =
          ∑ i : Fin (m₁ + 1), Polynomial.monomial i.val (f₁ i) := by
      ext d
      rw [coeff_sum_monomial_fin, coeff_sum_monomial_fin]
      split_ifs <;> first | omega | simp [*]
    rw [hsum _ (fun i ↦ ab ⟨i.val, by omega⟩) fun i ↦ by
          dsimp only [padF]
          split_ifs <;> first | rfl | omega,
        hsum _ (fun j ↦ ab ⟨m₁ + 1 + j.val, by omega⟩) fun j ↦ by
          dsimp only [padF]
          split_ifs <;> first | rfl | omega | exact congrArg ab (Fin.ext (by simp))]
  obtain ⟨c₁, hc₁, hsz₁⟩ := (b.finish (k := polyMulComplexity F m₂ + 1) hsub
    (by simp [b, Synthesis.Builder.add, Synthesis.Builder.start, hsize, add_comm]))
    |>.exists_circuit_outputs
  exact le_trans (Nat.sInf_le ⟨c₁, hc₁, rfl⟩) hsz₁

private def splitArg {F : Type*} (m aOff bOff : ℕ) (ha : aOff + m + 1 ≤ 2 * (2 * m + 2))
    (hb : bOff + m + 1 ≤ 2 * (2 * m + 2)) (i : Fin (2 * (m + 1)))
    (ab : Fin (2 * (2 * m + 2)) → F) : F :=
  if hi : i.val < m + 1 then ab ⟨aOff + i.val, by omega⟩
  else ab ⟨bOff + (i.val - (m + 1)), by omega⟩

private lemma polyMulTarget_split_eq {F : Type*} [CommSemiring F] (m : ℕ)
    (k : Fin (2 * (2 * m + 1) + 1)) :
    let P (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ 2 * (2 * m + 2))
        (hb : bOff + m + 1 ≤ 2 * (2 * m + 2)) (j : Fin (2 * m + 1))
        (ab : Fin (2 * (2 * m + 2)) → F) : F :=
      polyMulTarget F m (fun i ↦ splitArg m aOff bOff ha hb i ab) j
    let P00 := P 0 (2 * m + 2) (by omega) (by omega)
    let P01 := P 0 (3 * m + 3) (by omega) (by omega)
    let P10 := P (m + 1) (2 * m + 2) (by omega) (by omega)
    let P11 := P (m + 1) (3 * m + 3) (by omega) (by omega)
    (fun ab ↦ polyMulTarget F (2 * m + 1) ab k) =
      if h1 : k.val ≤ m then P00 ⟨k.val, by omega⟩
      else if h2 : k.val ≤ 2 * m then
        fun ab ↦ P00 ⟨k.val, by omega⟩ ab +
          (P01 ⟨k.val - (m + 1), by omega⟩ ab + P10 ⟨k.val - (m + 1), by omega⟩ ab)
      else if h3 : k.val = 2 * m + 1 then fun ab ↦ P01 ⟨m, by omega⟩ ab + P10 ⟨m, by omega⟩ ab
      else if h4 : k.val ≤ 3 * m + 1 then
        fun ab ↦ (P01 ⟨k.val - (m + 1), by omega⟩ ab + P10 ⟨k.val - (m + 1), by omega⟩ ab) +
          P11 ⟨k.val - (2 * m + 2), by omega⟩ ab
      else P11 ⟨k.val - (2 * m + 2), by omega⟩ := by
  classical
  intro P P00 P01 P10 P11
  funext ab
  let slice (off : ℕ) (h : off + m + 1 ≤ 2 * (2 * m + 2)) : Polynomial F :=
    ∑ i : Fin (m + 1), Polynomial.monomial i.val (ab ⟨off + i.val, by omega⟩)
  have hsplit (off : ℕ) (h : off + 2 * m + 2 ≤ 2 * (2 * m + 2)) :
      (∑ i : Fin (2 * m + 2), Polynomial.monomial i.val (ab ⟨off + i.val, by omega⟩)) =
      slice off (by omega) + Polynomial.X ^ (m + 1) * slice (off + m + 1) (by omega) := by
    ext d
    simp only [slice, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_sum_monomial_fin]
    split_ifs <;> try simp only [add_zero, zero_add]
    all_goals first | omega | grind
  have hmul {aOff bOff : ℕ} {ha : aOff + m + 1 ≤ 2 * (2 * m + 2)}
      {hb : bOff + m + 1 ≤ 2 * (2 * m + 2)} (d : ℕ) :
      (slice aOff ha * slice bOff hb).coeff d =
        if hd : d < 2 * m + 1 then P aOff bOff ha hb ⟨d, hd⟩ ab else 0 := by
    split_ifs with hd
    · rw [show P aOff bOff ha hb ⟨d, hd⟩ ab = _ from polyMulTarget_eq_coeff_mul _ _ _]
      refine congrArg (fun p : Polynomial F ↦ p.coeff d) (congrArg₂ (· * ·)
        (Finset.sum_congr rfl fun i _ ↦ by simp only [splitArg, i.isLt, ↓reduceDIte])
        (Finset.sum_congr rfl fun i _ ↦ by
          simp only [splitArg, show ¬ m + 1 + i.val < m + 1 by omega, ↓reduceDIte]
          exact congrArg (Polynomial.monomial i.val) (congrArg ab (Fin.ext (by simp))))).symm
    · have hdeg (off : ℕ) (h : off + m + 1 ≤ 2 * (2 * m + 2)) : (slice off h).natDegree ≤ m :=
        Polynomial.natDegree_le_iff_degree_le.mpr <|
          (Polynomial.degree_le_iff_coeff_zero _ _).mpr fun j hj ↦ by
            have : m < j := by exact_mod_cast hj
            simp only [slice, coeff_sum_monomial_fin, show ¬ j < m + 1 by omega, ↓reduceDIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add (hdeg _ ha) (hdeg _ hb)))
          (by omega))
  rw [polyMulTarget_eq_coeff_mul,
    show (∑ i : Fin (2 * m + 2), Polynomial.monomial i.val (ab ⟨i.val, by omega⟩)) =
        slice 0 (by omega) + Polynomial.X ^ (m + 1) * slice (m + 1) (by omega) by
      simpa only [Nat.zero_add] using hsplit 0 (by omega),
    show (∑ j : Fin (2 * m + 2), Polynomial.monomial j.val (ab ⟨2 * m + 2 + j.val, by omega⟩)) =
        slice (2 * m + 2) (by omega) + Polynomial.X ^ (m + 1) * slice (3 * m + 3) (by omega) by
      simpa only [show 2 * m + 2 + m + 1 = 3 * m + 3 by omega] using hsplit (2 * m + 2) (by omega),
    show ∀ a0 a1 b0 b1 : Polynomial F,
        (a0 + Polynomial.X ^ (m + 1) * a1) * (b0 + Polynomial.X ^ (m + 1) * b1) =
        a0 * b0 + Polynomial.X ^ (m + 1) * (a0 * b1 + a1 * b0) +
          Polynomial.X ^ (2 * m + 2) * (a1 * b1) from fun _ _ _ _ ↦ by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add]
      ring]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', hmul]
  split_ifs <;> simp only [add_zero, zero_add, P00, P01, P10, P11]
  all_goals first | omega | simp only [show k.val - (m + 1) = m by omega]

private lemma polyMulComplexity_two_mul_add_one_tight (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F (2 * m + 1) ≤ 4 * polyMulComplexity F m + 4 * m + 1 := by
  classical
  obtain ⟨c, hc, hc_sz⟩ := exists_polyMulTarget_min F m
  let N := 2 * (2 * m + 2)
  let I := arithInterpretation F
  let P (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N)
      (j : Fin (2 * m + 1)) (ab : Fin N → F) : F :=
    polyMulTarget F m (fun i ↦ splitArg m aOff bOff ha hb i ab) j
  have hblock {s : Set ((Fin N → F) → F)} (hs : inputs N ⊆ s)
      (aOff bOff : ℕ) (ha : aOff + m + 1 ≤ N) (hb : bOff + m + 1 ≤ N) :
      Synthesis I s (Set.range (P aOff bOff ha hb)) c.size :=
    (show (fun j x ↦ c.eval I (fun i ↦ splitArg m aOff bOff ha hb i x) j) = P aOff bOff ha hb from
      funext fun j ↦ funext fun x ↦ congrFun (hc (fun i ↦ splitArg m aOff bOff ha hb i x)) j) ▸
      Synthesis.circuit (I := I) c (splitArg m aOff bOff ha hb) fun i ↦ hs (by
        unfold splitArg
        split_ifs <;> exact ⟨_, rfl⟩)
  have hadd {s : Set ((Fin N → F) → F)} {k : ℕ} (f g : Fin k → (Fin N → F) → F)
      (hf : ∀ j, f j ∈ s) (hg : ∀ j, g j ∈ s) :
      Synthesis I s (Set.range fun j ab ↦ f j ab + g j ab) k := by
    simpa [Finset.sum_const, Fintype.card_fin] using
      Synthesis.family (I := I) (fun j ab ↦ f j ab + g j ab) (fun _ ↦ 1) fun j ↦
        Synthesis.arith_add (hf j) (hg j)
  let P00 := P 0 (2 * m + 2) (by omega) (by omega)
  let P01 := P 0 (3 * m + 3) (by omega) (by omega)
  let P10 := P (m + 1) (2 * m + 2) (by omega) (by omega)
  let P11 := P (m + 1) (3 * m + 3) (by omega) (by omega)
  let mid (j : Fin (2 * m + 1)) (ab : Fin N → F) : F := P01 j ab + P10 j ab
  let b1 := (Synthesis.Builder.start I (inputs N)).add
    (hblock Set.Subset.rfl 0 (2 * m + 2) (by omega) (by omega))
  let b2 := b1.add (hblock Set.subset_union_left 0 (3 * m + 3) (by omega) (by omega))
  let b3 := b2.add (hblock (Set.subset_union_left.trans Set.subset_union_left)
    (m + 1) (2 * m + 2) (by omega) (by omega))
  let b4 := b3.add (hblock ((Set.subset_union_left.trans Set.subset_union_left).trans
    Set.subset_union_left) (m + 1) (3 * m + 3) (by omega) (by omega))
  let b5 := b4.add (show Synthesis I b4.wires (Set.range mid) (2 * m + 1) from
    hadd P01 P10 (fun _ ↦ by simp [b4, b3, b2, Synthesis.Builder.add, P01])
      (fun _ ↦ by simp [b4, b3, Synthesis.Builder.add, P10]))
  let b6 := b5.add (hadd (fun j : Fin m ↦ P00 ⟨m + 1 + j.val, by omega⟩)
    (fun j : Fin m ↦ mid ⟨j.val, by omega⟩)
    (fun _ ↦ by simp [b5, b4, b3, b2, b1, Synthesis.Builder.add, P00])
    (fun _ ↦ by simp [b5, Synthesis.Builder.add]))
  let b7 := b6.add (hadd (fun j : Fin m ↦ mid ⟨m + 1 + j.val, by omega⟩)
    (fun j : Fin m ↦ P11 ⟨j.val, by omega⟩)
    (fun _ ↦ by simp [b6, b5, Synthesis.Builder.add])
    (fun _ ↦ by simp [b6, b5, b4, Synthesis.Builder.add, P11]))
  have hsub : Set.range (fun k ab ↦ polyMulTarget F (2 * m + 1) ab k) ⊆ b7.wires := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [polyMulTarget_split_eq m k]
    split_ifs with h1 h2 h3 h4
    · exact show P00 ⟨k.val, by omega⟩ ∈ b7.wires by
        simp [b7, b6, b5, b4, b3, b2, b1, Synthesis.Builder.add, P00]
    · exact Or.inl (Or.inr ⟨⟨k.val - (m + 1), by omega⟩, funext fun ab ↦ by
        simp [mid, P00, P01, P10, P, show m + 1 + (k.val - (m + 1)) = k.val by omega]⟩)
    · exact show mid ⟨m, by omega⟩ ∈ b7.wires by simp [b7, b6, b5, Synthesis.Builder.add]
    · exact Or.inr ⟨⟨k.val - (2 * m + 2), by omega⟩, funext fun ab ↦ by
        simp [mid, P01, P10, P11, P,
          show m + 1 + (k.val - (2 * m + 2)) = k.val - (m + 1) by omega]⟩
    · exact show P11 ⟨k.val - (2 * m + 2), by omega⟩ ∈ b7.wires by
        simp [b7, b6, b5, b4, Synthesis.Builder.add, P11]
  obtain ⟨cBig, hcBig, hszBig⟩ := (b7.finish (k := 4 * polyMulComplexity F m + 4 * m + 1) hsub
    (by simp only [b7, b6, b5, b4, b3, b2, b1, Synthesis.Builder.add, Synthesis.Builder.start]
        omega)).exists_circuit_outputs
  exact le_trans (Nat.sInf_le ⟨cBig, hcBig, rfl⟩) hszBig

private lemma polyMulComplexity_eq_zero_of_subsingleton (F : Type*) [CommSemiring F]
    [Subsingleton F] (m : ℕ) : polyMulComplexity F m = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le
    ⟨Circuit.wiring (arithSignature F) (fun _ : Fin (2 * m + 1) ↦ ⟨0, by omega⟩),
      fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _, Circuit.size_wiring _⟩

/-- Doubling bound for polynomial multiplication over any commutative semiring:
`polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul_add_one (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F (2 * m + 1) ≤ 6 * polyMulComplexity F m := by
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [polyMulComplexity_eq_zero_of_subsingleton]
  · have h1 := polyMulComplexity_two_mul_add_one_tight F m
    have h2 := two_mul_add_one_le_polyMulComplexity F m
    omega

/-- Doubling bound for polynomial multiplication over any commutative semiring:
`polyMulComplexity F (2 * m) ≤ 6 * polyMulComplexity F m`. -/
theorem polyMulComplexity_two_mul (F : Type*) [CommSemiring F] (m : ℕ) :
    polyMulComplexity F (2 * m) ≤ 6 * polyMulComplexity F m := by
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [polyMulComplexity_eq_zero_of_subsingleton]
  · have h1 := polyMulComplexity_le_add_one F (show 2 * m ≤ 2 * m + 1 by omega)
    have h2 := polyMulComplexity_two_mul_add_one_tight F m
    have h3 := two_mul_add_one_le_polyMulComplexity F m
    omega

/-- Concrete non-vacuity checks over `ℕ` (nontrivial semiring, non-field) and `ℤ` (infinite
integral domain, non-field): linear lower bound, schoolbook upper bound, doubling bound
`M(4) ≤ 6 M(2)`, and algebra transfer to `Polynomial ℤ`. -/
private example :
    (5 ≤ polyMulComplexity ℕ 2 ∧ polyMulComplexity ℕ 2 ≤ 18) ∧
      polyMulComplexity ℕ 4 ≤ 6 * polyMulComplexity ℕ 2 ∧
      ∃ c : Circuit (arithSignature ℤ) 4 3,
        c.size = polyMulComplexity ℤ 1 ∧
        ∀ ab : Fin 4 → Polynomial ℤ,
          c.eval (arithInterpretationWith ℤ (algebraMap ℤ (Polynomial ℤ))) ab =
            polyMulTarget (Polynomial ℤ) 1 ab := by
  obtain ⟨c, hsz, halg⟩ := exists_circuit_polyMulTarget_algebra ℤ 1
  exact ⟨⟨two_mul_add_one_le_polyMulComplexity ℕ 2, polyMulComplexity_le ℕ 2⟩,
    polyMulComplexity_two_mul ℕ 2, c, hsz, fun ab ↦ halg ab⟩

end Cslib.Circuits.Arithmetic
