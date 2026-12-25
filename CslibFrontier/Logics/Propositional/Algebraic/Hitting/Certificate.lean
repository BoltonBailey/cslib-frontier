/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Cost
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
import CslibFrontier.Tactic.TotalDegree
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.MvPolynomial.Support
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Nullstellensatz certificates for the parts of a hitting refutation

A hitting refutation `1 = ∑ w_i · χ_{D_i}` becomes a Nullstellensatz refutation over twin variables
in two parts. The first part writes each term `w_i · ∏_{l ∈ D_i} X l.negate` as the clause
polynomial of the input clause `K` that `D_i` weakens times the polynomial
`w_i · ∏_{l ∈ D_i ∖ K} X l.negate` (`Cslib.Logic.PL.Hitting.exists_clause_certificate`). The second
part multiplies the complementarity axioms by given polynomials
(`Cslib.Logic.PL.Hitting.exists_comp_certificate`). Both give certificates for
`Cslib.Logic.PL.NS.IsProof` from `Cslib.Logic.PL.CNF.toPCRPolys` with explicit bounds on size and
degree, and the coefficients of the multipliers of the clause polynomials are sums of weights of
the terms. The coefficient cost (`Cslib.Logic.PL.Hitting.coeffCost`) of the certificates is
bounded as well.

## Main results

* `Cslib.Logic.PL.Hitting.exists_clause_certificate`: a certificate for `∑ w_i · χ̂_{D_i}`, of
  size at most the number of terms and degree at most the largest width.
* `Cslib.Logic.PL.Hitting.exists_comp_certificate`: a certificate for `∑_k u_k · Q_k`, where
  `u_k = x_k + x̄_k - 1`.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Corollary 3.2][BraulovFilmusSmal2026]
-/

public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Cslib.BitString

section Complementarity

variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R] [Nontrivial R]

/-- The complementarity axiom has two monomials, so it is not a clause polynomial. -/
private theorem complementAxiom_ne_toPCRPoly (k : V) (K : Clause V) :
    (PCR.complementAxiom k : MvPolynomial (Literal V) R) ≠ K.toPCRPoly R := by
  intro h
  have h1 := Clause.card_support_toPCRPoly_le (R := R) K
  rw [← h] at h1
  have hne : (Finsupp.single (k, true) 1 : Literal V →₀ ℕ) ≠ Finsupp.single (k, false) 1 := by
    simp [Finsupp.single_eq_single_iff]
  have hm1 : Finsupp.single (k, true) 1 ∈
      (PCR.complementAxiom k : MvPolynomial (Literal V) R).support := by
    rw [mem_support_iff]
    simp [PCR.complementAxiom, coeff_X, coeff_one, hne]
  have hm2 : Finsupp.single (k, false) 1 ∈
      (PCR.complementAxiom k : MvPolynomial (Literal V) R).support := by
    rw [mem_support_iff]
    simp [PCR.complementAxiom, coeff_X, coeff_one, hne.symm]
  exact hne (Finset.card_le_one.1 h1 _ hm1 _ hm2)

omit [DecidableEq V] in
/-- Distinct variables have distinct complementarity axioms. -/
private theorem complementAxiom_injective :
    Function.Injective fun k : V => (PCR.complementAxiom k : MvPolynomial (Literal V) R) := by
  classical
  intro k k' h
  dsimp only at h
  have h1 := congrArg (fun p : MvPolynomial (Literal V) R => p.coeff (Finsupp.single (k, true) 1)) h
  simpa [PCR.complementAxiom, coeff_one] using h1

end Complementarity

section ClauseTerms

variable {V : Type*} [DecidableEq V] {R : Type*} [CommRing R]

private theorem toFinset_subset {K D : Clause V} (h : ∀ l ∈ K, l ∈ D) :
    K.toFinset ⊆ D.toFinset :=
  fun l hl => List.mem_toFinset.2 (h l (List.mem_toFinset.1 hl))

/-- A weakening `D` of `K` has the clause polynomial of `K` as a factor, the other factor being the
clause polynomial of the literals of `D` not in `K`. -/
private theorem toPCRPoly_eq_mul {K D : Clause V} (h : ∀ l ∈ K, l ∈ D) :
    D.toPCRPoly R = K.toPCRPoly R * Clause.toPCRPoly (D.filter fun l => !K.any (· == l)) R := by
  rw [Clause.toPCRPoly_eq_prod, Clause.toPCRPoly_eq_prod, Clause.toPCRPoly_eq_prod,
    List.toFinset_filter_not_mem, mul_comm, Finset.prod_sdiff (toFinset_subset h)]

private theorem width_eq_add {K D : Clause V} (h : ∀ l ∈ K, l ∈ D) :
    D.width = K.width + Clause.width (D.filter fun l => !K.any (· == l)) := by
  unfold Clause.width
  rw [List.toFinset_filter_not_mem, add_comm,
    Finset.card_sdiff_add_card_eq_card (toFinset_subset h)]

end ClauseTerms

section Certificates

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- **The clause part.** The sum `∑ w_i · χ̂_{D_i}` of the terms of a list, each a weakening of an
input clause of `φ` of width at most `W`, has a Nullstellensatz certificate from
`φ.toPCRPolys R` with at most one monomial per term and degree at most `W`. If every weight lies in
the subsemiring `A`, the coefficients of the multipliers of the clause polynomials lie in `A`. The
multipliers of the other inputs are zero, and in every seminorm every coefficient is at most the
sum of the seminorms of the weights. -/
theorem exists_clause_certificate (φ : CNF V) {W : ℕ} (A : Subsemiring R) :
    ∀ L : List (WeightedClause R V),
      (∀ t ∈ L, ∃ K ∈ φ, ∀ l ∈ K, l ∈ t.clause) → (∀ t ∈ L, t.clause.width ≤ W) →
      (∀ t ∈ L, t.weight ∈ A) →
      ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
        NS.IsProof (φ.toPCRPolys R) P (L.map fun t => C t.weight * t.clause.toPCRPoly R).sum ∧
        NS.size (φ.toPCRPolys R) P ≤ L.length ∧ NS.degree (φ.toPCRPolys R) P ≤ W ∧
        (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) ∧
        (∀ i, (¬ ∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → P i = 0) ∧
        (∀ μ : AddGroupSeminorm R, ∀ i m, μ ((P i).coeff m) ≤ (L.map fun t => μ t.weight).sum) ∧
        ∀ ν : R → ℕ, ν 0 = 0 → (∀ a b, ν (a + b) ≤ ν a + ν b) →
          coeffCost ν P ≤ (L.map fun t => ν t.weight).sum := by
  intro L
  induction L with
  | nil =>
    intro _ _ _
    refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
    · simpa using NS.IsProof.zero (φ.toPCRPolys R)
    · simp [NS.size_zero]
    · simp [NS.degree_zero]
    · intro i _ m
      simp
    · intro μ i m
      simp
    · intro ν _ _
      simp [coeffCost, polyCost_zero]
  | cons t L ih =>
    intro hweak hW hA
    obtain ⟨P', hP', hs', hd', hc', hz', hμ', hν'⟩ := ih
      (fun t' h => hweak t' (List.mem_cons_of_mem _ h))
      (fun t' h => hW t' (List.mem_cons_of_mem _ h))
      (fun t' h => hA t' (List.mem_cons_of_mem _ h))
    obtain ⟨K, hK, hKD⟩ := hweak t List.mem_cons_self
    obtain ⟨i0, hi0⟩ := List.mem_iff_get.1 (CNF.toPCRPoly_mem_toPCRPolys (R := R) hK)
    set E : Clause V := t.clause.filter fun l => !K.any (· == l) with hE
    set p : MvPolynomial (Literal V) R := C t.weight * E.toPCRPoly R with hp
    have hsingle := NS.IsProof.single_mul (φ.toPCRPolys R) i0 p
    rw [hi0] at hsingle
    have hmul : K.toPCRPoly R * p = C t.weight * t.clause.toPCRPoly R := by
      rw [hp, toPCRPoly_eq_mul hKD]
      ring
    have hpmono : p = monomial (∑ l ∈ E.toFinset, Finsupp.single l.negate 1) t.weight := by
      rw [hp, Clause.toPCRPoly_eq_monomial, C_mul_monomial, mul_one]
    have hcoeff : ∀ i m, ((Pi.single i0 p : Fin (φ.toPCRPolys R).length →
        MvPolynomial (Literal V) R) i).coeff m = 0 ∨
        ((Pi.single i0 p : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) i).coeff m =
          t.weight := by
      intro i m
      by_cases hii : i = i0
      · subst hii
        rw [Pi.single_eq_same, hpmono, coeff_monomial]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [Pi.single_eq_of_ne hii]
        exact Or.inl (by simp)
    refine ⟨fun i =>
      (Pi.single i0 p : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) i + P' i,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      rw [← hmul]
      exact hsingle.add hP'
    · refine (NS.size_add_le _ _ _).trans ?_
      rw [NS.size_single, hi0]
      have h1 := Clause.card_support_toPCRPoly_le (R := R) K
      have h2 : p.support.card ≤ 1 := by
        rw [hpmono]
        exact card_support_monomial_le_one _ _
      have := Nat.mul_le_mul h1 h2
      simp only [List.length_cons]
      omega
    · refine (NS.degree_add_le _ _ _).trans (max_le ((NS.degree_single_le _ i0 p).trans ?_) hd')
      rw [hi0]
      have h0 := Clause.totalDegree_toPCRPoly_le (R := R) K
      have h3 : p.totalDegree ≤ E.width := by
        rw [hp]
        total_degree [Clause.totalDegree_toPCRPoly_le]
      have h4 : t.clause.width = K.width + E.width := width_eq_add hKD
      have h5 := hW t List.mem_cons_self
      omega
    · intro i hi m
      simp only [AddMonoidAlgebra.coeff_add]
      refine A.add_mem ?_ (hc' i hi m)
      rcases hcoeff i m with h | h <;> rw [h]
      · exact A.zero_mem
      · exact hA t List.mem_cons_self
    · intro i hi
      have hne : i ≠ i0 := fun h' => hi ⟨K, hK, by rw [h']; exact hi0⟩
      dsimp only
      rw [Pi.single_eq_of_ne hne, hz' i hi, add_zero]
    · intro μ i m
      simp only [AddMonoidAlgebra.coeff_add, List.map_cons, List.sum_cons]
      refine (map_add_le_add μ _ _).trans (add_le_add ?_ (hμ' μ i m))
      rcases hcoeff i m with h | h <;> rw [h]
      · simp
    · intro ν h0 hadd
      refine (coeffCost_add_le h0 hadd
        (Pi.single i0 p : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) P').trans ?_
      rw [coeffCost_single, List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ (hν' ν h0 hadd)
      rw [hpmono]
      exact polyCost_monomial_le _ _

/-- **The complementarity part.** Multiplying the complementarity axioms `x_k + x̄_k - 1` by the
polynomials of tables `Q k` has a Nullstellensatz certificate from `φ.toPCRPolys R`, of size at
most three times the total sparsity and degree at most one more than the degree of the tables,
and with zero multipliers for the clause polynomials. -/
theorem exists_comp_certificate [Nontrivial R] (φ : CNF V) (Q : V → PartialAssignment V → R)
    {d : ℕ} (hd : ∀ k c, Q k c ≠ 0 → c.support.card ≤ d) :
    ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
      NS.IsProof (φ.toPCRPolys R) P (∑ k, PCR.complementAxiom k * toPoly (Q k)) ∧
      NS.size (φ.toPCRPolys R) P ≤ 3 * ∑ k, sparsity (Q k) ∧
      NS.degree (φ.toPCRPolys R) P ≤ 1 + d ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → P i = 0) ∧
      (∀ μ : AddGroupSeminorm R, ∀ {B : ℝ}, 0 ≤ B → (∀ k c, μ (Q k c) ≤ B) →
        ∀ i m, μ ((P i).coeff m) ≤ B) ∧
      ∀ (ν : R → ℕ), ν 0 = 0 → (∀ a b, ν (a + b) ≤ ν a + ν b) → ∀ {M : ℕ},
        (∀ k c, Q k c ≠ 0 → ν (Q k c) ≤ M) → coeffCost ν P ≤ M * ∑ k, sparsity (Q k) := by
  have hidx : ∀ k, ∃ i, (φ.toPCRPolys R).get i = PCR.complementAxiom k := fun k =>
    List.mem_iff_get.1 (CNF.axioms_subset_toPCRPolys φ (PCR.complementAxiom_mem_axioms k))
  choose idx hidx using hidx
  refine ⟨fun i => ∑ k,
      (Pi.single (idx k) (toPoly (Q k)) :
        Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine NS.IsProof.sum (F := φ.toPCRPolys R) Finset.univ
      (P := fun k => Pi.single (idx k) (toPoly (Q k)))
      (q := fun k => PCR.complementAxiom k * toPoly (Q k)) fun k _ => ?_
    have := NS.IsProof.single_mul (φ.toPCRPolys R) (idx k) (toPoly (Q k))
    rwa [hidx k] at this
  · refine (NS.size_sum_le _ _ _).trans ?_
    calc ∑ k, NS.size (φ.toPCRPolys R) (Pi.single (idx k) (toPoly (Q k)))
        ≤ ∑ k, 3 * sparsity (Q k) := Finset.sum_le_sum fun k _ => by
          rw [NS.size_single, hidx k]
          exact Nat.mul_le_mul (PCR.card_support_complementAxiom_le k) (card_support_toPoly_le _)
      _ = 3 * ∑ k, sparsity (Q k) := by rw [Finset.mul_sum]
  · refine NS.degree_sum_le _ _ _ fun k _ => (NS.degree_single_le _ _ _).trans ?_
    rw [hidx k]
    have h1 := totalDegree_toPoly_le (Q := Q k) (d := d) fun c hc => hd k c hc
    have h2 := PCR.totalDegree_complementAxiom_le (R := R) k
    omega
  · rintro i ⟨K, -, hK⟩
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = idx k
    · exfalso
      subst hik
      exact complementAxiom_ne_toPCRPoly k K ((hidx k).symm.trans hK)
    · exact Pi.single_eq_of_ne hik _
  · intro μ B hB hQB i m
    dsimp only
    have hinj : Function.Injective idx := fun k k' h => complementAxiom_injective (R := R)
      (by dsimp only; rw [← hidx k, ← hidx k', h])
    by_cases hi : ∃ k, idx k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [Finset.sum_eq_single k (fun k' _ hk' => Pi.single_eq_of_ne (hinj.ne hk').symm _)
        (by simp), Pi.single_eq_same]
      exact seminorm_coeff_toPoly_le μ hB (hQB k) m
    · rw [Finset.sum_eq_zero fun k _ => Pi.single_eq_of_ne (fun h => hi ⟨k, h.symm⟩) _]
      simpa using hB
  · intro ν h0 hadd M hM
    refine (coeffCost_sum_le h0 hadd Finset.univ fun k =>
      (Pi.single (idx k) (toPoly (Q k)) :
        Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [coeffCost_single]
    exact polyCost_toPoly_le h0 hadd (Q k) (hM k)

end Certificates

end Cslib.Logic.PL.Hitting
