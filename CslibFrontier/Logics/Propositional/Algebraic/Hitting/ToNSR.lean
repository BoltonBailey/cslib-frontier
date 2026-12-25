/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Certificate
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Algebra.Ring.Subsemiring.Order
import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Decomposition

/-!
# From hitting refutations to Nullstellensatz refutations over twin variables

Corollary 3.2 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026]: a hitting refutation of `φ` with
`s` clauses and width `W` gives a Nullstellensatz refutation over `ℤ` from `φ.toPCRPolys ℤ` (the
clause polynomials, the complementarity axioms and the Boolean axioms) of size at most
`3 * (s + 1) ^ 2` and degree at most `(3 * W + 2) / 2`, in which every coefficient has magnitude at
most `s + 1` and the multipliers of the clause polynomials have nonnegative coefficients.

The proof works for weighted hitting refutations over any nontrivial commutative ring, and this
file states that extension as well (the source treats weighted refutations separately, in its
Theorem 3.4): every coefficient of every multiplier is, in every seminorm `μ`, at most `μ 1` plus
the sum of the `μ` of the weights, the multipliers of the clause polynomials have coefficients in
any subsemiring that contains all the weights, and the cost of the coefficients is bounded for
every subadditive cost.

The proof writes `1 - ∑ w_i · χ̂_{D_i}` as a table of coefficients on partial assignments
(`Cslib.Logic.PL.Hitting.oneSubTable`) that vanishes at every valid assignment, applies the
splitting lemma `Cslib.Logic.PL.Hitting.exists_dual_decomposition` to express it through the
complementarity axioms (`Cslib.Logic.PL.Hitting.exists_comp_certificate`), and writes each
`w_i · χ̂_{D_i}` as a multiple of the clause polynomial of the input clause that `D_i` weakens
(`Cslib.Logic.PL.Hitting.exists_clause_certificate`).

## Main results

* `Cslib.Logic.PL.Hitting.exists_nsr_of_isRefutation`: Corollary 3.2.
* `Cslib.Logic.PL.Hitting.exists_nsr_of_isWeightedRefutation`: its extension to weighted hitting
  refutations over a nontrivial commutative ring, with the coefficient bound in every seminorm.
* `Cslib.Logic.PL.Hitting.exists_nsr_cost_of_isWeightedRefutation`: the same with a bound on the
  cost of the coefficients for every subadditive cost (unary, binary or monomial-count size).

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Corollary 3.2][BraulovFilmusSmal2026]
-/

public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Cslib.BitString CNF.Sparsification

section

variable {V : Type*} [DecidableEq V]

/-- Dropping the terms whose clause is a tautology does not change the weighted number of
falsified terms, since a tautology is never falsified. -/
theorem weightSum_filter {R : Type*} [AddMonoid R] (L : List (WeightedClause R V)) (σ : V → Bool) :
    weightSum (L.filter fun t => !Clause.isTautology t.clause) σ = weightSum L σ := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    cases hD : Clause.isTautology t.clause
    · simp only [weightSum, List.filter_cons, hD, Bool.not_false, ↓reduceIte, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
    · have := eval_eq_true_of_isTautology hD σ
      simp only [weightSum, List.filter_cons, hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, this, zero_add] at ih ⊢
      exact ih

/-- Dropping the terms whose clause is a tautology keeps a weighted hitting refutation. -/
theorem IsWeightedRefutation.filter_isTautology {R : Type*} [AddMonoidWithOne R] {φ : CNF V}
    {L : List (WeightedClause R V)} (h : IsWeightedRefutation φ L) :
    IsWeightedRefutation φ (L.filter fun t => !Clause.isTautology t.clause) where
  weight_ne_zero t ht := h.weight_ne_zero t (List.mem_filter.1 ht).1
  weakens t ht := h.weakens t (List.mem_filter.1 ht).1
  weightSum_eq_one σ := by rw [weightSum_filter, h.weightSum_eq_one σ]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] [Nontrivial R]

/-- An extension of Corollary 3.2 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026] to weighted
hitting refutations, with the cost of the coefficients (the source treats weighted refutations in
its Theorem 3.4). A weighted hitting refutation of `φ` over `R` with
`s` terms, each of width at most `W`, gives a Nullstellensatz refutation over twin variables of
size at most `3 * (s + 1) ^ 2` and of degree at most `(3 * W + 2) / 2`. If all weights lie in a
subsemiring `A` of `R`, the multipliers of the clause polynomials have all coefficients in `A`. In
every seminorm `μ'`, every coefficient of every multiplier is at most `μ' 1` plus the sum of the
`μ'` of the weights.

For a subadditive cost `ν` of coefficients with `ν 0 = 0`, the `ν`-cost of the multipliers is at
most the `ν`-cost of the weights plus `M * (s + 1) ^ 2`, where `M` bounds `ν` on the elements of a
seminorm `μ` at most `μ 1` plus the sum of the `μ` of the weights. With `R = ℤ`, `μ = ν = |·|` this
is the unary size, with `μ = |·|` and `ν` a bit length the binary size, and over a finite field
with `ν` the indicator of nonzero elements (and `μ = 0`) the number of monomials. -/
theorem exists_nsr_cost_of_isWeightedRefutation {φ : CNF V} {L : List (WeightedClause R V)}
    (hL : IsWeightedRefutation φ L) {W : ℕ} (hW : ∀ t ∈ L, t.clause.width ≤ W)
    (A : Subsemiring R) (hA : ∀ t ∈ L, t.weight ∈ A) (μ : AddGroupSeminorm R)
    (ν : R → ℕ) (h0 : ν 0 = 0) (hadd : ∀ a b, ν (a + b) ≤ ν a + ν b) {M : ℕ}
    (hM : ∀ x, μ x ≤ μ 1 + (L.map fun t => μ t.weight).sum → ν x ≤ M) :
    ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
      NS.IsProof (φ.toPCRPolys R) P 1 ∧ NS.size (φ.toPCRPolys R) P ≤ 3 * (L.length + 1) ^ 2 ∧
      2 * NS.degree (φ.toPCRPolys R) P ≤ 3 * W + 2 ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) ∧
      (∀ μ' : AddGroupSeminorm R, ∀ i m,
        μ' ((P i).coeff m) ≤ μ' 1 + (L.map fun t => μ' t.weight).sum) ∧
      coeffCost ν P ≤ (L.map fun t => ν t.weight).sum + M * (L.length + 1) ^ 2 := by
  set L' := L.filter fun t => !Clause.isTautology t.clause with hL'
  have hsub : L'.Sublist L := List.filter_sublist
  have hnt : ∀ t ∈ L', Clause.isTautology t.clause = false := fun t h => by
    simpa using (List.mem_filter.1 h).2
  have hW' : ∀ t ∈ L', t.clause.width ≤ W := fun t h => hW t (hsub.subset h)
  have hsum : ∀ μ' : AddGroupSeminorm R,
      (L'.map fun t => μ' t.weight).sum ≤ (L.map fun t => μ' t.weight).sum := fun μ' =>
    (hsub.map _).sum_le_sum fun a ha => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
      exact apply_nonneg μ' t.weight
  have hl1 : ∀ μ' : AddGroupSeminorm R,
      l1 μ' (oneSubTable L') ≤ μ' 1 + (L.map fun t => μ' t.weight).sum := fun μ' =>
    (l1_oneSubTable_le μ' L').trans (add_le_add le_rfl (hsum μ'))
  have hsp0 : sparsity (oneSubTable L') ≤ L.length + 1 :=
    sparsity_oneSubTable_le.trans (Nat.succ_le_succ hsub.length_le)
  obtain ⟨Q, hid, -, hspQ, hdegQ, hnuQ⟩ := exists_dual_decomposition (S := Finset.univ)
    (P := oneSubTable L') (d := W) (fun c _ v hv => absurd (Finset.mem_univ v) hv)
    (vanishes_oneSubTable hnt hL.filter_isTautology.weightSum_eq_one)
    fun c hc => card_support_le_of_oneSubTable_ne_zero hnt hW' hc
  obtain ⟨P1, hP1, hs1, hd1, hc1, hz1, hμ1, hν1⟩ := exists_clause_certificate φ A L'
    hL.filter_isTautology.weakens hW' fun t h => hA t (hsub.subset h)
  have hdegQ' : ∀ k c, Q k c ≠ 0 → c.support.card ≤ 3 * W / 2 := fun k c hc => by
    have := hdegQ k (Finset.mem_univ k) c hc
    omega
  obtain ⟨P2, hP2, hs2, hd2, hc2, hμ2, hν2⟩ := exists_comp_certificate φ Q hdegQ'
  have hsum1 : (L'.map fun t => C t.weight * t.clause.toPCRPoly R).sum +
      ∑ k, PCR.complementAxiom k * toPoly (Q k) = 1 := by
    have e : ∑ k, PCR.complementAxiom k * toPoly (Q k) =
        ∑ k, toPoly (Q k) * (X (k, true) + X (k, false) - 1) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e, ← hid, toPoly_oneSubTable hnt]
    ring
  have hspm : ∑ k, sparsity (Q k) + (L.length + 1) ≤ (L.length + 1) ^ 2 := by
    nlinarith [Nat.zero_le (sparsity (oneSubTable L'))]
  refine ⟨fun i => P1 i + P2 i, ?_, ?_, ?_, ?_, fun μ' i m => ?_, ?_⟩
  · have := hP1.add hP2
    rwa [hsum1] at this
  · refine (NS.size_add_le _ _ _).trans ?_
    have := hsub.length_le
    generalize (L.length + 1) ^ 2 = t at hspm ⊢
    omega
  · have h := NS.degree_add_le (φ.toPCRPolys R) P1 P2
    have h2 : NS.degree (φ.toPCRPolys R) (fun i => P1 i + P2 i) ≤ 1 + 3 * W / 2 :=
      h.trans (max_le (hd1.trans (by omega)) hd2)
    omega
  · intro i hi m
    change (P1 i + P2 i).coeff m ∈ A
    rw [hc2 i hi, add_zero]
    exact hc1 i hi m
  · change μ' ((P1 i + P2 i).coeff m) ≤ _
    by_cases hi : ∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R
    · rw [hc2 i hi, add_zero]
      exact ((hμ1 μ' i m).trans (hsum μ')).trans (le_add_of_nonneg_left (apply_nonneg μ' 1))
    · rw [hz1 i hi, zero_add]
      exact hμ2 μ' ((l1_nonneg μ' _).trans (hl1 μ'))
        (fun k c => (hnuQ μ' k (Finset.mem_univ k) c).trans (hl1 μ')) i m
  · have hQM : ∀ k c, Q k c ≠ 0 → ν (Q k c) ≤ M := fun k c _ =>
      hM _ ((hnuQ μ k (Finset.mem_univ k) c).trans (hl1 μ))
    refine (coeffCost_add_le h0 hadd P1 P2).trans (Nat.add_le_add ?_ ?_)
    · exact (hν1 ν h0 hadd).trans ((hsub.map _).sum_le_sum fun a _ => Nat.zero_le a)
    · exact (hν2 ν h0 hadd hQM).trans
        (Nat.mul_le_mul_left M ((Nat.le_add_right _ _).trans hspm))

/-- An extension of Corollary 3.2 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026] to weighted
hitting refutations (the source treats weighted refutations in its Theorem 3.4). A weighted
hitting refutation of `φ` over `R` with `s` terms, each of width at most `W`, gives a
Nullstellensatz refutation over twin variables of size at most `3 * (s + 1) ^ 2` and of degree at
most `(3 * W + 2) / 2`. If all weights lie in a subsemiring `A` of `R`, the multipliers of the
clause polynomials have all coefficients in `A`. In every seminorm `μ`, every coefficient of every
multiplier is at most `μ 1` plus the sum of the `μ` of the weights. -/
theorem exists_nsr_of_isWeightedRefutation {φ : CNF V} {L : List (WeightedClause R V)}
    (hL : IsWeightedRefutation φ L) {W : ℕ} (hW : ∀ t ∈ L, t.clause.width ≤ W)
    (A : Subsemiring R) (hA : ∀ t ∈ L, t.weight ∈ A) :
    ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
      NS.IsProof (φ.toPCRPolys R) P 1 ∧ NS.size (φ.toPCRPolys R) P ≤ 3 * (L.length + 1) ^ 2 ∧
      2 * NS.degree (φ.toPCRPolys R) P ≤ 3 * W + 2 ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) ∧
      ∀ μ : AddGroupSeminorm R, ∀ i m,
        μ ((P i).coeff m) ≤ μ 1 + (L.map fun t => μ t.weight).sum := by
  obtain ⟨P, h1, h2, h3, h4, h5, -⟩ := exists_nsr_cost_of_isWeightedRefutation hL hW A hA
    (0 : AddGroupSeminorm R) (fun _ => 0) rfl (fun _ _ => Nat.zero_le _) (M := 0)
    fun _ _ => le_rfl
  exact ⟨P, h1, h2, h3, h4, h5⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Corollary 3.2** of [Braulov, Filmus, Smal][BraulovFilmusSmal2026]. A hitting refutation of
`φ` with `s` clauses, each of width at most `W`, gives a Nullstellensatz refutation over twin
variables over `ℤ` of size at most `3 * (s + 1) ^ 2` (so of sparsity polynomial in `s`) and degree
at most `(3 * W + 2) / 2`, in which every coefficient has magnitude at most `s + 1` and the
multipliers of the clause polynomials have nonnegative coefficients. -/
theorem exists_nsr_of_isRefutation {φ : CNF V} {Ds : List (Clause V)} (h : IsRefutation φ Ds)
    {W : ℕ} (hW : ∀ D ∈ Ds, D.width ≤ W) :
    ∃ P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ,
      NS.IsProof (φ.toPCRPolys ℤ) P 1 ∧ NS.size (φ.toPCRPolys ℤ) P ≤ 3 * (Ds.length + 1) ^ 2 ∧
      2 * NS.degree (φ.toPCRPolys ℤ) P ≤ 3 * W + 2 ∧
      (∀ i m, |(P i).coeff m| ≤ Ds.length + 1) ∧
      ∀ i, (∃ K ∈ φ, (φ.toPCRPolys ℤ).get i = K.toPCRPoly ℤ) → ∀ m, 0 ≤ (P i).coeff m := by
  have hmem : ∀ t ∈ Ds.map (fun D => (⟨1, D⟩ : WeightedClause ℤ V)),
      t.weight = 1 ∧ t.clause ∈ Ds := by
    intro t ht
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 ht
    exact ⟨rfl, hD⟩
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := exists_nsr_of_isWeightedRefutation
    (h.isWeightedRefutation (R := ℤ)) (fun t ht => hW t.clause (hmem t ht).2)
    (Subsemiring.nonneg ℤ) fun t ht => by
      rw [(hmem t ht).1]
      exact Subsemiring.mem_nonneg.2 zero_le_one
  refine ⟨P, h1, by simpa using h2, h3, fun i m => ?_,
    fun i hi m => Subsemiring.mem_nonneg.1 (h4 i hi m)⟩
  have h6 := h5 (normAddGroupSeminorm ℤ) i m
  simp only [coe_normAddGroupSeminorm, List.map_map, Function.comp_def, Int.norm_eq_abs,
    Int.cast_one, abs_one, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h6
  exact_mod_cast (by linarith : (|(P i).coeff m| : ℝ) ≤ Ds.length + 1)

end

end Cslib.Logic.PL.Hitting
