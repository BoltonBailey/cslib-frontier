/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.ToNSR
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# From Nullstellensatz refutations over twin variables to weighted hitting refutations

A Nullstellensatz refutation from `φ.toPCRPolys R` gives a weighted hitting refutation with at most
as many terms as the size of the certificate and width at most its degree. Evaluating the identity
`∑ F_i · P_i = 1` at the truth values of an assignment kills the complementarity and Boolean
axioms. For the clause polynomial of a clause `K`, a monomial `c · ∏ x` of the multiplier
contributes `c` when `K` is falsified and every variable `x` is true, that is, when the weakening
of `K` by the negations of the variables of the monomial is falsified
(`Cslib.Logic.PL.Hitting.multiplierTerms`). Monomials that contain both `x_k` and `x̄_k` give
tautologies, which are dropped. This is the construction of the proofs of Theorem 3.3 and of the
directions from Nullstellensatz refutations to hitting refutations of Theorem 3.4 of
[Braulov, Filmus, Smal][BraulovFilmusSmal2026]; those theorems, with their size measures, are in
`Cslib.Logic.PL.Hitting.Variants`.

## Main definitions

* `Cslib.Logic.PL.Hitting.multiplierTerms`: the terms of the multiplier of a clause polynomial.
* `Cslib.Logic.PL.Hitting.nsrTerms`: the terms of all the multipliers of the clause polynomials.

## Main results

* `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr`: a Nullstellensatz refutation over
  twin variables gives a weighted hitting refutation with no tautologies among its clauses, at
  most as many terms as the size and width at most the degree, whose weights are coefficients of
  the multipliers of the clause polynomials, and whose weights cost at most as much as the
  multipliers for every cost of coefficients.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Theorems 3.3 and 3.4][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial CNF.Sparsification

section Terms

variable {V : Type*} {R : Type*} [CommRing R]

/-- The value of a polynomial at the truth values of an assignment: the sum of the coefficients of
the monomials all of whose variables are true. -/
private theorem eval_toPolyAssignment (σ : V → Bool) (p : MvPolynomial (Literal V) R) :
    MvPolynomial.eval (Literal.toPolyAssignment R σ) p =
      ∑ m ∈ p.support, p.coeff m *
        if ∀ l ∈ m.support, Literal.eval σ l = true then 1 else 0 := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have : ∀ l ∈ m.support, Literal.toPolyAssignment R σ l ^ m l =
      Literal.toPolyAssignment R σ l := by
    intro l hl
    have hl0 : m l ≠ 0 := Finsupp.mem_support_iff.1 hl
    by_cases h : Literal.eval σ l = true <;> simp [Literal.toPolyAssignment, h, hl0]
  rw [Finset.prod_congr rfl this]
  unfold Literal.toPolyAssignment
  rw [Finset.prod_boole]

/-- The terms of a multiplier `p` of the clause polynomial of `K`: the weakening of `K` by the
negations of the variables of each monomial of `p`, with the coefficient of the monomial as
weight. -/
noncomputable def multiplierTerms (K : Clause V) (p : MvPolynomial (Literal V) R) :
    List (WeightedClause R V) :=
  p.support.toList.map fun m => ⟨p.coeff m, K ++ m.support.toList.map fun l => l.negate⟩

theorem mem_multiplierTerms {K : Clause V} {p : MvPolynomial (Literal V) R}
    {t : WeightedClause R V} (h : t ∈ multiplierTerms K p) :
    ∃ m ∈ p.support, t.weight = p.coeff m ∧
      t.clause = K ++ m.support.toList.map fun l => l.negate := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨m, Finset.mem_toList.1 hm, rfl, rfl⟩

theorem length_multiplierTerms (K : Clause V) (p : MvPolynomial (Literal V) R) :
    (multiplierTerms K p).length = p.support.card := by
  simp [multiplierTerms]

/-- The weakening of `K` by the negations of the variables of `m` is falsified exactly when `K`
is falsified and every variable of `m` is true. -/
private theorem eval_append_negate_eq_false_iff (σ : V → Bool) (K : Clause V) (m : Literal V →₀ ℕ) :
    (K ++ m.support.toList.map fun l => l.negate).eval σ = false ↔
      K.eval σ = false ∧ ∀ l ∈ m.support, Literal.eval σ l = true := by
  rw [Clause.eval_append, Bool.or_eq_false_iff]
  refine and_congr_right fun _ => ?_
  simp [Clause.eval, List.any_map, Function.comp_def]

/-- The terms of a multiplier carry its coefficients as weights. -/
theorem sum_multiplierTerms (ν : R → ℕ) (K : Clause V) (p : MvPolynomial (Literal V) R) :
    ((multiplierTerms K p).map fun t => ν t.weight).sum = ∑ m ∈ p.support, ν (p.coeff m) := by
  unfold multiplierTerms
  rw [List.map_map]
  exact Finset.sum_map_toList p.support fun m => ν (p.coeff m)

variable [DecidableEq V]

/-- The weighted number of falsified terms of the multiplier of a clause polynomial is the value
of the product of the clause polynomial and the multiplier. -/
theorem weightSum_multiplierTerms (K : Clause V) (p : MvPolynomial (Literal V) R)
    (σ : V → Bool) :
    weightSum (multiplierTerms K p) σ =
      MvPolynomial.eval (Literal.toPolyAssignment R σ) (K.toPCRPoly R * p) := by
  rw [map_mul, Clause.eval_toPCRPoly, eval_toPolyAssignment, Finset.mul_sum]
  unfold weightSum multiplierTerms
  rw [List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hD := eval_append_negate_eq_false_iff σ K m
  dsimp only [Function.comp_def]
  generalize (K ++ m.support.toList.map fun l => l.negate).eval σ = a at hD ⊢
  generalize K.eval σ = b at hD ⊢
  by_cases hq : ∀ l ∈ m.support, Literal.eval σ l = true <;> cases a <;> cases b <;> simp_all

end Terms

section Sums

variable {V : Type*} {R : Type*} [AddMonoid R]

private theorem weightSum_flatMap {ι : Type*} (l : List ι) (f : ι → List (WeightedClause R V))
    (σ : V → Bool) :
    weightSum (l.flatMap f) σ = (l.map fun a => weightSum (f a) σ).sum := by
  induction l with
  | nil => simp [weightSum]
  | cons a l ih => simp [List.flatMap_cons, weightSum_append, ih]

end Sums

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- The terms of the hitting refutation read off a Nullstellensatz certificate from
`φ.toPCRPolys R`: the terms of the multiplier of the clause polynomial of each clause of `φ` (the
first `φ.length` inputs), and none for the complementarity and Boolean axioms. -/
noncomputable def nsrTerms (φ : CNF V)
    (P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R) : List (WeightedClause R V) :=
  Finset.univ.toList.flatMap fun i =>
    if h : i.val < φ.length then multiplierTerms φ[i.val] (P i) else []

private theorem get_toPCRPolys_of_lt {φ : CNF V} {i : Fin (φ.toPCRPolys R).length}
    (h : i.val < φ.length) : (φ.toPCRPolys R).get i = φ[i.val].toPCRPoly R := by
  rw [List.get_eq_getElem]
  simp [CNF.toPCRPolys, h]

private theorem get_toPCRPolys_mem_axioms {φ : CNF V} {i : Fin (φ.toPCRPolys R).length}
    (h : ¬ i.val < φ.length) : (φ.toPCRPolys R).get i ∈ PCR.axioms V R := by
  rw [List.get_eq_getElem]
  simp [CNF.toPCRPolys, List.getElem_append, h]

variable {φ : CNF V} {P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R}

theorem mem_nsrTerms {t : WeightedClause R V} (h : t ∈ nsrTerms φ P) :
    ∃ i : Fin (φ.toPCRPolys R).length, ∃ hi : i.val < φ.length, ∃ m ∈ (P i).support,
      t.weight = (P i).coeff m ∧ t.clause = φ[i.val] ++ m.support.toList.map fun l => l.negate := by
  unfold nsrTerms at h
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
  split_ifs at hi with hlt
  · obtain ⟨m, hm, hw, hD⟩ := mem_multiplierTerms hi
    exact ⟨i, hlt, m, hm, hw, hD⟩
  · simp at hi

/-- The weighted number of falsified terms is the sum of the values of the products of the inputs
and their multipliers. -/
theorem weightSum_nsrTerms (σ : V → Bool) :
    weightSum (nsrTerms φ P) σ = ∑ i, MvPolynomial.eval (Literal.toPolyAssignment R σ)
      ((φ.toPCRPolys R).get i * P i) := by
  unfold nsrTerms
  rw [weightSum_flatMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [get_toPCRPolys_of_lt hi, weightSum_multiplierTerms]
  · rw [map_mul, PCR.eval_eq_zero_of_mem_axioms σ (get_toPCRPolys_mem_axioms hi), zero_mul]
    rfl

theorem length_nsrTerms_le [Nontrivial R] : (nsrTerms φ P).length ≤ NS.size (φ.toPCRPolys R) P := by
  unfold nsrTerms NS.size
  rw [List.length_flatMap, Finset.sum_map_toList]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · rw [length_multiplierTerms, get_toPCRPolys_of_lt hi, Clause.card_support_toPCRPoly, one_mul]
  · exact Nat.zero_le _

theorem sum_nsrTerms_le (ν : R → ℕ) :
    ((nsrTerms φ P).map fun t => ν t.weight).sum ≤ coeffCost ν P := by
  unfold nsrTerms coeffCost polyCost
  rw [List.sum_map_flatMap, Finset.sum_map_toList]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact (sum_multiplierTerms ν _ _).le
  · exact Nat.zero_le _

omit [Fintype V] [DecidableEq V] in
private theorem card_support_le_degree (m : Literal V →₀ ℕ) : m.support.card ≤ m.degree := by
  change m.support.card ≤ ∑ i ∈ m.support, m i
  calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

/-- The clause of a term has width at most the degree of the certificate. -/
theorem width_le_degree_of_mem_nsrTerms [Nontrivial R] {t : WeightedClause R V}
    (h : t ∈ nsrTerms φ P) : t.clause.width ≤ NS.degree (φ.toPCRPolys R) P := by
  obtain ⟨i, hi, m, hm, -, hD⟩ := mem_nsrTerms h
  rw [hD]
  have h1 : Clause.width (φ[i.val] ++ m.support.toList.map fun l => l.negate) ≤
      φ[i.val].width + m.support.card := by
    unfold Clause.width
    rw [List.toFinset_append]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (List.toFinset_card_le _).trans (by simp)
  have h2 : ((φ.toPCRPolys R).get i).totalDegree + m.degree ≤ NS.degree (φ.toPCRPolys R) P :=
    (Finset.le_sup (f := fun m => ((φ.toPCRPolys R).get i).totalDegree + m.degree) hm).trans
      (Finset.le_sup (f := fun i => (P i).support.sup fun m =>
        ((φ.toPCRPolys R).get i).totalDegree + m.degree) (Finset.mem_univ i))
  rw [get_toPCRPolys_of_lt hi, Clause.totalDegree_toPCRPoly] at h2
  have h3 := card_support_le_degree m
  omega

/-- The construction of the proofs of Theorem 3.3 and of the directions from Nullstellensatz
refutations to hitting refutations of Theorem 3.4 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026].
A Nullstellensatz refutation of `φ` from `φ.toPCRPolys R` gives a weighted hitting refutation of
`φ` with no tautologies among its clauses, at most as many terms as the size of the certificate,
and width at most its degree. The weights are coefficients of the multipliers of the clause
polynomials, so they lie in any subsemiring `A` that contains all these coefficients, and for
every cost `ν` of coefficients the `ν`-cost of the weights is at most that of the multipliers. -/
theorem exists_isWeightedRefutation_of_nsr [Nontrivial R] (h : NS.IsProof (φ.toPCRPolys R) P 1)
    (A : Subsemiring R)
    (hA : ∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) :
    ∃ L : List (WeightedClause R V), IsWeightedRefutation φ L ∧
      (∀ t ∈ L, Clause.isTautology t.clause = false) ∧
      L.length ≤ NS.size (φ.toPCRPolys R) P ∧
      (∀ t ∈ L, t.clause.width ≤ NS.degree (φ.toPCRPolys R) P) ∧
      (∀ t ∈ L, t.weight ∈ A) ∧
      ∀ ν : R → ℕ, (L.map fun t => ν t.weight).sum ≤ coeffCost ν P := by
  obtain ⟨L, hL⟩ : ∃ L, L = (nsrTerms φ P).filter fun t => !Clause.isTautology t.clause :=
    ⟨_, rfl⟩
  have hmem : ∀ t ∈ L, t ∈ nsrTerms φ P ∧ Clause.isTautology t.clause = false := by
    intro t ht
    simpa [hL] using ht
  refine ⟨L, ⟨fun t ht => ?_, fun t ht => ?_, fun σ => ?_⟩, fun t ht => (hmem t ht).2,
    ?_, fun t ht => width_le_degree_of_mem_nsrTerms (hmem t ht).1, fun t ht => ?_,
    fun ν => ?_⟩
  · obtain ⟨i, -, m, hm', hw, -⟩ := mem_nsrTerms (hmem t ht).1
    rw [hw]
    exact mem_support_iff.1 hm'
  · obtain ⟨i, hi, m, -, -, hD⟩ := mem_nsrTerms (hmem t ht).1
    refine ⟨φ[i.val], List.getElem_mem hi, fun l hl => ?_⟩
    rw [hD]
    exact List.mem_append_left _ hl
  · rw [hL, weightSum_filter, weightSum_nsrTerms, ← map_sum, h, map_one]
  · rw [hL]
    exact (List.length_filter_le _ _).trans length_nsrTerms_le
  · obtain ⟨i, hi, m, -, hw, -⟩ := mem_nsrTerms (hmem t ht).1
    rw [hw]
    exact hA i ⟨_, List.getElem_mem hi, get_toPCRPolys_of_lt hi⟩ m
  · refine le_trans ?_ (sum_nsrTerms_le ν)
    rw [hL]
    exact (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _

end Main

end Cslib.Logic.PL.Hitting
