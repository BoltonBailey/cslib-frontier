/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Unary
import CslibFrontier.Tactic.LinarithCast

/-!
# Theorems 3.3 and 3.4: hitting refutations against measures of Nullstellensatz refutations

Theorem 3.3 of [Braulov, Filmus, Smal][BraulovFilmusSmal2026] says that hitting refutations and
positive unary Nullstellensatz refutations over twin variables (unary size, nonnegative integer
coefficients in the multipliers of the clause polynomials) are polynomially equivalent, with width
and degree preserved up to a constant factor. Theorem 3.4 says the same for the measures of
Section 2.2 of the source:

1. mod `p` hitting refutations (number of terms) and Nullstellensatz refutations over `𝔽_p`
   (number of monomials of the multipliers);
2. signed hitting refutations (weights `±1`) and unary Nullstellensatz refutations over `ℤ`;
3. weighted hitting refutations over `ℤ` (bit size of the weights) and Nullstellensatz
   refutations over `ℤ` with binary coefficients;
4. fractional hitting refutations and Nullstellensatz refutations over `ℚ` with nonnegative
   multipliers of the clause polynomials, and
5. signed fractional hitting refutations and Nullstellensatz refutations over `ℚ`, both in the bit
   size of fractions.

This file proves Theorem 3.3 and items 1–3 of Theorem 3.4, in both directions with explicit bounds;
the size of a Nullstellensatz refutation is the cost of the coefficients of its multipliers
(`Cslib.Logic.PL.Hitting.coeffCost`). Items 4 and 5 are not proved in the direction from hitting to
Nullstellensatz refutations: over `ℚ` with the nonnegative rationals as subsemiring of weights,
`Cslib.Logic.PL.Hitting.exists_nsr_monomials_of_isWeightedRefutation` bounds the number of
monomials and keeps the nonnegativity, but nothing here bounds the bit size of the coefficients.
In the other direction `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr` bounds the cost
of the weights by that of the multipliers for every cost, in particular for the bit size of
fractions, and keeps the nonnegativity.

## Main results

* `Cslib.Logic.PL.Hitting.exists_nsr_unary_nonneg_of_isRefutation`,
  `Cslib.Logic.PL.Hitting.exists_refutation_of_nsr_unary_nonneg`: Theorem 3.3.
* `Cslib.Logic.PL.Hitting.exists_nsr_monomials_of_isWeightedRefutation`,
  `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr_monomials`: Theorem 3.4, item 1.
* `Cslib.Logic.PL.Hitting.exists_nsr_unary_of_signed`,
  `Cslib.Logic.PL.Hitting.exists_signed_refutation_of_nsr_unary`: Theorem 3.4, item 2.
* `Cslib.Logic.PL.Hitting.exists_nsr_binary_of_isWeightedRefutation`,
  `Cslib.Logic.PL.Hitting.exists_isWeightedRefutation_of_nsr_binary`: Theorem 3.4, item 3.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Section 2.2 and Theorems 3.3 and 3.4][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial

section NzCount

variable {R : Type*} [Zero R]

open scoped Classical in
/-- Cost `1` for a nonzero coefficient and `0` for zero: the cost of a family of multipliers is its
number of monomials. -/
private noncomputable def nzCount (a : R) : ℕ := if a = 0 then 0 else 1

private theorem nzCount_zero : nzCount (0 : R) = 0 := by simp [nzCount]

private theorem nzCount_le_one (a : R) : nzCount a ≤ 1 := by
  unfold nzCount
  split_ifs <;> omega

private theorem nzCount_eq_one {a : R} (h : a ≠ 0) : nzCount a = 1 := by simp [nzCount, h]

variable {V : Type*}

private theorem sum_nzCount_le (L : List (WeightedClause R V)) :
    (L.map fun t => nzCount t.weight).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := nzCount_le_one t.weight
    omega

private theorem sum_nzCount_eq {L : List (WeightedClause R V)} (h : ∀ t ∈ L, t.weight ≠ 0) :
    (L.map fun t => nzCount t.weight).sum = L.length := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ih' := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih']
    rw [nzCount_eq_one (h t List.mem_cons_self)]
    omega

end NzCount

section NzCountAdd

variable {R : Type*} [AddZeroClass R]

private theorem nzCount_add_le (a b : R) : nzCount (a + b) ≤ nzCount a + nzCount b := by
  unfold nzCount
  split_ifs <;> first | omega | (exfalso; simp_all)

end NzCountAdd

section CostPoly

variable {R : Type*} [CommSemiring R]

private theorem coeffCost_nzCount {ι σ : Type*} [Fintype ι] (P : ι → MvPolynomial σ R) :
    coeffCost nzCount P = ∑ i, (P i).support.card := by
  unfold coeffCost polyCost
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun m hm => nzCount_eq_one (mem_support_iff.1 hm)

end CostPoly

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] [Nontrivial R]

/-- **Theorem 3.4**, item 1, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from hitting to
Nullstellensatz refutations, over every nontrivial commutative ring (in particular `𝔽_p`): a
weighted hitting refutation of `φ` with `s` terms of width at most `W` gives a Nullstellensatz
refutation over twin variables of degree at most `(3 * W + 2) / 2` whose multipliers have at most
`s + (s + 1) ^ 2` monomials in all, with coefficients of the multipliers of the clause polynomials
in `A` if the weights are. -/
theorem exists_nsr_monomials_of_isWeightedRefutation {φ : CNF V}
    {L : List (WeightedClause R V)} (hL : IsWeightedRefutation φ L) {W : ℕ}
    (hW : ∀ t ∈ L, t.clause.width ≤ W) (A : Subsemiring R) (hA : ∀ t ∈ L, t.weight ∈ A) :
    ∃ P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R,
      NS.IsProof (φ.toPCRPolys R) P 1 ∧ 2 * NS.degree (φ.toPCRPolys R) P ≤ 3 * W + 2 ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) ∧
      ∑ i, (P i).support.card ≤ L.length + (L.length + 1) ^ 2 := by
  obtain ⟨P, h1, -, h3, h4, -, h6⟩ := exists_nsr_cost_of_isWeightedRefutation hL hW A hA
    (0 : AddGroupSeminorm R) nzCount nzCount_zero nzCount_add_le (M := 1)
    fun x _ => nzCount_le_one x
  refine ⟨P, h1, h3, h4, ?_⟩
  rw [← coeffCost_nzCount]
  have h7 := sum_nzCount_le L
  rw [one_mul] at h6
  omega

/-- **Theorem 3.4**, item 1, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from
Nullstellensatz to hitting refutations, over every nontrivial commutative ring (in particular
`𝔽_p`): a Nullstellensatz refutation over twin variables with `S` monomials in its multipliers and
degree at most `d` gives a weighted hitting refutation with at most `S` terms of width at most `d`,
with weights in `A` if the coefficients of the multipliers of the clause polynomials are. -/
theorem exists_isWeightedRefutation_of_nsr_monomials {φ : CNF V}
    {P : Fin (φ.toPCRPolys R).length → MvPolynomial (Literal V) R}
    (h : NS.IsProof (φ.toPCRPolys R) P 1) (A : Subsemiring R)
    (hA : ∀ i, (∃ K ∈ φ, (φ.toPCRPolys R).get i = K.toPCRPoly R) → ∀ m, (P i).coeff m ∈ A) :
    ∃ L : List (WeightedClause R V), IsWeightedRefutation φ L ∧
      L.length ≤ ∑ i, (P i).support.card ∧
      (∀ t ∈ L, t.clause.width ≤ NS.degree (φ.toPCRPolys R) P) ∧ ∀ t ∈ L, t.weight ∈ A := by
  obtain ⟨L, hL, -, -, hw, hA', hν⟩ := exists_isWeightedRefutation_of_nsr h A hA
  refine ⟨L, hL, ?_, hw, hA'⟩
  have := hν nzCount
  rwa [sum_nzCount_eq hL.weight_ne_zero, coeffCost_nzCount] at this

end General

section IntegerSizes

variable {V : Type*}

/-- The unary size of the weights of a list of integer terms. -/
def unarySize (L : List (WeightedClause ℤ V)) : ℕ := (L.map fun t => t.weight.natAbs).sum

/-- The binary size of the weights of a list of integer terms. -/
def binarySize (L : List (WeightedClause ℤ V)) : ℕ := (L.map fun t => bitCost t.weight).sum

private theorem normAddGroupSeminorm_int (a : ℤ) : normAddGroupSeminorm ℤ a = (a.natAbs : ℝ) := by
  rw [coe_normAddGroupSeminorm, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

private theorem sum_normAddGroupSeminorm_eq_unarySize (L : List (WeightedClause ℤ V)) :
    (L.map fun t => normAddGroupSeminorm ℤ t.weight).sum = (unarySize L : ℝ) := by
  induction L with
  | nil => simp [unarySize]
  | cons t L ih =>
    simp only [unarySize, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih, normAddGroupSeminorm_int]

private theorem unarySize_eq_length {L : List (WeightedClause ℤ V)}
    (h : ∀ t ∈ L, t.weight = 1 ∨ t.weight = -1) : unarySize L = L.length := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have ih' := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have hw : t.weight.natAbs = 1 := by rcases h t List.mem_cons_self with h' | h' <;> simp [h']
    unfold unarySize at ih' ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, hw]
    omega

/-- A bound `‖1‖ + B` on the norm of an integer gives the bound `B + 1` on its absolute value. -/
private theorem natAbs_le_of_norm_le {x : ℤ} {B : ℕ}
    (h : normAddGroupSeminorm ℤ x ≤ normAddGroupSeminorm ℤ 1 + B) : x.natAbs ≤ B + 1 := by
  rw [normAddGroupSeminorm_int, normAddGroupSeminorm_int, Int.natAbs_one, Nat.cast_one] at h
  have : (x.natAbs : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by cast_linarith
  exact_mod_cast this

end IntegerSizes

section Integers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The direction from hitting to Nullstellensatz refutations of Theorem 3.4, item 2, of
[Braulov, Filmus, Smal][BraulovFilmusSmal2026], extended to weighted hitting refutations over `ℤ`:
a weighted hitting refutation of `φ` with `s` terms of width at most `W` and unary weight size `N`
gives a Nullstellensatz refutation over twin variables of degree at most `(3 * W + 2) / 2` and
unary size at most `N + (N + 1) * (s + 1) ^ 2`, with coefficients of the multipliers of the clause
polynomials in `A` if the weights are. -/
private theorem exists_nsr_unary_of_isWeightedRefutation {φ : CNF V} {L : List (WeightedClause ℤ V)}
    (hL : IsWeightedRefutation φ L) {W : ℕ} (hW : ∀ t ∈ L, t.clause.width ≤ W)
    (A : Subsemiring ℤ) (hA : ∀ t ∈ L, t.weight ∈ A) :
    ∃ P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ,
      NS.IsProof (φ.toPCRPolys ℤ) P 1 ∧ 2 * NS.degree (φ.toPCRPolys ℤ) P ≤ 3 * W + 2 ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys ℤ).get i = K.toPCRPoly ℤ) → ∀ m, (P i).coeff m ∈ A) ∧
      coeffCost Int.natAbs P ≤ unarySize L + (unarySize L + 1) * (L.length + 1) ^ 2 := by
  have hM : ∀ x : ℤ, normAddGroupSeminorm ℤ x ≤ normAddGroupSeminorm ℤ 1 +
      (L.map fun t => normAddGroupSeminorm ℤ t.weight).sum → x.natAbs ≤ unarySize L + 1 :=
    fun x hx => natAbs_le_of_norm_le (by rwa [sum_normAddGroupSeminorm_eq_unarySize] at hx)
  obtain ⟨P, h1, -, h3, h4, -, h6⟩ := exists_nsr_cost_of_isWeightedRefutation hL hW A hA
    (normAddGroupSeminorm ℤ) Int.natAbs rfl Int.natAbs_add_le (M := unarySize L + 1) hM
  exact ⟨P, h1, h3, h4, h6⟩

/-- **Theorem 3.4**, item 2, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from signed hitting
refutations (weights `±1`) to unary Nullstellensatz refutations: a signed hitting refutation of `φ`
with `s` terms of width at most `W` gives a Nullstellensatz refutation over twin variables over `ℤ`
of degree at most `(3 * W + 2) / 2` and unary size at most `s + (s + 1) ^ 3`. -/
theorem exists_nsr_unary_of_signed {φ : CNF V} {L : List (WeightedClause ℤ V)}
    (hL : IsWeightedRefutation φ L) (hs : ∀ t ∈ L, t.weight = 1 ∨ t.weight = -1) {W : ℕ}
    (hW : ∀ t ∈ L, t.clause.width ≤ W) :
    ∃ P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ,
      NS.IsProof (φ.toPCRPolys ℤ) P 1 ∧ 2 * NS.degree (φ.toPCRPolys ℤ) P ≤ 3 * W + 2 ∧
      coeffCost Int.natAbs P ≤ L.length + (L.length + 1) ^ 3 := by
  obtain ⟨P, h1, h2, -, h4⟩ := exists_nsr_unary_of_isWeightedRefutation hL hW ⊤
    (fun _ _ => Subsemiring.mem_top _)
  rw [unarySize_eq_length hs] at h4
  exact ⟨P, h1, h2, h4.trans (le_of_eq (by ring))⟩

/-- **Theorem 3.3** of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from hitting refutations to
positive unary Nullstellensatz refutations: a hitting refutation of `φ` with `s` clauses of width
at most `W` gives a Nullstellensatz refutation over twin variables over `ℤ` of degree at most
`(3 * W + 2) / 2` and unary size at most `s + (s + 1) ^ 3` whose multipliers of the clause
polynomials have nonnegative coefficients. -/
theorem exists_nsr_unary_nonneg_of_isRefutation {φ : CNF V} {Ds : List (Clause V)}
    (h : IsRefutation φ Ds) {W : ℕ} (hW : ∀ D ∈ Ds, D.width ≤ W) :
    ∃ P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ,
      NS.IsProof (φ.toPCRPolys ℤ) P 1 ∧ 2 * NS.degree (φ.toPCRPolys ℤ) P ≤ 3 * W + 2 ∧
      (∀ i, (∃ K ∈ φ, (φ.toPCRPolys ℤ).get i = K.toPCRPoly ℤ) → ∀ m, 0 ≤ (P i).coeff m) ∧
      coeffCost Int.natAbs P ≤ Ds.length + (Ds.length + 1) ^ 3 := by
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_nsr_unary_of_isWeightedRefutation
    (h.isWeightedRefutation (R := ℤ)) (fun t ht => hW t.clause (weight_eq_one_of_mem_map ht).2)
    (Subsemiring.nonneg ℤ) fun t ht => by
      rw [(weight_eq_one_of_mem_map ht).1]
      exact Subsemiring.mem_nonneg.2 zero_le_one
  have hu : unarySize (Ds.map fun D => (⟨1, D⟩ : WeightedClause ℤ V)) = Ds.length := by
    rw [unarySize_eq_length fun t ht => Or.inl (weight_eq_one_of_mem_map ht).1, List.length_map]
  rw [hu, List.length_map] at h4
  exact ⟨P, h1, h2, fun i hi m => Subsemiring.mem_nonneg.1 (h3 i hi m),
    h4.trans (le_of_eq (by ring))⟩

/-- **Theorem 3.4**, item 2, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from unary
Nullstellensatz refutations to signed hitting refutations: a Nullstellensatz refutation over twin
variables over `ℤ` of degree at most `d` gives a signed hitting refutation (weights `±1`) with at
most as many terms as the unary size of the multipliers, of width at most `d`. -/
theorem exists_signed_refutation_of_nsr_unary {φ : CNF V}
    {P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ}
    (h : NS.IsProof (φ.toPCRPolys ℤ) P 1) :
    ∃ L : List (WeightedClause ℤ V), IsWeightedRefutation φ L ∧
      (∀ t ∈ L, t.weight = 1 ∨ t.weight = -1) ∧ L.length ≤ coeffCost Int.natAbs P ∧
      ∀ t ∈ L, t.clause.width ≤ NS.degree (φ.toPCRPolys ℤ) P := by
  obtain ⟨L0, hL0, -, -, hw0, -, hν⟩ := exists_isWeightedRefutation_of_nsr h ⊤
    (fun _ _ _ => Subsemiring.mem_top _)
  refine ⟨unitTerms L0, hL0.unitTerms, fun t ht => unitTerms_signed ht, ?_, fun t ht => ?_⟩
  · rw [length_unitTerms]
    exact hν Int.natAbs
  · obtain ⟨t', ht', hD, -, -⟩ := mem_unitTerms ht
    rw [← hD]
    exact hw0 t' ht'

/-- **Theorem 3.3** of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from positive unary
Nullstellensatz refutations to hitting refutations: a Nullstellensatz refutation over twin
variables over `ℤ` whose multipliers of the clause polynomials have nonnegative coefficients gives
a hitting refutation with at most as many clauses as the unary size of the multipliers, of width at
most the degree. -/
theorem exists_refutation_of_nsr_unary_nonneg {φ : CNF V}
    {P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ}
    (h : NS.IsProof (φ.toPCRPolys ℤ) P 1)
    (hnn : ∀ i, (∃ K ∈ φ, (φ.toPCRPolys ℤ).get i = K.toPCRPoly ℤ) → ∀ m, 0 ≤ (P i).coeff m) :
    ∃ Ds : List (Clause V), IsRefutation φ Ds ∧ Ds.length ≤ coeffCost Int.natAbs P ∧
      ∀ D ∈ Ds, D.width ≤ NS.degree (φ.toPCRPolys ℤ) P := by
  obtain ⟨L0, hL0, -, -, hw0, hA0, hν⟩ := exists_isWeightedRefutation_of_nsr h
    (Subsemiring.nonneg ℤ) fun i hi m => Subsemiring.mem_nonneg.2 (hnn i hi m)
  have h1 : ∀ t ∈ unitTerms L0, t.weight = 1 := fun t ht =>
    unitTerms_eq_one (fun t' ht' => Subsemiring.mem_nonneg.1 (hA0 t' ht')) ht
  refine ⟨(unitTerms L0).map WeightedClause.clause,
    hL0.unitTerms.isRefutation_of_forall_eq_one h1, ?_, fun D hD => ?_⟩
  · rw [List.length_map, length_unitTerms]
    exact hν Int.natAbs
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hD
    obtain ⟨t', ht', hD', -, -⟩ := mem_unitTerms ht
    rw [← hD']
    exact hw0 t' ht'

/-- **Theorem 3.4**, item 3, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from weighted
hitting refutations to Nullstellensatz refutations with binary coefficients: a weighted hitting
refutation of `φ` over `ℤ` with `s` terms of width at most `W` and binary weight size `B` gives a
Nullstellensatz refutation over twin variables of degree at most `(3 * W + 2) / 2` and binary size
at most `B + (B + 2) * (s + 1) ^ 2`. -/
theorem exists_nsr_binary_of_isWeightedRefutation {φ : CNF V} {L : List (WeightedClause ℤ V)}
    (hL : IsWeightedRefutation φ L) {W : ℕ} (hW : ∀ t ∈ L, t.clause.width ≤ W) :
    ∃ P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ,
      NS.IsProof (φ.toPCRPolys ℤ) P 1 ∧ 2 * NS.degree (φ.toPCRPolys ℤ) P ≤ 3 * W + 2 ∧
      coeffCost bitCost P ≤ binarySize L + (binarySize L + 2) * (L.length + 1) ^ 2 := by
  have hM : ∀ x : ℤ, normAddGroupSeminorm ℤ x ≤ normAddGroupSeminorm ℤ 1 +
      (L.map fun t => normAddGroupSeminorm ℤ t.weight).sum → bitCost x ≤ binarySize L + 2 := by
    intro x hx
    rw [sum_normAddGroupSeminorm_eq_unarySize] at hx
    have h1 : x.natAbs ≤ 1 + unarySize L := by
      have := natAbs_le_of_norm_le hx
      omega
    have h2 := bitCost_le_of_natAbs_le h1
    have h3 := size_one_add_sum_le L fun t => t.weight.natAbs
    have h4 : (L.map fun t => Nat.size t.weight.natAbs).sum ≤ binarySize L :=
      List.sum_le_sum fun t _ => size_le_bitCost t.weight
    have h5 : Nat.size (1 + unarySize L) ≤ binarySize L + 1 := by
      unfold unarySize
      omega
    omega
  obtain ⟨P, h1, -, h3, -, -, h6⟩ := exists_nsr_cost_of_isWeightedRefutation hL hW ⊤
    (fun _ _ => Subsemiring.mem_top _) (normAddGroupSeminorm ℤ) bitCost bitCost_zero
    bitCost_add_le (M := binarySize L + 2) hM
  exact ⟨P, h1, h3, h6⟩

/-- **Theorem 3.4**, item 3, of [Braulov, Filmus, Smal][BraulovFilmusSmal2026], from Nullstellensatz
refutations with binary coefficients to weighted hitting refutations: a Nullstellensatz refutation
over twin variables over `ℤ` gives a weighted hitting refutation of width at most the degree whose
binary weight size is at most the binary size of the multipliers. -/
theorem exists_isWeightedRefutation_of_nsr_binary {φ : CNF V}
    {P : Fin (φ.toPCRPolys ℤ).length → MvPolynomial (Literal V) ℤ}
    (h : NS.IsProof (φ.toPCRPolys ℤ) P 1) :
    ∃ L : List (WeightedClause ℤ V), IsWeightedRefutation φ L ∧
      binarySize L ≤ coeffCost bitCost P ∧
      ∀ t ∈ L, t.clause.width ≤ NS.degree (φ.toPCRPolys ℤ) P := by
  obtain ⟨L, hL, -, -, hw, -, hν⟩ := exists_isWeightedRefutation_of_nsr h ⊤
    (fun _ _ _ => Subsemiring.mem_top _)
  exact ⟨L, hL, hν bitCost, hw⟩

end Integers

end Cslib.Logic.PL.Hitting
