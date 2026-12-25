/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Support

/-!
# The table of a list of weighted clauses

The terms `(w, D)` of a weighted hitting refutation determine a table of coefficients on partial
assignments (`Cslib.Logic.PL.Hitting.termTable`): the entry of the partial assignment of `D` is the
sum of the weights of the terms with that clause. When no clause is a tautology, the polynomial of
the table is `∑ w ∏_{l ∈ D} X l.negate` (`Cslib.Logic.PL.Hitting.toPoly_termTable`), its value at
the valid assignment of `σ` is the weighted number of terms falsified by `σ`
(`Cslib.Logic.PL.Hitting.val_termTable`), and it has at most as many nonzero entries as there are
terms (`Cslib.Logic.PL.Hitting.sparsity_termTable_le`).

This file also bounds the number of monomials and the degree of the polynomial of a table by the
number of nonzero entries and by the largest support of a partial assignment with a nonzero entry
(`Cslib.Logic.PL.Hitting.card_support_toPoly_le`,
`Cslib.Logic.PL.Hitting.totalDegree_toPoly_le`).

## Main definitions

* `Cslib.Logic.PL.Hitting.termTable`: the table of a list of weighted clauses.

## Main results

* `Cslib.Logic.PL.Hitting.toPoly_termTable`, `Cslib.Logic.PL.Hitting.val_termTable`,
  `Cslib.Logic.PL.Hitting.sparsity_termTable_le`: the polynomial, value and sparsity of the table.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Cslib.BitString CNF.Sparsification

section Tables

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- The polynomial of the table with the single entry `w` at `c` is `w` times the monomial of
`c`. -/
theorem toPoly_single (c : PartialAssignment V) (w : R) :
    toPoly (Pi.single c w) = C w * cubePoly R c := by
  unfold toPoly
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem val_single (c : PartialAssignment V) (w : R) (σ : V → Bool) :
    val (Pi.single c w) σ = if c.Agrees σ then w else 0 := by
  unfold val
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ c) h

theorem sparsity_single_le (c : PartialAssignment V) (w : R) :
    sparsity (Pi.single c w : PartialAssignment V → R) ≤ 1 := by
  classical
  unfold sparsity
  refine (Finset.card_le_card (t := {c}) fun c' hc' => ?_).trans (by simp)
  rw [Finset.mem_singleton]
  by_contra hne
  simp [hne] at hc'

omit [DecidableEq V] in
/-- The monomial of a partial assignment is a monomial with coefficient `1`. -/
theorem cubePoly_eq_monomial (c : PartialAssignment V) :
    cubePoly R c = monomial (∑ v, (c v).elim 0 fun b => Finsupp.single (v, b) 1) 1 := by
  unfold cubePoly
  rw [monomial_sum_one]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases c v <;> simp [X]

omit [DecidableEq V] in
/-- Distinct partial assignments have distinct monomials. -/
theorem cubePoly_exponent_injective : Function.Injective fun c : PartialAssignment V =>
    ∑ v, (c v).elim 0 fun b => Finsupp.single ((v, b) : Literal V) 1 := by
  classical
  intro c c' h
  dsimp only at h
  have key : ∀ (d : PartialAssignment V) (v : V) (b : Bool),
      (∑ u, (d u).elim 0 fun b' => Finsupp.single ((u, b') : Literal V) 1) (v, b) =
        if d v = some b then 1 else 0 := by
    intro d v b
    rw [_root_.sum_apply, Finset.sum_eq_single v]
    · cases d v with
      | none => simp
      | some b' =>
        rw [Option.elim, Finsupp.single_apply]
        simp [eq_comm]
    · intro u _ hu
      cases d u <;> simp [hu]
    · simp
  funext v
  refine Option.ext fun b => ?_
  have hb := key c v b
  rw [h, key c' v b] at hb
  by_cases h1 : c v = some b <;> by_cases h2 : c' v = some b <;> simp_all

/-- Every coefficient of the polynomial of a table is an entry of the table or zero, so a bound on
the entries in a seminorm bounds every coefficient. -/
theorem seminorm_coeff_toPoly_le (μ : AddGroupSeminorm R) {Q : PartialAssignment V → R} {B : ℝ}
    (hB : 0 ≤ B) (hQ : ∀ c, μ (Q c) ≤ B) (m : Literal V →₀ ℕ) : μ ((toPoly Q).coeff m) ≤ B := by
  have h : (toPoly Q).coeff m = ∑ c, if m = (∑ v, (c v).elim 0 fun b =>
      Finsupp.single ((v, b) : Literal V) 1) then Q c else 0 := by
    unfold toPoly
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cubePoly_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  rw [h]
  by_cases hm : ∃ c₀ : PartialAssignment V,
      m = ∑ v, (c₀ v).elim 0 fun b => Finsupp.single ((v, b) : Literal V) 1
  · obtain ⟨c₀, rfl⟩ := hm
    rw [Finset.sum_eq_single c₀ (fun c _ hc => ite_eq_right_iff.2 fun h' =>
      absurd (cubePoly_exponent_injective h').symm hc) (by simp)]
    simpa using hQ c₀
  · rw [Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun h' => absurd ⟨c, h'⟩ hm, map_zero]
    exact hB

/-- The polynomial of a table has at most as many monomials as the table has nonzero entries. -/
theorem card_support_toPoly_le (Q : PartialAssignment V → R) :
    (toPoly Q).support.card ≤ sparsity Q := by
  classical
  unfold toPoly sparsity
  have hsub : (∑ c, C (Q c) * cubePoly R c).support ⊆
      (Finset.univ.filter fun c => Q c ≠ 0).biUnion fun c => (C (Q c) * cubePoly R c).support := by
    refine (support_sum).trans ?_
    intro m hm
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hm
    refine Finset.mem_biUnion.2 ⟨c, ?_, hc⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ c, fun h => ?_⟩
    simp [h] at hc
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ c ∈ Finset.univ.filter (fun c => Q c ≠ 0), (C (Q c) * cubePoly R c).support.card
      ≤ ∑ _c ∈ Finset.univ.filter (fun c => Q c ≠ 0), 1 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [cubePoly_eq_monomial, C_mul_monomial, mul_one]
        exact card_support_monomial_le_one _ _
    _ = (Finset.univ.filter fun c => Q c ≠ 0).card := by simp

/-- The polynomial of a table has degree at most `d` when every partial assignment with a nonzero
entry fixes at most `d` variables. -/
theorem totalDegree_toPoly_le {Q : PartialAssignment V → R} {d : ℕ}
    (hd : ∀ c, Q c ≠ 0 → c.support.card ≤ d) : (toPoly Q).totalDegree ≤ d := by
  unfold toPoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
  by_cases hc : Q c = 0
  · simp [hc]
  · refine le_trans ?_ (hd c hc)
    rw [cubePoly_eq_monomial, C_mul_monomial, mul_one]
    refine (totalDegree_monomial_le _ _).trans ?_
    change Finsupp.degree _ ≤ _
    rw [map_sum, PartialAssignment.support, Finset.card_filter]
    refine Finset.sum_le_sum fun v _ => ?_
    cases c v <;> simp [Finsupp.degree_single]

/-- The table of a list of weighted clauses: the sum over the terms `(w, D)` of the table with the
single entry `w` at the partial assignment of `D`. -/
def termTable : List (WeightedClause R V) → PartialAssignment V → R
  | [] => 0
  | t :: L => Pi.single (cubeOf t.clause) t.weight + termTable L

section TermTable

variable {L : List (WeightedClause R V)}

theorem toPoly_termTable (hL : ∀ t ∈ L, Clause.isTautology t.clause = false) :
    toPoly (termTable L) = (L.map fun t => C t.weight * t.clause.toPCRPoly R).sum := by
  induction L with
  | nil => simp [termTable, toPoly]
  | cons t L ih =>
    simp only [termTable, toPoly_add, toPoly_single, List.map_cons, List.sum_cons]
    rw [cubePoly_cubeOf (hL t List.mem_cons_self),
      ih fun t' h => hL t' (List.mem_cons_of_mem _ h)]

theorem val_termTable (hL : ∀ t ∈ L, Clause.isTautology t.clause = false) (σ : V → Bool) :
    val (termTable L) σ = weightSum L σ := by
  induction L with
  | nil => simp [termTable, weightSum, val]
  | cons t L ih =>
    have ih' := ih fun t' h => hL t' (List.mem_cons_of_mem _ h)
    simp only [termTable, val_add, val_single, weightSum, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    have hh := agrees_cubeOf_iff (hL t List.mem_cons_self) σ
    cases hD : t.clause.eval σ
    · simp [hh.2 hD]
    · have : ¬ (cubeOf t.clause).Agrees σ := fun h => by simpa [hD] using hh.1 h
      simp [this]

theorem sparsity_termTable_le : sparsity (termTable L) ≤ L.length := by
  induction L with
  | nil => simp [termTable, sparsity]
  | cons t L ih =>
    simp only [termTable, List.length_cons]
    have := sparsity_single_le (cubeOf t.clause) t.weight
    exact (sparsity_add_le _ _).trans (by omega)

theorem ne_zero_termTable {c : PartialAssignment V} (h : termTable L c ≠ 0) :
    ∃ t ∈ L, c = cubeOf t.clause := by
  induction L with
  | nil => simp [termTable] at h
  | cons t L ih =>
    simp only [termTable, Pi.add_apply] at h
    by_cases hc : c = cubeOf t.clause
    · exact ⟨t, List.mem_cons_self, hc⟩
    · rw [Pi.single_eq_of_ne hc, zero_add] at h
      obtain ⟨t', hmem, rfl⟩ := ih h
      exact ⟨t', List.mem_cons_of_mem _ hmem, rfl⟩

/-- The table of `1 - ∑ w_i χ̂_{D_i}` for a list of terms `(w_i, D_i)`: the entry `1` at the
partial assignment fixing nothing, minus the table of the terms. -/
noncomputable def oneSubTable (L : List (WeightedClause R V)) : PartialAssignment V → R :=
  Pi.single PartialAssignment.empty 1 - termTable L

theorem toPoly_oneSubTable (hL : ∀ t ∈ L, Clause.isTautology t.clause = false) :
    toPoly (oneSubTable L) = 1 - (L.map fun t => C t.weight * t.clause.toPCRPoly R).sum := by
  rw [oneSubTable, toPoly_sub, toPoly_single, toPoly_termTable hL]
  simp [cubePoly]

/-- The table of `1 - ∑ w_i χ̂_{D_i}` vanishes at every valid assignment when the weights of the
falsified terms sum to `1` at every assignment. -/
theorem vanishes_oneSubTable (hL : ∀ t ∈ L, Clause.isTautology t.clause = false)
    (h1 : ∀ σ, weightSum L σ = 1) : Vanishes (oneSubTable L) := fun σ => by
  rw [oneSubTable, val_sub, val_single, val_termTable hL, h1]
  simp

/-- The partial assignments with a nonzero entry in the table of `1 - ∑ w_i χ̂_{D_i}` fix at most
as many variables as the widest clause has distinct literals. -/
theorem card_support_le_of_oneSubTable_ne_zero
    (hL : ∀ t ∈ L, Clause.isTautology t.clause = false) {W : ℕ}
    (hW : ∀ t ∈ L, t.clause.width ≤ W) {c : PartialAssignment V}
    (hc : oneSubTable L c ≠ 0) : c.support.card ≤ W := by
  by_cases hce : c = PartialAssignment.empty
  · simp [hce]
  · rw [oneSubTable, Pi.sub_apply, Pi.single_eq_of_ne hce, zero_sub, neg_ne_zero] at hc
    obtain ⟨t, ht, rfl⟩ := ne_zero_termTable hc
    rw [card_support_cubeOf (hL t ht)]
    exact hW t ht

theorem sparsity_oneSubTable_le : sparsity (oneSubTable L) ≤ L.length + 1 := by
  have h1 := sparsity_sub_le (Pi.single PartialAssignment.empty 1 : PartialAssignment V → R)
    (termTable L)
  have h2 := sparsity_single_le (PartialAssignment.empty : PartialAssignment V) (1 : R)
  have h3 := sparsity_termTable_le (L := L)
  rw [oneSubTable]
  omega

end TermTable

end Tables

end Cslib.Logic.PL.Hitting
