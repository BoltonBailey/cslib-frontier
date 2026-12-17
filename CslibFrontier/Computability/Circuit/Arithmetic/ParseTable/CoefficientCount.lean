/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable
public import Mathlib.Data.Finsupp.Multiset

/-!
# Counting the parse choices in a coefficient

Each ordered derivation in the parse table chooses an input variable at a leaf, or a
degree split and two ordered child slots at an internal node. It contributes a single
input monomial and a single parameter monomial. Distinct derivations with the same
exponents contribute separately to the integer coefficient.

## Main definitions

* `Derivations`, `Derivations.leaves`, `Derivations.branches`, `derivations`: the types of ordered
  parse choices for the table recursion and their preorder records.
* `Derivations.inputs`, `Derivations.params`: the input and parameter exponents of a choice.
* `Derivations.expansion`: the sum of the resulting monomials over the choices.

## Main results

* `expansion_derivations`: the sum over ordered choices equals the parse table.
* `coeff_coeff_table_eq_card`: a pair of coefficients counts choices with the given exponents.
* `coeff_contraction_eq_card`: a coefficient of a sum of products of coordinates counts linked
  assignments and compatible processor parses.

## References

`coeff_contraction_eq_card` formalizes the coefficient identity used in the proof of
[OpenAI2026HamiltonianPermanent, Lemma 16.2]. The index `A` ranges over assignments of linked bits,
`P` indexes the `R` processors, and `query a p` gives the exponent of the input monomial
`∏ i, Z_{i,x_i}` at processor `p`. The sum of products of coordinates is `A_D = F_D(Y(X))`,
and `ν` is the source's parameter exponent `μ`. The identity allows an arbitrary number `m` of
input variables and arbitrary requested monomials. The binary-guess program without private jobs,
its preorder record checks and its encoding-length and time-cap bounds remain open in #8623.
-/

public section

open Finset MvPolynomial
namespace Cslib.Circuits.Arithmetic.ParseTable

/-- A finite family of parse choices with the input and parameter exponents of each choice. -/
structure Derivations (m s n : ℕ) where
  /-- An ordered derivation. -/
  Choice : Type
  [fintype : Fintype Choice]
  /-- Node records in preorder, including their gate slots and degree splits. -/
  preorder : Choice → List (Param m s n)

attribute [instance] Derivations.fintype

open Derivations

variable {m s n : ℕ}

/-- The leaf count used by the parse-table certificate, ignoring split records. -/
noncomputable abbrev inputHistogram (xs : List (Param m s n)) : Fin m →₀ ℕ :=
  Multiset.toFinsupp (xs.filterMap (Sum.elim (fun a => some a.2) (fun _ => none)) :
    Multiset (Fin m))

/-- Input exponents contributed by the leaf records of an ordered derivation. -/
noncomputable abbrev Derivations.inputs (D : Derivations m s n) (t : D.Choice) : Fin m →₀ ℕ :=
  inputHistogram (D.preorder t)

/-- Parameter exponents contributed by an ordered derivation. -/
abbrev Derivations.params (D : Derivations m s n) (t : D.Choice) : Param m s n →₀ ℕ :=
  Multiset.toFinsupp (D.preorder t : Multiset (Param m s n))

/-- At degree one a derivation chooses a single input variable. -/
@[expose] def Derivations.leaves (g : Fin (s + 1)) : Derivations m s n where
  Choice := Fin m
  preorder i := [.inl (g, i)]

/-- Combine two ordered choices and record the split and its two child slots.
The internal record stores the total degree `d + 2` and the left degree `e + 1` capped at `n`,
as in the parse table. The child choices still use the selected split `e`. -/
@[expose] def Derivations.branches (d : ℕ) (g : Fin (s + 1))
    (L R : Fin (d + 1) → Fin (s + 1) → Derivations m s n) : Derivations m s n where
  Choice := (e : Fin (d + 1)) × (a : Fin (s + 1)) × (b : Fin (s + 1)) ×
    ((L e a).Choice × (R e b).Choice)
  preorder := fun ⟨e, a, b, l, r⟩ =>
    .inr (g, deg n (d + 2), deg n (e + 1), a, b) :: (L e a).preorder l ++ (R e b).preorder r

/-- The actual ordered choices for the recursion at degree `d` and gate slot `g`.
At degree zero there are no choices. Internal records cap their total and left degrees at `n`
to match the table indices. Both degrees are stored literally when `d ≤ n`. -/
@[expose] def derivations (m s n : ℕ) : ℕ → Fin (s + 1) → Derivations m s n
  | 0, _ => { Choice := Empty, preorder := Empty.elim }
  | 1, g => leaves g
  | d + 2, g => branches d g (fun e => derivations m s n (e + 1))
      (fun e => derivations m s n (d + 1 - e))
  decreasing_by all_goals have := e.isLt; omega

/-- Sum of the bivariate monomials contributed by the parse choices. -/
noncomputable def Derivations.expansion (D : Derivations m s n) :
    MvPolynomial (Fin m) (MvPolynomial (Param m s n) ℤ) :=
  ∑ t : D.Choice, monomial (D.inputs t) (monomial (D.params t) 1)

private theorem expansion_leaves (g : Fin (s + 1)) : (leaves (m := m) (n := n) g).expansion =
    ∑ i, C (X (.inl (g, i))) * X i := by
  unfold Derivations.expansion
  apply sum_congr rfl
  intro i _
  change Fin m at i
  simp only [leaves, Derivations.inputs, inputHistogram, Derivations.params,
    List.filterMap, Sum.elim_inl,
    Multiset.coe_singleton, Multiset.toFinsupp_singleton, X, C_mul_monomial, mul_one]

private theorem expansion_branches (d : ℕ) (g : Fin (s + 1))
    (L R : Fin (d + 1) → Fin (s + 1) → Derivations m s n) :
    (branches d g L R).expansion = ∑ e : Fin (d + 1), ∑ a, ∑ b,
      C (X (.inr (g, deg n (d + 2), deg n (e + 1), a, b))) *
        (L e a).expansion * (R e b).expansion := by
  unfold Derivations.expansion branches
  dsimp only
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [Derivations.inputs, inputHistogram, Derivations.params,
    List.filterMap_cons, Sum.elim_inr,
    List.filterMap_append, ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add,
    Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, C_mul_monomial, monomial_mul_monomial,
    mul_one, add_assoc]

/-- The parse choices with their multiplicities expand the full table at a gate. -/
theorem expansion_derivations (d : ℕ) (g : Fin (s + 1)) :
    (derivations m s n d g).expansion = table m s n d g := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [derivations, table]; simp [Derivations.expansion]
    | 1 => rw [derivations, table_one, expansion_leaves]
    | d + 2 =>
      rw [derivations, expansion_branches, table_add_two]
      apply sum_congr rfl
      intro e _
      have he := e.isLt
      simp only [ih (e + 1) (by omega), ih (d + 1 - e) (by omega)]

open Classical in
/-- A double coefficient counts exactly the derivations with the two requested exponents. -/
theorem coeff_coeff_table_eq_card (d : ℕ) (g : Fin (s + 1))
    (μ : Fin m →₀ ℕ) (ν : Param m s n →₀ ℕ) :
    (((table m s n d g).coeff μ).coeff ν) =
      (univ.filter fun t : (derivations m s n d g).Choice =>
        (derivations m s n d g).inputs t = μ ∧ (derivations m s n d g).params t = ν).card := by
  rw [← expansion_derivations, Derivations.expansion, coeff_sum, coeff_sum]
  rw [Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  by_cases h : (derivations m s n d g).inputs t = μ
  · simp [coeff_monomial, h, eq_comm]
  · simp [coeff_monomial, h, Ne.symm h]

open Classical in
/-- The coefficient identity used in the proof of [OpenAI2026HamiltonianPermanent, Lemma 16.2].
The source's linked-bit assignments form `A`, `P` indexes its `R` processors, and `query a p` is
the exponent of the input monomial `∏ i, Z_{i,x_i}` at processor `p`. The sum of products of
coordinates is `A_D = F_D(Y(X))`, and `ν` is the source's parameter exponent `μ`. Its coefficient
counts compatible assignments and ordered parses with total parameter exponent `ν`.

This identity allows arbitrary `m` and arbitrary requested monomials. The binary-guess program
without private jobs, its record checks and its encoding-length and time-cap bounds remain open. -/
theorem coeff_contraction_eq_card {A P : Type*} [Fintype A] [Fintype P]
    (query : A → P → Fin m →₀ ℕ) (ν : Param m s n →₀ ℕ) :
    (∑ a, ∏ p, coord m s n (query a p)).coeff ν =
      (univ.filter fun w : A × (P → (derivations m s n n (Fin.last s)).Choice) =>
        (∀ p, (derivations m s n n (Fin.last s)).inputs (w.2 p) = query w.1 p) ∧
          ∑ p, (derivations m s n n (Fin.last s)).params (w.2 p) = ν).card := by
  let D := derivations m s n n (Fin.last s)
  have hcoord (μ : Fin m →₀ ℕ) : coord m s n μ =
      ∑ t : D.Choice, if D.inputs t = μ then monomial (D.params t) 1 else 0 := by
    rw [coord, ← expansion_derivations, Derivations.expansion, coeff_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [coeff_monomial]
    exact if_congr eq_comm rfl rfl
  change _ = ((univ.filter (fun w : A × (P → D.Choice) =>
    (∀ p, D.inputs (w.2 p) = query w.1 p) ∧ ∑ p, D.params (w.2 p) = ν)).card : ℤ)
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [hcoord, Fintype.prod_sum, coeff_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_ite_zero, ← monomial_sum_one]
  by_cases h : ∀ p, D.inputs (w p) = query a p
  · simp [h, coeff_monomial, eq_comm]
  · simp [h]

end Cslib.Circuits.Arithmetic.ParseTable
