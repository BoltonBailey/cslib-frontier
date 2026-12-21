/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.Prufer
public import Mathlib.Data.Nat.Choose.Multinomial

import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd

/-!
# Cayley's Multinomial Degree-Sequence Formula and Vertex-Weight Generating Polynomial

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
consequences of Prüfer's bijection (`pruferEquiv`) and degree-frequency law
(`degree_eq_count_pruferEquiv_add_one`):

* `cayley_card_trees_with_degreeSeq`: Cayley's (1889) multinomial count of labelled trees on
  `Fin (n + 2)` with a prescribed degree sequence `d`.
* `exists_tree_with_degreeSeq_iff`: exact realizability characterization for tree degree sequences
  on `Fin (n + 2)`.
* `cayley_sum_prod_vertexWeight_trees`: all-`CommRing` multivariate vertex-weight generating
  polynomial `∑ c, ∏ v, x v ^ ((pruferDecode n c).degree v - 1) = (∑ v, x v) ^ n`.

## Main results

* `cayley_card_trees_with_degreeSeq`: `Nat.card` of trees on `Fin (n + 2)` with degree sequence `d`
  equals `Nat.multinomial Finset.univ (fun v => d v - 1)`.
* `exists_tree_with_degreeSeq_iff`: `d : Fin (n + 2) → ℕ` is a tree degree sequence iff
  `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`.
* `cayley_sum_prod_vertexWeight_trees`: multivariate Cayley generating identity over every
  `CommRing R`.

## Implementation notes

Extracting the coefficient of `∏ v, X v ^ (d v - 1)` from the two expansions of `(∑ v, X v) ^ n`
in `MvPolynomial (Fin (n + 2)) ℕ` (`Fintype.prod_sum` vs. `Finset.sum_pow_eq_sum_piAntidiag`)
counts words `c : Fin n → Fin (n + 2)` with prescribed letter frequencies by
`Nat.multinomial Finset.univ (fun v => d v - 1)`. Combining this with `pruferEquiv` and
`degree_eq_count_pruferEquiv_add_one` yields both Cayley's multinomial formula and exact
realizability via `Nat.multinomial_pos`.

## References

* [A. Cayley, *A theorem on trees*][Cayley1889].
* H. Prüfer, *Neuer Beweis eines Satzes über Permutationen*, Arch. Math. Phys. (3) 27 (1918).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

universe u

private theorem sum_pow_eq_sum_prod {R : Type*} [CommSemiring R] (N k : ℕ) (x : Fin N → R) :
    (∑ a : Fin N, x a) ^ k = ∑ c : Fin k → Fin N, ∏ j : Fin k, x (c j) := by
  rw [← Fintype.prod_sum (fun (_ : Fin k) a => x a), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **Cayley's Multinomial Degree-Sequence Theorem (1889)** [Cayley1889]: for any
`d : Fin (n + 2) → ℕ` with `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`, the number of labelled
trees on `Fin (n + 2)` with degree sequence `d` equals
`Nat.multinomial Finset.univ (fun v => d v - 1)` (satisfying
`(∏ v, (d v - 1)!) * cnt = n!` by `Nat.multinomial_spec`). -/
theorem cayley_card_trees_with_degreeSeq {n : ℕ} (d : Fin (n + 2) → ℕ)
    (hd : ∀ v : Fin (n + 2), 1 ≤ d v) (hsum : ∑ v : Fin (n + 2), d v = 2 * n + 2) :
    Nat.card {T : SimpleGraph (Fin (n + 2)) //
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v} =
      Nat.multinomial Finset.univ (fun v => d v - 1) := by
  set m : Fin (n + 2) → ℕ := fun v => d v - 1
  have hsum_sub : ∑ v : Fin (n + 2), m v = n := by
    have hadd : ∑ v : Fin (n + 2), (m v + 1) = 2 * n + 2 :=
      (Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hd v)).trans hsum
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hadd
    omega
  set S := Finset.univ.filter fun c : Fin n → Fin (n + 2) =>
    m = fun v => (Finset.univ.filter fun j : Fin n => c j = v).card
  trans S.card
  · rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun T => ⟨pruferEquiv n ⟨T.val, T.property.1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun v => by
            classical
            have hdeg := degree_eq_count_pruferEquiv_add_one ⟨T.val, T.property.1⟩ v
            rw [← T.val.ncard_neighborSet, T.property.2 v] at hdeg
            dsimp only [m]
            omega⟩⟩
        invFun := fun c => ⟨((pruferEquiv n).symm c.val).val,
          ((pruferEquiv n).symm c.val).property, fun v => by
            rw [pruferEquiv_symm_apply, SimpleGraph.ncard_neighborSet, degree_pruferDecode,
              ← congrFun (Finset.mem_filter.mp c.property).2 v]
            exact Nat.sub_add_cancel (hd v)⟩
        left_inv := fun T => Subtype.ext <| congrArg (Subtype.val (p := SimpleGraph.IsTree))
          ((pruferEquiv n).symm_apply_apply ⟨T.val, T.property.1⟩)
        right_inv := fun c => Subtype.ext ((pruferEquiv n).apply_symm_apply c.val) }
  · let μ : Fin (n + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm m
    have hEq := congrArg (fun p : MvPolynomial (Fin (n + 2)) ℕ => p.coeff μ)
      ((sum_pow_eq_sum_prod (n + 2) n (MvPolynomial.X (R := ℕ))).symm.trans
        (Finset.sum_pow_eq_sum_piAntidiag Finset.univ (MvPolynomial.X (R := ℕ)) n))
    simpa only [MvPolynomial.coeff_sum, MvPolynomial.prod_X_eq_monomial_count,
      ← MvPolynomial.monomial_equivFunOnFinite_eq_prod, ← MvPolynomial.C_eq_natCast,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero,
      μ, Equiv.apply_eq_iff_eq, Finset.sum_boole, Nat.cast_id,
      Finset.sum_ite_eq, Finset.mem_piAntidiag, Finset.mem_univ, imp_false,
      not_true_eq_false, implies_true, and_true, hsum_sub, ↓reduceIte] using hEq

/-- **Exact tree degree-sequence realizability `iff`:** `d : Fin (n + 2) → ℕ` is the degree
sequence of a tree on `Fin (n + 2)` if and only if `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`. -/
theorem exists_tree_with_degreeSeq_iff {n : ℕ} (d : Fin (n + 2) → ℕ) :
    (∃ T : SimpleGraph (Fin (n + 2)),
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v) ↔
      (∀ v : Fin (n + 2), 1 ≤ d v) ∧ ∑ v : Fin (n + 2), d v = 2 * n + 2 := by
  refine ⟨fun ⟨T, hT, hd_eq⟩ => ?_, fun ⟨hd, hsum⟩ => ?_⟩
  · classical
    have hdeg (v : Fin (n + 2)) : T.degree v = d v :=
      (T.ncard_neighborSet (v := v)).symm.trans (hd_eq v)
    refine ⟨fun v =>
      (hdeg v ▸ degree_eq_count_pruferEquiv_add_one ⟨T, hT⟩ v) ▸ Nat.le_add_left 1 _, ?_⟩
    have h1 := T.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    simp only [hdeg, Fintype.card_fin] at h1 h2
    omega
  · obtain ⟨⟨T, hT⟩⟩ := Nat.card_pos_iff.mp <|
      (cayley_card_trees_with_degreeSeq d hd hsum).symm ▸ Nat.multinomial_pos _ _
    exact ⟨T, hT⟩

/-- **Cayley's multivariate vertex-weight generating polynomial** over *every* `[CommRing R]`:
summing over Prüfer codes `c : Fin n → Fin (n + 2)` (which biject with labelled trees on
`Fin (n + 2)` via `pruferEquiv n`),
`∑ c, ∏ v, x v ^ ((pruferDecode n c).degree v - 1) = (∑ v, x v) ^ n`. -/
theorem cayley_sum_prod_vertexWeight_trees {R : Type u} [CommRing R] (n : ℕ)
    (x : Fin (n + 2) → R) :
    (∑ c : Fin n → Fin (n + 2),
      ∏ v : Fin (n + 2), x v ^ ((pruferDecode n c).degree v - 1)) =
      (∑ v : Fin (n + 2), x v) ^ n := by
  rw [sum_pow_eq_sum_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.prod_congr rfl fun v _ => by
    rw [degree_pruferDecode, Nat.add_sub_cancel, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

end Cslib.Combinatorics.ChaikenAndPrufer
