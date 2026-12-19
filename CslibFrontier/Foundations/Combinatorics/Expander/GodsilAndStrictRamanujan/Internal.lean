/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Init

import CslibFrontier.Tactic.NatDegree

/-!
# Shared Matching-Polynomial Helpers for Godsil Path Trees and Heilmann–Lieb

Internal matching-polynomial lemmas shared privately across `ForestMatchingPoly`, `PathTree`, and
`HeilmannLieb`.
-/

public section

namespace Cslib.InterlacingFamilies.Internal

open Finset Polynomial
open scoped BigOperators

/-- `matchingPoly G` is monic of degree `Fintype.card V`. -/
theorem matchingPoly_monic_and_natDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Cslib.Ramanujan.matchingPoly G).Monic ∧
    (Cslib.Ramanujan.matchingPoly G).natDegree = Fintype.card V := by
  have hdef : Cslib.Ramanujan.matchingPoly G =
      ∑ M ∈ Cslib.Ramanujan.matchingsFinset G,
        (-1 : ℝ) ^ M.card • Polynomial.X ^ (Fintype.card V - 2 * M.card) := rfl
  rw [hdef]
  have hemp : (∅ : Finset (Sym2 V)) ∈ Cslib.Ramanujan.matchingsFinset G :=
    (Cslib.Ramanujan.mem_matchingsFinset G).mpr
      ⟨Finset.empty_subset _, fun _ h => absurd h (notMem_empty _)⟩
  rw [← Finset.add_sum_erase _ _ hemp]
  simp only [card_empty, pow_zero, Nat.mul_zero, Nat.sub_zero, one_smul]
  set rest : Polynomial ℝ := ∑ M ∈ (Cslib.Ramanujan.matchingsFinset G).erase ∅,
    (-1 : ℝ) ^ M.card • Polynomial.X ^ (Fintype.card V - 2 * M.card)
  by_cases hV0 : Fintype.card V = 0
  · have her : (Cslib.Ramanujan.matchingsFinset G).erase ∅ = ∅ := by
      ext M
      simp only [mem_erase, notMem_empty, iff_false, not_and]
      intro hne hM
      have := Cslib.Ramanujan.two_mul_card_le_of_mem_matchingsFinset hM
      have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
      omega
    have hrest0 : rest = 0 := by simp [rest, her]
    simp [hrest0, hV0]
  · have hrest_lt : rest.natDegree < Fintype.card V := by
      have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV0
      have hM_pos : ∀ M ∈ (Cslib.Ramanujan.matchingsFinset G).erase ∅, 1 ≤ M.card := fun M hM =>
        Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (mem_erase.mp hM).1)
      nat_degree [rest]
      have := hM_pos _ ‹_›
      omega
    have hdeg : (Polynomial.X ^ Fintype.card V + rest).natDegree = Fintype.card V := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rwa [Polynomial.natDegree_X_pow]
    refine ⟨?_, hdeg⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, ite_eq_left rfl,
      Polynomial.coeff_eq_zero_of_natDegree_lt hrest_lt, add_zero]

/-- On an empty vertex type, `matchingPoly G = 1`. -/
theorem matchingPoly_eq_one_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Cslib.Ramanujan.matchingPoly G = 1 := by
  obtain ⟨hm, hd0⟩ := matchingPoly_monic_and_natDegree G
  exact Polynomial.eq_one_of_monic_natDegree_zero hm (hd0.trans Fintype.card_eq_zero)

/-- Iterated single-vertex deletion equals simultaneous two-vertex deletion on `matchingPoly`. -/
theorem matchingPoly_induce_del_del {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (v' : {w : V | w ≠ u}) :
    Cslib.Ramanujan.matchingPoly ((G.induce {w : V | w ≠ u}).induce {z | z ≠ v'}) =
      Cslib.Ramanujan.matchingPoly (G.induce {w : V | w ≠ u ∧ w ≠ v'.val}) :=
  Cslib.Ramanujan.matchingPoly_congr_iso
    { toFun := fun z => ⟨z.val.val, z.val.property, fun h => z.property (Subtype.ext h)⟩
      invFun := fun w => ⟨⟨w.val, w.property.left⟩,
        fun h => w.property.right (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

end Cslib.InterlacingFamilies.Internal
