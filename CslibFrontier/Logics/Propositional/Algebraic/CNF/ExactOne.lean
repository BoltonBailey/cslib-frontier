/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.SumEqOne
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import CslibFrontier.Tactic.CircuitBound

/-!
# Product and linear encodings of an exact-one constraint in PCR

Write `xⱼ` and `yⱼ` for the positive and negative coordinates of a row. Given complementarity
and the pairwise collision equations, PCR interderives `∏ yⱼ` and `1 - ∑ xⱼ` in degree at most
the row length `n`, with at most `10 * (n + 1) ^ 2` monomial occurrences in either proof.

[Mikša and Nordström, §6, p. 37:41][MiksaNordstrom2024] observe that the pigeon and
functionality axioms imply the linear row equation. [Hakoniemi, Limaye and Tzameret, §5.2,
proof of Proposition 21][HakoniemiLimayeTzameret2026] express the difference between the
product of `1 - xⱼ` and the linear polynomial as a sum of multiples of the collision axioms.

To obtain the stated PCR bounds with separate negative coordinates, fix a pivot `k` and a
product `P` of earlier negative coordinates and derive `yₖ P - P + xₖ`. Extending `P` by
`yⱼ` takes a variable multiplication and a correction `xₖ - yⱼ xₖ` from the collision and
complementarity inputs. Each pivot line has at most three monomials. Their sum telescopes
to the difference of the two row equations.

## Main results

* `exists_isProof_prod_neg_of_one_sub_sum_pos` derives the product from the linear equation.
* `exists_isProof_one_sub_sum_pos_of_prod_neg` derives the linear equation from the product.
-/

public section

namespace Cslib.Logic.PL.PCR

open Algebraic MvPolynomial

attribute [local circuit_bound] card_support_add_le card_support_mul_le card_support_X_le_one
  totalDegree_add totalDegree_mul totalDegree_X_le totalDegree_finsetProd

variable {ι V R : Type*} [CommRing R]

/-- Local bookkeeping for the two simultaneous bounds on one PC derivation. -/
private abbrev Bounded (F : List (MvPolynomial V R)) (p : MvPolynomial V R) (S d : ℕ) : Prop :=
  ∃ ls, PC.IsProof F ls ∧ p ∈ ls ∧ PC.size ls ≤ S ∧ PC.degree ls ≤ d

section

variable {F : List (MvPolynomial V R)} {p q r : MvPolynomial V R} {S T d e w : ℕ}

private theorem Bounded.input (hp : p ∈ F) (hs : p.support.card ≤ S) (hd : p.totalDegree ≤ d) :
    Bounded F p S d :=
  ⟨[p], PC.IsProof.nil.mem hp, List.mem_cons_self, by simpa using hs, by simpa using hd⟩

private theorem Bounded.mulVar (h : Bounded F p S d) (u : V) (hw : p.support.card ≤ w) :
    Bounded F (X u * p) (S + w) (d + 1) :=
  let ⟨ls, hls, hp, hs, hd⟩ := h
  have := PC.degree_le_iff.mp hd p hp
  ⟨X u * p :: ls, hls.mulVar u hp, List.mem_cons_self,
    by circuit_bound [PC.size_cons], by circuit_bound [PC.degree_cons]⟩

private theorem Bounded.linear (h : Bounded F p S d) (h' : Bounded F q T e)
    (a b : R) (eq : C a * p + C b * q = r) {S' d' : ℕ}
    (hS : S + T + r.support.card ≤ S') (hd' : max d e ≤ d') :
    Bounded F r S' d' :=
  let ⟨ls, hls, hp, hs, hd⟩ := h
  let ⟨ms, hms, hq, ht, he⟩ := h'
  have := PC.degree_le_iff.mp hd _ hp
  have := PC.degree_le_iff.mp he _ hq
  ⟨r :: (ls ++ ms), eq ▸ (hls.append hms).linear a b
    (List.mem_append_left _ hp) (List.mem_append_right _ hq), List.mem_cons_self,
    by circuit_bound [PC.size_cons, PC.size_append],
    by circuit_bound [PC.degree_cons, ← eq, PC.degree_append, totalDegree_C]⟩

end

@[circuit_bound] private theorem card_sub (p q : MvPolynomial V R) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  simpa only [sub_eq_add_neg, support_neg] using card_support_add_le p (-q)

private noncomputable abbrev negProd (s : Finset ι) (v : ι → V) : MvPolynomial (Literal V) R :=
  ∏ j ∈ s, X (v j, false)

private noncomputable abbrev linearRow (s : Finset ι) (v : ι → V) : MvPolynomial (Literal V) R :=
  sumEqOnePoly s (fun j => (v j, true))

@[circuit_bound] private theorem card_negProd (s : Finset ι) (v : ι → V) :
    (negProd (R := R) s v).support.card ≤ 1 := by
  classical
  simpa only [negProd, X, ← monomial_sum_one] using card_support_monomial_le_one _ _

@[circuit_bound] private theorem card_linearRow (s : Finset ι) (v : ι → V) :
    (linearRow (R := R) s v).support.card ≤ s.card + 1 := by
  classical
  exact (card_sub _ _).trans <| Nat.add_comm 1 s.card ▸ Nat.add_le_add
    (card_support_monomial_le_one 0 1) (((Finset.card_le_card support_sum).trans
      Finset.card_biUnion_le).trans (by circuit_bound [Finset.sum_const, smul_eq_mul]))

private noncomputable def pivot (P : MvPolynomial (Literal V) R) (u : V) :=
  X (u, false) * P - P + X (u, true)

@[circuit_bound] private theorem card_pivot (s : Finset ι) (v : ι → V) (u : V) :
    (pivot (negProd (R := R) s v) u).support.card ≤ 3 := by
  circuit_bound [pivot]

variable {F : List (MvPolynomial (Literal V) R)}

private theorem bounded_complement (u : V) (hu : complementAxiom u ∈ F) {S : ℕ} (hS : 3 ≤ S) :
    Bounded F (complementAxiom u) S 1 :=
  Bounded.input hu ((card_support_complementAxiom_le u).trans hS) (totalDegree_complementAxiom_le u)

private theorem derives_correction (u v : V) (hc : complementAxiom v ∈ F)
    (hp : X (u, true) * X (v, true) ∈ F) :
    Bounded F (X (u, true) - X (v, false) * X (u, true)) 9 2 :=
  (Bounded.input hp (S := 1) (by circuit_bound) (totalDegree_X_mul_X_le _ _)).linear
    ((bounded_complement v hc le_rfl).mulVar (u, true) (card_support_complementAxiom_le v)) 1 (-1)
    (by simp only [map_one, map_neg, one_mul, neg_one_mul, complementAxiom]; ring)
    (by circuit_bound) (by decide)

/-- Construct one pivot, paying at most fifteen monomials per earlier coordinate. -/
private theorem derives_pivot (s : Finset ι) (v : ι → V) (u : V) (hu : complementAxiom u ∈ F)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, X (u, true) * X (v j, true) ∈ F) :
    Bounded F (pivot (negProd s v) u) (15 * s.card + 3) (s.card + 1) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa [pivot, complementAxiom, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      bounded_complement u hu le_rfl
  | insert j s hj ih =>
    have hsub := Finset.subset_insert j s
    exact ((ih (fun k hk => hc k (hsub hk)) (fun k hk => hp k (hsub hk))).mulVar (v j, false)
      (card_pivot s v u)).linear (derives_correction u (v j)
        (hc j (Finset.mem_insert_self ..)) (hp j (Finset.mem_insert_self ..))) 1 1
      (by simp only [map_one, one_mul, pivot, negProd, Finset.prod_insert hj]; ring)
      (by circuit_bound [Finset.card_insert_of_notMem hj])
      (by simp [Finset.card_insert_of_notMem hj])

/-- The successive pivots telescope to the product minus the linear row equation. -/
private theorem derives_rowDifference (s : Finset ι) (v : ι → V) (hs : s.Nonempty)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → X (v j, true) * X (v k, true) ∈ F) :
    Bounded F (negProd s v - linearRow s v) (8 * s.card ^ 2) s.card := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa [sumEqOnePoly, complementAxiom, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      bounded_complement (v j) (hc j (Finset.mem_singleton_self _)) (by decide)
  | cons j s hj _ ih =>
    have hsub := Finset.subset_cons hj
    have hc' k hk := hc k (hsub hk)
    exact (ih hc' fun k hk l hl => hp k (hsub hk) l (hsub hl)).linear
      (derives_pivot s v (v j) (hc j (Finset.mem_cons_self ..)) hc'
        fun k hk => hp j (Finset.mem_cons_self ..) k (hsub hk) fun h => hj (h ▸ hk)) 1 1
      (by simp only [map_one, one_mul, pivot, negProd, linearRow, sumEqOnePoly,
        Finset.prod_cons, Finset.sum_cons]; ring)
      (by circuit_bound [Finset.card_cons, pow_two]) (by simp [Finset.card_insert_of_notMem hj])

private theorem row_interderivation (s : Finset ι) (v : ι → V)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → X (v j, true) * X (v k, true) ∈ F) :
    (linearRow s v ∈ F → Bounded F (negProd s v) (10 * (s.card + 1) ^ 2) s.card) ∧
    (negProd s v ∈ F → Bounded F (linearRow s v) (10 * (s.card + 1) ^ 2) s.card) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [linearRow, negProd] using and_self_iff.2
      fun (h1 : (1 : MvPolynomial (Literal V) R) ∈ F) =>
        Bounded.input h1 ((card_support_monomial_le_one 0 1).trans (by decide)) (by simp)
  have diff := derives_rowDifference s v hs hc hp
  exact ⟨fun h => (Bounded.input h (card_linearRow s v)
      ((totalDegree_sumEqOnePoly_le s _).trans (Finset.card_pos.mpr hs))).linear diff 1 1
      (by simp) (by circuit_bound [pow_two]) (max_self _).le,
    fun h => (Bounded.input h (card_negProd s v)
      (by circuit_bound [negProd, Finset.sum_const, smul_eq_mul])).linear diff 1 (-1)
      (by simp) (by circuit_bound [pow_two]) (max_self _).le⟩

/-- Derive the negative product from the linear row equation, using only the row's complementarity
and pairwise collision inputs. Size counts supported monomials across all proof lines. -/
theorem exists_isProof_prod_neg_of_one_sub_sum_pos (s : Finset ι) (v : ι → V)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → X (v j, true) * X (v k, true) ∈ F)
    (h : sumEqOnePoly s (fun j => (v j, true)) ∈ F) :
    ∃ ls, PC.IsProof F ls ∧ (∏ j ∈ s, X (v j, false)) ∈ ls ∧
      PC.size ls ≤ 10 * (s.card + 1) ^ 2 ∧ PC.degree ls ≤ s.card :=
  (row_interderivation s v hc hp).1 h

/-- Derive the linear row equation from the negative product with the same size and degree bounds.
Repeated coordinates are allowed when the collision input is present for distinct positions. -/
theorem exists_isProof_one_sub_sum_pos_of_prod_neg (s : Finset ι) (v : ι → V)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → X (v j, true) * X (v k, true) ∈ F)
    (h : (∏ j ∈ s, X (v j, false)) ∈ F) :
    ∃ ls, PC.IsProof F ls ∧ sumEqOnePoly s (fun j => (v j, true)) ∈ ls ∧
      PC.size ls ≤ 10 * (s.card + 1) ^ 2 ∧ PC.degree ls ≤ s.card :=
  (row_interderivation s v hc hp).2 h

end Cslib.Logic.PL.PCR
