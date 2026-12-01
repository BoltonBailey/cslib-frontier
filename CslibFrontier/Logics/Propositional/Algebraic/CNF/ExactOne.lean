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
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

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

variable {ι V R : Type*} [CommRing R]

/-- Local bookkeeping for the two simultaneous bounds on one PC derivation. -/
private abbrev Bounded (F : List (MvPolynomial V R)) (p : MvPolynomial V R) (S d : ℕ) : Prop :=
  ∃ ls, PC.IsProof F ls ∧ p ∈ ls ∧ PC.size ls ≤ S ∧ PC.degree ls ≤ d

section

variable {F : List (MvPolynomial V R)} {p q r : MvPolynomial V R} {S T d e w : ℕ}

private theorem Bounded.mono (h : Bounded F p S d) {S' d' : ℕ} (hs : S ≤ S') (hd : d ≤ d') :
    Bounded F p S' d' := by
  obtain ⟨ls, hls, hp, hs', hd'⟩ := h
  exact ⟨ls, hls, hp, hs'.trans hs, hd'.trans hd⟩

private theorem Bounded.input (hp : p ∈ F) (hs : p.support.card ≤ S) (hd : p.totalDegree ≤ d) :
    Bounded F p S d :=
  ⟨[p], PC.IsProof.nil.mem hp, List.mem_cons_self, by simpa using hs, by simpa using hd⟩

private theorem Bounded.mulVar (h : Bounded F p S d) (u : V) (hw : p.support.card ≤ w) :
    Bounded F (X u * p) (S + w) (d + 1) := by
  obtain ⟨ls, hls, hp, hs, hd⟩ := h
  refine ⟨X u * p :: ls, hls.mulVar u hp, List.mem_cons_self, ?_, ?_⟩
  · rw [PC.size_cons, support_X_mul, Finset.card_map]
    omega
  · have hpdeg := PC.degree_le_iff.mp hd p hp
    have hm := (totalDegree_mul (X u) p).trans
      (Nat.add_le_add (totalDegree_X_le u) hpdeg)
    rw [PC.degree_cons]
    omega

private theorem Bounded.linear (h : Bounded F p S d) (h' : Bounded F q T e)
    (a b : R) (eq : C a * p + C b * q = r) (hw : r.support.card ≤ w) :
    Bounded F r (S + T + w) (max d e) := by
  obtain ⟨ls, hls, hp, hs, hd⟩ := h
  obtain ⟨ms, hms, hq, ht, he⟩ := h'
  refine ⟨r :: (ls ++ ms), eq ▸ (hls.append hms).linear a b
    (List.mem_append_left _ hp) (List.mem_append_right _ hq), List.mem_cons_self, ?_, ?_⟩
  · rw [PC.size_cons, PC.size_append]
    omega
  · have hscale (c : R) (f : MvPolynomial V R) : (C c * f).totalDegree ≤ f.totalDegree :=
      (totalDegree_mul _ _).trans_eq (by simp)
    rw [PC.degree_cons]
    refine max_le ?_ (by simpa only [PC.degree_append] using max_le_max hd he)
    rw [← eq]
    exact (totalDegree_add _ _).trans (max_le_max
      ((hscale a p).trans (PC.degree_le_iff.mp hd _ hp))
      ((hscale b q).trans (PC.degree_le_iff.mp he _ hq)))

end

private theorem card_sub (p q : MvPolynomial V R) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  simpa only [sub_eq_add_neg, support_neg] using card_support_add_le p (-q)

private theorem card_X (u : V) : (X u : MvPolynomial V R).support.card ≤ 1 :=
  card_support_monomial_le_one (Finsupp.single u 1) 1

private noncomputable abbrev negProd (s : Finset ι) (v : ι → V) : MvPolynomial (Literal V) R :=
  ∏ j ∈ s, X (v j, false)

private noncomputable abbrev linearRow (s : Finset ι) (v : ι → V) : MvPolynomial (Literal V) R :=
  sumEqOnePoly s (fun j => (v j, true))

private theorem card_negProd (s : Finset ι) (v : ι → V) :
    (negProd (R := R) s v).support.card ≤ 1 := by
  classical
  erw [negProd, ← monomial_sum_one]
  exact card_support_monomial_le_one _ _

private theorem card_linearRow (s : Finset ι) (v : ι → V) :
    (linearRow (R := R) s v).support.card ≤ s.card + 1 := by
  classical
  have hsum : (∑ j ∈ s, X (v j, true) : MvPolynomial (Literal V) R).support.card ≤ s.card := calc
    _ ≤ ∑ j ∈ s, (X (v j, true) : MvPolynomial (Literal V) R).support.card :=
      (Finset.card_le_card support_sum).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum fun j _ => card_X (v j, true)
    _ = _ := by simp
  exact (card_sub _ _).trans
    ((Nat.add_le_add (card_support_monomial_le_one 0 1) hsum).trans_eq (Nat.add_comm _ _))

private noncomputable def pivot (P : MvPolynomial (Literal V) R) (u : V) :=
  X (u, false) * P - P + X (u, true)

private theorem card_pivot {P : MvPolynomial (Literal V) R} (hP : P.support.card ≤ 1) (u : V) :
    (pivot P u).support.card ≤ 3 := by
  have hy : (X (u, false) * P).support.card ≤ 1 := by simpa using hP
  exact (card_support_add_le _ _).trans (Nat.add_le_add
    ((card_sub _ _).trans (Nat.add_le_add hy hP)) (card_X (u, true)))

variable {F : List (MvPolynomial (Literal V) R)}

private theorem derives_correction (u v : V) (hc : complementAxiom v ∈ F)
    (hp : X (u, true) * X (v, true) ∈ F) :
    Bounded F (X (u, true) - X (v, false) * X (u, true)) 9 2 := by
  have hcomp := Bounded.input hc (card_support_complementAxiom_le v)
    (totalDegree_complementAxiom_le v)
  have hmul := hcomp.mulVar (u, true) (card_support_complementAxiom_le v)
  have hpair : Bounded F (X (u, true) * X (v, true)) 1 2 := Bounded.input hp
    (by simpa only [support_X_mul, Finset.card_map] using card_X (R := R) (v, true))
    (totalDegree_X_mul_X_le _ _)
  apply hpair.linear hmul (w := 2) 1 (-1)
  · simp only [map_one, map_neg, one_mul, neg_one_mul, complementAxiom]
    ring
  · have hw : (X (v, false) * X (u, true) : MvPolynomial (Literal V) R).support.card ≤ 1 := by
      simpa only [support_X_mul, Finset.card_map] using card_X (R := R) (u, true)
    exact (card_sub _ _).trans (Nat.add_le_add (card_X _) hw)

/-- Construct one pivot, paying at most fifteen monomials per earlier coordinate. -/
private theorem derives_pivot (s : Finset ι) (v : ι → V) (u : V) (hu : complementAxiom u ∈ F)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, X (u, true) * X (v j, true) ∈ F) :
    Bounded F (pivot (negProd s v) u) (15 * s.card + 3) (s.card + 1) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have heq : pivot (negProd (R := R) (∅ : Finset ι) v) u = complementAxiom u := by
      simp only [pivot, negProd, Finset.prod_empty, mul_one, complementAxiom]
      ring
    rw [heq]
    simpa using Bounded.input hu (card_support_complementAxiom_le u)
      (totalDegree_complementAxiom_le u)
  | insert j s hj ih =>
    have old := ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))
      (fun k hk => hp k (Finset.mem_insert_of_mem hk))
    have shift := old.mulVar (v j, false) (card_pivot (card_negProd s v) u)
    have corr := derives_correction u (v j) (hc j (Finset.mem_insert_self ..))
      (hp j (Finset.mem_insert_self ..))
    have step := shift.linear corr 1 1 (r := pivot (negProd (insert j s) v) u) (by
      simp only [map_one, one_mul, pivot, negProd, Finset.prod_insert hj]
      ring) (card_pivot (card_negProd _ _) u)
    apply step.mono <;> rw [Finset.card_insert_of_notMem hj] <;> omega

/-- The successive pivots telescope to the product minus the linear row equation. -/
private theorem derives_rowDifference (s : Finset ι) (v : ι → V) (hs : s.Nonempty)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → X (v j, true) * X (v k, true) ∈ F) :
    Bounded F (negProd s v - linearRow s v) (8 * s.card ^ 2) s.card := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    have heq : negProd (R := R) {j} v - linearRow {j} v = complementAxiom (v j) := by
      simp only [negProd, linearRow, sumEqOnePoly, Finset.prod_singleton, Finset.sum_singleton,
        complementAxiom]
      ring
    rw [heq, Finset.card_singleton]
    exact Bounded.input (hc j (Finset.mem_singleton_self _))
      ((card_support_complementAxiom_le _).trans (by decide)) (totalDegree_complementAxiom_le _)
  | cons j s hj _ ih =>
    simp only [Finset.cons_eq_insert] at hc hp ⊢
    have sub := Finset.subset_insert j s
    have old := ih (fun k hk => hc k (sub hk))
      (fun k hk l hl => hp k (sub hk) l (sub hl))
    have next := derives_pivot s v (v j) (hc j (Finset.mem_insert_self ..))
      (fun k hk => hc k (sub hk))
      (fun k hk => hp j (Finset.mem_insert_self ..) k (sub hk) (by rintro rfl; exact hj hk))
    have step := old.linear next 1 1
      (r := negProd (insert j s) v - linearRow (insert j s) v) (by
        simp only [map_one, one_mul, pivot, negProd, linearRow, sumEqOnePoly, Finset.prod_insert hj,
          Finset.sum_insert hj]
        ring) ((card_sub _ _).trans (Nat.add_le_add (card_negProd _ _) (card_linearRow _ _)))
    apply step.mono
    · rw [Finset.card_insert_of_notMem hj]
      simp only [pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    · rw [Finset.card_insert_of_notMem hj]
      omega

private theorem row_interderivation (s : Finset ι) (v : ι → V)
    (hc : ∀ j ∈ s, complementAxiom (v j) ∈ F)
    (hp : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → X (v j, true) * X (v k, true) ∈ F) :
    (linearRow s v ∈ F → Bounded F (negProd s v) (10 * (s.card + 1) ^ 2) s.card) ∧
    (negProd s v ∈ F → Bounded F (linearRow s v) (10 * (s.card + 1) ^ 2) s.card) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h (h1 : (1 : MvPolynomial (Literal V) R) ∈ F) : Bounded F 1 10 0 :=
      Bounded.input h1 ((card_support_monomial_le_one 0 1).trans (by decide)) (by simp)
    simpa [linearRow, negProd] using And.intro h h
  have hpdeg : (negProd (R := R) s v).totalDegree ≤ s.card :=
    (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j (_ : j ∈ s) => totalDegree_X_le (R := R) (v j, false)).trans_eq
        (by simp))
  have hldeg : (linearRow (R := R) s v).totalDegree ≤ s.card :=
    (totalDegree_sumEqOnePoly_le s (fun j => (v j, true))).trans (Finset.card_pos.mpr hs)
  have diff := derives_rowDifference s v hs hc hp
  have hP := card_negProd (R := R) s v
  have hL := card_linearRow (R := R) s v
  have budget : 8 * s.card ^ 2 + (s.card + 1) + 1 ≤ 10 * (s.card + 1) ^ 2 := by
    simp only [pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  constructor
  · intro h
    have base := Bounded.input h hL hldeg
    have result := base.linear diff 1 1 (r := negProd s v) (by simp) hP
    exact result.mono (by omega) (max_self _).le
  · intro h
    have base := Bounded.input h hP hpdeg
    have result := base.linear diff 1 (-1) (r := linearRow s v) (by simp) hL
    exact result.mono (by omega) (max_self _).le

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
