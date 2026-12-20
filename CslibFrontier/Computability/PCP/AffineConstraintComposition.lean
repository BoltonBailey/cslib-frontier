/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.NatDegree

/-!
# Composing a constraint polynomial with affine queries

A constraint in the address and queried values becomes a univariate polynomial when
each queried value is obtained by evaluating one labeling polynomial at an affine
function of the address. The address degree is counted once, and the sum of the
individual query degrees is multiplied by the labeling degree.

## Main definitions

* `Cslib.PCP.affineConstraintEval`: evaluate the constraint on the queried values and the address.

## Main results

* `Cslib.PCP.exists_affineConstraintComposition`: the composition agrees pointwise
  with the affine query check and has the stated degree bound.
* `Cslib.PCP.card_agree_affineConstraint_le_of_eval_ne_zero`: a consistency check
  that fails on the constraint domain has bounded agreement with an oracle close to
  a polynomial vanishing on that domain.
* `Cslib.PCP.affineConstraint_agreement_lt_twelve_percent`: the error and degree
  budgets in the consistency test give agreement strictly below twelve percent.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §3.3, equation (3.2) and the ensuing soundness argument.
-/

public section

namespace Cslib.PCP

open Polynomial MvPolynomial
open Finset
open scoped BigOperators

/-- Evaluate a constraint with the oracle answers to the affine queries in the first
`k` slots and the address itself in the last slot. -/
@[expose] def affineConstraintEval {F : Type*} [CommSemiring F] {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (oracle : F → F) (address : F) : F :=
  MvPolynomial.eval (Fin.snoc (fun i => oracle (scale i * address + offset i)) address) constraint

/-- Evaluating the naturally numbered constraint on the ordered labels followed by the
address agrees with the typed affine evaluation when each label is the oracle answer at its
affine query. -/
theorem eval_rename_affineConstraint_eq {F : Type*} [CommSemiring F] {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
    (oracle : F → F) (point : F) (labels : List F) (hlen : labels.length = k)
    (hlabels : ∀ i : Fin k, labels.getD i.val 0 = oracle (scale i * point + offset i)) :
    MvPolynomial.eval (fun j => (labels ++ [point]).getD j 0)
      (MvPolynomial.rename Fin.val constraint) =
      affineConstraintEval constraint scale offset oracle point := by
  rw [MvPolynomial.eval_rename, affineConstraintEval]
  congr 2
  funext i
  refine Fin.lastCases (by simp [hlen]) (fun j => ?_) i
  simpa only [Function.comp_apply, Fin.val_castSucc, Fin.snoc_castSucc,
    List.getD_append labels [point] 0 j.val (hlen ▸ j.isLt)] using hlabels j

/-- The univariate polynomial of [BenSassonSudan2008], §3.3, equation (3.2), with
the address in the last coordinate. Its evaluations agree with the constraint check. -/
theorem exists_affineConstraintComposition {F : Type*} [CommSemiring F] {k : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) F) (labeling : Polynomial F)
    (scale offset : Fin k → F) :
    ∃ p : Polynomial F,
      p.natDegree ≤ (∑ i : Fin k, constraint.degreeOf i.castSucc) * labeling.natDegree +
        constraint.degreeOf (Fin.last k) ∧
      ∀ x, p.eval x = affineConstraintEval constraint scale offset labeling.eval x := by
  let arg : Fin (k + 1) → Polynomial F :=
    Fin.snoc (fun i => labeling.comp (Polynomial.C (scale i) * Polynomial.X +
      Polynomial.C (offset i))) Polynomial.X
  let w : Fin (k + 1) → ℕ := Fin.snoc (fun _ => labeling.natDegree) 1
  refine ⟨MvPolynomial.aeval arg constraint, ?_, fun x => ?_⟩
  · have hw (i : Fin (k + 1)) : (arg i).natDegree ≤ w i :=
      Fin.lastCases (by simpa only [arg, w, Fin.snoc_last] using natDegree_X_le (R := F))
        (fun j => by nat_degree [arg, w, Fin.snoc_castSucc]) i
    simpa only [w, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_mul,
      Nat.mul_one] using natDegree_aeval_le_sum_degreeOf_mul hw constraint
  · rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval, affineConstraintEval]
    congr 2
    funext i
    refine Fin.lastCases (by simp only [arg, Fin.snoc_last, Polynomial.eval_X]) (fun j => ?_) i
    simp only [arg, Fin.snoc_castSucc, eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]

/-- The agreement estimate in the soundness proof of [BenSassonSudan2008], §3.3.
If the labeling polynomial fails a constraint on `H` and the comparison polynomial
vanishes on `H`, agreement of the two oracle answers is bounded by the two Hamming
errors and the maximum degree of the two univariate checks. Every nonzero slope
allows charging the labeling error once per query. -/
theorem card_agree_affineConstraint_le_of_eval_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (constraint : MvPolynomial (Fin (k + 1)) F)
    (scale offset : Fin k → F) (hscale : ∀ i, scale i ≠ 0)
    (H : Set F) (labeling comparison : Polynomial F) (p₀ p₁ : F → F)
    (hvanish : ∀ x ∈ H, comparison.eval x = 0) :
    let check := affineConstraintEval constraint scale offset
    (∃ x ∈ H, check labeling.eval x ≠ 0) →
    #{x | p₁ x = check p₀ x} ≤
      k * hammingDist p₀ labeling.eval + hammingDist p₁ comparison.eval +
        max ((∑ i : Fin k, constraint.degreeOf i.castSucc) * labeling.natDegree +
          constraint.degreeOf (Fin.last k)) comparison.natDegree := by
  intro check ⟨x₀, hx₀, hbad⟩
  obtain ⟨composed, hdegree, heval⟩ := exists_affineConstraintComposition constraint labeling
    scale offset
  have hroot := Code.card_filter_eval_eq_eval_le (α := id) Function.injective_id
    (le_max_right _ _) (hdegree.trans (le_max_left _ _))
    (fun h => hbad ((heval x₀).symm.trans (h ▸ hvanish x₀ hx₀)))
  let bad (i : Fin k) : Finset F :=
    {x | p₀ (scale i * x + offset i) ≠ labeling.eval (scale i * x + offset i)}
  have hdist : hammingDist (check p₀) composed.eval ≤ k * hammingDist p₀ labeling.eval := calc
    hammingDist (check p₀) composed.eval = hammingDist (check p₀) (check labeling.eval) :=
      congrArg _ (funext heval)
    _ ≤ (univ.biUnion bad).card := card_mono fun x hx => by
      by_contra h
      simp only [mem_biUnion, mem_univ, true_and, mem_filter, bad, not_exists, not_not] at h
      exact (mem_filter.1 hx).2 <| congrArg (MvPolynomial.eval · constraint) <|
        funext <| Fin.lastCases (by simp only [Fin.snoc_last]) fun j => by
          simpa only [Fin.snoc_castSucc] using h j
    _ ≤ ∑ i, (bad i).card := card_biUnion_le
    _ ≤ ∑ _ : Fin k, hammingDist p₀ labeling.eval := sum_le_sum fun i _ =>
      card_le_card_of_injOn (fun x => scale i * x + offset i)
        (fun _ hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
        (fun _ _ _ _ h => mul_left_cancel₀ (hscale i) (add_right_cancel h))
    _ = k * hammingDist p₀ labeling.eval := by
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [id_eq] at hroot
  grind [card_filter_eq_add_hammingDist p₁ (check p₀),
    card_filter_eq_add_hammingDist comparison.eval composed.eval,
    hammingDist_triangle comparison.eval p₁ composed.eval,
    hammingDist_triangle p₁ (check p₀) composed.eval, hammingDist_comm comparison.eval p₁]

/-- The quantitative agreement bound in [BenSassonSudan2008], §3.3.1, p. 568.
The individual degree bounds give the composition bound `(k * d + 1) * (|H| - 1)`
from equation (3.2) and its degree estimate on p. 567. The paper bounds agreement
by twelve percent on p. 568. The strict field-size inequality from Theorem 3.7(2),
p. 564, makes the degree contribution strictly less than one hundredth here. -/
theorem affineConstraint_agreement_lt_twelve_percent {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k d : ℕ} (constraint : MvPolynomial (Fin (k + 1)) F)
    (scale offset : Fin k → F) (hscale : ∀ i, scale i ≠ 0)
    (H : Finset F) (labeling comparison : Polynomial F) (p₀ p₁ : F → F)
    (hvanish : ∀ x ∈ H, comparison.eval x = 0)
    (haddress : constraint.degreeOf (Fin.last k) ≤ H.card - 1)
    (hanswer : ∀ i : Fin k, constraint.degreeOf i.castSucc ≤ d)
    (hlabelDegree : labeling.natDegree ≤ H.card - 1)
    (hcomparisonDegree : comparison.natDegree ≤ (k * d + 1) * (H.card - 1))
    (hfield : 100 * ((k * d + 1) * (H.card - 1)) < Fintype.card F)
    (hlabelError : 10 * (k * hammingDist p₀ labeling.eval) ≤ Fintype.card F)
    (hcomparisonError : 100 * hammingDist p₁ comparison.eval ≤ Fintype.card F) :
    let check := affineConstraintEval constraint scale offset
    (∃ x ∈ H, check labeling.eval x ≠ 0) →
    100 * #{x | p₁ x = check p₀ x} < 12 * Fintype.card F := by
  intro check hfail
  have hagree := card_agree_affineConstraint_le_of_eval_ne_zero constraint scale offset hscale
    H labeling comparison p₀ p₁ hvanish hfail
  have hsum : ∑ i : Fin k, constraint.degreeOf i.castSucc ≤ k * d :=
    (sum_le_card_nsmul _ _ _ fun i _ => hanswer i).trans_eq (by simp)
  have hdegree : (∑ i : Fin k, constraint.degreeOf i.castSucc) * labeling.natDegree +
      constraint.degreeOf (Fin.last k) ≤ (k * d + 1) * (H.card - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    gcongr
  have : max _ comparison.natDegree ≤ (k * d + 1) * (H.card - 1) :=
    max_le hdegree hcomparisonDegree
  lia

end Cslib.PCP
