/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Foundations.Data.MvPolynomial.InterpolateLast
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialDegree
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange

/-!
# A polynomial for addressed ternary coloring constraints

The first copy of the vertex set indexes the ternary constraints. The second copy checks that
each vertex value belongs to the embedded alphabet. Each ternary constraint selects three
entries of the query tuple at its address, with repetitions allowed. Interpolating these two
kinds of constraints in the address variable gives one polynomial. Its address degree is
bounded by the number of addresses minus one. Its individual query degrees depend only on the
alphabet size.

## Main results

* `Cslib.PCP.exists_coloringConstraintPolynomial_of_queryAddresses`: the polynomial vanishes at
  every address exactly when the field labeling restricts to an accepted alphabet labeling.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2, proof of Theorem 3.7, equation (5.5).
-/

public section

namespace Cslib.PCP

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (interpolateLast specializeLast_interpolateLast
  degreeOf_last_interpolateLast_le degreeOf_castSucc_interpolateLast_le
  degreeOf_toMvPolynomial_le)

variable {F A V : Type*} [Field F] [Fintype A] [Fintype V] {k : ℕ}

private theorem exists_ternaryConstraintSlice (alphabet : A ↪ F)
    (select : Fin 3 → Fin k) (accepts : (Fin 3 → A) → Prop) :
    ∃ p : MvPolynomial (Fin k) F, p.totalDegree ≤ 3 * (Fintype.card A - 1) ∧
      ∀ (x : Fin k → F) (a : Fin 3 → A), (∀ i, x (select i) = alphabet (a i)) →
        (eval x p = 0 ↔ accepts a) := by
  classical
  obtain ⟨p, hdegree, -, heval⟩ := Code.exists_degreeOf_le_eval_eq_lowDegreeExtension alphabet
    (fun a : Fin 3 → A => if accepts a then (0 : F) else 1)
  refine ⟨rename select p, (totalDegree_rename_le _ _).trans ?_, ?_⟩
  · simpa only [Fintype.card_fin] using totalDegree_le_card_mul_of_degreeOf_le hdegree
  · intro x a hx
    rw [eval_rename, show x ∘ select = fun i => alphabet (a i) from funext hx, heval]
    by_cases ha : accepts a <;> simp [ha]

private theorem alphabetConstraintSlice (alphabet : A ↪ F) (i : Fin k) :
    ∃ p : MvPolynomial (Fin k) F, (∀ j, p.degreeOf j ≤ Fintype.card A) ∧
      ∀ x : Fin k → F, eval x p = 0 ↔ x i ∈ Set.range alphabet := by
  classical
  let p : MvPolynomial (Fin k) F := (Lagrange.nodal univ alphabet).toMvPolynomial i
  refine ⟨p, fun j => ?_, fun x => ?_⟩
  · refine (degreeOf_toMvPolynomial_le _ i j).trans ?_
    rw [Lagrange.natDegree_nodal, card_univ]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  · simp only [p, eval_toMvPolynomial, Lagrange.eval_nodal_eq_zero_iff, mem_univ, true_and,
      Set.mem_range]

/-- The coloring arithmetization step of [BenSassonSudan2008], §5.2, equation (5.5).
The two copies of `V` give distinct addresses. A constraint at the first copy reads its
three vertex values via `select`. A constraint at the second copy reads its vertex value via
`check` and checks alphabet membership. The last polynomial variable is the address. The
remaining variables are the values read at `query` for that address. The result is a semantic
interpolation theorem for these query addresses. -/
theorem exists_coloringConstraintPolynomial_of_queryAddresses
    (alphabet : A ↪ F) (address : V ⊕ V ↪ F) (query : F → Fin k → F)
    (neighbor : V → Fin 3 → V) (select : V → Fin 3 → Fin k) (check : Fin k)
    (accepts : V → (Fin 3 → A) → Prop)
    (hread : ∀ v i, query (address (.inl v)) (select v i) = address (.inl (neighbor v i)))
    (hcheck : ∀ v, query (address (.inr v)) check = address (.inl v)) :
    ∃ p : MvPolynomial (Fin (k + 1)) F,
      p.degreeOf (Fin.last k) ≤ Fintype.card (V ⊕ V) - 1 ∧
      (∀ i : Fin k, p.degreeOf i.castSucc ≤ max (3 * (Fintype.card A - 1)) (Fintype.card A)) ∧
      ∀ f : F → F,
        (∀ s, eval (Fin.snoc (f ∘ query (address s)) (address s)) p = 0) ↔
          ∃ color : V → A, ∀ v,
            f (address (.inl v)) = alphabet (color v) ∧ accepts v (color ∘ neighbor v) := by
  classical
  choose localSlice hdegree hconstraint using
    fun v => exists_ternaryConstraintSlice alphabet (select v) (accepts v)
  obtain ⟨checkSlice, hcheckDegree, hcheckEval⟩ := alphabetConstraintSlice alphabet check
  let slices := Sum.elim localSlice (fun _ : V => checkSlice)
  let p := interpolateLast univ address slices
  refine ⟨p, ?_, ?_, fun f => ?_⟩
  · simpa only [p, card_univ] using
      degreeOf_last_interpolateLast_le (s := univ) address.injective.injOn slices
  · intro i
    apply degreeOf_castSucc_interpolateLast_le
    intro s _
    cases s with
    | inl v => exact ((degreeOf_le_totalDegree _ _).trans (hdegree v)).trans (le_max_left _ _)
    | inr v => exact (hcheckDegree i).trans (le_max_right _ _)
  · have heval (s : V ⊕ V) :
        eval (Fin.snoc (f ∘ query (address s)) (address s)) p =
          eval (f ∘ query (address s)) (slices s) := by
      rw [← eval_specializeLast,
        specializeLast_interpolateLast address.injective.injOn slices (mem_univ s)]
    have hcolor (v : V) :
        eval (f ∘ query (address (.inr v))) (slices (.inr v)) = 0 ↔
          ∃ a, f (address (.inl v)) = alphabet a := by
      change eval (f ∘ query (address (.inr v))) checkSlice = 0 ↔ _
      rw [hcheckEval, Function.comp_apply, hcheck]
      exact exists_congr fun _ => eq_comm
    have hlocal (color : V → A) (hc : ∀ v, f (address (.inl v)) = alphabet (color v)) (v : V) :
        eval (f ∘ query (address (.inl v))) (slices (.inl v)) = 0 ↔
          accepts v (color ∘ neighbor v) :=
      hconstraint v _ _ fun i => by simpa only [Function.comp_apply, hread] using hc (neighbor v i)
    constructor
    · intro h
      choose color hc using fun v => (hcolor v).mp ((heval (.inr v)).symm ▸ h (.inr v))
      exact ⟨color, fun v => ⟨hc v, (hlocal color hc v).mp ((heval (.inl v)).symm ▸ h (.inl v))⟩⟩
    · rintro ⟨color, hc⟩ s
      rw [heval]
      cases s with
      | inl v => exact (hlocal color (fun w => (hc w).1) v).mpr (hc v).2
      | inr v => exact (hcolor v).mpr ⟨color v, (hc v).1⟩

end Cslib.PCP
