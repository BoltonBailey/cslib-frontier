/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Raz's Multilinear Partial-Derivative Matrix and Syntactically Multilinear Lower Bound
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Positive and negative witnesses for `Formula.IsSyntacticallyMultilinear` -/

/-- Concrete syntactically multilinear formula of size `5` computing `(detFamily K).poly 2 =
X 0 * X 3 + C (-1) * (X 1 * X 2)`. -/
private def det2Formula (K : Type*) [Ring K] : Formula (arithSignature K) (2 * 2) :=
  .gate .add
    ![.gate .mul ![.input 0, .input 3],
      .gate .mul ![.gate (.const (-1 : K)) Fin.elim0, .gate .mul ![.input 1, .input 2]]]

/-- Concrete syntactically multilinear formula of size `3` computing `(permFamily K).poly 2 =
X 0 * X 3 + X 1 * X 2`. -/
private def perm2Formula (K : Type*) [Semiring K] : Formula (arithSignature K) (2 * 2) :=
  .gate .add
    ![.gate .mul ![.input 0, .input 3],
      .gate .mul ![.input 1, .input 2]]

/-- Non-syntactically-multilinear formula computing `x₀ * x₀`. -/
private def sqFormula : Formula (arithSignature ℚ) 2 :=
  .gate .mul ![.input 0, .input 0]

example : ¬ sqFormula.IsSyntacticallyMultilinear := by
  intro ⟨hmul, _⟩
  have hdisj := hmul rfl (show (0 : Fin 2) ≠ 1 by decide)
  exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)

example :
    (det2Formula ℚ).size = 5 ∧
      (det2Formula ℚ).IsSyntacticallyMultilinear ∧
      (det2Formula ℚ).toCircuit.IsSyntacticallyMultilinear ∧
      (det2Formula ℚ).arithPoly = (detFamily ℚ).poly 2 ∧
      (det2Formula (ZMod 2)).IsSyntacticallyMultilinear ∧
      (det2Formula (ZMod 2)).arithPoly = (detFamily (ZMod 2)).poly 2 ∧
      (perm2Formula ℚ).size = 3 ∧
      (perm2Formula ℚ).IsSyntacticallyMultilinear ∧
      (perm2Formula (ZMod 2)).IsSyntacticallyMultilinear ∧
      (perm2Formula (ZMod 2)).arithPoly = (permFamily (ZMod 2)).poly 2 := by
  have hml_det : ∀ (K : Type) [CommRing K], (det2Formula K).IsSyntacticallyMultilinear := by
    intro K _
    refine ⟨(fun h => by cases h), fun a => ?_⟩
    fin_cases a
    · refine ⟨(fun _ i j hij => ?_), fun b => by fin_cases b <;> trivial⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · refine ⟨(fun _ i j hij => ?_), fun b => ?_⟩
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simp [supportInterpretation]
        · simp [supportInterpretation]
        · exact absurd rfl hij
      · fin_cases b
        · exact ⟨(fun h => by cases h), fun c => c.elim0⟩
        · refine ⟨(fun _ i j hij => ?_), fun c => by fin_cases c <;> trivial⟩
          fin_cases i <;> fin_cases j <;> simp_all
  have hml_perm : ∀ (K : Type) [CommRing K], (perm2Formula K).IsSyntacticallyMultilinear := by
    intro K _
    refine ⟨(fun h => by cases h), fun a => ?_⟩
    fin_cases a
    · refine ⟨(fun _ i j hij => ?_), fun b => by fin_cases b <;> trivial⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · refine ⟨(fun _ i j hij => ?_), fun b => by fin_cases b <;> trivial⟩
      fin_cases i <;> fin_cases j <;> simp_all
  have hpoly_det : ∀ (K : Type) [CommRing K], (det2Formula K).arithPoly = (detFamily K).poly 2 := by
    intro K _
    simp only [det2Formula, Formula.arithPoly, Formula.eval_gate,
      arithInterpretationWith, detFamily, genericMatrix, Matrix.det_fin_two, Matrix.of_apply]
    simp [map_neg, map_one,
      show finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 from rfl,
      show finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 from rfl]
    ring
  have hpoly_perm : ∀ (K : Type) [CommRing K],
      (perm2Formula K).arithPoly = (permFamily K).poly 2 := by
    intro K _
    simp only [perm2Formula, Formula.arithPoly, Formula.eval_gate,
      arithInterpretationWith, permFamily, genericMatrix]
    rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
    simp only [Matrix.permanent_succ_row_zero, Matrix.submatrix_apply, Matrix.of_apply]
    dsimp only [Fin.succAbove]
    simp [Matrix.permanent_isEmpty,
      show finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 from rfl,
      show finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 from rfl,
      show finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 from rfl]
  exact ⟨by decide, hml_det ℚ,
    (Formula.isSyntacticallyMultilinear_iff_toCircuit _).mp (hml_det ℚ),
    hpoly_det ℚ, hml_det (ZMod 2), hpoly_det (ZMod 2), by decide, hml_perm ℚ,
    hml_perm (ZMod 2), hpoly_perm (ZMod 2)⟩

/-! ### Concrete routing and master-partition non-vacuity checks -/

example : (routedBlock4 (2 : ℚ) 3).det = -5 ∧ (routedBlock4 (2 : ℚ) 3).permanent = 7 := by
  rw [det_routedBlock4, permanent_routedBlock4]
  norm_num

example : (routedBlock4 (1 : ZMod 2) 1).det = 0 ∧ (routedBlock4 (1 : ZMod 2) 1).permanent = 0 := by
  rw [det_routedBlock4, permanent_routedBlock4]
  decide

/-- Non-vacuous concrete instantiation of `exists_passive_specialization_det_perm` at
`m = 1, n = 4`. -/
example :
    let e : Fin 1 ⊕ Fin 1 ≃ Fin (2 * 1) := finSumFinEquiv.trans (finCongr (by decide))
    ∃ c : Fin (4 * 4) → ℚ,
      aeval (evalInactive (activeEntry 1 4 (le_refl 4)) c) ((detFamily ℚ).poly 4) =
        pairedProdPoly ℚ (-1) e ∧
      aeval (evalInactive (activeEntry 1 4 (le_refl 4)) c) ((permFamily ℚ).poly 4) =
        pairedProdPoly ℚ 1 e :=
  exists_passive_specialization_det_perm ℚ (le_refl 4) (finSumFinEquiv.trans (finCongr (by decide)))

/-- Non-vacuous concrete instantiation of `exists_partition_rank_razMatrix_le` at `r = 10`. -/
example :
    ∃ A : Finset (Fin (2 * 2 ^ 60)), A.card = 2 ^ 60 ∧
      ∀ c : Fin (2 * 2 ^ 60) → ℚ,
        (razMatrix A Aᶜ
          (evalSub id c (Formula.input ⟨0, by norm_num⟩))).rank ≤
          ((Formula.input (σ := arithSignature ℚ) (⟨0, by norm_num⟩ : Fin (2 * 2 ^ 60))).size +
            1) * 2 ^ (2 ^ 60 - 2 ^ 10) := by
  have hsize :
      (Formula.input (σ := arithSignature ℚ) (⟨0, by norm_num⟩ : Fin (2 * 2 ^ 60))).size + 1 ≤
        2 ^ (10 ^ 2 / 4) := by
    simp only [Formula.size_input, zero_add]
    exact Nat.one_le_two_pow
  exact exists_partition_rank_razMatrix_le (r := 10) (m := 2 ^ 60) (le_refl 10) rfl
    Function.injective_id
    (F := Formula.input (σ := arithSignature ℚ) (⟨0, by norm_num⟩ : Fin (2 * 2 ^ 60)))
    trivial hsize

/-! ### Concrete numerical evaluation at the threshold `n = 2 ^ 62` -/

/-- At `n = 2 ^ 62`, the quantitative lower bound gives `33554432 = 2 ^ 25 ≤ F.size` and
`25 < c.depth` over both `ℚ` and `ZMod 2`. -/
example :
    (∀ F : Formula (arithSignature ℚ) (2 ^ 62 * 2 ^ 62),
      F.IsSyntacticallyMultilinear → F.arithPoly = (detFamily ℚ).poly (2 ^ 62) →
      33554432 ≤ F.size) ∧
    (∀ F : Formula (arithSignature (ZMod 2)) (2 ^ 62 * 2 ^ 62),
      F.IsSyntacticallyMultilinear → F.arithPoly = (permFamily (ZMod 2)).poly (2 ^ 62) →
      33554432 ≤ F.size) ∧
    (∀ c : Circuit (arithSignature (ZMod 2)) (2 ^ 62 * 2 ^ 62) 1,
      c.IsSyntacticallyMultilinear → c.polynomial 0 = (detFamily (ZMod 2)).poly (2 ^ 62) →
      25 < c.depth) ∧
    (∀ c : Circuit (arithSignature ℚ) (2 ^ 62 * 2 ^ 62) 1,
      c.IsSyntacticallyMultilinear → c.polynomial 0 = (permFamily ℚ).poly (2 ^ 62) →
      25 < c.depth) := by
  have hlog : Nat.log 2 (2 ^ 62 / 4) = 60 := by
    have hdiv : (2 : ℕ) ^ 62 / 4 = 2 ^ 60 := by norm_num
    rw [hdiv]
    exact Nat.log_pow (by decide) 60
  refine ⟨fun F hF hFP => ?_, fun F hF hFP => ?_, fun c hc hcp => ?_, fun c hc hcp => ?_⟩
  · have h := two_pow_log_sq_le_size_of_detFamily (le_refl (2 ^ 62)) hF hFP
    rw [hlog] at h
    norm_num at h
    exact h
  · have h := two_pow_log_sq_le_size_of_permFamily (le_refl (2 ^ 62)) hF hFP
    rw [hlog] at h
    norm_num at h
    exact h
  · have h := log_sq_lt_depth_of_syntacticallyMultilinear_detFamily (le_refl (2 ^ 62)) hc hcp
    rw [hlog] at h
    norm_num at h
    exact h
  · have h := log_sq_lt_depth_of_syntacticallyMultilinear_permFamily (le_refl (2 ^ 62)) hc hcp
    rw [hlog] at h
    norm_num at h
    exact h

end CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazMatrix

open Cslib.Circuits.Arithmetic Finset MvPolynomial

/-- Canonical bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` pairing `inl t` with `2 * t` and `inr t`
with `2 * t + 1`. -/
def pairEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | .inl t => ⟨2 * t.val, by omega⟩
    | .inr t => ⟨2 * t.val + 1, by omega⟩
  invFun i :=
    if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩ else .inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl t =>
      simp only [Nat.mul_mod_right, ↓reduceDIte]
      refine congrArg Sum.inl (Fin.ext ?_)
      dsimp
      omega
    | inr t =>
      have h : (2 * t.val + 1) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceDIte]
      refine congrArg Sum.inr (Fin.ext ?_)
      dsimp
      omega
  right_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      refine Fin.ext ?_
      dsimp
      omega
    · simp only [h, ↓reduceDIte]
      refine Fin.ext ?_
      dsimp
      omega

/-- Exact full rank `4 = 2 ^ 2` for `pairedProdPoly` over `ℚ` (with `sgn = -1` and `sgn = 2`) and
over `ZMod 2` (with `sgn = 1`). -/
example :
    let e := pairEquiv 2
    let A := Finset.univ.image fun t : Fin 2 => e (.inl t)
    let B := Finset.univ.image fun t : Fin 2 => e (.inr t)
    (razMatrix A B (pairedProdPoly ℚ (-1) e)).rank = 4 ∧
      (razMatrix A B (pairedProdPoly ℚ 2 e)).rank = 4 ∧
      (razMatrix A B (pairedProdPoly (ZMod 2) 1 e)).rank = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using rank_razMatrix_pairedProdPoly (K := ℚ) (m := 2) (sgn := -1) (by norm_num)
      (pairEquiv 2)
  · simpa using rank_razMatrix_pairedProdPoly (K := ℚ) (m := 2) (sgn := 2) (by norm_num)
      (pairEquiv 2)
  · simpa using rank_razMatrix_pairedProdPoly (K := ZMod 2) (m := 2) (sgn := 1) one_ne_zero
      (pairEquiv 2)

/-- Boundary witness showing `sgn ≠ 0` is essential in `rank_razMatrix_pairedProdPoly`: when
`sgn = 0`, `pairedProdPoly ℚ 0 (pairEquiv 2) = 1`, whose `razMatrix` has rank at most `1 < 4`. -/
example :
    let e := pairEquiv 2
    let A := Finset.univ.image fun t : Fin 2 => e (.inl t)
    let B := Finset.univ.image fun t : Fin 2 => e (.inr t)
    (razMatrix A B (pairedProdPoly ℚ 0 e)).rank ≤ 1 := by
  intro e A B
  have h1 : pairedProdPoly ℚ 0 e = 1 := by
    simp [pairedProdPoly]
  rw [h1]
  simpa using rank_razMatrix_le_of_vars_subset (K := ℚ) (A := A) (B := B)
    (U := ∅) (f := (1 : MvPolynomial (Fin 4) ℚ)) (by simp)

/-- Concrete variable-disjoint product and unused-variable rank drops on `Fin 4`:
for `f = X 0 * X 1` (vars `⊆ {0, 1}`) and `A = {0, 2}`, `B = {1, 3}`, `f` has `2` unused variables
so `(razMatrix A Aᶜ f).rank ≤ 2 ^ (2 - 1) = 2`; and multiplying `X 0` (`⊆ {0}`) by `X 2`
(`⊆ {2}`) drops the rank of `razMatrix A B (X 0 * X 2)` to at most `1`. -/
example :
    let A : Finset (Fin 4) := {0, 2}
    let B : Finset (Fin 4) := {1, 3}
    (razMatrix A Aᶜ (X 0 * X 1 : MvPolynomial (Fin 4) ℚ)).rank ≤ 2 ∧
      (razMatrix A B (X 0 * X 2 : MvPolynomial (Fin 4) ℚ)).rank ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have hvars : (X 0 * X 1 : MvPolynomial (Fin 4) ℚ).vars ⊆ ({0, 1} : Finset (Fin 4)) := by
      refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · rw [MvPolynomial.vars_X]
        decide
      · rw [MvPolynomial.vars_X]
        decide
    simpa using rank_razMatrix_le_of_unused_card (K := ℚ) (m := 2) (D := 1)
      ({0, 2} : Finset (Fin 4)) hvars (by decide)
  · have hmul := rank_razMatrix_mul_le (K := ℚ) (A := ({0, 2} : Finset (Fin 4)))
      (B := ({1, 3} : Finset (Fin 4))) (S := ({0} : Finset (Fin 4))) (T := ({2} : Finset (Fin 4)))
      (by decide) (by rw [MvPolynomial.vars_X]) (by rw [MvPolynomial.vars_X])
    refine hmul.trans ?_
    have h1 : (razMatrix ({0, 2} ∩ {0}) ({1, 3} ∩ {0}) (X 0 : MvPolynomial (Fin 4) ℚ)).rank ≤ 1 :=
      (rank_razMatrix_le_two_pow_min _ _ _).trans_eq (by decide)
    have h2 : (razMatrix ({0, 2} ∩ {2}) ({1, 3} ∩ {2}) (X 2 : MvPolynomial (Fin 4) ℚ)).rank ≤ 1 :=
      (rank_razMatrix_le_two_pow_min _ _ _).trans_eq (by decide)
    exact (Nat.mul_le_mul h1 h2).trans_eq (by decide)

/-- Non-vacuity witness for `exists_balanced_partition_unbalanced_on_families` at the threshold
`r = 10`, `m = 2 ^ 60`, `S = 1`: `10` pairwise disjoint contiguous blocks of size `2 ^ 40` inside
`Fin (2 * 2 ^ 60)` satisfy every hypothesis, yielding a balanced partition `A` (`A.card = 2 ^ 60`)
that `2 ^ 10`-unbalances at least one block. -/
example :
    ∃ A : Finset (Fin (2 * 2 ^ 60)), A.card = 2 ^ 60 ∧
      ∃ j : Fin 10,
        let U : Fin 10 → Finset (Fin (2 * 2 ^ 60)) := fun k =>
          Finset.univ.filter fun x => k.val * 2 ^ 40 ≤ x.val ∧ x.val < (k.val + 1) * 2 ^ 40
        2 * min (A ∩ U j).card (Aᶜ ∩ U j).card + 2 * 2 ^ 10 ≤ (U j).card := by
  let L : ℕ := 2 ^ 40
  let M : ℕ := 2 * 2 ^ 60
  have h10L : 10 * L ≤ M := by
    calc 10 * 2 ^ 40 ≤ 2 ^ 4 * 2 ^ 40 := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ 44 := by rw [← pow_add]
      _ ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) (by decide)
      _ = 2 * 2 ^ 60 := by rw [pow_succ']
  let U : Fin 10 → Finset (Fin M) := fun k =>
    Finset.univ.filter fun x => k.val * L ≤ x.val ∧ x.val < (k.val + 1) * L
  have hdisj : Pairwise fun j₁ j₂ : Fin 10 => Disjoint (U j₁) (U j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have hlt : j₁.val < j₂.val ∨ j₂.val < j₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt with h | h
    · have : (j₁.val + 1) * L ≤ j₂.val * L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
      omega
    · have : (j₂.val + 1) * L ≤ j₁.val * L := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
      omega
  have hcard : ∀ j : Fin 10, L ≤ (U j).card := by
    intro j
    have hlt_M : ∀ t : Fin L, j.val * L + t.val < M := fun t => by
      have h1 : (j.val + 1) * L ≤ 10 * L := Nat.mul_le_mul_right _ j.isLt
      have h2 : j.val * L + t.val < (j.val + 1) * L := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left t.isLt (j.val * L)
      exact lt_of_lt_of_le h2 (h1.trans h10L)
    let f : Fin L → Fin M := fun t => ⟨j.val * L + t.val, hlt_M t⟩
    have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin L)), f t ∈ U j := by
      intro t _
      simp only [U, f, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left t.isLt (j.val * L)
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin L)) := by
      intro t₁ _ t₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp [f] at hval
      exact Fin.ext (Nat.add_left_cancel hval)
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  obtain ⟨A, hAcard, hA⟩ := exists_balanced_partition_unbalanced_on_families (r := 10) (m := 2 ^ 60)
    (S := 1) (by decide) le_rfl (by norm_num) (fun _ => U) (fun _ => hdisj) (fun _ => hcard)
  exact ⟨A, hAcard, hA 0⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazMatrix
