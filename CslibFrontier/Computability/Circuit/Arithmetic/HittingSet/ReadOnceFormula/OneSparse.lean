/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Internal

/-!
# All-field `(n + 1)`-point `1`-sparse hitting set for `0`-justified read-once formulas

Defines `oneSparseSet F n` (`0` and all standard basis vectors `Pi.single i 1`) and proves that
over every integral domain `F` (including `ZMod 2`, with no field-size restriction) it hits all
syntactically `0`-justified read-once arithmetic formulas and their constant shifts
([ShpilkaVolkovich2015]).

## Main definitions

* `Cslib.Circuits.Arithmetic.oneSparseSet`: `(n + 1)`-element `1`-sparse point set.

## Main results

* `Cslib.Circuits.Arithmetic.mem_oneSparseSet_iff`,
  `Cslib.Circuits.Arithmetic.card_oneSparseSet_eq`: membership and exact cardinality `n + 1`.
* `Cslib.Circuits.Arithmetic.isHittingSet_oneSparseSet_zeroJustified`: characteristic-free
  `(n + 1)`-point hitting set for `0`-justified read-once formulas ([ShpilkaVolkovich2015]).

## References

* [A. Shpilka, I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
-/

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.ReadOnceFormula.Internal

public section

namespace Cslib.Circuits.Arithmetic

open scoped Classical in
/-- The `(n + 1)`-element set consisting of `0` and all standard basis vectors `Pi.single i 1`. -/
noncomputable def oneSparseSet (F : Type*) [Zero F] [One F] (n : ℕ) : Finset (Fin n → F) :=
  insert 0 (Finset.univ.image fun i : Fin n => Pi.single i (1 : F))

/-- Membership characterization for `oneSparseSet`. -/
theorem mem_oneSparseSet_iff {F : Type*} [Zero F] [One F] {n : ℕ} (x : Fin n → F) :
    x ∈ oneSparseSet F n ↔ x = 0 ∨ ∃ i : Fin n, x = Pi.single i (1 : F) := by
  classical
  simp only [oneSparseSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Over any nontrivial ring, `oneSparseSet F n` has cardinality `n + 1`. -/
theorem card_oneSparseSet_eq (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (n : ℕ) :
    (oneSparseSet F n).card = n + 1 := by
  classical
  have hnot : (0 : Fin n → F) ∉ Finset.univ.image fun i : Fin n => Pi.single i (1 : F) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    exact one_ne_zero (α := F) (by simpa using congrFun hi i)
  rw [oneSparseSet, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    by_contra hne
    exact one_ne_zero (α := F) (by simpa [Pi.single_eq_of_ne hne] using congrFun hij i)

private theorem eval_zero_pderiv_ne_zero_of_isZeroJustified {F : Type*} [CommRing F] [IsDomain F]
    {n : ℕ} {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) (hzj : Φ.IsZeroJustified)
    {i : Fin n} (hpd : pderiv i Φ.arithPoly ≠ 0) :
    (pderiv i Φ.arithPoly).eval 0 ≠ 0 := by
  induction Φ with
  | input k =>
    rw [Formula.arithPoly_input] at hpd ⊢
    by_cases hik : i = k
    · subst hik
      simp
    · exact absurd (by simp [hik]) hpd
  | gate op args ih =>
    cases op with
    | const _ => exact absurd (by simp [Formula.arithPoly_const]) hpd
    | add =>
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rcases isZeroJustified_gate_add_iff.mp hzj with ⟨hzj0, hzj1⟩
      rw [Formula.arithPoly_add, map_add] at hpd ⊢
      by_cases hi0 : i ∈ (args 0).varSupport
      · rw [pderiv_eq_zero_of_disjoint hdisj hi0, add_zero] at hpd ⊢
        exact ih 0 hRO0 hzj0 hpd
      · rw [pderiv_eq_zero_of_notMem_varSupport hi0, zero_add] at hpd ⊢
        exact ih 1 hRO1 hzj1 hpd
    | mul =>
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rcases isZeroJustified_gate_mul_iff.mp hzj with ⟨he0, he1, hzj0, hzj1⟩
      rw [Formula.arithPoly_mul, MvPolynomial.pderiv_mul] at hpd ⊢
      by_cases hi0 : i ∈ (args 0).varSupport
      · rw [pderiv_eq_zero_of_disjoint hdisj hi0, mul_zero, add_zero] at hpd ⊢
        rw [map_mul]
        exact mul_ne_zero (ih 0 hRO0 hzj0 fun h => hpd (by rw [h, zero_mul])) he1
      · rw [pderiv_eq_zero_of_notMem_varSupport hi0, zero_mul, zero_add] at hpd ⊢
        rw [map_mul]
        exact mul_ne_zero he0 (ih 1 hRO1 hzj1 fun h => hpd (by rw [h, mul_zero]))

private theorem eval_single_eq_eval_zero_of_notMem_vars {F : Type*} [CommRing F] {n : ℕ}
    {i : Fin n} {q : MvPolynomial (Fin n) F} (hq : i ∉ q.vars) :
    MvPolynomial.eval (Pi.single i (1 : F)) q = MvPolynomial.eval 0 q :=
  MvPolynomial.eval₂Hom_congr' rfl (fun k hk _ => by
    have hki : k ≠ i := fun h => hq (h ▸ hk)
    simp [Pi.single_eq_of_ne hki]) rfl

/-- Over **every** integral domain `F` (including `ZMod 2`, with no field-size hypothesis), the
`(n + 1)`-element set `oneSparseSet F n` is a hitting set for all `0`-justified read-once
formulas and their constant shifts ([ShpilkaVolkovich2015]). -/
theorem isHittingSet_oneSparseSet_zeroJustified {F : Type*} [CommRing F] [IsDomain F] {n : ℕ} :
    IsHittingSet (oneSparseSet F n)
      {p | ∃ (Φ : Formula (arithSignature F) n) (c : F),
        Φ.IsReadOnce ∧ Φ.IsZeroJustified ∧ p = Φ.arithPoly + C c} := by
  rintro p ⟨Φ, c, hRO, hzj, rfl⟩ hne
  by_cases hz : (Φ.arithPoly + C c).eval 0 ≠ 0
  · exact ⟨0, (mem_oneSparseSet_iff 0).mpr (Or.inl rfl), hz⟩
  push Not at hz
  have hnc : ∀ a : F, Φ.arithPoly ≠ C a := fun a ha => by
    rw [ha, map_add, eval_C, eval_C] at hz
    exact hne (by rw [ha, ← map_add, hz, map_zero])
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_not_const
    (degreeOf_arithPoly_le_one hRO.isSyntacticallyMultilinear) hnc
  obtain ⟨hsplit, hj0, hjpd⟩ := eq_aeval_update_zero_add_X_mul_pderiv i
    (degreeOf_arithPoly_le_one hRO.isSyntacticallyMultilinear i)
  have h0' :
      (MvPolynomial.aeval (Function.update (X (R := F)) i 0) Φ.arithPoly).eval 0 + c = 0 := by
    have hsub := congrArg (MvPolynomial.eval 0) hsplit
    rw [map_add, map_mul, eval_X, Pi.zero_apply, zero_mul, add_zero] at hsub
    rw [map_add, eval_C] at hz
    rwa [hsub] at hz
  refine ⟨Pi.single i (1 : F), (mem_oneSparseSet_iff _).mpr (Or.inr ⟨i, rfl⟩), ?_⟩
  conv_lhs => rw [hsplit]
  rw [map_add, map_add, map_mul, eval_X, eval_single_eq_eval_zero_of_notMem_vars hj0,
    eval_single_eq_eval_zero_of_notMem_vars hjpd, eval_C, Pi.single_eq_same, one_mul,
    add_right_comm, h0', zero_add]
  exact eval_zero_pderiv_ne_zero_of_isZeroJustified hRO hzj hi

end Cslib.Circuits.Arithmetic
