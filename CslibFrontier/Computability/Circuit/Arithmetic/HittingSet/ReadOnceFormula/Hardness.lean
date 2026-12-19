/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Internal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.FinCases

/-!
# All-domain hardness of representation for `X 0 * X 1 * X 2`

Proves the fixed `(n = 3, k = 2)` hardness-of-representation base case after
[ShpilkaVolkovich2015]: over every integral domain `F` (including `ZMod 2`), the degree-`3`
monomial `X 0 * X 1 * X 2` cannot be represented as the sum of two `0`-justified read-once
arithmetic formulas.

## Main results

* `Cslib.Circuits.Arithmetic.monomial_three_not_sum_two_zeroJustified`: `X 0 * X 1 * X 2` is not
  a sum of two `0`-justified read-once arithmetic formulas over any integral domain.

## References

* [A. Shpilka, I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
-/

open Finset MvPolynomial Cslib.Circuits Cslib.Circuits.ReadOnceFormula.Internal

public section

namespace Cslib.Circuits.Arithmetic

private noncomputable abbrev mOne (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1
private noncomputable abbrev mTwo (i j : Fin 3) : Fin 3 →₀ ℕ :=
  Finsupp.single i 1 + Finsupp.single j 1
private noncomputable abbrev mThree : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

private def mDeg (m : Fin 3 →₀ ℕ) : ℕ := m 0 + m 1 + m 2

private theorem ne_of_mDeg_ne {m₁ m₂ : Fin 3 →₀ ℕ} (h : mDeg m₁ ≠ mDeg m₂) : m₁ ≠ m₂ :=
  fun heq => h (congrArg mDeg heq)

private theorem mDeg_zero : mDeg 0 = 0 := rfl

private theorem mDeg_mOne (i : Fin 3) : mDeg (mOne i) = 1 := by
  fin_cases i <;> simp [mDeg]

private theorem mDeg_mTwo (i j : Fin 3) : mDeg (mTwo i j) = 2 := by
  fin_cases i <;> fin_cases j <;> simp [mDeg]

private theorem mDeg_mThree : mDeg mThree = 3 := by
  simp [mDeg]

private theorem mThree_apply (t : Fin 3) : mThree t = 1 := by
  fin_cases t <;> simp

private theorem mTwo_comm (a b : Fin 3) : mTwo a b = mTwo b a :=
  add_comm _ _

private theorem support_mTwo_subset (i j : Fin 3) : (mTwo i j).support ⊆ {i, j} :=
  Finsupp.support_add.trans (Finset.union_subset
    (Finsupp.support_single_subset.trans (by simp))
    (Finsupp.support_single_subset.trans (by simp)))

private theorem coeff_zero_ne_zero_of_eval_zero {F : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial (Fin n) F} (h : p.eval 0 ≠ 0) : p.coeff 0 ≠ 0 := by
  rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]

private theorem coeff_eq_zero_of_mem_support_notMem_vars {F : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial (Fin n) F} {k : Fin n} (hk : k ∉ p.vars)
    {m : Fin n →₀ ℕ} (hm : k ∈ m.support) : p.coeff m = 0 := by
  by_contra hc
  exact hk
    (MvPolynomial.support_subset_vars_of_mem_support (MvPolynomial.mem_support_iff.mpr hc) hm)

private theorem coeff_eq_zero_of_varSupport_eq_empty {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hem : Φ.varSupport = ∅)
    {m : Fin n →₀ ℕ} (hm : m ≠ 0) : Φ.arithPoly.coeff m = 0 := by
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hm
  exact coeff_eq_zero_of_mem_support_notMem_vars
    (fun hmem => Finset.notMem_empty k (hem ▸ arithPoly_vars_subset_varSupport _ hmem)) hk

private theorem coeff_mul_eq_of_vars_subset {F : Type*} [CommSemiring F] {n : ℕ}
    {p₁ p₂ : MvPolynomial (Fin n) F} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (hv₁ : p₁.vars ⊆ S₁) (hv₂ : p₂.vars ⊆ S₂)
    {a b : Fin n →₀ ℕ} (ha : a.support ⊆ S₁) (hb : b.support ⊆ S₂) :
    (p₁ * p₂).coeff (a + b) = p₁.coeff a * p₂.coeff b := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ (fun hnot => False.elim (hnot (by simp)))
  rintro ⟨u, v⟩ huv hne
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu : p₁.coeff u = 0
  · rw [hu, zero_mul]
  · by_cases hv : p₂.coeff v = 0
    · rw [hv, mul_zero]
    · exfalso
      have hus := (MvPolynomial.support_subset_vars_of_mem_support
        (MvPolynomial.mem_support_iff.mpr hu)).trans hv₁
      have hvs := (MvPolynomial.support_subset_vars_of_mem_support
        (MvPolynomial.mem_support_iff.mpr hv)).trans hv₂
      have hzero {f : Fin n →₀ ℕ} {T : Finset (Fin n)} (hf : f.support ⊆ T) {k : Fin n}
          (hk : k ∉ T) : f k = 0 := by
        by_contra hn
        exact hk (hf (Finsupp.mem_support_iff.mpr hn))
      have hua : u = a := Finsupp.ext fun k => by
        by_cases hk1 : k ∈ S₁
        · have hk2 := Finset.disjoint_left.mp hdisj hk1
          have hk_eq := congrFun (congrArg DFunLike.coe huv) k
          simp only [FunLike.coe_add, Pi.add_apply, hzero hvs hk2, hzero hb hk2, add_zero] at hk_eq
          exact hk_eq
        · rw [hzero hus hk1, hzero ha hk1]
      subst hua
      exact hne (Prod.ext rfl (add_left_cancel huv))

private theorem coeff_mul_zero_right {F : Type*} [CommSemiring F] {n : ℕ}
    {p₁ p₂ : MvPolynomial (Fin n) F} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (hv₁ : p₁.vars ⊆ S₁) (hv₂ : p₂.vars ⊆ S₂)
    {a : Fin n →₀ ℕ} (ha : a.support ⊆ S₁) :
    (p₁ * p₂).coeff a = p₁.coeff a * p₂.coeff 0 := by
  nth_rw 1 [← add_zero a]
  exact coeff_mul_eq_of_vars_subset hdisj hv₁ hv₂ ha (by simp)

private theorem exists_notMem_of_card_lt_three {S : Finset (Fin 3)} (hlt : S.card < 3) :
    ∃ k : Fin 3, k ∉ S := by
  by_contra hall
  push Not at hall
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hlt
  omega

private theorem exists_pair_erase_fin3 (k : Fin 3) :
    ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Finset.univ.erase k = ({i, j} : Finset (Fin 3)) := by
  fin_cases k
  · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩

private theorem coeff_mOne_ne_zero_mul_disjoint_pair {F : Type*} [CommRing F] [IsDomain F]
    {P Q : MvPolynomial (Fin 3) F} {S₀ S₁ : Finset (Fin 3)} {i j : Fin 3} (hij : i ≠ j)
    (hdisj : Disjoint S₀ S₁) (hsub : S₀ ∪ S₁ ⊆ {i, j})
    (h0 : S₀ ≠ ∅) (h1 : S₁ ≠ ∅) (hv₀ : P.vars ⊆ S₀) (hv₁ : Q.vars ⊆ S₁)
    (hP0 : P.coeff 0 ≠ 0) (hQ0 : Q.coeff 0 ≠ 0) (hne : (P * Q).coeff (mTwo i j) ≠ 0) :
    (P * Q).coeff (mOne i) ≠ 0 ∧ (P * Q).coeff (mOne j) ≠ 0 := by
  have hc01 : S₀.card = 1 ∧ S₁.card = 1 := by
    have hne0 := Finset.ne_empty_iff_nonempty.mp h0
    have hne1 := Finset.ne_empty_iff_nonempty.mp h1
    finset_card
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hc01.1
  obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hc01.2
  have hu₀_mem : u₀ ∈ ({i, j} : Finset (Fin 3)) :=
    hsub (Finset.mem_union_left _ (hu₀ ▸ Finset.mem_singleton_self _))
  have hu₁_mem : u₁ ∈ ({i, j} : Finset (Fin 3)) :=
    hsub (Finset.mem_union_right _ (hu₁ ▸ Finset.mem_singleton_self _))
  have hu_ne : u₀ ≠ u₁ := fun h => by
    subst h
    exact Finset.disjoint_left.mp hdisj
      (hu₀ ▸ Finset.mem_singleton_self _) (hu₁ ▸ Finset.mem_singleton_self _)
  have hsplit_pair : (u₀ = i ∧ u₁ = j) ∨ (u₀ = j ∧ u₁ = i) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_mem hu₁_mem
    omega
  have hstep {A B : MvPolynomial (Fin 3) F} (hAv : A.vars ⊆ {i}) (hBv : B.vars ⊆ {j})
      (hA0 : A.coeff 0 ≠ 0) (hB0 : B.coeff 0 ≠ 0) (hm2 : (A * B).coeff (mTwo i j) ≠ 0) :
      (A * B).coeff (mOne i) ≠ 0 ∧ (A * B).coeff (mOne j) ≠ 0 := by
    have hdj := Finset.disjoint_singleton.mpr hij
    rw [coeff_mul_eq_of_vars_subset hdj hAv hBv Finsupp.support_single_subset
      Finsupp.support_single_subset] at hm2
    rw [coeff_mul_zero_right hdj hAv hBv Finsupp.support_single_subset, mul_comm A B,
      coeff_mul_zero_right hdj.symm hBv hAv Finsupp.support_single_subset]
    exact ⟨mul_ne_zero (fun h => hm2 (by rw [h, zero_mul])) hB0,
      mul_ne_zero (fun h => hm2 (by rw [h, mul_zero])) hA0⟩
  rcases hsplit_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hstep (hv₀.trans hu₀.subset) (hv₁.trans hu₁.subset) hP0 hQ0 hne
  · rw [mul_comm] at hne ⊢
    exact hstep (hv₁.trans hu₁.subset) (hv₀.trans hu₀.subset) hQ0 hP0 hne

private theorem coeff_mTwo_eq_zero_of_card_varSupport_eq_one {F : Type*} [CommRing F]
    {Ψ : Formula (arithSignature F) 3} {i j : Fin 3} (hij : i ≠ j) (hcΨ : Ψ.varSupport.card = 1) :
    Ψ.arithPoly.coeff (mTwo i j) = 0 := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcΨ
  by_cases hui : i = u
  · refine coeff_eq_zero_of_mem_support_notMem_vars (k := j) (fun hm => ?_) (by simp)
    have hj := Finset.mem_singleton.mp (hu ▸ arithPoly_vars_subset_varSupport _ hm)
    exact hij (hui.trans hj.symm)
  · refine coeff_eq_zero_of_mem_support_notMem_vars (k := i) (fun hm => ?_) (by simp)
    exact hui (Finset.mem_singleton.mp (hu ▸ arithPoly_vars_subset_varSupport _ hm))

private theorem coeff_mOne_ne_zero_add_empty_left {F : Type*} [CommRing F]
    {i j : Fin 3} {Ψ₀ Ψ₁ : Formula (arithSignature F) 3} (hem : Ψ₀.varSupport = ∅)
    (hsum : (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mTwo i j) ≠ 0)
    (hrec : Ψ₁.arithPoly.coeff (mTwo i j) ≠ 0 →
      Ψ₁.arithPoly.coeff (mOne i) ≠ 0 ∧ Ψ₁.arithPoly.coeff (mOne j) ≠ 0) :
    (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mOne i) ≠ 0 ∧
      (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mOne j) ≠ 0 := by
  have hm2 : mTwo i j ≠ 0 := ne_of_mDeg_ne (by simp [mDeg_mTwo, mDeg_zero])
  have hm1 (x : Fin 3) : mOne x ≠ 0 := ne_of_mDeg_ne (by simp [mDeg_mOne, mDeg_zero])
  simp only [AddMonoidAlgebra.coeff_add, add_apply,
    coeff_eq_zero_of_varSupport_eq_empty hem hm2,
    coeff_eq_zero_of_varSupport_eq_empty hem (hm1 i),
    coeff_eq_zero_of_varSupport_eq_empty hem (hm1 j), zero_add] at hsum ⊢
  exact hrec hsum

private theorem coeff_mOne_ne_zero_mul_empty_left {F : Type*} [CommRing F] [IsDomain F]
    {i j : Fin 3} {Ψ₀ Ψ₁ : Formula (arithSignature F) 3} (hem : Ψ₀.varSupport = ∅)
    (hc₀ : Ψ₀.arithPoly.coeff 0 ≠ 0) (hprod : (Ψ₀.arithPoly * Ψ₁.arithPoly).coeff (mTwo i j) ≠ 0)
    (hrec : Ψ₁.arithPoly.coeff (mTwo i j) ≠ 0 →
      Ψ₁.arithPoly.coeff (mOne i) ≠ 0 ∧ Ψ₁.arithPoly.coeff (mOne j) ≠ 0) :
    (Ψ₀.arithPoly * Ψ₁.arithPoly).coeff (mOne i) ≠ 0 ∧
      (Ψ₀.arithPoly * Ψ₁.arithPoly).coeff (mOne j) ≠ 0 := by
  have ha := arithPoly_eq_C_of_varSupport_eq_empty hem
  rw [ha, MvPolynomial.coeff_C_mul] at hprod
  rw [ha, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  obtain ⟨hi1, hj1⟩ := hrec fun h => hprod (by rw [h, mul_zero])
  exact ⟨mul_ne_zero hc₀ hi1, mul_ne_zero hc₀ hj1⟩

private theorem coeff_mOne_ne_zero_of_vars_subset_pair {F : Type*} [CommRing F] [IsDomain F]
    {Φ : Formula (arithSignature F) 3} (hRO : Φ.IsReadOnce) (hzj : Φ.IsZeroJustified) :
    ∀ {i j : Fin 3}, i ≠ j → Φ.varSupport ⊆ {i, j} →
      Φ.arithPoly.coeff (mTwo i j) ≠ 0 →
      Φ.arithPoly.coeff (mOne i) ≠ 0 ∧ Φ.arithPoly.coeff (mOne j) ≠ 0 := by
  induction Φ with
  | input k =>
    intro i j _ _ hne
    rw [Formula.arithPoly_input, MvPolynomial.X, MvPolynomial.coeff_monomial,
      ite_eq_right (ne_of_mDeg_ne (by simp [mDeg_mOne, mDeg_mTwo])).symm] at hne
    exact absurd rfl hne
  | gate op args ih =>
    cases op with
    | const _ =>
      intro i j _ _ hne
      rw [Formula.arithPoly_const, MvPolynomial.C_apply, MvPolynomial.coeff_monomial,
        ite_eq_right (ne_of_mDeg_ne (by simp [mDeg_mTwo, mDeg_zero]))] at hne
      exact absurd rfl hne
    | add =>
      intro i j hij hsub hne
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rcases isZeroJustified_gate_add_iff.mp hzj with ⟨hzj0, hzj1⟩
      rw [varSupport_gate_add] at hsub
      rw [Formula.arithPoly_add] at hne ⊢
      by_cases h0 : (args 0).varSupport = ∅
      · exact coeff_mOne_ne_zero_add_empty_left h0 hne
          (ih 1 hRO1 hzj1 hij (Finset.subset_union_right.trans hsub))
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [add_comm] at hne ⊢
          exact coeff_mOne_ne_zero_add_empty_left h1 hne
            (ih 0 hRO0 hzj0 hij (Finset.subset_union_left.trans hsub))
        · exfalso
          have hc01 : (args 0).varSupport.card = 1 ∧ (args 1).varSupport.card = 1 := by
            have hne0 := Finset.ne_empty_iff_nonempty.mp h0
            have hne1 := Finset.ne_empty_iff_nonempty.mp h1
            finset_card
          rw [AddMonoidAlgebra.coeff_add, add_apply,
            coeff_mTwo_eq_zero_of_card_varSupport_eq_one hij hc01.1,
            coeff_mTwo_eq_zero_of_card_varSupport_eq_one hij hc01.2, add_zero] at hne
          exact hne rfl
    | mul =>
      intro i j hij hsub hne
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rcases isZeroJustified_gate_mul_iff.mp hzj with ⟨he0, he1, hzj0, hzj1⟩
      rw [varSupport_gate_mul] at hsub
      rw [Formula.arithPoly_mul] at hne ⊢
      by_cases h0 : (args 0).varSupport = ∅
      · exact coeff_mOne_ne_zero_mul_empty_left h0 (coeff_zero_ne_zero_of_eval_zero he0) hne
          (ih 1 hRO1 hzj1 hij (Finset.subset_union_right.trans hsub))
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [mul_comm] at hne ⊢
          exact coeff_mOne_ne_zero_mul_empty_left h1 (coeff_zero_ne_zero_of_eval_zero he1) hne
            (ih 0 hRO0 hzj0 hij (Finset.subset_union_left.trans hsub))
        · exact coeff_mOne_ne_zero_mul_disjoint_pair hij hdisj hsub h0 h1
            (arithPoly_vars_subset_varSupport _) (arithPoly_vars_subset_varSupport _)
            (coeff_zero_ne_zero_of_eval_zero he0) (coeff_zero_ne_zero_of_eval_zero he1) hne

private def GoodAt {F : Type*} [CommSemiring F] (P : MvPolynomial (Fin 3) F) (x : Fin 3) : Prop :=
  P.coeff (mOne x) ≠ 0 ∧
    ∀ y z : Fin 3, y ≠ x → z ≠ x → y ≠ z →
      P.coeff (mTwo x y) * P.coeff (mTwo x z) = P.coeff (mOne x) * P.coeff mThree

private def Fin3Dichotomy {F : Type*} [CommSemiring F] (P : MvPolynomial (Fin 3) F) : Prop :=
  (P.coeff mThree = 0 ∧ ∃ u v : Fin 3, u ≠ v ∧ P.coeff (mTwo u v) = 0) ∨
  (P.coeff mThree ≠ 0 ∧
    (∀ u v : Fin 3, u ≠ v → P.coeff (mTwo u v) ≠ 0) ∧
    ∃ i j : Fin 3, i ≠ j ∧ GoodAt P i ∧ GoodAt P j)

private theorem goodAt_C_mul {F : Type*} [CommRing F] [IsDomain F]
    {P : MvPolynomial (Fin 3) F} {a : F} (ha : a ≠ 0) {x : Fin 3} (h : GoodAt P x) :
    GoodAt (C a * P) x := by
  refine ⟨?_, fun y z hyx hzx hyz => ?_⟩
  · rw [MvPolynomial.coeff_C_mul]
    exact mul_ne_zero ha h.1
  · simp only [MvPolynomial.coeff_C_mul]
    have heq := h.2 y z hyx hzx hyz
    calc a * P.coeff (mTwo x y) * (a * P.coeff (mTwo x z))
        = a * a * (P.coeff (mTwo x y) * P.coeff (mTwo x z)) := by ring
      _ = a * a * (P.coeff (mOne x) * P.coeff mThree) := by rw [heq]
      _ = a * P.coeff (mOne x) * (a * P.coeff mThree) := by ring

private theorem fin3Dichotomy_of_exists_notMem_vars {F : Type*} [CommSemiring F]
    {p : MvPolynomial (Fin 3) F} {k : Fin 3} (hk : k ∉ p.vars) : Fin3Dichotomy p := by
  left
  obtain ⟨u, _, _, huk, _, _⟩ := exists_pair_erase_fin3 k
  exact ⟨coeff_eq_zero_of_mem_support_notMem_vars hk (by fin_cases k <;> simp),
    k, u, huk.symm, coeff_eq_zero_of_mem_support_notMem_vars hk (by simp)⟩

private theorem fin3Dichotomy_add_empty {F : Type*} [CommRing F]
    {Ψ₀ Ψ₁ : Formula (arithSignature F) 3} (hem : Ψ₀.varSupport = ∅)
    (ih₁ : Fin3Dichotomy Ψ₁.arithPoly) : Fin3Dichotomy (Ψ₀.arithPoly + Ψ₁.arithPoly) := by
  have hadd {m : Fin 3 →₀ ℕ} (hm : m ≠ 0) :
      (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff m = Ψ₁.arithPoly.coeff m := by
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_eq_zero_of_varSupport_eq_empty hem hm,
      zero_add]
  have hm3_ne : mThree ≠ 0 := ne_of_mDeg_ne (by simp [mDeg_mThree, mDeg_zero])
  have hm2_ne (u v : Fin 3) : mTwo u v ≠ 0 := ne_of_mDeg_ne (by simp [mDeg_mTwo, mDeg_zero])
  have hm1_ne (x : Fin 3) : mOne x ≠ 0 := ne_of_mDeg_ne (by simp [mDeg_mOne, mDeg_zero])
  have hgood {x : Fin 3} (hx : GoodAt Ψ₁.arithPoly x) : GoodAt (Ψ₀.arithPoly + Ψ₁.arithPoly) x := by
    refine ⟨(hadd (hm1_ne x)).symm ▸ hx.1, fun y z hyx hzx hyz => ?_⟩
    rw [hadd (hm2_ne x y), hadd (hm2_ne x z), hadd (hm1_ne x), hadd hm3_ne]
    exact hx.2 y z hyx hzx hyz
  rcases ih₁ with ⟨hm3, u, v, huv, hm2⟩ | ⟨hm3, hm2, i, j, hij, hi, hj⟩
  · exact Or.inl ⟨by rwa [hadd hm3_ne], u, v, huv, by rwa [hadd (hm2_ne u v)]⟩
  · exact Or.inr ⟨by rwa [hadd hm3_ne], fun u v huv => (hadd (hm2_ne u v)).symm ▸ hm2 u v huv,
      i, j, hij, hgood hi, hgood hj⟩

private theorem fin3Dichotomy_add_nonempty {F : Type*} [CommRing F]
    {Φ₀ Φ₁ : Formula (arithSignature F) 3} (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport)
    (h0 : Φ₀.varSupport ≠ ∅) (h1 : Φ₁.varSupport ≠ ∅) :
    Fin3Dichotomy (Φ₀.arithPoly + Φ₁.arithPoly) := by
  left
  have hmiss {Ψ : Formula (arithSignature F) 3} (hlt : Ψ.varSupport.card < 3) :
      Ψ.arithPoly.coeff mThree = 0 := by
    obtain ⟨k, hk⟩ := exists_notMem_of_card_lt_three hlt
    exact coeff_eq_zero_of_mem_support_notMem_vars
      (fun hm => hk (arithPoly_vars_subset_varSupport _ hm)) (by fin_cases k <;> simp)
  have hne0 := Finset.ne_empty_iff_nonempty.mp h0
  have hne1 := Finset.ne_empty_iff_nonempty.mp h1
  have hlt0 : Φ₀.varSupport.card < 3 := by finset_card
  have hlt1 : Φ₁.varSupport.card < 3 := by finset_card
  have hone : Φ₀.varSupport.card = 1 ∨ Φ₁.varSupport.card = 1 := by finset_card
  refine ⟨by rw [AddMonoidAlgebra.coeff_add, add_apply, hmiss hlt0, hmiss hlt1, add_zero], ?_⟩
  have hm2_of_disj_one {Ψ₀ Ψ₁ : Formula (arithSignature F) 3}
      (hd : Disjoint Ψ₀.varSupport Ψ₁.varSupport) (hc1 : Ψ₁.varSupport.card = 1) :
      ∃ u v : Fin 3, u ≠ v ∧ (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mTwo u v) = 0 := by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨u, _, _, huk, _, _⟩ := exists_pair_erase_fin3 k
    refine ⟨k, u, huk.symm, ?_⟩
    rw [AddMonoidAlgebra.coeff_add, add_apply,
      coeff_eq_zero_of_mem_support_notMem_vars
        (fun hm => Finset.disjoint_right.mp hd (hk ▸ Finset.mem_singleton_self _)
          (arithPoly_vars_subset_varSupport _ hm)) (by simp),
      coeff_eq_zero_of_mem_support_notMem_vars
        (fun hm => huk (Finset.mem_singleton.mp (hk ▸ arithPoly_vars_subset_varSupport _ hm)))
        (by simp), add_zero]
  rcases hone with hc0 | hc1
  · simpa only [add_comm Φ₀.arithPoly] using hm2_of_disj_one hdisj.symm hc0
  · exact hm2_of_disj_one hdisj hc1

private theorem fin3Dichotomy_mul_empty {F : Type*} [CommRing F] [IsDomain F]
    {Ψ₀ Ψ₁ : Formula (arithSignature F) 3} (hem : Ψ₀.varSupport = ∅)
    (heΨ₀ : Ψ₀.arithPoly.eval 0 ≠ 0) (ih₁ : Fin3Dichotomy Ψ₁.arithPoly) :
    Fin3Dichotomy (Ψ₀.arithPoly * Ψ₁.arithPoly) := by
  have ha0 := coeff_zero_ne_zero_of_eval_zero heΨ₀
  rw [arithPoly_eq_C_of_varSupport_eq_empty hem]
  rcases ih₁ with ⟨hm3, u, v, huv, hm2⟩ | ⟨hm3, hm2, i, j, hij, hi, hj⟩
  · exact Or.inl ⟨by rw [MvPolynomial.coeff_C_mul, hm3, mul_zero],
      u, v, huv, by rw [MvPolynomial.coeff_C_mul, hm2, mul_zero]⟩
  · right
    refine ⟨?_, fun u v huv => ?_, i, j, hij, goodAt_C_mul ha0 hi, goodAt_C_mul ha0 hj⟩
    · rw [MvPolynomial.coeff_C_mul]
      exact mul_ne_zero ha0 hm3
    · rw [MvPolynomial.coeff_C_mul]
      exact mul_ne_zero ha0 (hm2 u v huv)

private theorem goodAt_of_pair_triple_eq {F : Type*} [CommRing F]
    {R : MvPolynomial (Fin 3) F} {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : R.coeff (mOne a) ≠ 0)
    (hid : R.coeff (mTwo a b) * R.coeff (mTwo a c) = R.coeff (mOne a) * R.coeff mThree) :
    GoodAt R a := by
  refine ⟨h1, fun y z hya hza hyz => ?_⟩
  have hyz_eq : (y = b ∧ z = c) ∨ (y = c ∧ z = b) := by omega
  rcases hyz_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hid
  · rw [mul_comm, hid]

private theorem fin3_forall_mTwo_ne_zero {F : Type*} [CommSemiring F] {P : MvPolynomial (Fin 3) F}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij_ne : P.coeff (mTwo i j) ≠ 0) (hik_ne : P.coeff (mTwo i k) ≠ 0)
    (hjk_ne : P.coeff (mTwo j k) ≠ 0) :
    ∀ u v : Fin 3, u ≠ v → P.coeff (mTwo u v) ≠ 0 := by
  intro u v huv
  have hcases : (u = i ∧ v = j) ∨ (u = i ∧ v = k) ∨ (u = j ∧ v = i) ∨
      (u = j ∧ v = k) ∨ (u = k ∧ v = i) ∨ (u = k ∧ v = j) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hij_ne
  · exact hik_ne
  · rwa [mTwo_comm]
  · exact hjk_ne
  · rwa [mTwo_comm]
  · rwa [mTwo_comm]

private theorem fin3Dichotomy_mul_two_one {F : Type*} [CommRing F] [IsDomain F]
    {Ψ₁ Ψ₂ : Formula (arithSignature F) 3} (hd : Disjoint Ψ₁.varSupport Ψ₂.varSupport)
    (hRO₁ : Ψ₁.IsReadOnce) (hzj₁ : Ψ₁.IsZeroJustified) (he₂ : Ψ₂.arithPoly.eval 0 ≠ 0)
    (hc₁ : Ψ₁.varSupport.card = 2) (hc₂ : Ψ₂.varSupport.card = 1) :
    Fin3Dichotomy (Ψ₁.arithPoly * Ψ₂.arithPoly) := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc₂
  obtain ⟨i, j, hij, hik, hjk, hpair_eq⟩ := exists_pair_erase_fin3 k
  have hS₁_eq : Ψ₁.varSupport = {i, j} := by
    rw [← hpair_eq]
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr
      ⟨fun h => Finset.disjoint_left.mp hd hx (hk ▸ h ▸ Finset.mem_singleton_self _),
        Finset.mem_univ _⟩) ?_
    rw [hc₁, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hv₁ : Ψ₁.arithPoly.vars ⊆ ({i, j} : Finset (Fin 3)) :=
    (arithPoly_vars_subset_varSupport _).trans hS₁_eq.subset
  have hv₂ : Ψ₂.arithPoly.vars ⊆ ({k} : Finset (Fin 3)) :=
    (arithPoly_vars_subset_varSupport _).trans hk.subset
  have hdij_k : Disjoint ({i, j} : Finset (Fin 3)) {k} :=
    Finset.disjoint_singleton_right.mpr (by simp [hik.symm, hjk.symm])
  have hc2_0 := coeff_zero_ne_zero_of_eval_zero he₂
  have hm3_split : mThree = mTwo i j + mOne k := Finsupp.ext fun t => by
    rw [mThree_apply t, add_apply]
    have ht : t = i ∨ t = j ∨ t = k := by omega
    rcases ht with rfl | rfl | rfl <;>
      simp [hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
  have hm3_eq : (Ψ₁.arithPoly * Ψ₂.arithPoly).coeff mThree =
      Ψ₁.arithPoly.coeff (mTwo i j) * Ψ₂.arithPoly.coeff (mOne k) :=
    hm3_split ▸ coeff_mul_eq_of_vars_subset hdij_k hv₁ hv₂ (support_mTwo_subset i j)
      Finsupp.support_single_subset
  have hm2_ij := coeff_mul_zero_right hdij_k hv₁ hv₂ (support_mTwo_subset i j)
  have hm1_i := coeff_mul_zero_right hdij_k hv₁ hv₂ (a := mOne i)
    (Finsupp.support_single_subset.trans (by simp))
  have hm1_j := coeff_mul_zero_right hdij_k hv₁ hv₂ (a := mOne j)
    (Finsupp.support_single_subset.trans (by simp))
  have hm2_ik := coeff_mul_eq_of_vars_subset hdij_k hv₁ hv₂ (a := mOne i) (b := mOne k)
    (Finsupp.support_single_subset.trans (by simp)) Finsupp.support_single_subset
  have hm2_jk := coeff_mul_eq_of_vars_subset hdij_k hv₁ hv₂ (a := mOne j) (b := mOne k)
    (Finsupp.support_single_subset.trans (by simp)) Finsupp.support_single_subset
  by_cases hm3_zero : (Ψ₁.arithPoly * Ψ₂.arithPoly).coeff mThree = 0
  · left
    refine ⟨hm3_zero, ?_⟩
    rw [hm3_eq, mul_eq_zero] at hm3_zero
    rcases hm3_zero with hP₁ | hP₂
    · exact ⟨i, j, hij, by rw [hm2_ij, hP₁, zero_mul]⟩
    · exact ⟨i, k, hik, by rw [hm2_ik, hP₂, mul_zero]⟩
  · right
    have hP₁ : Ψ₁.arithPoly.coeff (mTwo i j) ≠ 0 := fun h => hm3_zero (by rw [hm3_eq, h, zero_mul])
    have hP₂ : Ψ₂.arithPoly.coeff (mOne k) ≠ 0 := fun h => hm3_zero (by rw [hm3_eq, h, mul_zero])
    obtain ⟨hmi, hmj⟩ := coeff_mOne_ne_zero_of_vars_subset_pair hRO₁ hzj₁ hij hS₁_eq.subset hP₁
    exact ⟨hm3_zero,
      fin3_forall_mTwo_ne_zero hij hik hjk (hm2_ij.symm ▸ mul_ne_zero hP₁ hc2_0)
        (hm2_ik.symm ▸ mul_ne_zero hmi hP₂) (hm2_jk.symm ▸ mul_ne_zero hmj hP₂),
      i, j, hij,
      goodAt_of_pair_triple_eq hij hik hjk (hm1_i ▸ mul_ne_zero hmi hc2_0) (by
        rw [hm2_ij, hm2_ik, hm1_i, hm3_eq]
        ring),
      goodAt_of_pair_triple_eq hij.symm hjk hik (hm1_j ▸ mul_ne_zero hmj hc2_0) (by
        rw [mTwo_comm j i, hm2_ij, hm2_jk, hm1_j, hm3_eq]
        ring)⟩

private theorem zeroJustified_fin3_dichotomy {F : Type*} [CommRing F] [IsDomain F]
    (Φ : Formula (arithSignature F) 3) (hRO : Φ.IsReadOnce) (hzj : Φ.IsZeroJustified) :
    Fin3Dichotomy Φ.arithPoly := by
  induction Φ with
  | input k =>
    obtain ⟨u, _, _, huk, _, _⟩ := exists_pair_erase_fin3 k
    exact fin3Dichotomy_of_exists_notMem_vars fun hm =>
      huk (Finset.mem_singleton.mp (MvPolynomial.vars_X_subset hm))
  | gate op args ih =>
    cases op with
    | const _ =>
      exact fin3Dichotomy_of_exists_notMem_vars (k := 0) (by simp [Formula.arithPoly_const])
    | add =>
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rcases isZeroJustified_gate_add_iff.mp hzj with ⟨hzj0, hzj1⟩
      rw [Formula.arithPoly_add]
      by_cases h0 : (args 0).varSupport = ∅
      · exact fin3Dichotomy_add_empty h0 (ih 1 hRO1 hzj1)
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [add_comm]
          exact fin3Dichotomy_add_empty h1 (ih 0 hRO0 hzj0)
        · exact fin3Dichotomy_add_nonempty hdisj h0 h1
    | mul =>
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rcases isZeroJustified_gate_mul_iff.mp hzj with ⟨he0, he1, hzj0, hzj1⟩
      rw [Formula.arithPoly_mul]
      by_cases h0 : (args 0).varSupport = ∅
      · exact fin3Dichotomy_mul_empty h0 he0 (ih 1 hRO1 hzj1)
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [mul_comm]
          exact fin3Dichotomy_mul_empty h1 he1 (ih 0 hRO0 hzj0)
        · by_cases hlt3 : (args 0).varSupport.card + (args 1).varSupport.card < 3
          · have hu_lt : ((args 0).varSupport ∪ (args 1).varSupport).card < 3 := by
              rwa [Finset.card_union_of_disjoint hdisj]
            obtain ⟨k, hk⟩ := exists_notMem_of_card_lt_three hu_lt
            exact fin3Dichotomy_of_exists_notMem_vars fun hm => by
              rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h0v | h1v
              · exact hk (Finset.mem_union_left _ (arithPoly_vars_subset_varSupport _ h0v))
              · exact hk (Finset.mem_union_right _ (arithPoly_vars_subset_varSupport _ h1v))
          · have hc_cases : ((args 0).varSupport.card = 2 ∧ (args 1).varSupport.card = 1) ∨
                ((args 0).varSupport.card = 1 ∧ (args 1).varSupport.card = 2) := by
              have hne0 := Finset.ne_empty_iff_nonempty.mp h0
              have hne1 := Finset.ne_empty_iff_nonempty.mp h1
              finset_card
            rcases hc_cases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
            · exact fin3Dichotomy_mul_two_one hdisj hRO0 hzj0 he1 hc0 hc1
            · rw [mul_comm]
              exact fin3Dichotomy_mul_two_one hdisj.symm hRO1 hzj1 he0 hc1 hc0

/-- **Fixed `(n = 3, k = 2)` hardness-of-representation base case after [ShpilkaVolkovich2015]**
(does not prove the general `k`-summand asymptotic hardness-of-representation theorem): over
**every** integral domain `F` (including `ZMod 2`), the degree-`3`
monomial `X 0 * X 1 * X 2` cannot be represented as the sum of two `0`-justified read-once
arithmetic formulas. -/
theorem monomial_three_not_sum_two_zeroJustified {F : Type*} [CommRing F] [IsDomain F]
    (Φ₁ Φ₂ : Formula (arithSignature F) 3)
    (hRO₁ : Φ₁.IsReadOnce) (hRO₂ : Φ₂.IsReadOnce)
    (hzj₁ : Φ₁.IsZeroJustified) (hzj₂ : Φ₂.IsZeroJustified) :
    Φ₁.arithPoly + Φ₂.arithPoly ≠ X 0 * X 1 * X 2 := by
  intro heq
  have hcoeff (m : Fin 3 →₀ ℕ) :
      Φ₁.arithPoly.coeff m + Φ₂.arithPoly.coeff m = if m = mThree then 1 else 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff m) heq
    have hm3 : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) F) = monomial mThree 1 := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rwa [AddMonoidAlgebra.coeff_add, add_apply, hm3, MvPolynomial.coeff_monomial] at h
  have hm3_sum : Φ₁.arithPoly.coeff mThree + Φ₂.arithPoly.coeff mThree = 1 := by
    simpa using hcoeff mThree
  have hm2_sum (u v : Fin 3) :
      Φ₁.arithPoly.coeff (mTwo u v) + Φ₂.arithPoly.coeff (mTwo u v) = 0 := by
    simpa [ne_of_mDeg_ne (by simp [mDeg_mTwo, mDeg_mThree] : mDeg (mTwo u v) ≠ mDeg mThree)] using
      hcoeff (mTwo u v)
  have hm1_sum (x : Fin 3) :
      Φ₁.arithPoly.coeff (mOne x) + Φ₂.arithPoly.coeff (mOne x) = 0 := by
    simpa [ne_of_mDeg_ne (by simp [mDeg_mOne, mDeg_mThree] : mDeg (mOne x) ≠ mDeg mThree)] using
      hcoeff (mOne x)
  rcases zeroJustified_fin3_dichotomy Φ₁ hRO₁ hzj₁ with
    ⟨hz₁, u, v, huv, hm2₁⟩ | ⟨_, hall₁, i₁, j₁, hij₁, hg₁i, hg₁j⟩ <;>
  rcases zeroJustified_fin3_dichotomy Φ₂ hRO₂ hzj₂ with
    ⟨hz₂, u', v', huv', hm2₂⟩ | ⟨_, hall₂, i₂, j₂, hij₂, hg₂i, hg₂j⟩
  · rw [hz₁, hz₂, add_zero] at hm3_sum
    exact zero_ne_one hm3_sum
  · exact hall₂ u v huv (by simpa [hm2₁] using hm2_sum u v)
  · exact hall₁ u' v' huv' (by simpa [hm2₂] using hm2_sum u' v')
  · have hcommon : ∃ x : Fin 3, (x = i₁ ∨ x = j₁) ∧ (x = i₂ ∨ x = j₂) := by
      by_cases h : i₁ = i₂ ∨ i₁ = j₂
      · exact ⟨i₁, Or.inl rfl, h⟩
      · exact ⟨j₁, Or.inr rfl, by omega⟩
    obtain ⟨x, hx₁, hx₂⟩ := hcommon
    have hgx₁ : GoodAt Φ₁.arithPoly x := by rcases hx₁ with rfl | rfl <;> assumption
    have hgx₂ : GoodAt Φ₂.arithPoly x := by rcases hx₂ with rfl | rfl <;> assumption
    obtain ⟨y, z, hyz, hyx, hzx, _⟩ := exists_pair_erase_fin3 x
    have hid₁ := hgx₁.2 y z hyx hzx hyz
    have hid₂ := hgx₂.2 y z hyx hzx hyz
    rw [eq_neg_of_add_eq_zero_right (hm2_sum x y), eq_neg_of_add_eq_zero_right (hm2_sum x z),
      eq_neg_of_add_eq_zero_right (hm1_sum x), eq_sub_of_add_eq' hm3_sum, neg_mul_neg, hid₁] at hid₂
    have hcancel := mul_left_cancel₀ hgx₁.1 (show
      Φ₁.arithPoly.coeff (mOne x) * Φ₁.arithPoly.coeff mThree =
        Φ₁.arithPoly.coeff (mOne x) * (Φ₁.arithPoly.coeff mThree - 1) by
          rw [hid₂]
          ring)
    exact one_ne_zero (α := F)
      (by simpa using congrArg (fun t : F => Φ₁.arithPoly.coeff mThree - t) hcancel)

end Cslib.Circuits.Arithmetic
