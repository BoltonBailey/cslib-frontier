/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.HyperplaneCovers
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tight Punctured Hyperplane Covers and Bruen / Brouwer–Schrijver Blocking Sets

Certifies sharpness of `bruen_punctured_hyperplane_cover` at `t = 1` and `t = 2` with genuine
pairwise-distinct affine hyperplanes, and derives the Brouwer–Schrijver (1978) / Bruen (1992)
point-set `t`-fold `AG(n, q)` affine blocking-set bound together with its tight `t = 1` coordinate-
axes witness.

## Main results

* `Cslib.CombinatorialNullstellensatz.exists_tight_punctured_hyperplane_cover_one_and_two`:
  tight distinct-hyperplane punctured-origin `t`-cover witnesses at `t = 1, 2`.
* `Cslib.CombinatorialNullstellensatz.bruen_brouwerSchrijver_blocking_set`: Brouwer–Schrijver
  (1978) / Bruen (1992) point-set `t`-fold `AG(n, q)` blocking-set bound.
* `Cslib.CombinatorialNullstellensatz.exists_tight_brouwerSchrijver_blocking_set`: tight `t = 1`
  coordinate-axes `AG(n, q)` blocking set of size `n * (q - 1) + 1`.
-/

public section

namespace Cslib.CombinatorialNullstellensatz

open Finset
open scoped BigOperators

private noncomputable def equivNonzero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fin (Fintype.card F - 1) ≃ {c : F // c ∈ Finset.univ.erase (0 : F)} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ])).symm

private theorem coord_hyperplane_eq {F : Type*} [Field F] {n : ℕ}
    {i₁ i₂ : Fin n} {c₁ c₂ : F} (hc₂ : c₂ ≠ 0)
    (hset : {x : Fin n → F | x i₁ = c₁} = {x : Fin n → F | x i₂ = c₂}) :
    i₁ = i₂ ∧ c₁ = c₂ := by
  have h1 : (Pi.single i₁ c₁ : Fin n → F) i₂ = c₂ :=
    (Set.ext_iff.mp hset (Pi.single i₁ c₁)).mp (by simp)
  have hi : i₁ = i₂ := by
    by_contra hne
    rw [Pi.single_eq_of_ne (Ne.symm hne)] at h1
    exact hc₂ h1.symm
  subst hi
  rw [Pi.single_eq_same] at h1
  exact ⟨rfl, h1⟩

private theorem coord_ne_sum_hyperplane {F : Type*} [Field F] {n : ℕ}
    (hn2 : 2 ≤ n) (i : Fin n) (c₁ c₂ : F) :
    {x : Fin n → F | x i = c₁} ≠ {x : Fin n → F | (∑ k : Fin n, x k) = c₂} := by
  intro heq
  have hiff : ∀ x : Fin n → F, x i = c₁ ↔ (∑ k : Fin n, x k) = c₂ := fun x =>
    Set.ext_iff.mp heq x
  have ⟨i', hi'⟩ : ∃ i' : Fin n, i' ≠ i :=
    Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  have h1 := (hiff (Pi.single i c₁)).mp (by simp)
  have h2 := (hiff (Pi.single i c₁ + Pi.single i' 1)).mp (by
    simp [Pi.single_eq_of_ne (Ne.symm hi')])
  simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single'] at h1 h2
  have h10 : (1 : F) = 0 := add_left_cancel (by rw [h2, h1, add_zero])
  exact one_ne_zero h10

private theorem tight_punctured_cover_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} :
    ∃ (coeff : Fin (n * (Fintype.card F - 1)) → Fin n → F)
      (rhs : Fin (n * (Fintype.card F - 1)) → F),
      Function.Injective (fun j => {x : Fin n → F | (∑ i, coeff j i * x i) = rhs j}) ∧
      (∀ j, coeff j ≠ 0) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin n → F, x ≠ 0 → 1 ≤ (univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card :=
  by
  let eNZ := equivNonzero F
  have heNZ_ne : ∀ c, (eNZ c).val ≠ 0 := fun c => (Finset.mem_erase.mp (eNZ c).property).1
  let e₁ : Fin n × Fin (Fintype.card F - 1) ≃ Fin (n * (Fintype.card F - 1)) := finProdFinEquiv
  let coeff₁ : Fin (n * (Fintype.card F - 1)) → Fin n → F :=
    fun j => Pi.single (e₁.symm j).1 (1 : F)
  let rhs₁ : Fin (n * (Fintype.card F - 1)) → F := fun j => (eNZ (e₁.symm j).2).val
  refine ⟨coeff₁, rhs₁, ?_,
    fun j h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [coeff₁] using congrFun h (e₁.symm j).1),
    fun j => heNZ_ne _, ?_⟩
  · intro j₁ j₂ hset
    have hset' : {x : Fin n → F | x (e₁.symm j₁).1 = rhs₁ j₁} =
        {x : Fin n → F | x (e₁.symm j₂).1 = rhs₁ j₂} := by
      ext x
      simpa only [Set.mem_ofPred_eq, coeff₁, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] using Set.ext_iff.mp hset x
    obtain ⟨hfst, hr⟩ := coord_hyperplane_eq (heNZ_ne (e₁.symm j₂).2) hset'
    exact e₁.symm.injective (Prod.ext hfst (eNZ.injective (Subtype.ext hr)))
  · intro x hx
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    let j₀ := e₁ (i₀, eNZ.symm ⟨x i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ _⟩⟩)
    refine Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [coeff₁, rhs₁, j₀, Pi.single_apply]

private noncomputable def coverTwoCoeff (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (j : Fin ((n + 1) * (Fintype.card F - 1))) : Fin n → F :=
  Fin.lastCases (fun _ => (1 : F)) (fun i => Pi.single i (1 : F))
    (finProdFinEquiv.symm j).1

private noncomputable def coverTwoRhs (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (j : Fin ((n + 1) * (Fintype.card F - 1))) : F :=
  (equivNonzero F (finProdFinEquiv (m := n + 1) (n := Fintype.card F - 1) |>.symm j).2).val

private theorem tight_punctured_cover_two_inj (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn2 : 2 ≤ n) :
    Function.Injective (fun j : Fin ((n + 1) * (Fintype.card F - 1)) =>
      {x : Fin n → F | (∑ i, coverTwoCoeff F j i * x i) = coverTwoRhs F j}) := by
  intro j₁ j₂ hset
  let eNZ := equivNonzero F
  let e₂ : Fin (n + 1) × Fin (Fintype.card F - 1) ≃ Fin ((n + 1) * (Fintype.card F - 1)) :=
    finProdFinEquiv
  have heNZ_ne : ∀ c, (eNZ c).val ≠ 0 := fun c => (Finset.mem_erase.mp (eNZ c).property).1
  let H : Fin (n + 1) → F → Set (Fin n → F) := fun a c =>
    Fin.lastCases {x : Fin n → F | (∑ k : Fin n, x k) = c}
      (fun i => {x : Fin n → F | x i = c}) a
  have hset_eq : ∀ j : Fin ((n + 1) * (Fintype.card F - 1)),
      {x : Fin n → F | (∑ i, coverTwoCoeff F j i * x i) = coverTwoRhs F j} =
        H (e₂.symm j).1 (coverTwoRhs F j) := fun j => by
    unfold coverTwoCoeff
    refine Fin.lastCases ?_ (fun i => ?_) (e₂.symm j).1
    · simp [H]
    · ext x
      simp [H, Pi.single_apply]
  have hset' : H (e₂.symm j₁).1 (coverTwoRhs F j₁) = H (e₂.symm j₂).1 (coverTwoRhs F j₂) := by
    rw [← hset_eq j₁, ← hset_eq j₂]
    exact hset
  have hpair : (e₂.symm j₁).1 = (e₂.symm j₂).1 ∧ coverTwoRhs F j₁ = coverTwoRhs F j₂ := by
    have haux : ∀ (a b : Fin (n + 1)), H a (coverTwoRhs F j₁) = H b (coverTwoRhs F j₂) →
        a = b ∧ coverTwoRhs F j₁ = coverTwoRhs F j₂ := fun a b => by
      refine Fin.lastCases ?_ (fun i₁ => ?_) a <;> refine Fin.lastCases ?_ (fun i₂ => ?_) b <;>
        intro hEq
      · simp only [H, Fin.lastCases_last] at hEq
        have hiff := Set.ext_iff.mp hEq (Pi.single (⟨0, by omega⟩ : Fin n) (coverTwoRhs F j₁))
        simp only [Set.mem_ofPred_eq, Fintype.sum_pi_single', true_iff] at hiff
        exact ⟨rfl, hiff⟩
      · simp only [H, Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
        exact absurd hEq.symm (coord_ne_sum_hyperplane hn2 i₂ _ _)
      · simp only [H, Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
        exact absurd hEq (coord_ne_sum_hyperplane hn2 i₁ _ _)
      · simp only [H, Fin.lastCases_castSucc] at hEq
        obtain ⟨hi, hr⟩ := coord_hyperplane_eq (heNZ_ne (e₂.symm j₂).2) hEq
        exact ⟨congrArg Fin.castSucc hi, hr⟩
    exact haux (e₂.symm j₁).1 (e₂.symm j₂).1 hset'
  exact e₂.symm.injective (Prod.ext hpair.1 (eNZ.injective (Subtype.ext hpair.2)))

private theorem tight_punctured_cover_two (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (coeff : Fin ((n + 1) * (Fintype.card F - 1)) → Fin n → F)
      (rhs : Fin ((n + 1) * (Fintype.card F - 1)) → F),
      (2 ≤ n → Function.Injective (fun j => {x : Fin n → F | (∑ i, coeff j i * x i) = rhs j})) ∧
      (∀ j, coeff j ≠ 0) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin n → F, x ≠ 0 → 2 ≤ (univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card :=
  by
  let eNZ := equivNonzero F
  let e₂ : Fin (n + 1) × Fin (Fintype.card F - 1) ≃ Fin ((n + 1) * (Fintype.card F - 1)) :=
    finProdFinEquiv
  refine ⟨coverTwoCoeff F, coverTwoRhs F, fun hn2 => tight_punctured_cover_two_inj F hn2, ?_,
    fun j => (Finset.mem_erase.mp (eNZ (e₂.symm j).2).property).1, ?_⟩
  · intro j
    unfold coverTwoCoeff
    refine Fin.lastCases ?_ (fun i => ?_) (e₂.symm j).1
    · exact fun h => (one_ne_zero : (1 : F) ≠ 0)
        (by simpa [Fin.lastCases_last] using congrFun h ⟨0, hn⟩)
    · exact fun h => (one_ne_zero : (1 : F) ≠ 0)
        (by simpa [Fin.lastCases_castSucc] using congrFun h i)
  · intro x hx
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    let mkIdx : ∀ (i : Fin n), x i ≠ 0 → Fin ((n + 1) * (Fintype.card F - 1)) := fun i hi =>
      e₂ (i.castSucc, eNZ.symm ⟨x i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
    have hmem_coord : ∀ (i : Fin n) (hi : x i ≠ 0),
        mkIdx i hi ∈ univ.filter fun j => (∑ k, coverTwoCoeff F j k * x k) = coverTwoRhs F j :=
      fun i hi => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [coverTwoCoeff, coverTwoRhs, mkIdx, e₂, eNZ, Pi.single_apply]
    by_cases hex2 : ∃ i₁ : Fin n, i₁ ≠ i₀ ∧ x i₁ ≠ 0
    · obtain ⟨i₁, hi₁_ne, hi₁⟩ := hex2
      refine Finset.one_lt_card.mpr ⟨mkIdx i₀ hi₀, hmem_coord i₀ hi₀, mkIdx i₁ hi₁,
        hmem_coord i₁ hi₁, fun h => hi₁_ne ?_⟩
      exact (Fin.castSucc_injective n (congrArg Prod.fst (e₂.injective h))).symm
    · push Not at hex2
      let j₁ := e₂ (Fin.last n, eNZ.symm ⟨x i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ _⟩⟩)
      have hj₁_mem : j₁ ∈ univ.filter fun j => (∑ i, coverTwoCoeff F j i * x i) = coverTwoRhs F j :=
        by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [coverTwoCoeff, coverTwoRhs, j₁, e₂, eNZ, Equiv.symm_apply_apply,
          Fin.lastCases_last, one_mul, Equiv.apply_symm_apply]
        exact Finset.sum_eq_single i₀ (fun i _ hne => hex2 i hne)
          (fun hnot => absurd (Finset.mem_univ i₀) hnot)
      refine Finset.one_lt_card.mpr ⟨mkIdx i₀ hi₀, hmem_coord i₀ hi₀, j₁, hj₁_mem, fun h => ?_⟩
      exact Fin.castSucc_ne_last i₀ (congrArg Prod.fst (e₂.injective h))

/-- Exact tightness of the punctured-origin hyperplane `t`-cover bound at `t = 1` and `t = 2`
for `1 ≤ n`, with genuine affine hyperplanes (`coeff j ≠ 0`) that are pairwise distinct as subsets
of `F^n` (for `2 ≤ n` at `t = 2`). -/
theorem exists_tight_punctured_hyperplane_cover_one_and_two (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    (∃ (coeff : Fin (n * (Fintype.card F - 1)) → Fin n → F)
       (rhs : Fin (n * (Fintype.card F - 1)) → F),
      Function.Injective (fun j => {x : Fin n → F | (∑ i, coeff j i * x i) = rhs j}) ∧
      (∀ j, coeff j ≠ 0) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin n → F, x ≠ 0 → 1 ≤ (univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card) ∧
    (∃ (coeff : Fin ((n + 1) * (Fintype.card F - 1)) → Fin n → F)
       (rhs : Fin ((n + 1) * (Fintype.card F - 1)) → F),
      (2 ≤ n → Function.Injective (fun j => {x : Fin n → F | (∑ i, coeff j i * x i) = rhs j})) ∧
      (∀ j, coeff j ≠ 0) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin n → F, x ≠ 0 → 2 ≤ (univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card) :=
  ⟨tight_punctured_cover_one F, tight_punctured_cover_two F hn⟩

/-- Brouwer–Schrijver (1978) and Bruen (1992) point-set `t`-fold `AG(n, q)` affine blocking-set
lower bound: any `B : Finset (Fin n → F)` meeting every affine hyperplane
`{x | ∑ i, a i * x i = b}` (`a ≠ 0`) in at least `t` points satisfies
`(n + t - 1) * (Fintype.card F - 1) + 1 ≤ B.card`. -/
theorem bruen_brouwerSchrijver_blocking_set {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (B : Finset (Fin n → F))
    (hblock : ∀ (a : Fin n → F) (b : F), a ≠ 0 →
      t ≤ (B.filter fun x => (∑ i, a i * x i) = b).card) :
    (n + t - 1) * (Fintype.card F - 1) + 1 ≤ B.card := by
  have ha0 : (Pi.single (⟨0, hn⟩ : Fin n) (1 : F) : Fin n → F) ≠ 0 := fun h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h ⟨0, hn⟩)
  obtain ⟨x₀, hx₀⟩ : B.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by omega : 0 < t) (hblock _ 0 ha0))
    exact ⟨x₀, (Finset.mem_filter.mp hx₀).1⟩
  let B' : Finset (Fin n → F) := (B.erase x₀).image (fun x => x - x₀)
  have hB'_card : B'.card = B.card - 1 := by
    rw [Finset.card_image_of_injective _ sub_left_injective, Finset.card_erase_of_mem hx₀]
  have hB_pos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨x₀, hx₀⟩
  let e : Fin B'.card ≃ {y : Fin n → F // y ∈ B'} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe B')).symm
  have hcov : ∀ a : Fin n → F, a ≠ 0 →
      t ≤ (univ.filter fun j : Fin B'.card => (∑ i, (e j).val i * a i) = (1 : F)).card := by
    intro a ha
    let b : F := (∑ i : Fin n, a i * x₀ i) + 1
    refine (hblock a b ha).trans (Finset.card_le_card_of_surjOn (fun j => (e j).val + x₀) ?_)
    intro x hx
    obtain ⟨hxB, hxeq⟩ := Finset.mem_filter.mp hx
    have hne : x ≠ x₀ := by
      rintro rfl
      have h01 : (0 : F) = 1 := add_left_cancel (by
        rw [add_zero]
        exact hxeq)
      exact zero_ne_one h01
    have hyB' : x - x₀ ∈ B' := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hxB⟩)
    refine ⟨e.symm ⟨x - x₀, hyB'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [e.apply_symm_apply]
      have hsum : (∑ i : Fin n, (x - x₀) i * a i) =
          (∑ i : Fin n, a i * x i) - ∑ i : Fin n, a i * x₀ i := by
        simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_comm _ (a _)]
      rw [hsum, hxeq, add_sub_cancel_left]
    · simp [sub_add_cancel]
  have hlb := bruen_punctured_hyperplane_cover hn ht (fun j => (e j).val) (fun _ => 1)
    (fun _ => one_ne_zero) hcov
  omega

/-- Exact tightness of the Brouwer–Schrijver (1978) `t = 1` point-set `AG(n, q)` affine
blocking-set bound: the union of the `n` coordinate axes has cardinality `n * (q - 1) + 1`
and meets every affine hyperplane `{x | ∑ i, a i * x i = b}` (`a ≠ 0`). -/
theorem exists_tight_brouwerSchrijver_blocking_set (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) :
    ∃ B : Finset (Fin n → F),
      B.card = n * (Fintype.card F - 1) + 1 ∧
      ∀ (a : Fin n → F) (b : F), a ≠ 0 →
        1 ≤ (B.filter fun x => (∑ i, a i * x i) = b).card := by
  let nz : Finset F := Finset.univ.erase 0
  let axis : Fin n → Finset (Fin n → F) := fun i => nz.image (fun c => Pi.single i c)
  let axes : Finset (Fin n → F) := Finset.univ.biUnion axis
  let B : Finset (Fin n → F) := insert (0 : Fin n → F) axes
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) axis := fun i₁ _ i₂ _ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp hx₂
      have h1 := congrFun heq i₁
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_same] at h1
      exact (Finset.mem_erase.mp hc₁).1 h1.symm
  have h0_notMem : (0 : Fin n → F) ∉ axes := fun h0 => by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h0
    obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_erase.mp hc).1 (by simpa using congrFun heq i)
  have hB_card : B.card = n * (Fintype.card F - 1) + 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem,
      Finset.card_biUnion (fun i _ j _ h => hdisj trivial trivial h)]
    simp only [axis, Finset.card_image_of_injective _ (Pi.single_injective _), nz,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, Finset.sum_const,
      Fintype.card_fin, smul_eq_mul]
  refine ⟨B, hB_card, fun a b ha => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  let c : F := b / a i₀
  have hxB : (Pi.single i₀ c : Fin n → F) ∈ B := by
    by_cases hc : c = 0
    · simp [B, hc]
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩⟩)
  refine Finset.one_le_card.mpr ⟨Pi.single i₀ c, Finset.mem_filter.mpr ⟨hxB, ?_⟩⟩
  simp [Pi.single_apply, c, mul_div_cancel₀ _ hi₀]

end Cslib.CombinatorialNullstellensatz
