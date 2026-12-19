/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Antichain

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.GroupTheory.Perm.Basic

/-!
# LYM Inequality, Full-Layer Equality, and Sperner's Theorem

Strictly zero-`Real`, zero-`Complex`, zero-`ℚ` development of the division-free factorial
Lubell–Yamamoto–Meshalkin (1954/1963/1966) inequality (`lym_factorial_sum_le`), its exact
full-layer equality characterization (`lym_factorial_sum_eq_iff`), and Sperner's (1928) exact
even/odd middle-layer equality characterization (`sperner_antichain_card_eq_iff`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.KruskalKatonaAndHarper

open scoped BigOperators

private def permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < k).image σ

private theorem card_permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (permPrefix σ k).card = k := by
  rw [permPrefix, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter fun i : Fin n => i.val < k).card = (Finset.range k).card :=
    Finset.card_bij (fun i _ => i.val)
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).right)
      (fun _ _ _ _ h => Fin.ext h) fun j hj =>
        ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩
  rw [hbij, Finset.card_range]

private theorem permPrefix_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    permPrefix σ j ⊆ permPrefix σ k :=
  Finset.image_subset_image fun _ hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hi).right hjk⟩

private def hitPerms {n : ℕ} (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => permPrefix σ A.card = A

private theorem card_hitPerms {n : ℕ} (A : Finset (Fin n)) :
    (hitPerms A).card = A.card.factorial * (n - A.card).factorial := by
  have hk : A.card ≤ n := by finset_card
  let k := A.card
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  have hIcard : I.card = k := by
    simpa only [permPrefix, Equiv.Perm.coe_one, Finset.image_id] using
      card_permPrefix (1 : Equiv.Perm (Fin n)) hk
  have hI_not : Fintype.card {i : Fin n // i ∉ I} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hIcard]
  have hA_not : Fintype.card {a : Fin n // a ∉ A} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let e : {σ : Equiv.Perm (Fin n) // σ ∈ hitPerms A} ≃
      ({i // i ∈ I} ≃ {a // a ∈ A}) × ({i // i ∉ I} ≃ {a // a ∉ A}) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hmemI : ∀ i : Fin n, i ∈ I ↔ σ i ∈ A := fun i => by
          rw [← (Finset.mem_filter.mp hσ).right, permPrefix, Finset.mem_image]
          exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨_, hj, hji⟩ => σ.injective hji ▸ hj⟩
        (σ.subtypeEquiv hmemI, σ.subtypeEquiv fun i => not_congr (hmemI i))
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨(Equiv.sumCompl (· ∈ I)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ A))),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            ext a
            simp only [permPrefix, Finset.mem_image, Equiv.trans_apply, Equiv.sumCongr_apply]
            refine ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ by
                simp [Equiv.sumCompl_symm_apply_of_pos (show i ∈ I from hi)],
              fun ha => ⟨(e₁.symm ⟨a, ha⟩).val, (e₁.symm ⟨a, ha⟩).property, by
                simp [Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨a, ha⟩).property]⟩⟩⟩⟩
      left_inv := fun ⟨σ, _⟩ => Subtype.ext <| Equiv.ext fun i => by
        by_cases hi : i ∈ I <;>
          simp [Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, hi]
      right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
        (Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by simp [Equiv.sumCompl_symm_apply_of_pos hi]))
        (Equiv.ext fun ⟨i, hi⟩ => Subtype.ext (by simp [Equiv.sumCompl_symm_apply_of_neg hi])) }
  have he1 : {i // i ∈ I} ≃ {a // a ∈ A} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hIcard, k])
  have he2 : {i // i ∉ I} ≃ {a // a ∉ A} := Fintype.equivOfCardEq (hI_not.trans hA_not.symm)
  rw [← Fintype.card_coe (hitPerms A), Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he1.symm),
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he2.symm), Fintype.card_perm,
    Fintype.card_perm, Fintype.card_coe, hIcard, hI_not]

private theorem pairwiseDisjoint_hitPerms {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint hitPerms := fun A hA B hB hne => by
  rw [Function.onFun, Finset.disjoint_left]
  intro σ hσA hσB
  have h1 := (Finset.mem_filter.mp hσA).right
  have h2 := (Finset.mem_filter.mp hσB).right
  rcases le_total A.card B.card with hle | hle
  · exact h𝒜 hA hB hne (h1 ▸ h2 ▸ permPrefix_mono σ hle)
  · exact h𝒜 hB hA hne.symm (h2 ▸ h1 ▸ permPrefix_mono σ hle)

/-- **Lubell–Yamamoto–Meshalkin (LYM) inequality (factorial-cleared form):** for every `n : ℕ`
(including `n = 0`) and every inclusion antichain `𝒜` of subsets of `Fin n`,
`∑ A ∈ 𝒜, A.card! * (n - A.card)! ≤ n!`. -/
theorem lym_factorial_sum_le {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial ≤ n.factorial := by
  calc ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial
      = ∑ A ∈ 𝒜, (hitPerms A).card := Finset.sum_congr rfl fun A _ => (card_hitPerms A).symm
    _ = (𝒜.biUnion hitPerms).card := (Finset.card_biUnion (pairwiseDisjoint_hitPerms h𝒜)).symm
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private theorem permPrefix_mul_swap_eq {n k : ℕ} (σ : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n}
    (h : (i₁.val < k ∧ i₂.val < k) ∨ (k ≤ i₁.val ∧ k ≤ i₂.val)) :
    permPrefix (σ * Equiv.swap i₁ i₂) k = permPrefix σ k := by
  have hswap : ∀ i : Fin n, i.val < k → (Equiv.swap i₁ i₂ i).val < k := fun i hi => by
    by_cases h1 : i = i₁
    · subst h1
      simp only [Equiv.swap_apply_left]
      omega
    · by_cases h2 : i = i₂
      · subst h2
        simp only [Equiv.swap_apply_right]
        omega
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  ext a
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hEq⟩ => ⟨Equiv.swap i₁ i₂ i, hswap i hi, hEq⟩,
    fun ⟨i, hi, hEq⟩ => ⟨Equiv.swap i₁ i₂ i, hswap i hi, by simpa [Equiv.Perm.mul_apply] using hEq⟩⟩

private theorem permPrefix_mul_swap_boundary {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (σ : Equiv.Perm (Fin n)) :
    permPrefix (σ * Equiv.swap ⟨k - 1, by omega⟩ ⟨k, hkn⟩) k =
      insert (σ ⟨k, hkn⟩) ((permPrefix σ k).erase (σ ⟨k - 1, by omega⟩)) := by
  let i₁ : Fin n := ⟨k - 1, by omega⟩
  let i₂ : Fin n := ⟨k, hkn⟩
  ext z
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase, Equiv.Perm.mul_apply]
  refine ⟨fun ⟨i, hi, hEq⟩ => ?_, fun h => ?_⟩
  · by_cases hi1 : i = i₁
    · exact Or.inl (by subst hi1; simp [← hEq, i₁])
    · rw [Equiv.swap_apply_of_ne_of_ne hi1 (Fin.ne_of_val_ne (by dsimp [i₂]; omega))] at hEq
      exact Or.inr ⟨fun h => hi1 (σ.injective (hEq.trans h)), i, hi, hEq⟩
  · rcases h with rfl | ⟨hzx, i, hi, rfl⟩
    · exact ⟨i₁, by dsimp [i₁]; omega, by simp [i₁]⟩
    · exact ⟨i, hi, by rw [Equiv.swap_apply_of_ne_of_ne (fun h => hzx (congrArg σ h))
        (Fin.ne_of_val_ne (by dsimp [i₂]; omega))]⟩

private theorem lym_powersetCard_sum {n k : ℕ} (hk : k ≤ n) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      A.card.factorial * (n - A.card).factorial = n.factorial := by
  have hcongr : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      A.card.factorial * (n - A.card).factorial =
      ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard k, k.factorial * (n - k).factorial :=
    Finset.sum_congr rfl fun _ hA => by rw [(Finset.mem_powersetCard.mp hA).right]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]

private theorem exists_perm_swap_bridge {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {B : Finset (Fin n)} (hBcard : B.card = k) {x y : Fin n} (hx : x ∈ B) (hy : y ∉ B) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨k - 1, by omega⟩ = x ∧ σ ⟨k, hkn⟩ = y ∧ permPrefix σ k = B := by
  have hpos : 0 < (hitPerms B).card := by
    rw [card_hitPerms]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp hpos
  have hpre₀ : permPrefix σ₀ k = B := hBcard ▸ (Finset.mem_filter.mp hσ₀).right
  let i₁ : Fin n := ⟨k - 1, by omega⟩
  let i₂ : Fin n := ⟨k, hkn⟩
  let i₀ : Fin n := σ₀.symm x
  let j₀ : Fin n := σ₀.symm y
  have hi₀_lt : i₀.val < k := by
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (hpre₀.symm ▸ hx)
    exact (show i = i₀ from σ₀.injective (hix.trans (σ₀.apply_symm_apply x).symm)) ▸
      (Finset.mem_filter.mp hi).right
  have hj₀_ge : k ≤ j₀.val := by_contra fun hlt =>
    hy (hpre₀ ▸ Finset.mem_image.mpr
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, σ₀.apply_symm_apply y⟩)
  refine ⟨σ₀ * Equiv.swap i₀ i₁ * Equiv.swap j₀ i₂, ?_, ?_, ?_⟩
  · change σ₀ (Equiv.swap i₀ i₁ (Equiv.swap j₀ i₂ i₁)) = x
    have h1 : Equiv.swap j₀ i₂ i₁ = i₁ := Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by dsimp [i₁]; omega)) (Fin.ne_of_val_ne (by dsimp [i₁, i₂]; omega))
    rw [h1, Equiv.swap_apply_right, σ₀.apply_symm_apply]
  · change (σ₀ * Equiv.swap i₀ i₁ * Equiv.swap j₀ i₂) i₂ = y
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by dsimp [i₁]; omega)),
      σ₀.apply_symm_apply]
  · rw [permPrefix_mul_swap_eq _ (Or.inr ⟨hj₀_ge, show k ≤ i₂.val from le_rfl⟩),
      permPrefix_mul_swap_eq _ (Or.inl ⟨hi₀_lt, by dsimp [i₁]; omega⟩), hpre₀]

/-- **LYM equality characterization:** equality holds in `lym_factorial_sum_le` if and only if
`𝒜` is an entire uniform layer `Finset.univ.powersetCard k` for some `k ≤ n`. -/
theorem lym_factorial_sum_eq_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    (∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial = n.factorial) ↔
      ∃ k : ℕ, k ≤ n ∧ 𝒜 = (Finset.univ : Finset (Fin n)).powersetCard k := by
  refine ⟨fun heq => ?_, fun ⟨k, hk, h⟩ => h ▸ lym_powersetCard_sum hk⟩
  have hcover : 𝒜.biUnion hitPerms = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_biUnion (pairwiseDisjoint_hitPerms h𝒜), Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, ← heq]
    exact (Finset.sum_congr rfl fun A _ => card_hitPerms A).ge
  obtain ⟨A₀, hA₀, _⟩ := Finset.mem_biUnion.mp (hcover ▸ Finset.mem_univ (1 : Equiv.Perm (Fin n)))
  have hk : A₀.card ≤ n := by finset_card
  set k := A₀.card with hk_def
  have hadj : ∀ B ∈ 𝒜, B.card = k → ∀ x ∈ B, ∀ y ∉ B, insert y (B.erase x) ∈ 𝒜 := by
    intro B hB hBcard x hx y hy
    have hk0 : 0 < k := by finset_card
    have hkn : k < n := by finset_card
    obtain ⟨σ, hσ1, hσ2, hσpre⟩ := exists_perm_swap_bridge hk0 hkn hBcard hx hy
    let i₁ : Fin n := ⟨k - 1, by omega⟩
    let i₂ : Fin n := ⟨k, hkn⟩
    let τ := σ * Equiv.swap i₁ i₂
    obtain ⟨C, hC, hτC⟩ := Finset.mem_biUnion.mp (hcover ▸ Finset.mem_univ τ)
    have hCeq := (Finset.mem_filter.mp hτC).right
    have hC_card_eq : C.card = k := by
      rcases lt_trichotomy C.card k with hlt | heqC | hgt
      · have hCB : C ⊆ B := by
          rw [← hCeq,
            permPrefix_mul_swap_eq σ (Or.inr ⟨by dsimp [i₁]; omega, by dsimp [i₂]; omega⟩), ← hσpre]
          exact permPrefix_mono σ hlt.le
        exact absurd (hBcard ▸ (by_contra fun hne => h𝒜 hC hB hne hCB : C = B) ▸ hlt) (lt_irrefl _)
      · exact heqC
      · have hBC : B ⊆ C := by
          rw [← hCeq,
            permPrefix_mul_swap_eq σ (Or.inl ⟨by dsimp [i₁]; omega, by dsimp [i₂]; omega⟩), ← hσpre]
          exact permPrefix_mono σ hgt.le
        exact absurd (hBcard ▸ (by_contra fun hne => h𝒜 hB hC hne hBC : B = C) ▸ hgt) (lt_irrefl _)
    have hτk : permPrefix τ k = insert y (B.erase x) := by
      simpa only [hσ1, hσ2, hσpre] using permPrefix_mul_swap_boundary hk0 hkn σ
    rw [← hτk, ← hC_card_eq, hCeq]
    exact hC
  have hreach : ∀ d : ℕ, ∀ C : Finset (Fin n), C.card = k → (A₀ \ C).card = d → C ∈ 𝒜 := by
    intro d
    induction d with
    | zero =>
      intro C hCcard hsdiff
      exact (by finset_card : A₀ = C) ▸ hA₀
    | succ d ih =>
      intro C hCcard hsdiff
      obtain ⟨x, hxA, hxC⟩ : ∃ x ∈ A₀, x ∉ C := by finset_card
      obtain ⟨y, hyC, hyA⟩ : ∃ y ∈ C, y ∉ A₀ := by finset_card
      have hBcard : (insert x (C.erase y)).card = k := by finset_card
      have hBsdiff : (A₀ \ insert x (C.erase y)).card = d := by finset_card
      have hyB : y ∉ insert x (C.erase y) := by
        simp [show y ≠ x from fun h => hyA (h ▸ hxA)]
      have hC_eq : C = insert y ((insert x (C.erase y)).erase x) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        grind
      exact hC_eq ▸ hadj _ (ih _ hBcard hBsdiff) hBcard x (Finset.mem_insert_self x _) y hyB
  have hsub : (Finset.univ : Finset (Fin n)).powersetCard k ⊆ 𝒜 := fun C hC =>
    hreach (A₀ \ C).card C (Finset.mem_powersetCard.mp hC).right rfl
  refine ⟨k, hk, Finset.Subset.antisymm ?_ hsub⟩
  have hadd := Finset.sum_sdiff hsub
    (f := fun A : Finset (Fin n) => A.card.factorial * (n - A.card).factorial)
  rw [lym_powersetCard_sum hk, heq] at hadd
  have hsdiff0 : ∑ A ∈ 𝒜 \ (Finset.univ : Finset (Fin n)).powersetCard k,
      A.card.factorial * (n - A.card).factorial = 0 := by omega
  refine Finset.sdiff_eq_empty_iff_subset.mp (Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_)
  exact (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    ((Finset.sum_eq_zero_iff.mp hsdiff0) A hA)

private theorem factorial_mul_middle_le {n j : ℕ} (hj : j ≤ n) :
    (n / 2).factorial * (n - n / 2).factorial ≤ j.factorial * (n - j).factorial := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hj)
  calc n.choose j * ((n / 2).factorial * (n - n / 2).factorial)
      ≤ n.choose (n / 2) * ((n / 2).factorial * (n - n / 2).factorial) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_middle j n)
    _ = n.factorial := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)]
    _ = n.choose j * (j.factorial * (n - j).factorial) := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hj]

private theorem choose_lt_middle_of_lt_half {n j : ℕ} (hj : j < n / 2) :
    n.choose j < n.choose (n / 2) := by
  have hstep : ∀ i < n / 2, n.choose i < n.choose (i + 1) := fun i hi =>
    Nat.lt_of_mul_lt_mul_right (show n.choose i * (i + 1) < n.choose (i + 1) * (i + 1) by
      rw [Nat.choose_succ_right_eq n i]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega)))
  have haux : ∀ d : ℕ, j + d + 1 ≤ n / 2 → n.choose j < n.choose (j + d + 1) := fun d => by
    induction d with
    | zero => exact fun _ => hstep j hj
    | succ d ih => exact fun h => lt_trans (ih (by omega)) (hstep (j + d + 1) (by omega))
  simpa only [show j + (n / 2 - (j + 1)) + 1 = n / 2 by omega] using
    haux (n / 2 - (j + 1)) (by omega)

/-- **Sperner's equality characterization:** `𝒜.card = n.choose (n / 2)` holds iff `𝒜` is the
middle layer `n / 2`, or `n` is odd and `𝒜` is the upper-middle layer `n / 2 + 1`. -/
theorem sperner_antichain_card_eq_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    𝒜.card = n.choose (n / 2) ↔
      𝒜 = (Finset.univ : Finset (Fin n)).powersetCard (n / 2) ∨
        (n % 2 = 1 ∧ 𝒜 = (Finset.univ : Finset (Fin n)).powersetCard (n / 2 + 1)) := by
  constructor
  · intro hcard
    have hlym_eq : ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial = n.factorial := by
      refine le_antisymm (lym_factorial_sum_le h𝒜) ?_
      calc n.factorial
          = n.choose (n / 2) * ((n / 2).factorial * (n - n / 2).factorial) := by
            rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)]
        _ = ∑ _A ∈ 𝒜, (n / 2).factorial * (n - n / 2).factorial := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
        _ ≤ ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial :=
            Finset.sum_le_sum fun A _ => factorial_mul_middle_le (by finset_card)
    obtain ⟨k, hk, rfl⟩ := (lym_factorial_sum_eq_iff h𝒜).mp hlym_eq
    have hchk : n.choose k = n.choose (n / 2) := by
      simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hcard
    by_cases hlt : k < n / 2
    · exact absurd hchk (choose_lt_middle_of_lt_half hlt).ne
    · by_cases heq1 : k = n / 2
      · exact Or.inl (heq1 ▸ rfl)
      · rcases (by omega : n - k < n / 2 ∨ (n % 2 = 1 ∧ k = n / 2 + 1)) with hlt' | ⟨hodd, hk'⟩
        · rw [← Nat.choose_symm hk] at hchk
          exact absurd hchk (choose_lt_middle_of_lt_half hlt').ne
        · exact Or.inr ⟨hodd, hk' ▸ rfl⟩
  · rintro (rfl | ⟨hodd, rfl⟩)
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        ← Nat.choose_symm (by omega : n / 2 + 1 ≤ n), show n - (n / 2 + 1) = n / 2 by omega]

end Cslib.Combinatorics.KruskalKatonaAndHarper
