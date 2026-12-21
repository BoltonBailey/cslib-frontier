/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Sunflower

/-!
# Indexed Core-and-Disjoint-Petals Sunflower Decomposition

Given a finite index set `I₀ : Finset ι`, an indexed family of finite sets `A : ι → Finset α`
with `∀ i ∈ I₀, (A i).card ≤ c`, and a threshold schedule `m : Fin (c + 1) → ℕ` with
`m 0 ≤ I₀.card`, we extract a core `S : Finset α` of size `ℓ ≤ c` and a subset `I ⊆ I₀` whose
members all contain `S`, yielding a dichotomy:

* **Full-core branch (`ℓ = c`):** `I.card = m (Fin.last c)` and `A i = S` for every `i ∈ I`.
* **Disjoint-petals branch (`ℓ < c`):** `I` satisfies the sharp greedy lower bound
  `m ⟨ℓ, _⟩ ≤ ((c - ℓ) * (m ⟨ℓ + 1, _⟩ - 1) + 1) * I.card`.

Across both branches, the petals `A i \ S` for `i ∈ I` are pairwise disjoint (empty when `ℓ = c`),
so `I.image A` is a `Cslib.IsSunflower` with core `S` (and yields `Cslib.ContainsSunflower` when
`A` is injective on `I`), and there is an enclosing witness `J ⊆ I₀` with `I ⊆ J`,
`J.card = m ⟨ℓ, _⟩`, and `∀ i ∈ J, S ⊆ A i`.

This is a reusable combinatorial decomposition for bounded-size indexed set families, motivated
as background infrastructure for sunflower-style core-and-petal arguments such as
[AlonDinurVenkitasubramaniam2026].

## Main definitions

* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.IndexedSunflowerDecomposition`: packaged
  core `core`, core size `coreSize ≤ c`, index subset `indices ⊆ I₀`, and full-core /
  disjoint-petals dichotomy.

## Main results

* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.exists_independent_of_card_filter_le`:
  bounded-degree greedy independent set bound `I₀.card ≤ (d + 1) * I'.card`.
* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.exists_disjointPetals_of_freq_lt_sharp`:
  extracts a large subset with pairwise disjoint petals outside a common core `S` when every
  outside element has frequency `< p`.
* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.exists_indexedSunflowerDecomposition`:
  constructs an `IndexedSunflowerDecomposition` for any bounded-size family `A` and schedule `m`
  with `m 0 ≤ I₀.card`.
* `IndexedSunflowerDecomposition.disjoint_petals`,
  `IndexedSunflowerDecomposition.isSunflower_image`,
  `IndexedSunflowerDecomposition.containsSunflower_image`,
  `IndexedSunflowerDecomposition.exists_enclosing`:
  unconditional petal disjointness, bridges to `Cslib.IsSunflower` and `Cslib.ContainsSunflower`,
  and enclosing common-core subset across both branches.
* `IndexedSunflowerDecomposition.le_card_indices_of_schedule`:
  uniform lower bound `ν ≤ D.indices.card` across both dichotomy branches from a schedule ratio
  condition.

## References

* [B. Alon, I. Dinur, M. Venkitasubramaniam, *Lower Bounds on Black-Box Constructions of
  Pseudorandom Functions*][AlonDinurVenkitasubramaniam2026]
-/

public section

namespace Cslib.Combinatorics.Sunflower.IndexedDecomposition

open Finset

section GreedyIndependentSet

variable {ι : Type*}

/-- **Bounded-degree greedy independent set.** Given an irreflexive, symmetric relation `adj` on
`I₀ : Finset ι` such that every `i ∈ I₀` has at most `d` neighbors in `I₀`, there exists a
pairwise non-adjacent subset `I' ⊆ I₀` with `I₀.card ≤ (d + 1) * I'.card`. -/
theorem exists_independent_of_card_filter_le {adj : ι → ι → Prop} [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    {I₀ : Finset ι} {d : ℕ} (hdeg : ∀ i ∈ I₀, (I₀.filter (adj i)).card ≤ d) :
    ∃ I' ⊆ I₀, I₀.card ≤ (d + 1) * I'.card ∧ ∀ i ∈ I', ∀ j ∈ I', ¬ adj i j := by
  classical
  induction hcard : I₀.card using Nat.strong_induction_on generalizing I₀ with
  | ind n ih =>
    rcases I₀.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, subset_refl _, by simp [← hcard], by simp⟩
    · set N := I₀.filter (adj v)
      set I₁ := (I₀.erase v) \ N
      have hI₁_sub : I₁ ⊆ I₀ := sdiff_subset.trans (erase_subset v I₀)
      have hv_not_mem : v ∉ I₁ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
      have hI₁_lt : I₁.card < n := by
        rw [← hcard]
        exact card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨hI₁_sub, fun heq => hv_not_mem (heq ▸ hv)⟩)
      have hdeg₁ : ∀ i ∈ I₁, (I₁.filter (adj i)).card ≤ d := fun i hi =>
        (card_le_card (filter_subset_filter _ hI₁_sub)).trans (hdeg i (hI₁_sub hi))
      obtain ⟨I₁', hI₁'_sub, hI₁'_card, hI₁'_indep⟩ := ih I₁.card hI₁_lt hdeg₁ rfl
      have hv_not_mem' : v ∉ I₁' := fun h => hv_not_mem (hI₁'_sub h)
      refine ⟨insert v I₁', insert_subset hv (hI₁'_sub.trans hI₁_sub), ?_, ?_⟩
      · have hcover : I₀ ⊆ I₁ ∪ insert v N := by
          intro x hx
          by_cases hxv : x = v
          · exact mem_union_right _ (hxv ▸ mem_insert_self v N)
          · by_cases hxN : x ∈ N
            · exact mem_union_right _ (mem_insert_of_mem hxN)
            · exact mem_union_left _ (mem_sdiff.2 ⟨mem_erase.2 ⟨hxv, hx⟩, hxN⟩)
        have hI₀_le : I₀.card ≤ I₁.card + (d + 1) :=
          calc I₀.card ≤ (I₁ ∪ insert v N).card := card_le_card hcover
            _ ≤ I₁.card + (insert v N).card := card_union_le I₁ (insert v N)
            _ ≤ I₁.card + (N.card + 1) := Nat.add_le_add_left (card_insert_le v N) _
            _ ≤ I₁.card + (d + 1) := Nat.add_le_add_left (Nat.add_le_add_right (hdeg v hv) 1) _
        rw [← hcard]
        calc I₀.card ≤ I₁.card + (d + 1) := hI₀_le
          _ ≤ (d + 1) * I₁'.card + (d + 1) := Nat.add_le_add_right hI₁'_card (d + 1)
          _ = (d + 1) * (insert v I₁').card := by
            rw [card_insert_of_notMem hv_not_mem', mul_add, mul_one]
      · intro x hx y hy
        rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
        · exact hirr _
        · have hyN : y ∉ N := (mem_sdiff.1 (hI₁'_sub hy')).2
          exact fun hadj => hyN (mem_filter.2 ⟨hI₁_sub (hI₁'_sub hy'), hadj⟩)
        · have hxN : x ∉ N := (mem_sdiff.1 (hI₁'_sub hx')).2
          exact fun hadj => hxN (mem_filter.2 ⟨hI₁_sub (hI₁'_sub hx'), hsym x y hadj⟩)
        · exact hI₁'_indep x hx' y hy'

end GreedyIndependentSet

section DisjointPetals

variable {ι α : Type*} [DecidableEq α]

/-- **Disjoint-petals extraction outside a common core.** If every `i ∈ I₀` satisfies `S ⊆ A i`
and `(A i).card ≤ c` where `S.card = t`, and every `a ∉ S` appears in strictly fewer than `p` sets
`A i`, then there exists `I' ⊆ I₀` with pairwise disjoint petals `A i \ S` and
`I₀.card ≤ ((c - t) * (p - 2) + 1) * I'.card`.

Because each `i ∈ I₀` accounts for one of the `< p` occurrences of any `a ∈ A i \ S`, each vertex
of the petal-overlap graph has degree at most `(c - t) * (p - 2)`. -/
theorem exists_disjointPetals_of_freq_lt_sharp {I₀ : Finset ι} {A : ι → Finset α}
    {S : Finset α} {c t p : ℕ}
    (hS_card : S.card = t)
    (hS_sub : ∀ i ∈ I₀, S ⊆ A i) (hA_card : ∀ i ∈ I₀, (A i).card ≤ c)
    (hfreq : ∀ a, a ∉ S → (I₀.filter (fun i => a ∈ A i)).card < p) :
    ∃ I' ⊆ I₀,
      I₀.card ≤ ((c - t) * (p - 2) + 1) * I'.card ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (A i \ S) (A j \ S) := by
  classical
  let adj : ι → ι → Prop := fun i j => i ≠ j ∧ ¬ Disjoint (A i \ S) (A j \ S)
  have hirr : ∀ i, ¬ adj i i := fun _ h => h.1 rfl
  have hsym : ∀ i j, adj i j → adj j i := fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩
  have hdeg : ∀ i ∈ I₀, (I₀.filter (adj i)).card ≤ (c - t) * (p - 2) := by
    intro i hi
    have hsub : I₀.filter (adj i) ⊆
        (A i \ S).biUnion (fun a => (I₀.erase i).filter (fun j => a ∈ A j)) := by
      intro j hj
      obtain ⟨hjI₀, hij, hndisj⟩ := mem_filter.1 hj
      rw [not_disjoint_iff] at hndisj
      obtain ⟨a, ha₁, ha₂⟩ := hndisj
      exact mem_biUnion.2 ⟨a, ha₁, mem_filter.2 ⟨mem_erase.2 ⟨hij.symm, hjI₀⟩, (mem_sdiff.1 ha₂).1⟩⟩
    have hfiber : ∀ a ∈ A i \ S, ((I₀.erase i).filter (fun j => a ∈ A j)).card ≤ p - 2 := by
      intro a ha
      have haAi : a ∈ A i := (mem_sdiff.1 ha).1
      have haS : a ∉ S := (mem_sdiff.1 ha).2
      have hmem : i ∈ I₀.filter (fun j => a ∈ A j) := mem_filter.2 ⟨hi, haAi⟩
      have herase : (I₀.erase i).filter (fun j => a ∈ A j) =
          (I₀.filter (fun j => a ∈ A j)).erase i := by
        ext j
        simp only [mem_filter, mem_erase]
        tauto
      have hcard_lt := hfreq a haS
      rw [herase, card_erase_of_mem hmem]
      have hpos : 0 < (I₀.filter (fun j => a ∈ A j)).card := card_pos.2 ⟨i, hmem⟩
      omega
    have hpetal : (A i \ S).card ≤ c - t := by
      rw [card_sdiff_of_subset (hS_sub i hi), hS_card]
      exact Nat.sub_le_sub_right (hA_card i hi) t
    calc (I₀.filter (adj i)).card
        ≤ ((A i \ S).biUnion (fun a => (I₀.erase i).filter (fun j => a ∈ A j))).card :=
          card_le_card hsub
      _ ≤ ∑ a ∈ A i \ S, ((I₀.erase i).filter (fun j => a ∈ A j)).card := card_biUnion_le
      _ ≤ ∑ _a ∈ A i \ S, (p - 2) := sum_le_sum hfiber
      _ = (A i \ S).card * (p - 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ (c - t) * (p - 2) := Nat.mul_le_mul_right _ hpetal
  obtain ⟨I', hI'_sub, hI'_card, hI'_indep⟩ := exists_independent_of_card_filter_le hirr hsym hdeg
  refine ⟨I', hI'_sub, hI'_card, fun i hi j hj hij => ?_⟩
  by_contra hndisj
  exact hI'_indep i hi j hj ⟨hij, hndisj⟩

end DisjointPetals

section Decomposition

variable {ι α : Type*} [DecidableEq α]

/-- An indexed core-and-disjoint-petals decomposition of `A : ι → Finset α` on `I₀` relative to
a cardinality bound `c` and threshold schedule `m : Fin (c + 1) → ℕ`.

Packages a common core `core` of size `coreSize ≤ c` and index subset `indices ⊆ I₀` satisfying
either the full-core equality (`coreSize = c`, `A i = core`) or pairwise disjointness of petals
`A i \ core` with greedy lower bound
`m ⟨coreSize, _⟩ ≤ ((c - coreSize) * (m ⟨coreSize + 1, _⟩ - 1) + 1) * indices.card`. -/
structure IndexedSunflowerDecomposition (c : ℕ) (I₀ : Finset ι) (A : ι → Finset α)
    (m : Fin (c + 1) → ℕ) where
  /-- Number of common core elements `ℓ ≤ c`. -/
  coreSize : ℕ
  /-- The core size is at most `c`. -/
  coreSize_le : coreSize ≤ c
  /-- Common core `S` contained in every `A i` for `i ∈ indices`. -/
  core : Finset α
  /-- The core has exact cardinality `coreSize`. -/
  core_card : core.card = coreSize
  /-- Selected index subset `I ⊆ I₀`. -/
  indices : Finset ι
  /-- Selected indices lie inside `I₀`. -/
  indices_subset : indices ⊆ I₀
  /-- Every selected index contains the entire core. -/
  core_subset : ∀ i ∈ indices, core ⊆ A i
  /-- Full-core (`coreSize = c`) vs. disjoint-petals (`coreSize < c`) dichotomy. -/
  dichotomy :
    (coreSize = c ∧ indices.card = m (Fin.last c) ∧ ∀ i ∈ indices, A i = core) ∨
    (∃ hlt : coreSize < c,
      (∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → Disjoint (A i \ core) (A j \ core)) ∧
      (∃ J ⊆ I₀, indices ⊆ J ∧ J.card = m ⟨coreSize, by omega⟩ ∧ ∀ i ∈ J, core ⊆ A i) ∧
      m ⟨coreSize, by omega⟩ ≤
        ((c - coreSize) * (m ⟨coreSize + 1, by omega⟩ - 1) + 1) * indices.card)

attribute [simp, scoped grind =] IndexedSunflowerDecomposition.core_card

scoped grind_pattern IndexedSunflowerDecomposition.coreSize_le => self.coreSize

namespace IndexedSunflowerDecomposition

variable {c : ℕ} {I₀ : Finset ι} {A : ι → Finset α} {m : Fin (c + 1) → ℕ}

/-- In the full-core branch (`D.coreSize = c`), `D.indices.card = m (Fin.last c)`. -/
theorem card_indices_eq_of_coreSize_eq (D : IndexedSunflowerDecomposition c I₀ A m)
    (heq : D.coreSize = c) : D.indices.card = m (Fin.last c) := by
  rcases D.dichotomy with ⟨_, hcard, _⟩ | ⟨hlt, _⟩
  · exact hcard
  · omega

/-- In the full-core branch (`D.coreSize = c`), every selected set equals the core. -/
theorem apply_eq_core_of_coreSize_eq (D : IndexedSunflowerDecomposition c I₀ A m)
    (heq : D.coreSize = c) {i : ι} (hi : i ∈ D.indices) : A i = D.core := by
  rcases D.dichotomy with ⟨_, _, hall⟩ | ⟨hlt, _⟩
  · exact hall i hi
  · omega

/-- Distinct selected indices always have pairwise disjoint petals `A i \ D.core` (in the
full-core branch `D.coreSize = c`, every petal is empty). -/
theorem disjoint_petals (D : IndexedSunflowerDecomposition c I₀ A m)
    {i j : ι} (hi : i ∈ D.indices) (hj : j ∈ D.indices) (hij : i ≠ j) :
    Disjoint (A i \ D.core) (A j \ D.core) := by
  rcases D.dichotomy with ⟨_, _, hall⟩ | ⟨_, hdisj, _⟩
  · rw [hall i hi, sdiff_self]
    exact disjoint_empty_left _
  · exact hdisj i hi j hj hij

/-- The image family `D.indices.image A` forms a sunflower with core `D.core` in the sense of
`Cslib.IsSunflower`. -/
theorem isSunflower_image (D : IndexedSunflowerDecomposition c I₀ A m) :
    Cslib.IsSunflower (D.indices.image A) D.core := by
  refine ⟨forall_mem_image.2 fun i hi => D.core_subset i hi, ?_⟩
  rw [coe_image]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
  have hij : i ≠ j := fun h => hne (congrArg A h)
  have hdisj := D.disjoint_petals hi hj hij
  ext x
  simp only [mem_inter]
  refine ⟨fun ⟨hxi, hxj⟩ => ?_, fun hx => ⟨D.core_subset i hi hx, D.core_subset j hj hx⟩⟩
  by_contra hxC
  exact Finset.disjoint_left.1 hdisj (mem_sdiff.2 ⟨hxi, hxC⟩) (mem_sdiff.2 ⟨hxj, hxC⟩)

/-- When `A` is injective on `D.indices`, the image family `I₀.image A` contains a sunflower of
size `D.indices.card` with core `D.core`. -/
theorem containsSunflower_image (D : IndexedSunflowerDecomposition c I₀ A m)
    (hinj : Set.InjOn A D.indices) :
    Cslib.ContainsSunflower D.indices.card (I₀.image A) :=
  ⟨D.indices.image A, image_subset_image D.indices_subset,
    card_image_of_injOn hinj, D.core, D.isSunflower_image⟩

/-- There exists an enclosing common-core subset `J ⊆ I₀` containing `D.indices` of exact size
`m ⟨D.coreSize, Nat.lt_succ_of_le D.coreSize_le⟩`. -/
theorem exists_enclosing (D : IndexedSunflowerDecomposition c I₀ A m) :
    ∃ J ⊆ I₀, D.indices ⊆ J ∧
      J.card = m ⟨D.coreSize, Nat.lt_succ_of_le D.coreSize_le⟩ ∧ ∀ i ∈ J, D.core ⊆ A i := by
  rcases D.dichotomy with ⟨heq, hcard, _⟩ | ⟨_, _, hJ, _⟩
  · refine ⟨D.indices, D.indices_subset, subset_refl _, ?_, D.core_subset⟩
    simpa only [show (⟨D.coreSize, Nat.lt_succ_of_le D.coreSize_le⟩ : Fin (c + 1)) =
      Fin.last c from Fin.ext heq] using hcard
  · exact hJ

/-- In the disjoint-petals branch (`D.coreSize < c`), the schedule obeys the sharp greedy bound
`m ⟨D.coreSize, _⟩ ≤ ((c - D.coreSize) * (m ⟨D.coreSize + 1, _⟩ - 1) + 1) * D.indices.card`. -/
theorem schedule_le_sharp_mul_card_indices (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) :
    m ⟨D.coreSize, by omega⟩ ≤
      ((c - D.coreSize) * (m ⟨D.coreSize + 1, by omega⟩ - 1) + 1) * D.indices.card := by
  rcases D.dichotomy with ⟨heq, _⟩ | ⟨_, _, _, hle⟩
  · omega
  · exact hle

/-- In the disjoint-petals branch (`D.coreSize < c`) with `1 ≤ m ⟨D.coreSize + 1, _⟩`,
`m ⟨D.coreSize, _⟩ ≤ (c - D.coreSize) * m ⟨D.coreSize + 1, _⟩ * D.indices.card`. -/
theorem schedule_le_mul_card_indices (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) (hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩) :
    m ⟨D.coreSize, by omega⟩ ≤
      (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ * D.indices.card := by
  have hsharp := D.schedule_le_sharp_mul_card_indices hlt
  have hfactor :
      (c - D.coreSize) * (m ⟨D.coreSize + 1, by omega⟩ - 1) + 1 ≤
        (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ := by
    have hmul :
        (c - D.coreSize) * (m ⟨D.coreSize + 1, by omega⟩ - 1) + (c - D.coreSize) =
          (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ := by
      rw [← mul_add_one, Nat.sub_add_cancel hp]
    omega
  exact hsharp.trans (Nat.mul_le_mul_right _ hfactor)

/-- **Uniform floor corollary.** If the threshold schedule satisfies `ν ≤ m (Fin.last c)` and
`(c - t) * m (t + 1) * ν ≤ m t` for every `t : Fin c`, then `ν ≤ D.indices.card` unconditionally
across both branches of the dichotomy. -/
theorem le_card_indices_of_schedule (D : IndexedSunflowerDecomposition c I₀ A m) {ν : ℕ}
    (hlast : ν ≤ m (Fin.last c))
    (hstep : ∀ t : Fin c, (c - t.val) * m t.succ * ν ≤ m t.castSucc) :
    ν ≤ D.indices.card := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · exact Nat.zero_le _
  · have hm_ge : ∀ d k, c - k = d → ∀ (hk : k ≤ c), 1 ≤ m ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro d
      induction d with
      | zero =>
        intro k hck hk
        have hkc : k = c := by omega
        subst hkc
        exact hν.trans_le hlast
      | succ d ih =>
        intro k hck hk
        have hlt : k < c := by omega
        have hnext : 1 ≤ m ⟨k + 1, by omega⟩ := ih (k + 1) (by omega) (by omega)
        have hmul : 1 ≤ (c - k) * m ⟨k + 1, by omega⟩ * ν :=
          Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hlt) hnext) hν
        exact hmul.trans (hstep ⟨k, hlt⟩)
    by_cases heq : D.coreSize = c
    · rw [D.card_indices_eq_of_coreSize_eq heq]
      exact hlast
    · have hlt : D.coreSize < c := lt_of_le_of_ne D.coreSize_le heq
      let t : Fin c := ⟨D.coreSize, hlt⟩
      have hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩ :=
        hm_ge (c - (D.coreSize + 1)) (D.coreSize + 1) rfl (by omega)
      have hmul := D.schedule_le_mul_card_indices hlt hp
      have hpos : 0 < (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ :=
        Nat.mul_pos (Nat.sub_pos_of_lt hlt) hp
      exact Nat.le_of_mul_le_mul_left ((hstep t).trans hmul) hpos

end IndexedSunflowerDecomposition

/-- Recursive core-growing step for `exists_indexedSunflowerDecomposition`: given a current core
`S` of size `t ≤ c` and an index subset `J ⊆ I₀` of exact size `m ⟨t, _⟩` containing `S`, either
extend `S` by a frequent outside element or terminate via
`exists_disjointPetals_of_freq_lt_sharp`. -/
private theorem exists_indexedSunflowerDecomposition_step {c : ℕ} {I₀ : Finset ι}
    {A : ι → Finset α} {m : Fin (c + 1) → ℕ} (hA : ∀ i ∈ I₀, (A i).card ≤ c) :
    ∀ (r t : ℕ), c - t = r → ∀ (ht : t ≤ c) (S : Finset α) (J : Finset ι),
      S.card = t → J ⊆ I₀ → J.card = m ⟨t, by omega⟩ → (∀ i ∈ J, S ⊆ A i) →
      Nonempty (IndexedSunflowerDecomposition c I₀ A m)
  | 0, t, hr, ht, S, J, hScard, hJsub, hJcard, hJS => by
    have htc : t = c := by omega
    subst htc
    refine ⟨⟨t, le_rfl, S, hScard, J, hJsub, hJS, Or.inl ⟨rfl, hJcard, fun i hi => ?_⟩⟩⟩
    exact (eq_of_subset_of_card_le (hJS i hi) (by rw [hScard]; exact hA i (hJsub hi))).symm
  | r + 1, t, hr, ht, S, J, hScard, hJsub, hJcard, hJS => by
    have hlt : t < c := by omega
    by_cases hex : ∃ a, a ∉ S ∧ m ⟨t + 1, by omega⟩ ≤ (J.filter (fun i => a ∈ A i)).card
    · obtain ⟨a, haS, hfreq⟩ := hex
      obtain ⟨J', hJ'sub, hJ'card⟩ := exists_subset_card_eq hfreq
      refine exists_indexedSunflowerDecomposition_step hA r (t + 1) (by omega) (by omega)
        (insert a S) J' (by rw [card_insert_of_notMem haS, hScard])
        (hJ'sub.trans ((filter_subset _ _).trans hJsub)) hJ'card (fun i hi => ?_)
      have hmem := mem_filter.1 (hJ'sub hi)
      exact insert_subset hmem.2 (hJS i hmem.1)
    · have hfreq : ∀ a, a ∉ S → (J.filter (fun i => a ∈ A i)).card < m ⟨t + 1, by omega⟩ := by
        intro a haS
        exact lt_of_not_ge fun hge => hex ⟨a, haS, hge⟩
      obtain ⟨I', hI'sub, hI'card, hI'disj⟩ :=
        exists_disjointPetals_of_freq_lt_sharp hScard hJS (fun i hi => hA i (hJsub hi)) hfreq
      have hI'bound :
          m ⟨t, by omega⟩ ≤ ((c - t) * (m ⟨t + 1, by omega⟩ - 1) + 1) * I'.card := by
        rw [← hJcard]
        exact hI'card.trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1))
      exact ⟨⟨t, ht, S, hScard, I', hI'sub.trans hJsub, fun i hi => hJS i (hI'sub hi),
        Or.inr ⟨hlt, hI'disj, ⟨J, hJsub, hI'sub, hJcard, hJS⟩, hI'bound⟩⟩⟩

/-- **Existence of an indexed core-and-disjoint-petals decomposition.** Given a finite family
`A : ι → Finset α` on `I₀` with `∀ i ∈ I₀, (A i).card ≤ c` and any threshold schedule
`m : Fin (c + 1) → ℕ` with `m 0 ≤ I₀.card`, there exists an
`IndexedSunflowerDecomposition c I₀ A m`. -/
theorem exists_indexedSunflowerDecomposition {c : ℕ} {I₀ : Finset ι}
    {A : ι → Finset α} {m : Fin (c + 1) → ℕ}
    (hA : ∀ i ∈ I₀, (A i).card ≤ c) (hm0 : m 0 ≤ I₀.card) :
    Nonempty (IndexedSunflowerDecomposition c I₀ A m) := by
  obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := exists_subset_card_eq hm0
  exact exists_indexedSunflowerDecomposition_step hA c 0 (Nat.sub_zero c) (Nat.zero_le c)
    ∅ J₀ card_empty hJ₀sub hJ₀card (fun _ _ => empty_subset _)

end Decomposition

section Witnesses

-- Non-vacuity witness for `exists_disjointPetals_of_freq_lt_sharp`: 4 sets `{0, i + 1}` with
-- shared core `{0}` and outside elements appearing `< 2` times yield all 4 indices with pairwise
-- disjoint petals.
private example :
    ∃ I' ⊆ (Finset.univ : Finset (Fin 4)),
      4 ≤ I'.card ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j →
        Disjoint (({0, i.val + 1} : Finset ℕ) \ {0}) (({0, j.val + 1} : Finset ℕ) \ {0}) := by
  let A : Fin 4 → Finset ℕ := fun i => {0, i.val + 1}
  have hfreq : ∀ a : ℕ, a ∉ ({0} : Finset ℕ) →
      ((Finset.univ : Finset (Fin 4)).filter (fun i => a ∈ A i)).card < 2 := by
    intro a ha
    have ha0 : a ≠ 0 := fun h => ha (mem_singleton.2 h)
    have hsub : (Finset.univ : Finset (Fin 4)).filter (fun i => a ∈ A i) ⊆
        (Finset.univ : Finset (Fin 4)).filter (fun i => i.val + 1 = a) := fun i hi => by
      have hmem := (mem_filter.1 hi).2
      simp only [A, mem_insert, mem_singleton] at hmem
      exact mem_filter.2 ⟨mem_univ i, (hmem.resolve_left ha0).symm⟩
    have hle : ((Finset.univ : Finset (Fin 4)).filter (fun i => i.val + 1 = a)).card ≤ 1 :=
      card_le_one.2 fun i hi j hj => Fin.ext (by
        have hi' := (mem_filter.1 hi).2
        have hj' := (mem_filter.1 hj).2
        omega)
    have hlt := card_le_card hsub
    omega
  obtain ⟨I', hsub, hcard, hdisj⟩ :=
    exists_disjointPetals_of_freq_lt_sharp (c := 2) (t := 1) (p := 2) (by decide)
      (by decide) (by decide) hfreq
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  exact ⟨I', hsub, by omega, hdisj⟩

-- Non-vacuity witness forcing the full-core branch (`ℓ = c = 2`) on constant family `{0, 1}`
-- and exercising `isSunflower_image`, `exists_enclosing`, and `le_card_indices_of_schedule`.
private example :
    let m : Fin 3 → ℕ := fun | 0 => 10 | 1 => 4 | 2 => 2
    ∃ D : IndexedSunflowerDecomposition 2 (Finset.univ : Finset (Fin 10))
        (fun _ => ({0, 1} : Finset ℕ)) m,
      D.coreSize = 2 ∧ D.indices.card = 2 ∧ 1 ≤ D.indices.card ∧
      Cslib.IsSunflower (D.indices.image fun _ => ({0, 1} : Finset ℕ)) D.core ∧
      (∃ J ⊆ (Finset.univ : Finset (Fin 10)),
        D.indices ⊆ J ∧ J.card = m ⟨D.coreSize, Nat.lt_succ_of_le D.coreSize_le⟩) ∧
      ∀ i ∈ D.indices, ({0, 1} : Finset ℕ) = D.core := by
  intro m
  obtain ⟨D⟩ := exists_indexedSunflowerDecomposition (c := 2)
    (I₀ := (Finset.univ : Finset (Fin 10))) (A := fun _ => ({0, 1} : Finset ℕ)) (m := m)
    (by decide) (by decide)
  have hfull : D.coreSize = 2 := by
    by_contra hne
    have hlt : D.coreSize < 2 := lt_of_le_of_ne D.coreSize_le hne
    have hle1 : D.indices.card ≤ 1 := card_le_one.2 fun i hi j hj => by
      by_contra hij
      have hpos : 0 < (({0, 1} : Finset ℕ) \ D.core).card := by
        rw [card_sdiff_of_subset (D.core_subset i hi), D.core_card]
        have h2 : ({0, 1} : Finset ℕ).card = 2 := by decide
        omega
      obtain ⟨x, hx⟩ := card_pos.1 hpos
      exact Finset.disjoint_left.1 (D.disjoint_petals hi hj hij) hx hx
    have hsharp := D.schedule_le_sharp_mul_card_indices hlt
    rcases (show D.coreSize = 0 ∨ D.coreSize = 1 by omega) with h0 | h1
    · simp only [h0, m] at hsharp
      omega
    · simp only [h1, m] at hsharp
      omega
  obtain ⟨J, hJsub, hDJ, hJcard, _⟩ := D.exists_enclosing
  have hsched : 1 ≤ D.indices.card :=
    D.le_card_indices_of_schedule (ν := 1) (by decide) (by decide)
  exact ⟨D, hfull, D.card_indices_eq_of_coreSize_eq hfull, hsched, D.isSunflower_image,
    ⟨J, hJsub, hDJ, hJcard⟩, fun i hi => D.apply_eq_core_of_coreSize_eq hfull hi⟩

-- Non-vacuity witness forcing the disjoint-petals branch (`ℓ < c = 2`) and exercising
-- `isSunflower_image`, `containsSunflower_image`, `exists_enclosing`, and
-- `le_card_indices_of_schedule` on injective family `A i = {0, i + 1}`.
private example :
    let m : Fin 3 → ℕ := fun | 0 => 6 | 1 => 3 | 2 => 2
    let A : Fin 6 → Finset ℕ := fun i => {0, i.val + 1}
    ∃ D : IndexedSunflowerDecomposition 2 (Finset.univ : Finset (Fin 6)) A m,
      D.coreSize < 2 ∧ 2 ≤ D.indices.card ∧ 1 ≤ D.indices.card ∧
      Cslib.IsSunflower (D.indices.image A) D.core ∧
      Cslib.ContainsSunflower D.indices.card ((Finset.univ : Finset (Fin 6)).image A) ∧
      ∃ J ⊆ (Finset.univ : Finset (Fin 6)),
        D.indices ⊆ J ∧ J.card = m ⟨D.coreSize, Nat.lt_succ_of_le D.coreSize_le⟩ := by
  intro m A
  obtain ⟨D⟩ := exists_indexedSunflowerDecomposition (c := 2)
    (I₀ := (Finset.univ : Finset (Fin 6))) (A := A) (m := m) (by decide) (by decide)
  have hAinj : Function.Injective A := fun i j hij => by
    have hmem : i.val + 1 ∈ A j := hij ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [A, mem_insert, mem_singleton] at hmem
    exact Fin.ext (by omega)
  have hlt : D.coreSize < 2 := by
    by_contra hge
    have heq : D.coreSize = 2 := by
      have := D.coreSize_le
      omega
    have h2 := D.card_indices_eq_of_coreSize_eq heq
    change D.indices.card = 2 at h2
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (show 1 < D.indices.card by omega)
    exact hij (hAinj ((D.apply_eq_core_of_coreSize_eq heq hi).trans
      (D.apply_eq_core_of_coreSize_eq heq hj).symm))
  have hcard : 2 ≤ D.indices.card := by
    have hsharp := D.schedule_le_sharp_mul_card_indices hlt
    rcases (show D.coreSize = 0 ∨ D.coreSize = 1 by omega) with h0 | h1
    · simp only [h0, m] at hsharp
      omega
    · simp only [h1, m] at hsharp
      omega
  obtain ⟨J, hJsub, hDJ, hJcard, _⟩ := D.exists_enclosing
  have hsched : 1 ≤ D.indices.card :=
    D.le_card_indices_of_schedule (ν := 1) (by decide) (by decide)
  exact ⟨D, hlt, hcard, hsched, D.isSunflower_image,
    D.containsSunflower_image (hAinj.injOn), ⟨J, hJsub, hDJ, hJcard⟩⟩

-- Automation API witness (`@[simp]` and `scoped grind_pattern` directly on structure fields).
open scoped Cslib.Combinatorics.Sunflower.IndexedDecomposition in
private example {ι α : Type*} [DecidableEq α] {c : ℕ} {I₀ : Finset ι} {A : ι → Finset α}
    {m : Fin (c + 1) → ℕ} (D : IndexedSunflowerDecomposition c I₀ A m) :
    D.core.card ≤ c := by
  grind

end Witnesses

end Cslib.Combinatorics.Sunflower.IndexedDecomposition
