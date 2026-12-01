/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Signs of permutations restricted to invariant sets

The sign of a permutation of a finite linear order is the product of `-1` over its inversions
(`Equiv.Perm.sign_eq_prod_inversions`). For a permutation `σ` of a finite type and a `σ`-invariant
set `B`, write `σ_B` for `σ` on `B` and the identity elsewhere (`Equiv.Perm.restrictTo`). If `σ` has
no fixed points, then summing `(-1) ^ |B| sign σ_B` over the invariant sets `B` avoiding a point
`r` gives `1` when `σ` is a single cycle and `0` otherwise (`Equiv.Perm.sum_invariantWeight`). The
sum is `∏ (1 - 1)` over the cycles not through `r`: toggling the cycle of a point outside the cycle
of `r` changes the sign.
This is the cancellation in the proof of Proposition 9 of the manuscript of #8623
[Anonymous, Proposition 9][Anonymous2026MonotoneCNF].

## Main definitions

* `Equiv.Perm.restrictTo`: a permutation on an invariant set and the identity elsewhere.
* `Equiv.Perm.invariantWeight`: the signed weight `(-1) ^ |B| sign σ_B` of an invariant set.

## Main results

* `Equiv.Perm.sign_eq_prod_inversions`: the sign as a product over the inversions.
* `Equiv.Perm.sum_invariantWeight`: the cancellation.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Proposition 9][Anonymous2026MonotoneCNF]
-/

public section

open Finset

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The sign by inversions.** On a finite linear order, the sign of a permutation is the product
of `-1` over its inversions, the pairs `u < v` with `τ v < τ u`. This is
`Equiv.Perm.sign_eq_prod_prod_Ioi` transported from `Fin n` along the order isomorphism. -/
theorem sign_eq_prod_inversions [LinearOrder α] (τ : Perm α) :
    (sign τ : ℤ) = ∏ p ∈ univ.filter (fun p : α × α => p.1 < p.2),
      if τ p.2 < τ p.1 then -1 else 1 := by
  set e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  set τ' : Perm (Fin (Fintype.card α)) := (e.symm.toEquiv.trans τ).trans e.toEquiv
  have hs : sign τ' = sign τ := sign_symm_trans_trans τ e.toEquiv
  rw [← hs, sign_eq_prod_prod_Ioi, Units.coe_prod]
  simp only [Units.coe_prod, apply_ite Units.val, Units.val_one, Units.val_neg]
  rw [prod_sigma']
  refine prod_nbij' (fun x => (e.symm x.1, e.symm x.2)) (fun q => ⟨e q.1, e q.2⟩)
    (fun x hx => ?_) (fun q hq => ?_) (fun x _ => ?_) (fun q _ => ?_) (fun x hx => ?_)
  · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    simpa using hx
  · simp only [mem_filter, mem_univ, true_and] at hq
    simpa using hq
  · simp
  · simp
  · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    simp only [τ', trans_apply]
    have hne : τ (e.symm x.2) ≠ τ (e.symm x.1) := fun h =>
      (ne_of_lt hx) (e.symm.injective (τ.injective h)).symm
    by_cases h : τ (e.symm x.1) < τ (e.symm x.2)
    · simp [h, not_lt_of_gt h]
    · have h' : τ (e.symm x.2) < τ (e.symm x.1) := lt_of_le_of_ne (not_lt.1 h) hne
      simp [h, h']

/-- `σ` on a `σ`-invariant set `B` and the identity elsewhere. -/
@[expose] def restrictTo (σ : Perm α) (B : Finset α) (hB : ∀ a, σ a ∈ B ↔ a ∈ B) : Perm α :=
  ofSubtype (σ.subtypePerm hB)

omit [Fintype α] in
/-- `σ_B` agrees with `σ` on `B`. -/
theorem restrictTo_apply_of_mem (σ : Perm α) {B : Finset α} (hB : ∀ a, σ a ∈ B ↔ a ∈ B) {a : α}
    (ha : a ∈ B) : restrictTo σ B hB a = σ a := by
  simp [restrictTo, ofSubtype_apply_of_mem _ ha]

omit [Fintype α] in
/-- `σ_B` fixes the points outside `B`. -/
theorem restrictTo_apply_of_notMem (σ : Perm α) {B : Finset α} (hB : ∀ a, σ a ∈ B ↔ a ∈ B)
    {a : α} (ha : a ∉ B) : restrictTo σ B hB a = a :=
  ofSubtype_apply_of_not_mem _ ha

/-- The sign of `σ_B` is the sign of `σ` as a permutation of `B`. -/
theorem sign_restrictTo (σ : Perm α) (B : Finset α) (hB : ∀ a, σ a ∈ B ↔ a ∈ B) :
    sign (restrictTo σ B hB) = sign (σ.subtypePerm hB) :=
  sign_ofSubtype _

omit [Fintype α] in
/-- On disjoint invariant sets the restrictions multiply. -/
theorem restrictTo_union (σ : Perm α) {B C : Finset α} (hB : ∀ a, σ a ∈ B ↔ a ∈ B)
    (hC : ∀ a, σ a ∈ C ↔ a ∈ C) (hBC : _root_.Disjoint B C) :
    restrictTo σ (B ∪ C) (fun a => by simp [hB, hC]) = restrictTo σ B hB * restrictTo σ C hC := by
  ext a
  by_cases haB : a ∈ B
  · have haC : a ∉ C := disjoint_left.mp hBC haB
    rw [restrictTo_apply_of_mem _ _ (mem_union_left _ haB), mul_apply,
      restrictTo_apply_of_notMem _ hC haC, restrictTo_apply_of_mem _ hB haB]
  · by_cases haC : a ∈ C
    · have hσB : σ a ∉ B := disjoint_right.mp hBC ((hC a).mpr haC)
      rw [restrictTo_apply_of_mem _ _ (mem_union_right _ haC), mul_apply,
        restrictTo_apply_of_mem _ hC haC, restrictTo_apply_of_notMem _ hB hσB]
    · rw [restrictTo_apply_of_notMem _ _ (by simp [haB, haC]), mul_apply,
        restrictTo_apply_of_notMem _ hC haC, restrictTo_apply_of_notMem _ hB haB]

omit [Fintype α] [DecidableEq α] in
/-- An invariant set contains the cycle of each of its points. -/
theorem SameCycle.mem_of_invariant [Finite α] {σ : Perm α} {B : Finset α}
    (hB : ∀ a, σ a ∈ B ↔ a ∈ B) {a b : α} (hab : σ.SameCycle a b) (ha : a ∈ B) : b ∈ B := by
  obtain ⟨i, -, rfl⟩ := hab.exists_pow_eq'
  clear hab
  induction i with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ', mul_apply, hB]; exact ih

/-- The signed weight `(-1) ^ |B| sign σ_B` of an invariant set `B`, and `0` for other sets. -/
@[expose] def invariantWeight (σ : Perm α) (B : Finset α) : ℤ :=
  if hB : ∀ a, σ a ∈ B ↔ a ∈ B then (-1) ^ B.card * (sign (restrictTo σ B hB) : ℤ) else 0

/-- The cycle of a point that `σ` moves is invariant, and `σ` on it is the cycle of the point. -/
theorem restrictTo_cycleOf (σ : Perm α) (u : α) :
    ∃ hO : ∀ a, σ a ∈ (σ.cycleOf u).support ↔ a ∈ (σ.cycleOf u).support,
      restrictTo σ _ hO = σ.cycleOf u := by
  have hO (a : α) : σ a ∈ (σ.cycleOf u).support ↔ a ∈ (σ.cycleOf u).support := by
    simp only [mem_support_cycleOf_iff, sameCycle_apply_right]
  refine ⟨hO, ?_⟩
  ext a
  by_cases ha : a ∈ (σ.cycleOf u).support
  · rw [restrictTo_apply_of_mem _ _ ha, (mem_support_cycleOf_iff.mp ha).1.cycleOf_apply]
  · rw [restrictTo_apply_of_notMem _ _ ha]
    exact (notMem_support.mp ha).symm

/-- Adding the cycle of a moved point to a disjoint invariant set negates the weight. -/
theorem invariantWeight_union_cycleOf (σ : Perm α) {u : α} (hu : σ u ≠ u) {B : Finset α}
    (hB : ∀ a, σ a ∈ B ↔ a ∈ B) (hdisj : _root_.Disjoint B (σ.cycleOf u).support) :
    invariantWeight σ (B ∪ (σ.cycleOf u).support) = -invariantWeight σ B := by
  obtain ⟨hO, hres⟩ := restrictTo_cycleOf σ u
  have hBO : ∀ a, σ a ∈ B ∪ (σ.cycleOf u).support ↔ a ∈ B ∪ (σ.cycleOf u).support := fun a => by
    simp [hB, hO]
  rw [invariantWeight, dite_eq_left hBO, invariantWeight, dite_eq_left hB,
    card_union_of_disjoint hdisj, restrictTo_union σ hB hO hdisj, hres, map_mul,
    (isCycle_cycleOf σ hu).sign, pow_add]
  push_cast
  have h2 : ((-1 : ℤ) ^ (σ.cycleOf u).support.card) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(sign (restrictTo σ B hB) : ℤ) * (-1) ^ B.card) * h2

open Classical in
/-- **The cancellation of the cycles not through `r`.** For a permutation without fixed points,
the weights of the invariant sets avoiding `r` sum to `1` if the permutation is a single cycle and
to `0` otherwise. -/
theorem sum_invariantWeight (σ : Perm α) (hσ : ∀ a, σ a ≠ a) (r : α) :
    ∑ B ∈ univ.filter (fun B : Finset α => r ∉ B), invariantWeight σ B =
      if σ.IsCycleOn _root_.Set.univ then 1 else 0 := by
  split_ifs with hcyc
  · -- Only the empty set is invariant and avoids `r`.
    rw [sum_eq_single_of_mem ∅ (by simp) fun B hB hne => ?_]
    · have h1 : restrictTo σ ∅ (by simp) = 1 := by
        ext a; exact restrictTo_apply_of_notMem _ _ (notMem_empty a)
      simp [invariantWeight, h1]
    · rw [invariantWeight, dite_eq_right]
      rintro hinv
      obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp hne
      exact (mem_filter.mp hB).2 (SameCycle.mem_of_invariant hinv
        (hcyc.2 (_root_.Set.mem_univ a) (_root_.Set.mem_univ r)) ha)
  · -- Toggle the cycle of a point outside the cycle of `r`.
    obtain ⟨u, hu⟩ : ∃ u, ¬σ.SameCycle r u := by
      by_contra h
      push Not at h
      exact hcyc ⟨_root_.Set.bijOn_univ.mpr σ.bijective, fun x _ y _ =>
        (h x).symm.trans (h y)⟩
    obtain ⟨hO, -⟩ := restrictTo_cycleOf σ u
    set O := (σ.cycleOf u).support
    have huO : u ∈ O := mem_support_cycleOf_iff.mpr ⟨SameCycle.refl _ _, mem_support.mpr (hσ u)⟩
    have hrO : r ∉ O := fun h => hu (mem_support_cycleOf_iff.mp h).1.symm
    have hinv_iff (B : Finset α) :
        (∀ a, σ a ∈ symmDiff B O ↔ a ∈ symmDiff B O) ↔ ∀ a, σ a ∈ B ↔ a ∈ B := by
      constructor
      · intro h a
        have := h a
        rw [mem_symmDiff, mem_symmDiff, hO] at this
        tauto
      · intro h a
        rw [mem_symmDiff, mem_symmDiff, hO, h a]
    -- An invariant set contains `O` or is disjoint from it.
    have hdich (B : Finset α) (hB : ∀ a, σ a ∈ B ↔ a ∈ B) : O ⊆ B ∨ _root_.Disjoint B O := by
      by_cases h : ∃ a ∈ O, a ∈ B
      · obtain ⟨a, haO, haB⟩ := h
        left
        intro b hb
        exact SameCycle.mem_of_invariant hB
          ((mem_support_cycleOf_iff.mp haO).1.symm.trans (mem_support_cycleOf_iff.mp hb).1) haB
      · push Not at h
        exact .inr (disjoint_left.mpr fun a ha haO => h a haO ha)
    refine sum_involution (fun B _ => symmDiff B O) (fun B hB => ?_) (fun B _ _ => ?_)
      (fun B hB => ?_) (fun B _ => symmDiff_symmDiff_cancel_right _ _)
    · by_cases hinv : ∀ a, σ a ∈ B ↔ a ∈ B
      · rcases hdich B hinv with hsub | hdisj
        · have hsd : ∀ a, σ a ∈ B \ O ↔ a ∈ B \ O := fun a => by simp [mem_sdiff, hinv, hO]
          have h := invariantWeight_union_cycleOf σ (hσ u) hsd disjoint_sdiff_self_left
          rw [sdiff_union_of_subset hsub] at h
          rw [symmDiff_of_ge hsub, h]
          ring
        · rw [hdisj.symmDiff_eq_sup, invariantWeight_union_cycleOf σ (hσ u) hinv hdisj]
          ring
      · rw [invariantWeight, dite_eq_right hinv, invariantWeight,
          dite_eq_right fun h => hinv ((hinv_iff B).mp h)]
        ring
    · intro h
      have hO0 := symmDiff_eq_left.mp h
      rw [hO0, bot_eq_empty] at huO
      exact notMem_empty u huO
    · simp only [mem_filter, mem_univ, true_and, mem_symmDiff, not_or, not_and, not_not] at hB ⊢
      exact ⟨fun h => absurd h hB, fun h => absurd h hrO⟩

end Equiv.Perm
