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
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sums over families of subsets of bounded total size

The pointwise cardinalities partition the bounded families into products of fixed-size
powersets. The value assigned to a family can lie in any additive commutative monoid.

## Main results

* `Cslib.ForMathlib.Finset.sum_degreeArrays_eq_sum_subsets` reindexes the sum over all families of
  subsets of bounded total size by their tuple of cardinalities.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

/-- Group a sum over tuples of subsets by their separate sizes under a global cardinality cap.
Each summand belongs to exactly one feasible degree array. -/
theorem sum_degreeArrays_eq_sum_subsets {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] (T : ι → Finset α) (K : ℕ) (f : (ι → Finset α) → R) :
    (∑ d : ι → Fin (K + 1) with (∑ i, (d i).val) ≤ K ∧ ∀ i, (d i).val ≤ #(T i),
      ∑ S : (i : ι) → ↥((T i).powersetCard (d i)), f (fun i => (S i).val)) =
    ∑ S ∈ Fintype.piFinset (fun i => (T i).powerset) with ∑ i, #(S i) ≤ K, f S := by
  classical
  let domain := (Fintype.piFinset fun i => (T i).powerset).filter fun S => ∑ i, #(S i) ≤ K
  let degree (S : ι → Finset α) (i : ι) := Fin.ofNat (K + 1) #(S i)
  have hd {S : ι → Finset α} (h : S ∈ domain) (i : ι) : (degree S i).val = #(S i) :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((single_le_sum (f := fun i => #(S i))
      (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (mem_filter.mp h).2))
  have hmap {S : ι → Finset α} (h : S ∈ domain) :
      (∑ i, (degree S i).val) ≤ K ∧ ∀ i, (degree S i).val ≤ #(T i) := by
    simp only [hd h]
    exact ⟨(mem_filter.mp h).2, fun i => card_le_card
      (mem_powerset.mp (Fintype.mem_piFinset.mp (mem_filter.mp h).1 i))⟩
  rw [← sum_fiberwise_of_maps_to (s := domain) (g := degree) (t := univ.filter
    (fun d : ι → Fin (K + 1) => (∑ i, (d i).val) ≤ K ∧ ∀ i, (d i).val ≤ #(T i)))
    (fun _ h => mem_filter.mpr ⟨mem_univ _, hmap h⟩)]
  apply sum_congr rfl
  intro d hdm
  have hcap := (mem_filter.mp hdm).2.1
  have hf (S : ι → Finset α) : S ∈ domain.filter (degree · = d) ↔
      ∀ i, S i ∈ (T i).powersetCard (d i) := by
    constructor
    · intro h i
      obtain ⟨hS, he⟩ := mem_filter.mp h
      exact mem_powersetCard.mpr ⟨mem_powerset.mp (Fintype.mem_piFinset.mp (mem_filter.mp hS).1 i),
        (hd hS i).symm.trans (congrArg Fin.val (congrFun he i))⟩
    · intro h
      have hS : S ∈ domain := mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (mem_powersetCard.mp (h i)).1,
          (sum_congr rfl fun i _ => (mem_powersetCard.mp (h i)).2).le.trans hcap⟩
      exact mem_filter.mpr ⟨hS, funext fun i =>
        Fin.ext ((hd hS i).trans (mem_powersetCard.mp (h i)).2)⟩
  let e := Equiv.subtypePiEquivPi (p := fun i S => S ∈ (T i).powersetCard (d i))
  let := Fintype.ofEquiv ((i : ι) → ↥((T i).powersetCard (d i))) e.symm
  rw [sum_subtype _ hf]
  exact e.symm.sum_comp (fun S => f S.val)

end Cslib.ForMathlib.Finset
