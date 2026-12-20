/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import CslibFrontier.Foundations.Combinatorics.SetFamily.Bollobas

/-!
# Private intersections of two families

Suppose every set `A i` meets every set `B j`, and the intersections `A i ∩ B i` are
singletons with distinct elements. Index the pairs by these elements. This situation
arises from choosing private edges in an irredundant rectangle cover.

Erasing each pair's own index gives disjoint diagonals. For a directed crossing from
`i` to `j` to disappear, either `j ∈ A i` or `i ∈ B j`. Greedy selection therefore extracts
an ordered family keeping all forward crossings. Apply the skew Bollobás bound
`Cslib.ForMathlib.Fintype.card_le_choose_of_lt_not_disjoint` to this family.

## Main results

* `Cslib.ForMathlib.Finset.card_le_mul_choose_of_private_inter`: with size bounds `a` and `b`,
  there are at most `(a + b - 1) * (a + b - 2).choose (a - 1)` private intersections.
* `Cslib.ForMathlib.Finset.card_le_four_of_private_inter`: when both bounds are two, four suffices.

These are original bounds.
-/

public section

open Finset

namespace Cslib.ForMathlib.Finset

variable {κ : Type*} [DecidableEq κ] {s : Finset κ} {A B : κ → Finset κ} {a b : ℕ}

private theorem mem_of_private_inter {i : κ} (h : A i ∩ B i = {i}) :
    i ∈ A i ∧ i ∈ B i :=
  mem_inter.mp (h.symm ▸ mem_singleton_self i)

private theorem exists_skew_of_private_inter
    (hA : ∀ i ∈ s, #(A i) ≤ a) (hB : ∀ i ∈ s, #(B i) ≤ b)
    (hd : ∀ i ∈ s, A i ∩ B i = {i})
    (hc : ∀ i ∈ s, ∀ j ∈ s, ¬ Disjoint (A i) (B j))
    {n : ℕ} (hn : (a + b - 1) * n < #s) :
    ∃ f : Fin (n + 1) → κ, (∀ u, f u ∈ s) ∧
      ∀ ⦃u v⦄, u < v → ¬ Disjoint ((A (f u)).erase (f u)) ((B (f v)).erase (f v)) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hn)
    exact ⟨fun _ => i, fun _ => hi, fun u v h => by omega⟩
  | succ n ih =>
    let D (i : κ) := s.filter fun j => i ∈ (B j).erase j
    have hsum : ∑ i ∈ s, #(D i) ≤ ∑ _i ∈ s, (b - 1) := by
      simp only [D, card_filter]
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← card_filter]
      have hjB : j ∈ B j := (mem_of_private_inter (hd j hj)).2
      refine (card_le_card (show {i ∈ s | i ∈ (B j).erase j} ⊆ (B j).erase j from
        fun _ h => (mem_filter.mp h).2)).trans ?_
      rw [card_erase_of_mem hjB]
      exact Nat.sub_le_sub_right (hB j hj) _
    obtain ⟨i, hi, hDi⟩ := exists_le_of_sum_le (card_pos.mp ((Nat.zero_le _).trans_lt hn)) hsum
    let t := s \ (A i ∪ D i)
    have hts : t ⊆ s := sdiff_subset
    obtain ⟨hiA, hiB⟩ := mem_of_private_inter (hd i hi)
    have ht : (a + b - 1) * n < #t := by
      have bound := card_le_card_sdiff_add_card (s := s) (t := A i ∪ D i)
      have hsize := (card_union_le (A i) (D i)).trans (Nat.add_le_add (hA i hi) hDi)
      have hbpos := (card_pos.mpr ⟨i, hiB⟩).trans_le (hB i hi)
      rw [Nat.mul_succ] at hn
      unfold t
      omega
    obtain ⟨f, hf, hsk⟩ := ih (fun j hj => hA j (hts hj)) (fun j hj => hB j (hts hj))
      (fun j hj => hd j (hts hj)) (fun j hj k hk => hc j (hts hj) k (hts hk)) ht
    refine ⟨Fin.cons i f, ?_, ?_⟩
    · intro u
      cases u using Fin.cases with
      | zero => exact hi
      | succ u => exact hts (hf u)
    intro u v huv
    cases v using Fin.cases with
    | zero => exact (Fin.not_lt_zero u huv).elim
    | succ v =>
      cases u using Fin.cases with
      | succ u => exact hsk (Fin.succ_lt_succ_iff.mp huv)
      | zero =>
        let j := f v
        obtain ⟨hj, hjout⟩ := mem_sdiff.mp (hf v)
        have hja : j ∉ A i := fun h => hjout (mem_union_left _ h)
        have hij : i ≠ j := fun h => hja (h ▸ hiA)
        have hib : i ∉ B j := fun h => hjout (mem_union_right _
          (mem_filter.mpr ⟨hj, mem_erase.mpr ⟨hij, h⟩⟩))
        obtain ⟨w, hwA, hwB⟩ := not_disjoint_iff.mp (hc i hi j hj)
        exact not_disjoint_iff.mpr ⟨w, mem_erase.mpr ⟨ne_of_mem_of_not_mem hwB hib, hwA⟩,
          mem_erase.mpr ⟨ne_of_mem_of_not_mem hwA hja, hwB⟩⟩

/-- A pair of cross-intersecting families with distinct singleton diagonal intersections
has at most `(a+b-1) * choose (a+b-2) (a-1)` pairs when the two sizes are bounded by `a, b`. -/
theorem card_le_mul_choose_of_private_inter
    (hA : ∀ i ∈ s, #(A i) ≤ a) (hB : ∀ i ∈ s, #(B i) ≤ b)
    (hd : ∀ i ∈ s, A i ∩ B i = {i})
    (hc : ∀ i ∈ s, ∀ j ∈ s, ¬ Disjoint (A i) (B j)) :
    #s ≤ (a + b - 1) * (a + b - 2).choose (a - 1) := by
  by_contra! h
  obtain ⟨f, hf, hsk⟩ := exists_skew_of_private_inter hA hB hd hc h
  have hp (i) : f i ∈ A (f i) ∧ f i ∈ B (f i) :=
    mem_of_private_inter (hd _ (hf i))
  have h1 := Cslib.ForMathlib.Fintype.card_le_choose_of_lt_not_disjoint
    (fun i => (A (f i)).erase (f i)) (fun i => (B (f i)).erase (f i))
    (r := a - 1) (s := b - 1)
    (fun i => by
      rw [card_erase_of_mem (hp i).1]
      exact Nat.sub_le_sub_right (hA _ (hf i)) _)
    (fun i => by
      rw [card_erase_of_mem (hp i).2]
      exact Nat.sub_le_sub_right (hB _ (hf i)) _)
    (fun i => disjoint_left.mpr fun w hwA hwB => (mem_erase.mp hwA).1
      (mem_singleton.mp (hd _ (hf i) ▸ mem_inter.mpr ⟨(mem_erase.mp hwA).2,
        (mem_erase.mp hwB).2⟩))) hsk
  have ha := (card_pos.mpr ⟨_, (hp 0).1⟩).trans_le (hA _ (hf 0))
  have hb := (card_pos.mpr ⟨_, (hp 0).2⟩).trans_le (hB _ (hf 0))
  rw [Fintype.card_fin, show a - 1 + (b - 1) = a + b - 2 by omega] at h1
  exact Nat.not_succ_le_self _ h1

-- If T meets P and Q but has a point outside their union, its other point meets both.
private theorem common_of_two {T P Q : Finset κ} {i : κ}
    (hT : #T ≤ 2) (hi : i ∈ T) (hout : i ∉ P ∪ Q)
    (hP : ¬ Disjoint T P) (hQ : ¬ Disjoint T Q) :
    ∃ x ∈ T, x ∈ P ∩ Q := by
  obtain ⟨x, hx, hxp⟩ := not_disjoint_iff.mp hP
  obtain ⟨y, hy, hyq⟩ := not_disjoint_iff.mp hQ
  have ht : #(T.erase i) ≤ 1 := by
    rw [card_erase_of_mem hi]
    omega
  have heq : x = y := card_le_one_iff.mp ht
    (mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_union_left Q hxp) hout, hx⟩)
    (mem_erase.mpr ⟨ne_of_mem_of_not_mem (mem_union_right P hyq) hout, hy⟩)
  exact ⟨x, hx, mem_inter.mpr ⟨hxp, heq.symm ▸ hyq⟩⟩

/-- With at most two elements on each side, there are at most four private intersections.
If either family contains two disjoint sets, their union contains every index. Otherwise
all sets meet pairwise, so fixing one pair forces every index into that pair's union. -/
theorem card_le_four_of_private_inter
    (hA : ∀ i ∈ s, #(A i) ≤ 2) (hB : ∀ i ∈ s, #(B i) ≤ 2)
    (hd : ∀ i ∈ s, A i ∩ B i = {i})
    (hc : ∀ i ∈ s, ∀ j ∈ s, ¬ Disjoint (A i) (B j)) :
    #s ≤ 4 := by
  by_contra! hs
  have hout {P Q : Finset κ} (hP : #P ≤ 2) (hQ : #Q ≤ 2) :
      ∃ i ∈ s, i ∉ P ∪ Q := by
    have hlt : #(P ∪ Q) < #s :=
      (card_union_le _ _).trans_lt ((Nat.add_le_add hP hQ).trans_lt hs)
    obtain ⟨i, hi⟩ := sdiff_nonempty_of_card_lt_card hlt
    exact ⟨i, mem_sdiff.mp hi⟩
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_lt_succ 3 |>.trans hs)
  obtain ⟨j, hj, hji⟩ := hout (hA i hi) (hB i hi)
  have hAA : ¬ Disjoint (A j) (A i) := by
    obtain ⟨k, hk, hkout⟩ := hout (hA j hj) (hA i hi)
    obtain ⟨x, -, hx⟩ := common_of_two (hB k hk) (mem_of_private_inter (hd k hk)).2 hkout
      (disjoint_comm.not.mpr (hc j hj k hk)) (disjoint_comm.not.mpr (hc i hi k hk))
    exact not_disjoint_iff.mpr ⟨x, mem_inter.mp hx⟩
  have hBB : ¬ Disjoint (B j) (B i) := by
    obtain ⟨k, hk, hkout⟩ := hout (hB j hj) (hB i hi)
    obtain ⟨x, -, hx⟩ := common_of_two (hA k hk) (mem_of_private_inter (hd k hk)).1 hkout
      (hc k hk j hj) (hc k hk i hi)
    exact not_disjoint_iff.mpr ⟨x, mem_inter.mp hx⟩
  obtain ⟨hjA, hjB⟩ := mem_of_private_inter (hd j hj)
  obtain ⟨x, hx, hx'⟩ := common_of_two (hA j hj) hjA hji hAA (hc j hj i hi)
  obtain ⟨y, hy, hy'⟩ := common_of_two (hB j hj) hjB hji (disjoint_comm.not.mpr (hc i hi j hj)) hBB
  rw [hd i hi, mem_singleton] at hx' hy'
  subst x y
  have hij : i = j := mem_singleton.mp (hd j hj ▸ mem_inter.mpr ⟨hx, hy⟩)
  exact hji (mem_union_left _ (hij ▸ (mem_of_private_inter (hd i hi)).1))

end Cslib.ForMathlib.Finset
