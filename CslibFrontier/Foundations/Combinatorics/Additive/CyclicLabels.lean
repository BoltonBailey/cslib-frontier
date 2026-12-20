/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Covering a finite abelian group by sums at distinct indices

## Main results

* `Cslib.CyclicBasis.exists_labels`: if `r` positions have at least as many `k`-subsets
  as group elements, then with `t` additional positions, where `2 ^ t` exceeds the group
  order, we can realize every element as a sum at exactly `k + 1` distinct positions.

The argument is original here. Choose random labels for the first block. Each pair of
different subsets collides with probability the reciprocal of the group order. A second
moment bound gives a choice hitting at least half the group. Independent translates of
this image then suffice for full coverage.
-/

namespace Cslib.CyclicBasis

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] {r k t : ℕ}

private theorem sum_collision [DecidableEq G] {s u : Finset (Fin r)}
    (h : ¬ s ⊆ u) :
    Fintype.card G * (∑ a : Fin r → G, if ∑ i ∈ s, a i = ∑ i ∈ u, a i then 1 else 0) =
      Fintype.card (Fin r → G) := by
  obtain ⟨j, hs, hu⟩ := not_subset.mp h
  rw [← card_univ, ← Nat.nsmul_eq_mul, ← sum_const]
  trans ∑ x : G, ∑ a : Fin r → G, if x = (∑ i ∈ u, a i) - ∑ i ∈ s, a i then 1 else 0
  · exact sum_congr rfl fun x _ => (Fintype.sum_equiv
      (Equiv.addRight fun i => if j = i then x else 0) _ _ fun a => by
        simp [sum_add_distrib, hs, hu, eq_sub_iff_add_eq, add_comm]).symm
  · exact (sum_comm ..).trans (by simp)

private theorem energy_lower {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    #s ^ 2 ≤ #(s.image f) *
      (∑ x ∈ s, ∑ y ∈ s, if f y = f x then 1 else 0) := by
  have h := sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1 : ℕ)) (fun z => #{x ∈ s | f x = z})
  have he := sum_fiberwise_of_maps_to' (s := s) (t := s.image f) (g := f)
    (fun _ => mem_image_of_mem _) (fun z => #{x ∈ s | f x = z})
  simp only [sum_const, Nat.nsmul_eq_mul, ← sq] at he
  simpa only [one_mul, one_pow, sum_const, Nat.nsmul_eq_mul, mul_one, ← card_eq_sum_card_image,
    he, ← card_filter] using h

private theorem exists_large_image [DecidableEq G] (hm : Fintype.card G ≤ r.choose k) :
    ∃ a : Fin r → G,
      Fintype.card G ≤ 2 * #((univ.powersetCard k).image fun s => ∑ i ∈ s, a i) := by
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin r)).powersetCard k)
    (by simpa using hm)
  let m := Fintype.card G
  let N := Fintype.card (Fin r → G)
  let hit (a : Fin r → G) (s u : Finset (Fin r)) :=
    if ∑ i ∈ u, a i = ∑ i ∈ s, a i then 1 else (0 : ℕ)
  have hp {s u} (hs : s ∈ B) (hu : u ∈ B) :
      m * (∑ a, hit a s u) ≤ N * (1 + if s = u then m else 0) := by
    by_cases hsu : s = u
    · simp [hsu, hit, N, mul_add, mul_comm]
    rw [ite_eq_right hsu, add_zero, mul_one]
    exact (sum_collision fun h => hsu (eq_of_subset_of_card_le h
      ((mem_powersetCard.mp (hB hs)).2.trans (mem_powersetCard.mp (hB hu)).2.symm).le).symm).le
  have havg : (∑ a, m * (∑ s ∈ B, ∑ u ∈ B, hit a s u)) ≤ ∑ _a : Fin r → G, m * (2 * m) := by
    calc _ = ∑ s ∈ B, ∑ u ∈ B, m * ∑ a, hit a s u := by
            rw [← mul_sum, sum_comm]
            simp_rw [sum_comm (s := univ), mul_sum]
      _ ≤ ∑ s ∈ B, ∑ u ∈ B, N * (1 + if s = u then m else 0) :=
            sum_le_sum fun s hs => sum_le_sum fun u hu => hp hs hu
      _ = _ := by simp [sum_add_distrib, hc, mul_add, add_mul, mul_assoc, mul_comm, mul_two, m, N]
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨a, Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := G))⟩
  simpa only [hc, sq, ← mul_assoc, mul_comm _ 2] using (energy_lower B fun s => ∑ i ∈ s, a i).trans
    (mul_le_mul' (card_le_card (image_mono _ hB)) (Nat.le_of_mul_le_mul_left ha Fintype.card_pos))

private theorem exists_translates (S : Finset G)
    (hS : Fintype.card G ≤ 2 * #S) (ht : Fintype.card G < 2 ^ t) :
    ∃ b : Fin t → G, ∀ z : G, ∃ j, z - b j ∈ S := by
  classical
  let miss (z : G) := Fintype.piFinset fun _ : Fin t => univ.filter fun x : G => z - x ∉ S
  have hm (z : G) (_ : z ∈ univ) : #(miss z) ≤ #Sᶜ ^ t := by
    rw [Fintype.card_piFinset_const, card_equiv (t := Sᶜ) (Equiv.subLeft z) (by simp)]
  have hlt : #(univ.biUnion miss) < #(univ : Finset (Fin t → G)) := by
    refine (card_biUnion_le_card_mul univ miss _ hm).trans_lt ?_
    rw [card_univ, card_univ, Fintype.card_pi_const]
    by_cases he : #Sᶜ = 0
    · rw [he, zero_pow (fun h => absurd (h ▸ ht) (Nat.not_lt_of_ge Fintype.card_pos)), mul_zero]
      exact pow_pos Fintype.card_pos _
    have := card_le_univ S
    exact (Nat.mul_lt_mul_of_pos_right ht (pow_pos (Nat.pos_of_ne_zero he) t)).trans_le
      (mul_pow 2 #Sᶜ t ▸ Nat.pow_le_pow_left (by simp only [card_compl]; omega) t)
  obtain ⟨b, _, h⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨b, fun z => ?_⟩
  by_contra! hf
  exact h (mem_biUnion.mpr ⟨z, mem_univ _, Fintype.mem_piFinset.mpr
    fun j => mem_filter.mpr ⟨mem_univ _, hf j⟩⟩)

/-- A group of order at most `r.choose k` and less than `2 ^ t` has an indexed additive
basis with `r + t` positions, using exactly `k + 1` distinct positions per sum. The labels
themselves may repeat. -/
public theorem exists_labels (hm : Fintype.card G ≤ r.choose k) (ht : Fintype.card G < 2 ^ t) :
    ∃ a : Fin (r + t) → G, ∀ z : G, ∃ s : Finset (Fin (r + t)),
      s.card = k + 1 ∧ ∑ i ∈ s, a i = z := by
  classical
  obtain ⟨a, ha⟩ := exists_large_image hm
  obtain ⟨b, hb⟩ := exists_translates _ ha ht
  refine ⟨Fin.addCases a b, fun z => ?_⟩
  obtain ⟨j, hj⟩ := hb z
  obtain ⟨s, hs, hv⟩ := mem_image.mp hj
  have hn : Fin.natAdd r j ∉ s.map (Fin.castAddEmb t) := fun h =>
    let ⟨i, _, hi⟩ := mem_map.mp h
    Nat.ne_of_lt (i.isLt.trans_le (Nat.le_add_right r j)) (congrArg Fin.val hi)
  exact ⟨insert (Fin.natAdd r j) (s.map (Fin.castAddEmb t)),
    by rw [card_insert_of_notMem hn, card_map, (mem_powersetCard.mp hs).2],
    by simpa [sum_insert hn, sum_map, add_comm] using eq_sub_iff_add_eq.mp hv⟩

end Cslib.CyclicBasis
