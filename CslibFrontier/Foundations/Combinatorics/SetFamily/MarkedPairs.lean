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
import CslibFrontier.Foundations.Combinatorics.SetFamily.Bollobas
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set pairs with distinct singleton intersections

Suppose every left set meets every other right set, and the diagonal intersections are distinct
singletons. How many pairs of total size at most k can there be? The theorem below gives
a constant times the middle layer of the k-cube. The proof uses the two-families inequality
[Bollobas1965]. It bounds the number of variables witnessed by small certificates in
Boolean functions. The two side lengths may trade off differently at every index.

Label the pairs by their diagonal points. Retain a set I of these labels. For the i-th pair
let h be the number of retained labels in its union and charge it h (2/3)^h at each such label.
Maximizing a potential ensures that at least half the labels survive and that every label
has total charge at most 15. Greedily take a pair of minimum charge and discard all pairs
sharing a retained label with it. This removes at most 15 (3/2)^h pairs. In the chosen
subfamily, removing I from both sides restores the ordinary two-families hypotheses.
The smaller binomial coefficients in that inequality pay for the discarded pairs.

## Main result

* `Cslib.ForMathlib.Finset.card_le_choose_of_singleton_inter` allows nonuniform sizes and
  arbitrary finite subfamilies.

## References

* [B. Bollobás, *On Generalized Graphs*][Bollobas1965], the two-families inequality.
-/

public section

open Finset

namespace Cslib.ForMathlib.Finset

variable {α : Type*} [DecidableEq α]

namespace MarkedPairs

private def charge (h : ℕ) : ℚ := h * (2 / 3 : ℚ) ^ h

private def bonus (h : ℕ) : ℚ := (h + 3 : ℚ) * (2 / 3 : ℚ) ^ h

private theorem charge_nonneg (h : ℕ) : 0 ≤ charge h := by
  unfold charge
  positivity

private theorem bonus_step (h : ℕ) :
    2 * bonus (h + 1) + charge (h + 1) = 2 * bonus h := by
  unfold bonus charge
  simp only [pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem bonus_le (h : ℕ) : bonus h ≤ 3 := by
  induction h with
  | zero => simp [bonus]
  | succ h ih => linarith [bonus_step h, charge_nonneg (h + 1)]

private theorem charge_le (h : ℕ) : charge h ≤ 3 := by
  refine le_trans ?_ (bonus_le h)
  unfold charge bonus
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private def score (D : α → Finset α) (I : Finset α) : ℚ :=
  ∑ i ∈ I, (3 + bonus #(D i ∩ I))

-- Deleting z leaves the bonus of each other row unchanged or raises it by half its charge.
private theorem erase_gain (d I : Finset α) (z : α) :
    2 * (3 + bonus #(d ∩ I)) + (if z ∈ d ∩ I then charge #(d ∩ I) else 0) =
      2 * (3 + bonus #(d ∩ I.erase z)) := by
  rw [inter_erase]
  split
  next h =>
    have hp := card_pos.mpr ⟨z, h⟩
    rw [card_erase_of_mem h]
    have hh := bonus_step (#(d ∩ I) - 1)
    rw [Nat.sub_add_cancel hp] at hh
    linarith
  next h => rw [erase_eq_of_notMem h, add_zero]

private theorem load_le {D : α → Finset α} {I : Finset α} {z : α} (hz : z ∈ I)
    (hmax : score D (I.erase z) ≤ score D I) :
    (∑ i ∈ I, if z ∈ D i ∩ I then charge #(D i ∩ I) else 0) ≤ 15 := by
  let L (i : α) := if z ∈ D i ∩ I then charge #(D i ∩ I) else 0
  let b (i : α) := 3 + bonus #(D i ∩ I)
  have hg : 2 * (∑ i ∈ I.erase z, b i) + (∑ i ∈ I.erase z, L i) =
      2 * score D (I.erase z) := by
    unfold score
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => erase_gain (D i) I z
  have hb : b z ≤ 6 := by
    unfold b
    linarith [bonus_le #(D z ∩ I)]
  have hl : L z ≤ 3 := by
    unfold L
    split
    · exact charge_le _
    · norm_num
  have he : (∑ i ∈ I.erase z, b i) + b z = score D I := sum_erase_add I b hz
  change (∑ i ∈ I, L i) ≤ 15
  rw [← sum_erase_add I L hz]
  linarith

private theorem exists_sparse (D : α → Finset α) (s : Finset α) :
    ∃ I ⊆ s, #s ≤ 2 * #I ∧ ∀ z ∈ I,
      (∑ i ∈ I, if z ∈ D i ∩ I then charge #(D i ∩ I) else 0) ≤ 15 := by
  obtain ⟨I, hI, hopt⟩ := exists_max_image s.powerset (score D) (powerset_nonempty s)
  have hs := mem_powerset.mp hI
  refine ⟨I, hs, ?_, fun z hz => load_le hz (hopt _ (mem_powerset.mpr
    ((erase_subset z I).trans hs)))⟩
  have ha : 3 * (#s : ℚ) ≤ score D s := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => le_add_of_nonneg_right ?_
    unfold bonus
    positivity
  have hb : score D I ≤ (#I : ℚ) * 6 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => by
      linarith [bonus_le #(D i ∩ I)]
  have hc := hopt s (mem_powerset.mpr (Subset.refl _))
  have hd : (#s : ℚ) ≤ 2 * #I := by linarith
  exact_mod_cast hd

-- Neighbours of a minimum-charge pair pay at least its own charge.
private theorem card_meeting_le {D : α → Finset α} {I t : Finset α} {i : α}
    (hload : ∀ z ∈ I, (∑ j ∈ I, if z ∈ D j then charge #(D j) else 0) ≤ 15)
    (hI : D i ⊆ I) (ht : t ⊆ I) (hne : (D i).Nonempty)
    (hmin : ∀ j ∈ t, charge #(D i) ≤ charge #(D j)) :
    (#{j ∈ t | ¬ Disjoint (D i) (D j)} : ℚ) ≤ 15 * (3 / 2 : ℚ) ^ #(D i) := by
  let N := {j ∈ t | ¬ Disjoint (D i) (D j)}
  let L (z j : α) := if z ∈ D j then charge #(D j) else 0
  have hL (z j : α) : 0 ≤ L z j := by
    by_cases h : z ∈ D j <;> simp [L, h, charge_nonneg]
  have ha (j) (hj : j ∈ N) : charge #(D i) ≤ ∑ z ∈ D i, L z j := by
    obtain ⟨hj', hd⟩ := mem_filter.mp hj
    obtain ⟨z, hzi, hzj⟩ := not_disjoint_iff.mp hd
    apply (hmin j hj').trans
    simpa only [L, ite_eq_left hzj] using
      (single_le_sum (f := fun x => L x j) (fun x _ => hL x j) hzi)
  have hb (z) (hz : z ∈ D i) : ∑ j ∈ N, L z j ≤ 15 :=
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans ht)
      (fun j _ _ => hL z j)).trans (hload z (hI hz))
  have hsum : (#N : ℚ) * charge #(D i) ≤ (#(D i) : ℚ) * 15 := by
    rw [← nsmul_eq_mul, ← sum_const, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum ha).trans ?_
    rw [sum_comm]
    exact sum_le_sum hb
  have hpos : (0 : ℚ) < charge #(D i) :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr hne)) (by positivity)
  refine (mul_le_mul_iff_left₀ hpos).mp (hsum.trans_eq ?_)
  calc
    (#(D i) : ℚ) * 15 = 15 * #(D i) * ((3 / 2 : ℚ) * (2 / 3)) ^ #(D i) := by
      rw [show (3 / 2 : ℚ) * (2 / 3) = 1 by norm_num, one_pow, mul_one, mul_comm]
    _ = 15 * (3 / 2 : ℚ) ^ #(D i) * charge #(D i) := by
      rw [mul_pow, charge]
      ring

-- Keep a subfamily with pairwise disjoint traces on I. Every choice pays for its
-- discarded neighbours, including the chosen pair itself.
private theorem pack (D : α → Finset α) {I : Finset α} (hI : ∀ i ∈ I, D i ⊆ I)
    (hne : ∀ i ∈ I, (D i).Nonempty)
    (hload : ∀ z ∈ I, (∑ j ∈ I, if z ∈ D j then charge #(D j) else 0) ≤ 15)
    (t : Finset α) (ht : t ⊆ I) :
    ∃ u ⊆ t, (#t : ℚ) ≤ 15 * (∑ i ∈ u, (3 / 2 : ℚ) ^ #(D i)) ∧
      ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (D i) (D j) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, Subset.rfl, by simp⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image t (fun j => charge #(D j)) h
    let N := {j ∈ t | ¬ Disjoint (D i) (D j)}
    have hiN : i ∈ N := mem_filter.mpr ⟨hi, not_disjoint_iff.mpr
      ((hne i (ht hi)).imp fun _ hx => ⟨hx, hx⟩)⟩
    have hN : N ⊆ t := filter_subset _ _
    have hc := card_meeting_le hload (hI i (ht hi)) ht (hne i (ht hi)) hmin
    obtain ⟨u, hu, hu', hd⟩ := ih (t \ N) (sdiff_ssubset hN ⟨_, hiN⟩)
      (sdiff_subset.trans ht)
    have hsub : u ⊆ t := hu.trans sdiff_subset
    have hdis (j) (hj : j ∈ u) : Disjoint (D i) (D j) := by
      by_contra hf
      exact (mem_sdiff.mp (hu hj)).2 (mem_filter.mpr ⟨hsub hj, hf⟩)
    refine ⟨insert i u, insert_subset hi hsub, ?_, ?_⟩
    · rw [sum_insert (fun hx => (mem_sdiff.mp (hu hx)).2 hiN), mul_add]
      have he : (#t : ℚ) = #N + (#(t \ N) : ℚ) := by
        exact_mod_cast (by rw [add_comm, card_sdiff_add_card_eq_card hN] :
          #t = #N + #(t \ N))
      rw [he]
      exact add_le_add hc hu'
    · simp only [mem_insert, forall_eq_or_imp]
      exact ⟨⟨fun he => (he rfl).elim, fun j hj _ => hdis j hj⟩,
        fun j hj => ⟨fun _ => (hdis j hj).symm, hd j hj⟩⟩

private theorem middle_step (n : ℕ) (hn : 1 ≤ n) :
    3 * n.choose (n / 2) ≤ 2 * (n + 1).choose ((n + 1) / 2) := by
  have ha : 3 * (n / 2 + 1) ≤ 2 * (n + 1) := by omega
  have hid := Nat.add_one_mul_choose_eq n (n / 2)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (n / 2))
  calc
    _ = (3 * (n / 2 + 1)) * n.choose (n / 2) := by
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
    _ ≤ (2 * (n + 1)) * n.choose (n / 2) := Nat.mul_le_mul_right _ ha
    _ = (n / 2 + 1) * (2 * (n + 1).choose (n / 2 + 1)) := by
      rw [mul_assoc, hid]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _))

-- Shifting by one avoids the tie between the middle layers of the 0- and 1-cubes.
private theorem pay (a b h k : ℕ) (hk : a + b + h + 1 ≤ k) :
    (3 / 2 : ℚ) ^ h ≤ (k.choose (k / 2) : ℚ) * ((a + b).choose a : ℚ)⁻¹ := by
  have haux (n : ℕ) : (3 / 2 : ℚ) ^ n * (↑((a + b).choose a) : ℚ) ≤
      ↑((a + b + n + 1).choose ((a + b + n + 1) / 2)) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact_mod_cast (Nat.choose_le_choose a (show a + b ≤ a + b + 0 + 1 by omega)).trans
        (Nat.choose_le_middle _ _)
    | succ n ih =>
      let m := a + b + n + 1
      have hm : (3 : ℚ) * m.choose (m / 2) ≤ 2 * ((m + 1).choose ((m + 1) / 2) : ℚ) := by
        exact_mod_cast middle_step m (by omega)
      rw [pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℚ) ≤ 3 / 2)).trans ?_
      change (3 / 2 : ℚ) * m.choose (m / 2) ≤ ↑((m + 1).choose ((m + 1) / 2))
      linarith
  have hp : (0 : ℚ) < (a + b).choose a := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  refine (haux h).trans ?_
  exact_mod_cast (Nat.choose_le_choose _ hk).trans (Nat.choose_le_middle _ _)

end MarkedPairs

open MarkedPairs

/-- If every left set meets every other right set, and the diagonal intersections are distinct
singletons (used to index the pairs), then the family has size at most a constant times
the middle layer at the maximum total size of a pair. -/
theorem card_le_choose_of_singleton_inter {s : Finset α} {A B : α → Finset α} {k : ℕ}
    (hd : ∀ i ∈ s, A i ∩ B i = {i})
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Disjoint (A i) (B j))
    (hk : ∀ i ∈ s, #(A i) + #(B i) ≤ k) :
    #s ≤ 30 * k.choose (k / 2) := by
  let D (i : α) := A i ∪ B i
  obtain ⟨I, hI, hs, hload⟩ := exists_sparse D s
  let T (i : α) := D i ∩ I
  have hne (i) (hi : i ∈ I) : (T i).Nonempty := by
    have ha : i ∈ A i ∩ B i := by
      rw [hd i (hI hi)]
      exact mem_singleton_self _
    exact ⟨i, mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp ha).1, hi⟩⟩
  obtain ⟨u, hu, hcount, hdis⟩ := pack T (fun _ _ => inter_subset_right) hne hload I Subset.rfl
  have hd' (i) (hi : i ∈ u) : Disjoint (A i \ I) (B i \ I) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have he : z ∈ A i ∩ B i := mem_inter.mpr ⟨(mem_sdiff.mp hz).1, (mem_sdiff.mp hz').1⟩
    rw [hd i (hI (hu hi)), mem_singleton] at he
    exact (mem_sdiff.mp hz).2 (he.symm ▸ hu hi)
  have hc' (i) (hi : i ∈ u) (j) (hj : j ∈ u) (hne : i ≠ j) :
      ¬ Disjoint (A i \ I) (B j \ I) := by
    obtain ⟨z, ha, hb⟩ := not_disjoint_iff.mp (hc i (hI (hu hi)) j (hI (hu hj)) hne)
    have hz : z ∉ I := fun hz => disjoint_left.mp (hdis i hi j hj hne)
      (mem_inter.mpr ⟨mem_union_left _ ha, hz⟩) (mem_inter.mpr ⟨mem_union_right _ hb, hz⟩)
    exact not_disjoint_iff.mpr ⟨z, mem_sdiff.mpr ⟨ha, hz⟩, mem_sdiff.mpr ⟨hb, hz⟩⟩
  have hsize (i) (hi : i ∈ u) : #(A i \ I) + #(B i \ I) + #(T i) + 1 ≤ k := by
    have hone : #(A i ∩ B i) = 1 := by rw [hd i (hI (hu hi)), card_singleton]
    unfold T D
    rw [← card_union_of_disjoint (hd' i hi), ← union_sdiff_distrib,
      card_sdiff_add_card_inter, ← hone]
    exact (card_union_add_card_inter (A i) (B i)).trans_le (hk i (hI (hu hi)))
  have hpay : (∑ i ∈ u, (3 / 2 : ℚ) ^ #(T i)) ≤ k.choose (k / 2) := by
    have h := sum_inv_choose_le_one_of_disjoint (K := ℚ) hd' hc'
    refine (sum_le_sum fun i hi => pay _ _ _ _ (hsize i hi)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) h
  have hfinal : (#s : ℚ) ≤ 30 * k.choose (k / 2) := by
    cast_linarith [hs, hcount, hpay]
  exact_mod_cast hfinal

end Cslib.ForMathlib.Finset
