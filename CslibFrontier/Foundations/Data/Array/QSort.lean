/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
-- The proofs unfold the body of `Array.qsort`.
import all Init.Data.Array.QSort.Basic

/-!
# Correctness of `Array.qsort`

Lean core's in-place quicksort `Array.qsort` comes without lemmas. This file proves that it
permutes the array and, for a comparison that is a strict weak order, sorts it.

## Main results

* `Array.qsort_perm`: the result is a permutation of the array.
* `Array.pairwise_qsort`: for `lt` asymmetric and negatively transitive, no entry of the result
  is `lt` an entry before it.

## Proof

The partition loop (`Array.qpartition.loop`) keeps the entries below the pointer `lt` the pivot
and those between the pointer and the scan position not `lt` it. The median-of-three swaps leave an
entry not `lt` the pivot strictly inside the range, so the pivot's final position is below the top
of the range, and `Array.qsort.sort` always recurses on two smaller ranges. Each recursive call
changes only its own range and keeps every property of all its entries, so the pivot separates the
two sorted halves.
-/

public section

namespace Array

variable {α : Type _} {n : Nat}

/-! ### The partition loop -/

private theorem loop_spec (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α)
    (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    let r := Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w
    (∀ x (hx : x < n), (x < lo ∨ hi < x) → r.2[x] = as[x]) ∧
    (∀ P : α → Prop, (∀ x (hx : x < n), lo ≤ x → x ≤ hi → P as[x]) →
      ∀ x (hx : x < n), lo ≤ x → x ≤ hi → P r.2[x]) ∧
    ((∀ x (hx : x < n), lo ≤ x → x < i → lt as[x] pivot) →
      (∀ x (hx : x < n), i ≤ x → x < k → lt as[x] pivot = false) →
      as[hi] = pivot →
      (i < k ∨ ∃ x, ∃ hx : x < n, k ≤ x ∧ x < hi ∧ lt as[x] pivot = false) →
      r.1.val < hi ∧
        (∀ x (hx : x < n) (hm : r.1.val < n), lo ≤ x → x < r.1.val → lt r.2[x] r.2[r.1.val]) ∧
        (∀ x (hx : x < n) (hm : r.1.val < n), r.1.val < x → x ≤ hi →
          lt r.2[x] r.2[r.1.val] = false)) := by
  induction as, i, k, ilo, ik, w using Array.qpartition.loop.induct lt lo hi hhi pivot with
  | case1 as i k ilo ik w h hlt ih =>
    dsimp only at *
    rw [Array.qpartition.loop]
    simp only [h, hlt, dite_true, ite_true]
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨fun x hx hx' => ?_, fun P hP => ih2 P fun x hx h1 h2 => ?_,
      fun h1 h2 h3 h4 => ih3 ?_ ?_ ?_ ?_⟩
    · rw [ih1 x hx hx', Vector.getElem_swap_of_ne (by omega) (by omega)]
    · rw [Vector.getElem_swap]
      split
      · exact hP k (by omega) (by omega) (by omega)
      · split
        · exact hP i (by omega) (by omega) (by omega)
        · exact hP x hx h1 h2
    · intro x hx hlo hxi
      rw [Vector.getElem_swap]
      split
      · exact hlt
      · split
        · omega
        · exact h1 x hx hlo (by omega)
    · intro x hx hix hxk
      rw [Vector.getElem_swap]
      split
      · omega
      · split
        · rename_i hne hxk'
          exact h2 i (by omega) (Nat.le_refl _) (by omega)
        · exact h2 x hx (by omega) (by omega)
    · rw [Vector.getElem_swap_of_ne (by omega) (by omega)]; exact h3
    · rcases h4 with h4 | ⟨x, hx, hkx, hxhi, hxp⟩
      · exact Or.inl (by omega)
      · by_cases hik : i < k
        · exact Or.inl (by omega)
        · have hik : i = k := by omega
          subst hik
          refine Or.inr ⟨x, hx, ?_, hxhi, ?_⟩
          · by_cases hxi : x = i
            · subst hxi; simp [hxp] at hlt
            · omega
          · have hxi : x ≠ i := by rintro rfl; simp [hxp] at hlt
            rw [Vector.getElem_swap_of_ne hxi hxi]; exact hxp
  | case2 as i k ilo ik w h hlt ih =>
    dsimp only at *
    rw [Array.qpartition.loop]
    simp only [h, hlt, dite_true]
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨ih1, ih2, fun h1 h2 h3 h4 => ih3 h1 ?_ h3 ?_⟩
    · intro x hx hix hxk
      by_cases hxk' : x = k
      · subst hxk'; simpa using hlt
      · exact h2 x hx hix (by omega)
    · rcases h4 with h4 | ⟨x, hx, hkx, hxhi, hxp⟩
      · exact Or.inl (by omega)
      · by_cases hik : i < k
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
  | case3 as i k ilo ik w h =>
    dsimp only at *
    rw [Array.qpartition.loop]
    simp only [h, dite_false]
    have hk : k = hi := by omega
    subst hk
    refine ⟨fun x hx hx' => Vector.getElem_swap_of_ne (by omega) (by omega),
      fun P hP x hx h1 h2 => ?_, fun h1 h2 h3 h4 => ?_⟩
    · rw [Vector.getElem_swap]
      split
      · exact hP k (by omega) (by omega) (Nat.le_refl _)
      · split
        · exact hP i (by omega) ilo (by omega)
        · exact hP x hx h1 h2
    · have hik : i < k := by
        rcases h4 with h4 | ⟨x, hx, hkx, hxhi, -⟩
        · exact h4
        · omega
      refine ⟨hik, fun x hx _ hlo hxi => ?_, fun x hx _ hix hxk => ?_⟩
      · rw [Vector.getElem_swap_left, h3, Vector.getElem_swap_of_ne (by omega) (by omega)]
        exact h1 x hx hlo hxi
      · rw [Vector.getElem_swap_left, h3]
        by_cases hxk' : x = k
        · subst hxk'
          rw [Vector.getElem_swap_right]
          exact h2 i (by omega) (Nat.le_refl _) hik
        · rw [Vector.getElem_swap_of_ne (by omega) hxk']
          exact h2 x hx (by omega) (by omega)

/-- A swap within `[lo, hi]`, possibly skipped, changes nothing outside the range and keeps a
property of every entry of the range. -/
private theorem iteSwap_spec {b : Prop} [Decidable b] (as : Vector α n) (lo hi a c : Nat)
    (ha : a < n) (hc : c < n) (hla : lo ≤ a) (hah : a ≤ hi) (hlc : lo ≤ c) (hch : c ≤ hi) :
    let r := if b then as.swap a c ha hc else as
    (∀ x (hx : x < n), (x < lo ∨ hi < x) → r[x] = as[x]) ∧
    (∀ P : α → Prop, (∀ x (hx : x < n), lo ≤ x → x ≤ hi → P as[x]) →
      ∀ x (hx : x < n), lo ≤ x → x ≤ hi → P r[x]) := by
  dsimp only
  split
  · refine ⟨fun x hx hx' => Vector.getElem_swap_of_ne (by omega) (by omega),
      fun P hP x hx h1 h2 => ?_⟩
    rw [Vector.getElem_swap]
    split
    · exact hP c hc hlc hch
    · split
      · exact hP a ha hla hah
      · exact hP x hx h1 h2
  · exact ⟨fun _ _ _ => rfl, fun _ hP => hP⟩

private theorem qpartition_spec (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    let r := Array.qpartition as lt lo hi w hlo hhi
    (∀ x (hx : x < n), (x < lo ∨ hi < x) → r.2[x] = as[x]) ∧
    (∀ P : α → Prop, (∀ x (hx : x < n), lo ≤ x → x ≤ hi → P as[x]) →
      ∀ x (hx : x < n), lo ≤ x → x ≤ hi → P r.2[x]) ∧
    ((∀ a b, lt a b = true → lt b a = false) → lo < hi →
      r.1.val < hi ∧
        (∀ x (hx : x < n) (hm : r.1.val < n), lo ≤ x → x < r.1.val → lt r.2[x] r.2[r.1.val]) ∧
        (∀ x (hx : x < n) (hm : r.1.val < n), r.1.val < x → x ≤ hi →
          lt r.2[x] r.2[r.1.val] = false)) := by
  unfold Array.qpartition
  dsimp only
  have hmid : (lo + hi) / 2 < n := by omega
  obtain ⟨o1, p1⟩ := iteSwap_spec (b := lt as[(lo + hi) / 2] as[lo] = true) as lo hi lo
    ((lo + hi) / 2) hlo hmid (Nat.le_refl _) w (by omega) (by omega)
  generalize (if lt as[(lo + hi) / 2] as[lo] = true then as.swap lo ((lo + hi) / 2) hlo hmid
    else as) = as1 at o1 p1 ⊢
  obtain ⟨o2, p2⟩ := iteSwap_spec (b := lt as1[hi] as1[lo] = true) as1 lo hi lo hi hlo hhi
    (Nat.le_refl _) w w (Nat.le_refl _)
  generalize (if lt as1[hi] as1[lo] = true then as1.swap lo hi hlo hhi else as1) = as2 at o2 p2 ⊢
  have hm3 : (∀ a b, lt a b = true → lt b a = false) →
      lt (if lt as2[(lo + hi) / 2] as2[hi] = true then as2.swap ((lo + hi) / 2) hi hmid hhi
        else as2)[(lo + hi) / 2] (if lt as2[(lo + hi) / 2] as2[hi] = true then
          as2.swap ((lo + hi) / 2) hi hmid hhi else as2)[hi] = false := by
    intro hasymm
    split
    · rename_i h
      rw [Vector.getElem_swap_left, Vector.getElem_swap_right]
      exact hasymm _ _ h
    · rename_i h; simpa using h
  obtain ⟨o3, p3⟩ := iteSwap_spec (b := lt as2[(lo + hi) / 2] as2[hi] = true) as2 lo hi
    ((lo + hi) / 2) hi hmid hhi (by omega) (by omega) w (Nat.le_refl _)
  generalize (if lt as2[(lo + hi) / 2] as2[hi] = true then as2.swap ((lo + hi) / 2) hi hmid hhi
    else as2) = as3 at o3 p3 hm3 ⊢
  obtain ⟨o4, p4, s4⟩ := loop_spec lt lo hi hhi as3[hi] as3 lo lo (Nat.le_refl _) (Nat.le_refl _) w
  refine ⟨fun x hx hx' => by rw [o4 x hx hx', o3 x hx hx', o2 x hx hx', o1 x hx hx'],
    fun P hP => p4 P (p3 P (p2 P (p1 P hP))), fun hasymm hlh => ?_⟩
  refine s4 (fun x _ h1 h2 => by omega) (fun x _ h1 h2 => by omega) rfl
    (Or.inr ⟨(lo + hi) / 2, hmid, by omega, by omega, hm3 hasymm⟩)

private theorem sort_out (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) (x : Nat) (hx : x < n) (hx' : x < lo ∨ hi < x) :
    (Array.qsort.sort lt as lo hi w hlo hhi)[x] = as[x] := by
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt with
  | case1 as lo hi w hlo hhi h mid hmid as1 hp hm =>
    have hq := (qpartition_spec as lt lo hi w hlo hhi).1 x hx hx'
    rw [hp] at hq
    rw [Array.qsort.sort]; simp only [h, dite_true, hp, hm]
    exact hq
  | case2 as lo hi w hlo hhi h mid hmid as1 hp hm ih1 ih2 =>
    have hq := (qpartition_spec as lt lo hi w hlo hhi).1 x hx hx'
    rw [hp] at hq
    rw [Array.qsort.sort]; simp only [h, dite_true, hp, hm, dite_false]
    rw [ih2 (by omega), ih1 (by omega), hq]
  | case3 as lo hi w hlo hhi h =>
    rw [Array.qsort.sort]; simp only [h, dite_false]

private theorem sort_range (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) (P : α → Prop)
    (hP : ∀ x (hx : x < n), lo ≤ x → x ≤ hi → P as[x]) (x : Nat) (hx : x < n) (h1 : lo ≤ x)
    (h2 : x ≤ hi) : P (Array.qsort.sort lt as lo hi w hlo hhi)[x] := by
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt generalizing x with
  | case1 as lo hi w hlo hhi h mid hmid as1 hp hm =>
    have hq := (qpartition_spec as lt lo hi w hlo hhi).2.1 P hP x hx h1 h2
    rw [hp] at hq
    rw [Array.qsort.sort]; simp only [h, dite_true, hp, hm]
    exact hq
  | case2 as lo hi w hlo hhi h mid hmid as1 hp hm ih1 ih2 =>
    have hq := (qpartition_spec as lt lo hi w hlo hhi).2.1 P hP
    rw [hp] at hq
    rw [Array.qsort.sort]; simp only [h, dite_true, hp, hm, dite_false]
    by_cases hxm : x ≤ mid
    · rw [sort_out lt _ _ _ _ _ _ x hx (by omega)]
      exact ih1 (fun y hy h1 h2 => hq y hy h1 (by omega)) x hx h1 hxm
    · refine ih2 (fun y hy h1 h2 => ?_) x hx (by omega) h2
      rw [sort_out lt _ _ _ _ _ _ y hy (by omega)]
      exact hq y hy (by omega) h2
  | case3 as lo hi w hlo hhi h =>
    rw [Array.qsort.sort]; simp only [h, dite_false]
    exact hP x hx h1 h2

private theorem sort_sorted (lt : α → α → Bool) (hasymm : ∀ a b, lt a b = true → lt b a = false)
    (hneg : ∀ a b c, lt a b = false → lt b c = false → lt a c = false) (as : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (x y : Nat) (hx : x < n)
    (hy : y < n) (h1 : lo ≤ x) (h2 : x < y) (h3 : y ≤ hi) :
    lt (Array.qsort.sort lt as lo hi w hlo hhi)[y] (Array.qsort.sort lt as lo hi w hlo hhi)[x] =
      false := by
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt generalizing x y with
  | case1 as lo hi w hlo hhi h mid hmid as1 hp hm =>
    have hq := (qpartition_spec as lt lo hi w hlo hhi).2.2 hasymm h
    rw [hp] at hq
    exact absurd hq.1 (by simp only; omega)
  | case2 as lo hi w hlo hhi h mid hmid as1 hp hm ih1 ih2 =>
    have hq := (qpartition_spec as lt lo hi w hlo hhi).2.2 hasymm h
    rw [hp] at hq
    obtain ⟨-, hl, hr⟩ := hq
    simp only at hl hr
    have hmn : mid < n := by omega
    rw [Array.qsort.sort]; simp only [h, dite_true, hp, hm, dite_false]
    have hirr : ∀ a, lt a a = false := fun a => by
      cases hb : lt a a
      · rfl
      · simpa [hb] using hasymm a a hb
    -- Left of the pivot, nothing is above it; right of it, nothing is below it.
    have hL : ∀ z (hz : z < n), lo ≤ z → z ≤ mid →
        lt as1[mid] (Array.qsort.sort lt as1 lo mid (by omega) hlo (by omega))[z] = false := by
      intro z hz hz1 hz2
      refine sort_range lt as1 lo mid _ _ _ (fun a => lt as1[mid] a = false) ?_ z hz hz1 hz2
      intro z hz hz1 hz2
      by_cases hzm : z = mid
      · subst hzm; exact hirr _
      · exact hasymm _ _ (hl z hz hmn hz1 (by omega))
    have hR : ∀ z (hz : z < n), mid + 1 ≤ z → z ≤ hi →
        lt (Array.qsort.sort lt (Array.qsort.sort lt as1 lo mid (by omega) hlo (by omega)) (mid + 1)
          hi (by omega) (by omega) hhi)[z] as1[mid] = false := by
      intro z hz hz1 hz2
      refine sort_range lt _ (mid + 1) hi _ _ _ (fun a => lt a as1[mid] = false) ?_ z hz hz1 hz2
      intro z hz hz1 hz2
      rw [sort_out lt _ _ _ _ _ _ z hz (by omega)]
      exact hr z hz hmn (by omega) hz2
    by_cases hym : y ≤ mid
    · rw [sort_out lt _ _ _ _ _ _ x hx (by omega), sort_out lt _ _ _ _ _ _ y hy (by omega)]
      exact ih1 x y hx hy h1 h2 hym
    · by_cases hxm : mid < x
      · exact ih2 x y hx hy (by omega) h2 h3
      · rw [sort_out lt _ (mid + 1) _ _ _ _ x hx (by omega)]
        exact hneg _ _ _ (hR y hy (by omega) h3) (hL x hx h1 (by omega))
  | case3 as lo hi w hlo hhi h => omega

/-! ### Permutation -/

private theorem loop_perm (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  induction as, i, k, ilo, ik, w using Array.qpartition.loop.induct lt lo hi hhi pivot with
  | case1 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop]; simp only [h, hlt, dite_true, ite_true]
    exact ih.trans (Vector.swap_perm _ _)
  | case2 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop]; simp only [h, hlt, dite_true]
    exact ih
  | case3 as i k ilo ik w h =>
    rw [Array.qpartition.loop]; simp only [h, dite_false]
    exact Vector.swap_perm _ _

private theorem iteSwap_perm {b : Prop} [Decidable b] {x : Vector α n} {i j : Nat} {hi : i < n}
    {hj : j < n} : (if b then x.swap i j hi hj else x).Perm x := by
  split
  · exact Vector.swap_perm _ _
  · exact Vector.Perm.refl _

private theorem qpartition_perm (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  exact (loop_perm _ _ _ _ _ _ _ _ _ _ _).trans
    (iteSwap_perm.trans (iteSwap_perm.trans iteSwap_perm))

private theorem sort_perm (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : (Array.qsort.sort lt as lo hi w hlo hhi).Perm as := by
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt with
  | case1 as lo hi w hlo hhi h mid hmid as1 hp hm =>
    have hq := qpartition_perm as lt lo hi w hlo hhi
    rw [hp] at hq
    rw [Array.qsort.sort]; simp only [h, dite_true, hp, hm]
    exact hq
  | case2 as lo hi w hlo hhi h mid hmid as1 hp hm ih1 ih2 =>
    have hq := qpartition_perm as lt lo hi w hlo hhi
    rw [hp] at hq
    rw [Array.qsort.sort]; simp only [h, dite_true, hp, hm, dite_false]
    exact ih2.trans (ih1.trans hq)
  | case3 as lo hi w hlo hhi h =>
    rw [Array.qsort.sort]; simp only [h, dite_false]; exact Vector.Perm.refl _

/-- `Array.qsort` permutes the array. -/
theorem qsort_perm (as : Array α) (lt : α → α → Bool) : (as.qsort lt).toList.Perm as.toList := by
  unfold Array.qsort
  split
  · exact List.Perm.refl _
  · exact Vector.perm_iff_toList_perm.1 (sort_perm _ _ _ _ _ _ _)

/-- `Array.qsort` sorts: for a comparison `lt` that is asymmetric and negatively transitive (a
strict weak order), no entry of the result is `lt` an entry before it. -/
theorem pairwise_qsort (as : Array α) (lt : α → α → Bool)
    (hasymm : ∀ a b, lt a b = true → lt b a = false)
    (hneg : ∀ a b c, lt a b = false → lt b c = false → lt a c = false) :
    (as.qsort lt).toList.Pairwise fun a b => lt b a = false := by
  unfold Array.qsort
  split
  · rename_i h
    simp [Array.size_eq_zero_iff.1 h]
  · rename_i h
    rw [List.pairwise_iff_getElem]
    intro x y hx hy hxy
    simp only [Array.getElem_toList, Vector.getElem_toArray]
    simp only [Array.length_toList, Vector.size_toArray] at hx hy
    exact sort_sorted lt hasymm hneg _ _ _ _ _ _ x y hx hy (by omega) hxy (by omega)

end Array
