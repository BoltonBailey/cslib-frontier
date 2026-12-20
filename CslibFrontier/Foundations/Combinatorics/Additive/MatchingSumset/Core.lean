/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith

/-!
# Shared Additive Representation, Shift-Loss, and Subgroup-Slicing Primitives

Internal Layer-A infrastructure shared across `MatchingSumset.Cube`, `MatchingSumset.Log`, and
`MatchingSumset.Stability`: representation counts (`reps`), shift boundary losses (`loss`),
bounded-degree predicates (`Deg`), subgroup coset slices (`slice`) with `simp` automation,
counting identities, coset lifting, and greedy subgroup rank growth (`grow_rank`).

## Main definitions

* `Cslib.MissingSums.reps`, `Cslib.MissingSums.loss`, `Cslib.MissingSums.Deg`,
  `Cslib.MissingSums.slice`

## Main results

* `Cslib.MissingSums.holes_bound`, `Cslib.MissingSums.loss_split`,
  `Cslib.MissingSums.many_small_shifts`, `Cslib.MissingSums.small_side`,
  `Cslib.MissingSums.few_shifts`, `Cslib.MissingSums.good_slices`,
  `Cslib.MissingSums.grow_rank`, `Cslib.MissingSums.lift_coset`
-/

open Finset

public section

namespace Cslib.MissingSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Number of additive representations `x + y = z` with `x ∈ A` and `y ∈ B`. -/
@[expose] def reps (A B : Finset G) (z : G) : ℕ := #{x ∈ A | z - x ∈ B}

/-- Number of elements of `A` carried outside `A` by the shift `+ g`. -/
@[expose] def loss (A : Finset G) (g : G) : ℕ := #{x ∈ A | x + g ∉ A}

/-- Every row `a ∈ A` participates in at most `r` pairs `(a, b) ∈ A × B` with `a + b ∈ D`. -/
@[expose] def Deg (A B D : Finset G) (r : ℕ) : Prop :=
  ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r

omit [Fintype G] in
/-- Shifting by zero loses no points of `A`. -/
@[simp]
theorem loss_zero (A : Finset G) : loss A 0 = 0 := by
  simp [loss]

/-- Sum of holes at `i` plus `#A + #B` is bounded by `|G| + reps A B i`. -/
theorem holes_bound (A B : Finset G) (i : G) :
    #{y ∈ Bᶜ | i - y ∉ A} + #A + #B ≤ Fintype.card G + reps A B i := by
  have hle : #{a ∈ A | i - a ∉ B} ≤ #{y ∈ Bᶜ | i - y ∈ A} :=
    card_le_card_of_injOn (i - ·) (fun a ha => by
      simp only [mem_coe, mem_filter, mem_compl] at ha ⊢
      exact ⟨ha.2, (sub_sub_cancel i a).symm ▸ ha.1⟩) (fun _ _ _ _ e => sub_right_inj.mp e)
  have hB := card_compl_add_card B
  have hA := card_filter_add_card_filter_not (s := A) (fun a => i - a ∈ B)
  have hBc := card_filter_add_card_filter_not (s := Bᶜ) (fun y => i - y ∈ A)
  unfold reps
  linarith only [hle, hB, hA, hBc]

/-- Under strict excess `|G| < #A + #B`, holes at `i` are strictly fewer than representations. -/
theorem holes_lt (A B : Finset G) (h : Fintype.card G < #A + #B) (i : G) :
    #{y ∈ Bᶜ | i - y ∉ A} < reps A B i := by
  have := holes_bound A B i
  omega

/-- A shift loses only representations on the departing rows or holes at the shifted label. -/
theorem loss_split (A B : Finset G) (h : Fintype.card G ≤ #A + #B) (z t : G) :
    loss A t ≤ reps {a ∈ A | a + t ∉ A} B z + reps A B (z + t) := by
  have h₂ : #{a ∈ {a ∈ A | a + t ∉ A} | z - a ∉ B} ≤ #{y ∈ Bᶜ | z + t - y ∉ A} :=
    card_le_card_of_injOn (z - ·) (fun a ha => by
      simp only [mem_coe, mem_filter, mem_compl] at ha ⊢
      exact ⟨ha.2, (show z + t - (z - a) = a + t by grind) ▸ ha.1.2⟩)
      (fun _ _ _ _ e => sub_right_inj.mp e)
  have := holes_bound A B (z + t)
  have := card_filter_add_card_filter_not (s := {a ∈ A | a + t ∉ A}) (fun a => z - a ∈ B)
  unfold loss reps at *
  omega

/-- Difference shift loss is bounded by the sum of representation counts at its two endpoints. -/
theorem shift_loss (A B : Finset G) (h : Fintype.card G ≤ #A + #B) (i j : G) :
    loss A (i - j) ≤ reps A B i + reps A B j := by
  have hs := loss_split A B h j (i - j)
  rw [add_sub_cancel, add_comm] at hs
  exact hs.trans (Nat.add_le_add_left (card_le_card (filter_subset_filter _ (filter_subset _ _))) _)

omit [Fintype G] in
/-- Each row `a ∈ A` contributes at most `r` labels in `D` under `Deg A B D r`. -/
theorem row_count (A B D : Finset G) (r : ℕ) (hab : Deg A B D r)
    (a : G) (ha : a ∈ A) : #{z ∈ D | z - a ∈ B} ≤ r :=
  (card_le_card_of_injOn (· - a) (fun z hz => by
    simp only [mem_coe, mem_filter] at hz ⊢
    exact ⟨hz.2, (add_sub_cancel a z).symm ▸ hz.1⟩) (fun _ _ _ _ e => sub_left_inj.mp e)).trans
    (hab a ha)

omit [Fintype G] in
/-- Total representations across all labels in `D` are at most `r * #A`. -/
theorem total_reps (A B D : Finset G) (r : ℕ) (hab : Deg A B D r) :
    ∑ z ∈ D, reps A B z ≤ r * #A := by
  simp only [reps, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha =>
    (card_filter (fun z => z - a ∈ B) D).symm ▸ row_count A B D r hab a ha

/-- At least half the labels in `D` have pairwise differences with small shift loss on `A`. -/
theorem many_small_shifts (A B D : Finset G) (r : ℕ)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) :
    ∃ S ⊆ D, #D ≤ 2 * #S ∧ ∀ i ∈ S, ∀ j ∈ S, #D * loss A (i - j) ≤ 4 * (r * #A) := by
  let S := {z ∈ D | #D * reps A B z ≤ 2 * (r * #A)}
  refine ⟨S, filter_subset _ _, ?_, fun i hi j hj => ?_⟩
  · have hs := (D \ S).card_nsmul_le_sum (fun z => #D * reps A B z) (2 * (r * #A) + 1)
      fun z hz => by
        simp only [S, mem_sdiff, mem_filter, not_and, not_le] at hz
        exact hz.2 hz.1
    rw [smul_eq_mul, ← mul_sum] at hs
    have hb := hs.trans (Nat.mul_le_mul_left _
      ((sum_le_sum_of_subset sdiff_subset).trans (total_reps A B D r hab)))
    have hcard := card_sdiff_add_card_eq_card (show S ⊆ D from filter_subset _ _)
    nlinarith only [hb, hcard, Nat.zero_le (r * #A)]
  · have he := Nat.mul_le_mul_left #D (shift_loss A B h i j)
    linarith only [he, (mem_filter.mp hi).2, (mem_filter.mp hj).2]

omit [Fintype G] in
/-- Subadditivity of shift loss under group addition. -/
theorem loss_add (A : Finset G) (g k : G) : loss A (g + k) ≤ loss A g + loss A k := by
  let L := {x ∈ A | x + (g + k) ∉ A}
  have h : #{x ∈ L | x + g ∈ A} ≤ loss A k :=
    card_le_card_of_injOn (· + g) (fun x hx => by
      simp only [L, mem_coe, mem_filter] at hx ⊢
      exact ⟨hx.2, add_assoc x g k ▸ hx.1.2⟩) (add_left_injective g).injOn
  have h' : #{x ∈ L | x + g ∉ A} ≤ loss A g :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  change #L ≤ _
  finset_card

private theorem loss_total (A : Finset G) :
    ∑ g, loss A g = #A * (Fintype.card G - #A) := by
  simp only [loss, card_filter]
  rw [sum_comm]
  refine sum_const_nat fun x _ =>
    (Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∉ A then (1 : ℕ) else 0)).trans ?_
  rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, card_sdiff_of_subset (subset_univ A),
    card_univ, smul_eq_mul, mul_one]

/-- Uniform small shift loss across all group elements forces `X` to be small or nearly full. -/
theorem small_side (X : Finset G) (m c : ℕ) (hl : ∀ g, 2 * c * loss X g ≤ m) :
    c * min #X (Fintype.card G - #X) ≤ m := by
  have hs := sum_le_sum (s := univ) fun g _ => hl g
  rw [← mul_sum, loss_total, sum_const, card_univ, smul_eq_mul] at hs
  have hX := card_le_univ X
  have hG := Fintype.card_pos (α := G)
  have hle : Fintype.card G * min #X (Fintype.card G - #X) ≤ 2 * (#X * (Fintype.card G - #X)) := by
    zify [hX]
    nlinarith [min_le_left (#X : ℤ) (Fintype.card G - #X),
      min_le_right (#X : ℤ) (Fintype.card G - #X)]
  nlinarith only [hs, hle, hG]

omit [Fintype G] in
/-- At most `2 * #A` shifts can lose at most half the elements of a nonempty set `A`. -/
theorem few_shifts [Finite G] (A U : Finset G) (ha : 0 < #A)
    (hu : ∀ g ∈ U, 2 * loss A g ≤ #A) : #U ≤ 2 * #A := by
  let _ := Fintype.ofFinite G
  have h1 : 2 * ∑ g ∈ U, loss A g ≤ #U * #A := by
    simpa only [← mul_sum, sum_const, smul_eq_mul] using sum_le_sum fun g hg => hu g hg
  have h2 : ∑ g ∈ univ \ U, loss A g ≤ (Fintype.card G - #U) * #A := by
    simpa only [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ U), card_univ] using
      sum_le_sum (s := univ \ U) fun g _ => (show loss A g ≤ #A from card_filter_le _ _)
  have ht : (∑ g ∈ univ \ U, loss A g) + ∑ g ∈ U, loss A g = #A * (Fintype.card G - #A) :=
    (sum_sdiff (subset_univ U)).trans (loss_total A)
  have hU := card_le_univ U
  have hA := card_le_univ A
  zify [hU, hA] at h1 h2 ht
  nlinarith only [h1, h2, ht, ha]

section Slice

variable (H : AddSubgroup G) [Fintype H]

/-- Intersection of `A` with the coset `x + H`, pulled back to a finset of `H`. -/
@[expose] def slice (A : Finset G) (x : G) : Finset H := {u : H | x + (u : G) ∈ A}

omit [Fintype G] in
/-- Membership characterization for a subgroup coset slice. -/
@[simp]
theorem mem_slice {A : Finset G} {x : G} {u : H} : u ∈ slice H A x ↔ x + (u : G) ∈ A := by
  simp [slice]

private theorem sum_slice (A : Finset G) :
    ∑ x : G, #(slice H A x) = Fintype.card H * #A := by
  simp only [slice, card_filter]
  rw [sum_comm]
  exact sum_const_nat fun u _ =>
    (Equiv.sum_comp (Equiv.addRight (u : G)) (fun x => if x ∈ A then (1 : ℕ) else 0)).trans
      (by simp)

/-- Sum of paired coset slice sizes across all coset shifts `x ∈ G`. -/
theorem sum_pair (A B : Finset G) (s : G) :
    ∑ x : G, (#(slice H A x) + #(slice H B (s - x))) = Fintype.card H * (#A + #B) := by
  have hb : ∑ x : G, #(slice H B (s - x)) = Fintype.card H * #B :=
    (Equiv.sum_comp (Equiv.subLeft s) (fun x => #(slice H B x))).trans (sum_slice H B)
  rw [sum_add_distrib, sum_slice, hb, mul_add]

omit [Fintype G] in
/-- Every coset slice of `A` has cardinality at most `#A`. -/
theorem slice_card_le (A : Finset G) (x : G) : #(slice H A x) ≤ #A :=
  card_le_card_of_injOn (fun u : H => x + (u : G)) (fun _ hu => (mem_slice H).mp hu)
    (fun _ _ _ _ e => Subtype.ext (add_left_cancel e))

omit [Fintype G] in
/-- Slicing into paired cosets preserves the row-degree bound `Deg`. -/
theorem slice_degree (A B S : Finset G) {r : ℕ} (h : Deg A B S r) (x y : G) :
    Deg (slice H A x) (slice H B y) (slice H S (x + y)) r := fun u hu =>
  (card_le_card_of_injOn (fun v : H => y + (v : G)) (fun v hv => by
    simp only [mem_coe, mem_filter, mem_slice, AddSubgroup.coe_add] at hv ⊢
    exact ⟨hv.1, add_add_add_comm x (u : G) y (v : G) ▸ hv.2⟩)
    (fun _ _ _ _ e => Subtype.ext (add_left_cancel e))).trans (h _ ((mem_slice H).mp hu))

omit [Fintype G] in
/-- If `S` lies inside the coset `s + H`, its slice at `s` has the same cardinality as `S`. -/
theorem slice_card (S : Finset G) (s : G) (hd : ∀ i ∈ S, i - s ∈ H) :
    #(slice H S s) = #S :=
  card_bij' (fun u _ => s + (u : G)) (fun i hi => ⟨i - s, hd i hi⟩)
    (fun _ hu => (mem_slice H).mp hu) (fun _ hi => (mem_slice H).mpr (by simpa using hi))
    (fun u _ => Subtype.ext (add_sub_cancel_left s (u : G))) (fun _ _ => add_sub_cancel _ _)

end Slice

/-- A paired coset slice retains excess `e ≤ 1` and both sides nonempty when `s ∈ A + B` if
`e = 0`. -/
theorem good_slices (A B S : Finset G) (r e : ℕ)
    (h : Fintype.card G + e ≤ #A + #B) (hab : Deg A B S r) (hba : Deg B A S r)
    (H : AddSubgroup G) [Fintype H] (s : G) (hd : ∀ i ∈ S, i - s ∈ H)
    (he : e ≤ 1) (hp : e = 0 → ∃ a ∈ A, ∃ b ∈ B, a + b = s) :
    ∃ x : G, Fintype.card H + e ≤ #(slice H A x) + #(slice H B (s - x)) ∧
      0 < #(slice H A x) ∧ 0 < #(slice H B (s - x)) ∧
      Deg (slice H A x) (slice H B (s - x)) (slice H S s) r ∧
      Deg (slice H B (s - x)) (slice H A x) (slice H S s) r ∧ #(slice H S s) = #S := by
  have hex : ∃ x : G, Fintype.card H + e ≤ #(slice H A x) + #(slice H B (s - x)) ∧
      0 < #(slice H A x) ∧ 0 < #(slice H B (s - x)) := by
    by_cases ht : ∃ x : G, Fintype.card H < #(slice H A x) + #(slice H B (s - x))
    · obtain ⟨x, hx⟩ := ht
      have := card_le_univ (slice H A x)
      have := card_le_univ (slice H B (s - x))
      exact ⟨x, by omega, by omega, by omega⟩
    push Not at ht
    have hsum := sum_pair H A B s
    have hle : Fintype.card H * (#A + #B) ≤ Fintype.card G * Fintype.card H := by
      simpa only [hsum, sum_const, card_univ, smul_eq_mul] using
        sum_le_sum (s := univ) fun x _ => ht x
    have heq : e = 0 := by nlinarith only [hle, h, Fintype.card_pos (α := H)]
    obtain ⟨a, ha, b, hb', rfl⟩ := hp heq
    refine ⟨a, ?_, card_pos.mpr ⟨0, by simpa⟩, card_pos.mpr ⟨0, by simpa⟩⟩
    rw [heq, add_zero]
    by_contra! hh
    have hu := sum_lt_sum (s := univ) (fun x _ => ht x) ⟨a, mem_univ _, hh⟩
    rw [hsum, sum_const, card_univ, smul_eq_mul] at hu
    nlinarith only [hu, h]
  obtain ⟨x, hx, ha, hb⟩ := hex
  exact ⟨x, hx, ha, hb, by simpa using slice_degree H A B S hab x (s - x),
    by simpa using slice_degree H B A S hba (s - x) x, slice_card H S s hd⟩

omit [Fintype G] in
/-- Monotonicity of the row-degree bound `Deg` in the label set. -/
theorem deg_subset {A B S D : Finset G} {r : ℕ} (hab : Deg A B D r) (hs : S ⊆ D) :
    Deg A B S r := fun a ha =>
  (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hs (mem_filter.mp hx).2⟩).trans
    (hab a ha)

omit [Fintype G] [DecidableEq G] in
private theorem double_card [Finite G] {H K : AddSubgroup G} (hK : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (AddSubgroup.card_lt_of_lt hK))
    (Nat.dvd_sub (AddSubgroup.card_dvd_of_le hK.le) (dvd_refl _))
  omega

omit [DecidableEq G] in
/-- Any proper subgroup of a finite group has order at most half the group order. -/
theorem two_mul_card_le_of_ne_top {H : AddSubgroup G} (hne : H ≠ ⊤) :
    2 * Nat.card H ≤ Fintype.card G := by
  have hd := double_card (lt_top_iff_ne_top.mpr hne)
  rwa [AddSubgroup.card_top, Nat.card_eq_fintype_card (α := G)] at hd

omit [Fintype G] in
/-- Pick a least-represented label `z ∈ D`, bounding its representations by `#A / 2` and
`r * #A / #D`. -/
theorem light_center (A B D : Finset G) (r : ℕ) (hD : 0 < #D) (hd : 2 * r ≤ #D)
    (ht : ∑ z ∈ D, reps A B z ≤ r * #A) :
    ∃ z ∈ D, 2 * reps A B z ≤ #A ∧ #D * reps A B z ≤ r * #A := by
  obtain ⟨z, hz, hm⟩ := D.exists_min_image (reps A B) (card_pos.mp hD)
  have hmin : #D * reps A B z ≤ r * #A := by
    simpa only [smul_eq_mul] using (D.card_nsmul_le_sum (reps A B) _ hm).trans ht
  exact ⟨z, hz, by nlinarith only [hmin, hd, hD], hmin⟩

open scoped Classical in
private theorem raise_floor {ι : Type*} (D U : Finset ι) (hu : U ⊆ D)
    (w : ι → ℕ) (t v n : ℕ) (ht : t ≤ v) (hn : n ≤ #U) (hv : ∀ x ∈ U, v ≤ w x) :
    (∑ x ∈ D, min t (w x)) + n * v ≤ (∑ x ∈ D, min v (w x)) + n * t := by
  have h := sum_le_sum (s := D) fun x _ =>
    show min t (w x) + (if x ∈ U then v - t else 0) ≤ min v (w x) by
      split_ifs with hx
      · have := hv x hx
        omega
      · omega
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset hu, sum_const, smul_eq_mul] at h
  zify [ht] at h
  nlinarith only [h, hn, ht]

open scoped Classical in
omit [Fintype G] [DecidableEq G] in
/-- Greedily adjoin cheapest shifts outside the subgroup `k` times, doubling subgroup order while
charging each cutoff increase to all labels still outside. -/
theorem grow_rank [Finite G] (D : Finset G) (z : G) (c k p : ℕ) (J : AddSubgroup G)
    (w : G → ℕ) (P : ℕ → AddSubgroup G → ℕ → Prop)
    (hJ : p ≤ Nat.card J) (hzero : P 0 J 0)
    (hskip : ∀ i < k, ∀ H b, P i H b → P (i + 1) H b)
    (hadd : ∀ i < k, ∀ H b, P i H b → ∀ x ∈ D, x - z ∉ H →
      P (i + 1) (H ⊔ AddSubgroup.zmultiples (x - z)) (b + w x))
    (hout : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) * p →
      c * (k - i) < #{x ∈ D | x - z ∉ H}) :
    ∃ (H : AddSubgroup G) (b : ℕ), 2 ^ k * p ≤ Nat.card H ∧ c * b ≤ (∑ x ∈ D, w x) ∧ P k H b := by
  classical
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ (H : AddSubgroup G) (b t : ℕ), 2 ^ i * p ≤ Nat.card H ∧ P i H b ∧
        c * b + c * (k - i) * t ≤ ∑ x ∈ D, min t (w x) ∧
        (∀ x ∈ D, x - z ∉ H → t ≤ w x) := by
    induction i with
    | zero => exact ⟨J, 0, 0, by simpa, hzero, by simp, fun _ _ _ => Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨H, b, t, hh, hb, hw, ht⟩ := ih (by omega)
      have hstep : c * (k - i) = c * (k - (i + 1)) + c := by
        rw [show k - i = k - (i + 1) + 1 by omega, Nat.mul_succ]
      by_cases h : 2 ^ (i + 1) * p ≤ Nat.card H
      · exact ⟨H, b, t, h, hskip i hi H b hb, by nlinarith only [hw, hstep], ht⟩
      let U := {x ∈ D | x - z ∉ H}
      have hu : c * (k - i) < #U := hout i hi H (by omega)
      obtain ⟨x, hx, hv⟩ := U.exists_min_image w (card_pos.mp (by omega))
      obtain ⟨hd, hn⟩ := mem_filter.mp hx
      have hcost := raise_floor D U (filter_subset _ _) w t (w x) _ (ht x hd hn) hu.le hv
      let K := H ⊔ AddSubgroup.zmultiples (x - z)
      have hsub : H < K := lt_of_le_not_ge le_sup_left fun h' =>
        hn (h' ((show AddSubgroup.zmultiples (x - z) ≤ K from le_sup_right)
          (AddSubgroup.mem_zmultiples _)))
      exact ⟨K, b + w x, w x, by
        rw [pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left 2 hh).trans (double_card hsub),
        hadd i hi H b hb x hd hn, by nlinarith only [hstep, hcost, hw],
        fun y hy hny => hv y (mem_filter.mpr ⟨hy, fun e => hny (hsub.le e)⟩)⟩
  obtain ⟨H, b, _, hh, hb, hw, _⟩ := aux k le_rfl
  exact ⟨H, b, hh, ((Nat.le_add_right _ _).trans hw).trans (sum_le_sum fun _ _ => min_le_right _ _),
    hb⟩

omit [Fintype G] in
/-- Lift a subset of a coset slice `slice H T s` carried by a coset of `K ≤ H` back to a subset of
`T` carried by a subgroup `J ≤ H` of the same cardinality. -/
theorem lift_coset (H : AddSubgroup G) [Fintype H] (T : Finset G) (s : G)
    (U : Finset H) (hu : U ⊆ slice H T s) (K : AddSubgroup H)
    (hd : ∀ i ∈ U, ∀ j ∈ U, i - j ∈ K) :
    ∃ (J : AddSubgroup G) (W : Finset G), J ≤ H ∧ Nat.card J = Nat.card K ∧
      W ⊆ T ∧ #W = #U ∧ ∀ i ∈ W, ∀ j ∈ W, i - j ∈ J := by
  refine ⟨K.map H.subtype, U.image fun u : H => s + (u : G), AddSubgroup.map_subtype_le K,
    (Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm,
    image_subset_iff.mpr fun _ hx => (mem_slice H).mp (hu hx),
    card_image_of_injective _ fun _ _ h => Subtype.ext (add_left_cancel h), fun i hi j hj => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  exact AddSubgroup.mem_map.mpr ⟨x - y, hd x hx y hy, by simp⟩

open scoped Classical in
omit [Fintype G] in
/-- Specialization of `lift_coset` to the filter of a slice by a single coset `z + K`. -/
theorem lift_coset_filter (H : AddSubgroup G) [Fintype H] (T : Finset G) (s : G)
    (K : AddSubgroup H) (z : H) :
    ∃ (J : AddSubgroup G) (W : Finset G), J ≤ H ∧ Nat.card J = Nat.card K ∧
      W ⊆ T ∧ #W = #{u ∈ slice H T s | u - z ∈ K} ∧ ∀ i ∈ W, ∀ j ∈ W, i - j ∈ J :=
  lift_coset H T s _ (filter_subset (fun u => u - z ∈ K) _) K fun _ hu _ hv => by
    simpa using K.sub_mem (mem_filter.mp hu).2 (mem_filter.mp hv).2

end Cslib.MissingSums
