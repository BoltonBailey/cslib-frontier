/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import CslibFrontier.Foundations.Combinatorics.Additive.MatchingSumset.Core
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Tactic.Linarith

/-!
# Cube-Root Bounds for Bounded-Degree Missing and Lost Sums

Proves the cube-root bounds on bounded-degree label sets `D` in arbitrary finite abelian groups,
both above the critical size threshold (`Fintype.card G < #A + #B`) via Sidon differences /
light–heavy shift packing into loss balls, and at equality (`Fintype.card G ≤ #A + #B`,
`D ⊆ A + B`) via minimal-subgroup concentration and period-coset retention.

## Main results

* `Cslib.matching_sumset_cube`
* `Cslib.haar_degree_cube`
* `Cslib.haar_represented_degree_cube`
-/

open Finset
open scoped Pointwise

namespace Cslib.MissingSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def Rows (A B D : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, a + b ∈ D → a + c ∈ D → b = c

omit [DecidableEq G] in
private theorem sidon (A B D : Finset G) (h : Fintype.card G < #A + #B)
    (hab : Rows A B D) (hba : Rows B A D) {i j k l : G} (hi : i ∈ D) (hj : j ∈ D)
    (hk : k ∈ D) (hl : l ∈ D) (hne : i ≠ j) (he : i - j = k - l) : i = k := by
  classical
  have step {x y z w : G} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
      (hxy : x ≠ y) (hxz : x ≠ z) (eq : x + w = z + y) : reps A B x < reps A B w := by
    refine lt_of_le_of_lt (card_le_card_of_injOn (y - ·) (fun a ha => ?_)
      (fun _ _ _ _ e => sub_right_inj.mp e)) (holes_lt A B h w)
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_compl.mpr fun hc => hxy (sub_left_inj.mp
      (hab a ha _ hb _ hc (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]))), fun hc => ?_⟩
    have e : x - a + (w - (y - a)) = z := by grind
    have heq := hba _ hb a ha _ hc (by rwa [sub_add_cancel]) (by rwa [e])
    exact hxz (by grind)
  by_contra hik
  have eq := sub_eq_sub_iff_add_eq_add.mp he
  exact lt_asymm (step hi hj hk hne hik eq)
    (step hl hj hk (fun hlj => hik (by grind)) (fun hlk => hne (by grind)) (by rwa [add_comm l]))

omit [Fintype G] in
private theorem rows_iff_degree {A B S : Finset G} : Rows A B S ↔ Deg A B S 1 :=
  ⟨fun h a ha => card_le_one.mpr fun _ hb _ hc =>
      h a ha _ (mem_filter.mp hb).1 _ (mem_filter.mp hc).1
        (mem_filter.mp hb).2 (mem_filter.mp hc).2,
    fun h a ha _ hb _ hc h₁ h₂ =>
      card_le_one.mp (h a ha) _ (mem_filter.mpr ⟨hb, h₁⟩) _ (mem_filter.mpr ⟨hc, h₂⟩)⟩

private def ball (A : Finset G) (d i : ℕ) : Finset G :=
  {x : G | d * loss A x ≤ i * (4 * #A)}

@[local simp]
private theorem mem_ball {A : Finset G} {d i : ℕ} {x : G} :
    x ∈ ball A d i ↔ d * loss A x ≤ i * (4 * #A) := by
  simp [ball]

private theorem grow (A S : Finset G) (d i : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (h : ∃ g ∈ ball A d (i + 2), g ∉ ball A d (i + 1)) :
    #(ball A d i) + #(S.offDiag.image (fun p => p.1 - p.2)) ≤ #(ball A d (i + 3)) := by
  obtain ⟨g, hg, hn⟩ := h
  simp only [mem_ball, add_mul] at hg hn
  refine le_trans (Nat.add_le_add_left (card_le_card_of_injOn (g + ·) (fun _ hx => ?_)
    (add_right_injective g).injOn) _) (le_of_eq ((add_comm _ _).trans
      (card_sdiff_add_card_eq_card fun x hx =>
        mem_ball.mpr ((mem_ball.mp hx).trans (Nat.mul_le_mul_right _ (Nat.le_add_right i 3))))))
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hx
  obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hxy
  have f := Nat.mul_le_mul_left d (loss_add A g (x - y))
  have b := Nat.mul_le_mul_left d (loss_add A (g + (x - y)) (y - x))
  rw [show g + (x - y) + (y - x) = g by grind] at b
  have := hs x hx y hy
  have := hs y hy x hx
  simp only [mem_coe, mem_sdiff, mem_ball, add_mul, mul_add] at f b ⊢
  grind

private theorem periods_of_gap (A S : Finset G) (d i : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (h : ball A d (i + 2) ⊆ ball A d (i + 1)) :
    ∀ x ∈ S, ∀ y ∈ S, x - y ∈ AddAction.stabilizer G (ball A d (i + 1)) := fun x hx y hy =>
  AddAction.mem_stabilizer_finset'.mpr fun g hg => h <| by
    have f := Nat.mul_le_mul_left d (loss_add A g (x - y))
    rw [vadd_eq_add, add_comm (x - y) g]
    simp only [mem_ball] at hg ⊢
    nlinarith only [f, hg, hs x hx y hy]

private theorem find_gap (A S : Finset G) (d n : ℕ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, d * loss A (x - y) ≤ 4 * #A)
    (hbig : 2 * #A < n * #(S.offDiag.image (fun p => p.1 - p.2)))
    (ha : 0 < #A) (hd : 768 * n ≤ d) :
    ∃ i, i + 1 ≤ 3 * n ∧ ball A d (i + 2) ⊆ ball A d (i + 1) := by
  by_contra! hn
  have hsteps (k : ℕ) (hk : k ≤ n) :
      k * #(S.offDiag.image (fun p => p.1 - p.2)) ≤ #(ball A d (3 * k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.mul_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans
        (grow A S d (3 * k) hs (not_subset.mp (hn _ (by omega))))
  refine hbig.not_ge ((hsteps n le_rfl).trans (few_shifts A _ ha fun g hg => ?_))
  have hp : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hbig
  nlinarith only [mem_ball.mp hg, hd, hp]

private theorem many_differences (A B D S : Finset G)
    (h : Fintype.card G < #A + #B) (hab : Rows A B D) (hba : Rows B A D)
    (hs : S ⊆ D) (hl : #D ≤ 2 * #S) (hd : 4 ≤ #D) :
    #D * #D ≤ 8 * #(S.offDiag.image (fun p => p.1 - p.2)) := by
  have hi : Set.InjOn (fun p : G × G => p.1 - p.2) ↑S.offDiag := by
    rintro ⟨i, j⟩ hp ⟨k, l⟩ hq he
    obtain ⟨hi, hj, hne⟩ := mem_offDiag.mp hp
    obtain ⟨hk, hl', _⟩ := mem_offDiag.mp hq
    obtain rfl : i = k := sidon A B D h hab hba (hs hi) (hs hj) (hs hk) (hs hl') hne he
    exact Prod.ext rfl (sub_right_inj.mp he)
  rw [card_image_of_injOn hi, offDiag_card]
  have hsub := Nat.sub_add_cancel (show #S ≤ #S * #S by nlinarith)
  nlinarith only [hl, hd, hsub]

private theorem columns_bound (X Y T : Finset G) (r : ℕ) (h : Deg Y X T r)
    (ht : 2 * r ≤ #T) (hp : 0 < #T) : #Y ≤ 2 * (Fintype.card G - #X) := by
  have hh := sum_le_sum (s := T) fun z _ => holes_bound Y X z
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hh
  have hX := card_le_univ X
  have htr := total_reps Y X T r h
  zify [hX] at hh htr ht hp ⊢
  nlinarith only [hh, htr, ht, hp, Nat.zero_le (∑ z ∈ T, #{y ∈ Xᶜ | z - y ∉ Y})]

private theorem restrict_coset (A B S : Finset G) (r k e : ℕ)
    (h : Fintype.card G + e ≤ #A + #B) (hab : Deg A B S r) (hba : Deg B A S r)
    (hs : 2 * r ≤ #S) (hp : 0 < #S)
    (H : AddSubgroup G) [Fintype H]
    (hd : ∀ i ∈ S, ∀ j ∈ S, i - j ∈ H) (hl : ∀ g ∈ H, 64 * k * loss A g ≤ #A)
    (he : e ≤ 1) (hp' : e = 0 → S ⊆ A + B) :
    ∃ (X Y : Finset H) (s : G),
      (Fintype.card H + e ≤ #X + #Y ∧ 0 < #X ∧ 0 < #Y) ∧
      (Deg X Y (slice H S s) r ∧ Deg Y X (slice H S s) r) ∧
      #(slice H S s) = #S ∧ 16 * k * min #X #Y ≤ #A := by
  obtain ⟨s, hs'⟩ := card_pos.mp hp
  obtain ⟨x, hx, ha, hb, hrest⟩ := good_slices A B S r e h hab hba H s
    (fun i hi => hd i hi s hs') he (fun h₀ => mem_add.mp (hp' h₀ hs'))
  obtain ⟨h₁, h₂, hT⟩ := hrest
  refine ⟨_, _, s, ⟨hx, ha, hb⟩, ⟨h₁, h₂⟩, hT, ?_⟩
  have hcol := columns_bound _ _ _ r h₂ (hT.symm ▸ hs) (hT.symm ▸ hp)
  have hb := small_side (slice H A x) #A (32 * k) fun g => by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun u : H => x + (u : G)) (fun u hu => by
      simp only [mem_coe, mem_filter, mem_slice, AddSubgroup.coe_add] at hu ⊢
      exact ⟨hu.1, add_assoc x (u : G) (g : G) ▸ hu.2⟩)
      (fun _ _ _ _ e => Subtype.ext (add_left_cancel e)))).trans (hl g g.property)
  simp only [mul_assoc, mul_min] at hb ⊢
  have := Nat.mul_le_mul_left k hcol
  rw [mul_left_comm k] at this
  omega

omit [Fintype G] in
private theorem pack [Finite G] (A S : Finset G) (k w v : ℕ)
    (ha : 0 < #A) (hk : 0 < k) (hv : 0 < v) (hw : 8 * v ≤ w)
    (hs : ∀ i ∈ S, ∀ j ∈ S, w * loss A (i - j) ≤ 4 * #A * v)
    (hbig : 3072 * k * #A * v < #(S.offDiag.image (fun p => p.1 - p.2)) * w) :
    ∃ H : AddSubgroup G, (∀ i ∈ S, ∀ j ∈ S, i - j ∈ H) ∧
      ∀ g ∈ H, 64 * k * loss A g ≤ #A := by
  let _ := Fintype.ofFinite G
  let U := S.offDiag.image (fun p => p.1 - p.2)
  have hu : 0 < #U := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hbig)
  let d := w / v
  have hd : 8 ≤ d := (Nat.le_div_iff_mul_le hv).mpr hw
  have hshift (x) (hx : x ∈ S) (y) (hy : y ∈ S) : d * loss A (x - y) ≤ 4 * #A :=
    Nat.le_of_mul_le_mul_right ((mul_right_comm d (loss A (x - y)) v ▸
      Nat.mul_le_mul_right (loss A (x - y)) (Nat.div_mul_le_self w v)).trans (hs x hx y hy)) hv
  have hub : #U ≤ 2 * #A := few_shifts A U ha fun g hg => by
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hg
    nlinarith only [hd, hshift x (mem_offDiag.mp hp).1 y (mem_offDiag.mp hp).2.1]
  let n := 2 * #A / #U + 1
  have hn : 2 * #A < n * #U := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
  have hn' : n * #U ≤ 4 * #A := by
    have := Nat.div_mul_le_self (2 * #A) #U
    rw [Nat.succ_mul]
    omega
  have hc : 768 * k * n ≤ d := (Nat.le_div_iff_mul_le hv).mpr <| by
    dsimp only [U] at hn' hu
    nlinarith only [Nat.mul_le_mul_left (768 * k * v) hn', hbig, hu]
  obtain ⟨i, hi, hg⟩ := find_gap A S d n hshift hn ha (by nlinarith only [hc, hk])
  refine ⟨_, periods_of_gap A S d i hshift hg, fun g hmem => ?_⟩
  have hb : d * loss A g ≤ (i + 1) * (4 * #A) := by
    simpa using
      AddAction.mem_stabilizer_finset'.mp hmem (show (0 : G) ∈ ball A d (i + 1) by simp)
  nlinarith only [hc, hi, hb, hd]

private def rho (S : Finset G) (t : G) := #{x ∈ S | x + t ∈ S}

omit [Fintype G] in
private theorem loss_neg (A : Finset G) (t : G) : loss A (-t) = loss A t := by
  have h : rho A t = rho A (-t) := card_equiv (Equiv.addRight t) fun x => by simp [and_comm]
  have h1 : rho A t + loss A t = #A := card_filter_add_card_filter_not (s := A) (fun x => x + t ∈ A)
  have h2 : rho A (-t) + loss A (-t) = #A :=
    card_filter_add_card_filter_not (s := A) (fun x => x + -t ∈ A)
  exact Nat.add_left_cancel (h2.trans (h1.symm.trans (congrArg (· + loss A t) h)))

private theorem rho_sum (S : Finset G) (f : G → ℕ) :
    ∑ t, rho S t * f t = ∑ x ∈ S, ∑ y ∈ S, f (y - x) := by
  have he (t : G) : rho S t * f t = ∑ x ∈ S, if x + t ∈ S then f t else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, rho]
  simp only [he]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by
    simpa [← sum_filter] using
      Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ S then f (y - x) else 0)

private theorem far_pairs (A S : Finset G) (r : ℕ) (ha : 0 < #A) (hr : 0 < r)
    (hh : (∑ t : G, if 4 * r ≤ rho S t then rho S t * loss A t else 0) ≤ 2 * r ^ 2 * #A)
    (hd : 16 * r * #(S.offDiag.image (fun p => p.1 - p.2)) < #S * #S) :
    2 * (∑ x ∈ S, #{y ∈ S | ¬ #S ^ 2 * loss A (y - x) ≤ 16 * (r ^ 2 * #A)}) ≤ #S ^ 2 := by
  let U := S.offDiag.image (fun p => p.1 - p.2)
  let W := 16 * (r ^ 2 * #A)
  let f (t : G) := if ¬ #S ^ 2 * loss A t ≤ W then 1 else 0
  have point (t : G) : W * (rho S t * f t) ≤
      #S ^ 2 * (if 4 * r ≤ rho S t then rho S t * loss A t else 0) +
      (if t ∈ U then W * (4 * r) else 0) := by
    by_cases h : #S ^ 2 * loss A t ≤ W
    · simp [f, h.not_gt]
    simp only [f, h, not_false_eq_true, ite_true, mul_one]
    by_cases he : 4 * r ≤ rho S t
    · simp only [he, ite_true]
      nlinarith only [not_le.mp h, Nat.zero_le (if t ∈ U then W * (4 * r) else 0)]
    rcases Nat.eq_zero_or_pos (rho S t) with hp | hp
    · simp [hp]
    obtain ⟨x, hx⟩ := card_pos.mp hp
    have hu : t ∈ U := mem_image.mpr ⟨(x + t, x), mem_offDiag.mpr ⟨(mem_filter.mp hx).2,
      (mem_filter.mp hx).1, by simpa using fun e => h (by simp [e])⟩, add_sub_cancel_left x t⟩
    simp only [he, hu, ite_false, ite_true, mul_zero, zero_add]
    nlinarith only [he]
  have h := sum_le_sum (s := univ) fun t _ => point t
  rw [← mul_sum, rho_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul] at h
  simp only [f, ← card_filter, W, U] at h
  rw [← sum_filter] at hh
  nlinarith only [h, hh, hd, Nat.mul_pos (pow_pos hr 2) ha]

private theorem choose_shifts (A S : Finset G) (r : ℕ) (ha : 0 < #A) (hr : 0 < r)
    (hs : 2 ≤ #S)
    (hh : (∑ t : G, if 4 * r ≤ rho S t then rho S t * loss A t else 0) ≤ 2 * r ^ 2 * #A) :
    #S * #S ≤ 16 * r * #(S.offDiag.image (fun p => p.1 - p.2)) ∨
      ∃ T ⊆ S, #S ≤ 2 * #T ∧ ∀ i ∈ T, ∀ j ∈ T, #S ^ 2 * loss A (i - j) ≤ 32 * (r ^ 2 * #A) := by
  refine or_iff_not_imp_left.mpr fun hd => ?_
  let P (x y : G) := #S ^ 2 * loss A (y - x) ≤ 16 * (r ^ 2 * #A)
  obtain ⟨x, _, hm⟩ := S.exists_min_image (fun x => #{y ∈ S | ¬ P x y}) (card_pos.mp (by omega))
  have h := (Nat.mul_le_mul_left 2 (S.card_nsmul_le_sum _ _ hm)).trans
    (far_pairs A S r ha hr hh (not_le.mp hd))
  rw [smul_eq_mul] at h
  refine ⟨S.filter (P x), filter_subset _ _, ?_, fun i hi j hj => ?_⟩
  · nlinarith only [h, card_filter_add_card_filter_not (s := S) (P x), hs]
  · have ht := Nat.mul_le_mul_left (#S ^ 2) (loss_add A (i - x) (x - j))
    rw [sub_add_sub_cancel, ← neg_sub j x, loss_neg] at ht
    nlinarith only [ht, (mem_filter.mp hi).2, (mem_filter.mp hj).2]

omit [Fintype G] in
private theorem sum_shifted (A B S : Finset G) (r : ℕ) (hab : Deg A B S r) (t : G) :
    ∑ z ∈ S with z + t ∈ S, reps A B (z + t) ≤ r * #A := by
  rw [← sum_image (f := reps A B) (add_left_injective t).injOn]
  exact (sum_le_sum_of_subset (image_subset_iff.mpr fun _ hz => (mem_filter.mp hz).2)).trans
    (total_reps A B S r hab)

omit [Fintype G] in
private theorem rep_split (A B : Finset G) (z t : G) :
    reps A B (z + t) ≤ reps {a ∈ A | a + -t ∉ A} B (z + t) +
      reps {a ∈ A | a + t ∈ A} B z := by
  unfold reps
  refine le_trans (le_of_eq (card_filter_add_card_filter_not (s := {a ∈ A | z + t - a ∈ B})
    (fun a => a + -t ∉ A)).symm) (Nat.add_le_add
      (card_le_card fun _ ha => by simpa [mem_filter, and_right_comm] using ha)
      (card_le_card_of_injOn (· + -t) (fun a ha => by
        simp only [mem_coe, mem_filter, not_not] at ha ⊢
        exact ⟨⟨ha.2, by simpa using ha.1.1⟩,
          (show z - (a + -t) = z + t - a by grind) ▸ ha.1.2⟩)
        (add_left_injective (-t)).injOn))

private theorem heavy_one (A B S : Finset G) (r : ℕ) (h : Fintype.card G ≤ #A + #B)
    (hab : Deg A B S r) (t : G) (ht : 4 * r ≤ rho S t) :
    rho S t * loss A t ≤ 2 * ∑ z ∈ S with z + t ∈ S, reps {a ∈ A | a + t ∈ A} B z := by
  let U := {z ∈ S | z + t ∈ S}
  have hl : ∑ z ∈ U, reps {a ∈ A | a + t ∉ A} B z ≤ r * loss A t :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans
      (total_reps _ B S r fun a ha => hab a (mem_filter.mp ha).1)
  have hr : ∑ z ∈ U, reps {a ∈ A | a + -t ∉ A} B (z + t) ≤ r * loss A t :=
    loss_neg A t ▸ sum_shifted _ B S r (fun a ha => hab a (mem_filter.mp ha).1) t
  have hh := sum_le_sum (s := U) fun z _ =>
    (loss_split A B h z t).trans (Nat.add_le_add_left (rep_split A B z t) _)
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib] at hh
  dsimp only [U, rho] at *
  nlinarith only [hh, hl, hr, ht]

private theorem column_pairs (A B S : Finset G) (r : ℕ) (hba : Deg B A S r) (z : G) :
    ∑ t : G, (if z + t ∈ S then reps {a ∈ A | a + t ∈ A} B z else 0) ≤
      r * reps A B z := by
  rw [← sum_filter]
  simp only [reps, filter_filter, card_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases hb : z - a ∈ B
  · simp only [hb, and_true, ite_true, mul_one, ← card_filter]
    exact (card_le_card_of_injOn (a + ·) (fun t ht => by
      simp only [mem_coe, mem_filter, mem_univ, true_and] at ht ⊢
      exact ⟨ht.2, (show z - a + (a + t) = z + t by grind) ▸ ht.1⟩)
      (add_right_injective a).injOn).trans (hba _ hb)
  · simp [hb]

private theorem heavy_total (A B S : Finset G) (r : ℕ) (h : Fintype.card G ≤ #A + #B)
    (hab : Deg A B S r) (hba : Deg B A S r) :
    (∑ t : G, if 4 * r ≤ rho S t then rho S t * loss A t else 0) ≤ 2 * r ^ 2 * #A := by
  refine (sum_le_sum (s := univ) (g := fun t =>
      2 * ∑ z ∈ S, if z + t ∈ S then reps {a ∈ A | a + t ∈ A} B z else 0) fun t _ => ?_).trans ?_
  · rw [← sum_filter]
    split_ifs with ht
    · exact heavy_one A B S r h hab t ht
    · exact Nat.zero_le _
  rw [← mul_sum, sum_comm, mul_assoc, sq, mul_assoc]
  refine Nat.mul_le_mul_left 2 ((sum_le_sum fun z _ => column_pairs A B S r hba z).trans ?_)
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (total_reps A B S r hab)

private theorem labels_le (A B D : Finset G) (r : ℕ)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) (ha : 0 < #A) :
    #D ≤ r + #A := by
  obtain ⟨a, ha⟩ := card_pos.mp ha
  have hb : #{z ∈ D | z - a ∉ B} ≤ #Bᶜ :=
    card_le_card_of_injOn (· - a) (fun _ hz => mem_compl.mpr (mem_filter.mp hz).2)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  have := row_count A B D r hab a ha
  finset_card

omit [Fintype G] in
private theorem difference_size (T : Finset G) (h : 2 ≤ #T) :
    #T ≤ 2 * #(T.offDiag.image (fun p => p.1 - p.2)) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #T by omega)
  have he : #(T.erase x) ≤ #(T.offDiag.image (fun p => p.1 - p.2)) :=
    card_le_card_of_injOn (· - x) (fun y hy => by
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      exact mem_image.mpr ⟨(y, x), mem_offDiag.mpr ⟨hy, hx, hne⟩, rfl⟩)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  finset_card

private theorem bounded_pack (A B D S : Finset G) (r k : ℕ) (hk : 0 < k) (ha : 0 < #A)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B S r) (hba : Deg B A S r)
    (hr : 0 < r) (hd : 16 * r < #D) (hc : #D ≤ 2 * #S)
    (hl : ∀ i ∈ S, ∀ j ∈ S, #D * loss A (i - j) ≤ 4 * (r * #A))
    (hbig : 786432 * k * r ^ 2 * #A < #D ^ 3) :
    ∃ (T : Finset G) (H : AddSubgroup G), T ⊆ S ∧ #S ≤ 2 * #T ∧
      (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧ ∀ g ∈ H, 64 * k * loss A g ≤ #A := by
  rcases choose_shifts A S r ha hr (by omega) (heavy_total A B S r h hab hba) with hu | ht
  · obtain ⟨H, hg, hp⟩ := pack A S k #D r ha hk hr (by omega)
      (fun i hi j hj => by nlinarith only [hl i hi j hj]) (by
        nlinarith only [Nat.mul_le_mul_right #D hu,
          Nat.mul_le_mul_right #D (Nat.pow_le_pow_left hc 2), hbig, hr])
    exact ⟨S, H, Subset.rfl, by omega, hg, hp⟩
  obtain ⟨T, hT, ht, hcost⟩ := ht
  obtain ⟨H, hg, hp⟩ := pack A T k (#S ^ 2) (8 * r ^ 2) ha hk
    (Nat.mul_pos (by decide) (pow_pos hr 2))
    (by nlinarith only [Nat.pow_le_pow_left (show 8 * r ≤ #S by omega) 2])
    (fun i hi j hj => by nlinarith only [hcost i hi j hj])
    (by
      nlinarith only [Nat.mul_le_mul_right (#S ^ 2)
        (ht.trans (Nat.mul_le_mul_left 2 (difference_size T (by omega)))),
        Nat.pow_le_pow_left hc 3, hbig])
  exact ⟨T, H, hT, ht, hg, hp⟩

private theorem many_labels (r a t : ℕ) (ht : t ≤ 16 * a)
    (hb : 4096 * r ^ 2 * a < t ^ 3) : 16 * r < t := by
  by_contra! he
  nlinarith only [hb, Nat.mul_le_mul (Nat.pow_le_pow_left he 2) ht]

private theorem compress (A B D : Finset G) (r C : ℕ)
    (h : Fintype.card G < #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (hc : (r = 1 ∧ C = 24576) ∨ C = 3145728 * r ^ 2)
    (hd : 2 * r < #D) (hbig : C * #A < #D ^ 3) :
    ∃ (T : Finset G) (H : AddSubgroup G) (k : ℕ), T ⊆ D ∧ 2 * r < #T ∧
      0 < k ∧ #D ^ 3 ≤ 16 * k * #T ^ 3 ∧
      (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧ ∀ g ∈ H, 64 * k * loss A g ≤ #A := by
  have ha : 0 < #A := by linarith only [h, card_le_univ B]
  have hr : 0 < r := by
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #D by omega)
    exact Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt ((holes_lt A B h z).trans_le
      ((single_le_sum (f := reps A B) (fun _ _ => Nat.zero_le _) hz).trans
        (total_reps A B D r hab))))
  obtain ⟨S, hs, hl, hshift⟩ := many_small_shifts A B D r h.le hab
  have hlarge := many_labels r #A #D (by linarith only [labels_le A B D r h.le hab ha, hd])
    (by rcases hc with ⟨rfl, rfl⟩ | rfl <;> nlinarith only [hbig])
  rcases hc with ⟨rfl, rfl⟩ | rfl
  · have hu := many_differences A B D S h (rows_iff_degree.mpr hab)
      (rows_iff_degree.mpr hba) hs hl (by omega)
    obtain ⟨H, hg, hp⟩ := pack A S 1 #D 1 ha (by decide) (by decide) (by omega)
      (fun i hi j hj => by simpa using hshift i hi j hj)
      (by nlinarith only [hbig, Nat.mul_le_mul_right #D hu])
    exact ⟨S, H, 1, hs, by omega, by decide,
      by nlinarith only [Nat.pow_le_pow_left hl 3, Nat.zero_le (#S ^ 3)], hg, hp⟩
  obtain ⟨T, H, ht, hm, hrest⟩ :=
    bounded_pack A B D S r 4 (by decide) ha h.le (deg_subset hab hs) (deg_subset hba hs)
      hr hlarge hl hshift hbig
  exact ⟨T, H, 4, ht.trans hs, by omega, by decide,
    by nlinarith only [Nat.pow_le_pow_left (show #D ≤ 4 * #T by omega) 3], hrest.1, hrest.2⟩

private theorem bound (n r C : ℕ) (hc : (r = 1 ∧ C = 24576) ∨ C = 3145728 * r ^ 2)
    (A B D : Finset G) (h : Fintype.card G < #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (ha : #A ≤ n) (hd : 2 * r < #D) : #D ^ 3 ≤ C * #A := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_contra! hbig
    obtain ⟨S, H, k, hsub, hrest⟩ := compress A B D r C h hab hba hc hd hbig
    obtain ⟨hs, hk, hpow, hg, hl⟩ := hrest
    let _ := Fintype.ofFinite H
    obtain ⟨X, Y, s, hsz, hrest'⟩ :=
      restrict_coset A B S r k 1 h (deg_subset hab hsub) (deg_subset hba hsub)
        hs.le (by omega) H hg hl le_rfl (by simp)
    obtain ⟨hdeg, ht, hm⟩ := hrest'
    have hpos : 0 < #A := by linarith only [h, card_le_univ B]
    have hlt : min #X #Y < n := by nlinarith only [hm, hk, ha, hpos]
    have small : #S ^ 3 ≤ C * min #X #Y := ht ▸ (le_total #X #Y).elim
      (fun he => (min_eq_left he).symm ▸
        ih #X (min_eq_left he ▸ hlt) X Y _ hsz.1 hdeg.1 hdeg.2 le_rfl (by omega))
      fun he => (min_eq_right he).symm ▸
        ih #Y (min_eq_right he ▸ hlt) Y X _ (by omega) hdeg.2 hdeg.1 le_rfl (by omega)
    nlinarith only [hbig, hpow, small, hm]

private theorem cube (r C : ℕ) (hc : (r = 1 ∧ C = 24576) ∨ C = 3145728 * r ^ 2)
    (A B D : Finset G) (h : Fintype.card G < #A + #B) (hab : Deg A B D r)
    (hba : Deg B A D r) (hd : 2 * r < #D) : #D ^ 3 ≤ C * min #A #B := by
  rw [mul_min]
  exact le_min (bound #A r C hc A B D h hab hba le_rfl hd)
    (bound #B r C hc B A D (by omega) hba hab le_rfl hd)

omit [DecidableEq G] in
private theorem period_coset (X Y U : Finset G) (h : Fintype.card G ≤ #X + #Y)
    (hx : 0 < #X) (hy : 0 < #Y) (hne : U.Nonempty)
    (hu : ∀ i ∈ U, ∀ a ∈ X, i - a ∉ Y) :
    ∃ K : AddSubgroup G, (∀ i ∈ U, ∀ j ∈ U, i - j ∈ K) ∧
      Nat.card K ≤ min #X #Y ∧ 2 * Nat.card K ≤ Fintype.card G := by
  classical
  let K := AddAction.stabilizer G X
  have exact_cover (i : G) (hi : i ∈ U) : #{b ∈ Yᶜ | i - b ∉ X} = 0 ∧
      #X + #Y = Fintype.card G := by
    have := holes_bound X Y i
    have : reps X Y i = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (hu i hi))
    omega
  refine ⟨K, fun i hi j hj => AddAction.mem_stabilizer_finset'.mpr fun a ha => ?_, ?_⟩
  · rw [vadd_eq_add, show i - j + a = i - (j - a) by grind]
    exact not_not.mp (filter_eq_empty_iff.mp (card_eq_zero.mp (exact_cover i hi).1)
      (mem_compl.mpr (hu j hj a ha)))
  obtain ⟨i, hi⟩ := hne
  obtain ⟨x, hx⟩ := card_pos.mp hx
  obtain ⟨y, hy⟩ := card_pos.mp hy
  let _ := Fintype.ofFinite K
  have hX : #(K : Set G).toFinset ≤ #X := card_le_card_of_injOn (· + x) (fun _ hg =>
    AddAction.mem_stabilizer_finset'.mp (Set.mem_toFinset.mp hg) hx) (add_left_injective x).injOn
  have hY : #(K : Set G).toFinset ≤ #Xᶜ := card_le_card_of_injOn (· + (i - y)) (fun g hg =>
    mem_compl.mpr fun hg' => hu i hi (i - y)
      ((AddAction.mem_stabilizer_finset.mp (Set.mem_toFinset.mp hg) _).mp hg')
      (by rwa [sub_sub_cancel])) (add_left_injective _).injOn
  have hk : Nat.card K = #(K : Set G).toFinset := by simp [Nat.card_eq_fintype_card]
  have := (exact_cover i hi).2
  finset_card [X, Y, (K : Set G).toFinset]

omit [Fintype G] [DecidableEq G] in
private theorem concentrate (A S : Finset G) (r : ℕ) (L : AddSubgroup G)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i - j ∈ L)
    (hm : 50331648 * r ^ 2 * #A < #S ^ 3) :
    ∃ (H : AddSubgroup G) (T : Finset G), H ≤ L ∧ T ⊆ S ∧
      (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧
      50331648 * r ^ 2 * min #A (32768 * Nat.card H) < #T ^ 3 ∧
      ∀ J : AddSubgroup G, J ≤ H → Nat.card J < Nat.card H → ∀ W ⊆ T,
        (∀ i ∈ W, ∀ j ∈ W, i - j ∈ J) →
        #W ^ 3 ≤ 50331648 * r ^ 2 * min #A (32768 * Nat.card J) := by
  classical
  let P (n : ℕ) := ∃ (H : AddSubgroup G) (T : Finset G), Nat.card H = n ∧ H ≤ L ∧ T ⊆ S ∧
    (∀ i ∈ T, ∀ j ∈ T, i - j ∈ H) ∧
    50331648 * r ^ 2 * min #A (32768 * Nat.card H) < #T ^ 3
  have hp : ∃ n, P n := ⟨_, L, S, rfl, le_rfl, Subset.rfl, hd,
    (Nat.mul_le_mul_left _ (min_le_left _ _)).trans_lt hm⟩
  obtain ⟨H, T, hn, hL, hrest⟩ := Nat.find_spec hp
  obtain ⟨ht, hd', hb⟩ := hrest
  refine ⟨H, T, hL, ht, hd', hb, fun J hj hlt W hw hg => ?_⟩
  by_contra! hbig
  exact Nat.find_min hp (hn ▸ hlt) ⟨J, W, rfl, hj.trans hL, hw.trans ht, hg, hbig⟩

omit [Fintype G] in
private theorem retain (H : AddSubgroup G) [Fintype H] (A T : Finset G) (s : G)
    (X Y : Finset H) (r : ℕ) (h : Fintype.card H ≤ #X + #Y)
    (hx : 0 < #X) (hy : 0 < #Y) (ht : #(slice H T s) = #T)
    (hm : 65536 * min #X #Y ≤ #A)
    (hb : 50331648 * r ^ 2 * min #A (32768 * Nat.card H) < #T ^ 3)
    (hmin : ∀ J : AddSubgroup G, J ≤ H → Nat.card J < Nat.card H → ∀ W ⊆ T,
      (∀ i ∈ W, ∀ j ∈ W, i - j ∈ J) →
      #W ^ 3 ≤ 50331648 * r ^ 2 * min #A (32768 * Nat.card J)) :
    #T ≤ 8 * #(slice H T s ∩ (X + Y)) := by
  classical
  let U := slice H T s \ (X + Y)
  have hc : #U + #(slice H T s ∩ (X + Y)) = #T := (card_sdiff_add_card_inter _ _).trans ht
  by_contra! hn
  obtain ⟨K, hk, hk₁, hk₂⟩ := period_coset X Y U h hx hy (card_pos.mp (by omega))
    fun i hi a ha hei => (mem_sdiff.mp hi).2 (mem_add.mpr ⟨a, ha, i - a, hei, add_sub_cancel _ _⟩)
  obtain ⟨J, W, hj, he, hrest⟩ := lift_coset H T s U sdiff_subset K hk
  have hk₂' : 2 * Nat.card K ≤ Nat.card H := Nat.card_eq_fintype_card (α := H) ▸ hk₂
  have hv := hmin J hj (by linarith only [he, hk₂', Nat.card_pos (α := H)]) W hrest.1 hrest.2.2
  rw [hrest.2.1, he] at hv
  have hu := Nat.pow_le_pow_left (show 7 * #T ≤ 8 * #U by omega) 3
  rw [mul_pow, mul_pow] at hu
  have hh := mul_left_comm (50331648 * r ^ 2) 2 _ ▸ Nat.mul_le_mul_left (50331648 * r ^ 2)
    (show 2 * min #A (32768 * Nat.card K) ≤ min #A (32768 * Nat.card H) by omega)
  omega

private theorem critical_step (A B D : Finset G) (r : ℕ)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (hw : D ⊆ A + B) (hd : 2 * r < #D) (hb : 3221225472 * r ^ 2 * #A < #D ^ 3) :
    ∃ (H : AddSubgroup G) (X Y V : Finset H),
      Nat.card H ≤ #X + #Y ∧ (Deg X Y V r ∧ Deg Y X V r) ∧ V ⊆ X + Y ∧
      (min #X #Y < #A ∧ 2 * r < #V ∧ 3221225472 * r ^ 2 * min #X #Y < #V ^ 3) := by
  classical
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #D by omega)
  obtain ⟨a, ha, b, hy, he⟩ := mem_add.mp (hw hz)
  have hr : 0 < r := (card_pos.mpr ⟨b, mem_filter.mpr ⟨hy, he.symm ▸ hz⟩⟩).trans_le (hab a ha)
  have hp := card_pos.mpr ⟨a, ha⟩
  have hle := labels_le A B D r h hab hp
  obtain ⟨S, hs, hc, hl⟩ := many_small_shifts A B D r h hab
  obtain ⟨P, L, hP, hsize, hPL⟩ := bounded_pack A B D S r 4096 (by decide) hp h (deg_subset hab hs)
    (deg_subset hba hs) hr (many_labels r #A #D (by omega) (by nlinarith only [hb])) hc hl hb
  have hmass : 50331648 * r ^ 2 * #A < #P ^ 3 := by
    nlinarith only [Nat.pow_le_pow_left (show #D ≤ 4 * #P by omega) 3, hb]
  obtain ⟨H, T, hj, ht, hHT⟩ := concentrate A P r L hPL.1 hmass
  obtain ⟨hdiff, hbad, hmin⟩ := hHT
  let _ := Fintype.ofFinite H
  have hpos : 0 < #T := Nat.pos_of_ne_zero fun e => by simp [e] at hbad
  obtain ⟨w, hw'⟩ := card_pos.mp hpos
  have htH : #T ≤ Nat.card H := (slice_card H T w fun i hi => hdiff i hi w hw').symm.trans_le
    ((card_le_univ _).trans_eq (Nat.card_eq_fintype_card (α := H)).symm)
  have hsub := ht.trans (hP.trans hs)
  have hmany := many_labels r (min #A (32768 * Nat.card H)) #T
    (by
      have := card_le_card hsub
      omega)
    (by nlinarith only [hbad, Nat.zero_le (r ^ 2 * min #A (32768 * Nat.card H))])
  obtain ⟨X, Y, s, hsz, hrest⟩ :=
    restrict_coset A B T r 4096 0 h (deg_subset hab hsub) (deg_subset hba hsub)
      (by omega) hpos H hdiff (fun g hg => hPL.2 g (hj hg)) (by decide) (fun _ => hsub.trans hw)
  let V := slice H T s ∩ (X + Y)
  have hv : #T ≤ 8 * #V := retain H A T s X Y r hsz.1 hsz.2.1 hsz.2.2 hrest.2.1 hrest.2.2 hbad hmin
  refine ⟨H, X, Y, V, Nat.card_eq_fintype_card (α := H) ▸ (Nat.add_zero _ ▸ hsz.1),
    ⟨deg_subset hrest.1.1 inter_subset_left, deg_subset hrest.1.2 inter_subset_left⟩,
    inter_subset_right, by linarith only [hrest.2.2, hpos, hle, htH, card_le_card hsub, hd],
    by omega, ?_⟩
  have hbound : 32768 * min #X #Y ≤ min #A (32768 * Nat.card H) := le_min (by omega)
    (Nat.mul_le_mul_left 32768 ((min_le_left _ _).trans
      ((card_le_univ X).trans_eq (Nat.card_eq_fintype_card (α := H)).symm)))
  nlinarith only [Nat.pow_le_pow_left hv 3, hbad, Nat.mul_le_mul_left (50331648 * r ^ 2) hbound]

private theorem critical_bound (n r : ℕ) (A B D : Finset G)
    (h : Fintype.card G ≤ #A + #B) (hab : Deg A B D r) (hba : Deg B A D r)
    (hw : D ⊆ A + B) (hd : 2 * r < #D) (hn : min #A #B ≤ n) :
    #D ^ 3 ≤ 3221225472 * r ^ 2 * min #A #B := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_contra! hb
    wlog ha : #A ≤ #B generalizing A B
    · exact this B A (by omega) hba hab (add_comm A B ▸ hw) (min_comm #A #B ▸ hn)
        (min_comm #A #B ▸ hb) (le_of_not_ge ha)
    obtain ⟨H, X, Y, V, hrest⟩ := critical_step A B D r h hab hba hw hd (min_eq_left ha ▸ hb)
    obtain ⟨hxy, hdeg, hV, hbd⟩ := hrest
    let _ := Fintype.ofFinite H
    exact hbd.2.2.not_ge (ih _ (hbd.1.trans_le (min_eq_left ha ▸ hn)) X Y V
      (Nat.card_eq_fintype_card (α := H) ▸ hxy) hdeg.1 hdeg.2 hV hbd.2.1 le_rfl)

end Cslib.MissingSums

namespace Cslib

/-- When the side sizes sum to more than the group order, the cube of the number of
sums missing after deleting a matching is at most 24576 times the smaller side size. -/
public theorem matching_sumset_cube {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (R : Finset (G × G)) (h : Fintype.card G < #A + #B)
    (hr : Set.InjOn Prod.fst (R : Set (G × G))) (hc : Set.InjOn Prod.snd (R : Set (G × G))) :
    (Fintype.card G - #(((A ×ˢ B) \ R).image fun p => p.1 + p.2)) ^ 3 ≤
      24576 * min #A #B := by
  let D := (((A ×ˢ B) \ R).image fun p => p.1 + p.2)ᶜ
  have edge (x y : G) (hx : x ∈ A) (hy : y ∈ B) (hs : x + y ∈ D) : (x, y) ∈ R := by
    by_contra he
    exact mem_compl.mp hs (mem_image.mpr ⟨(x, y),
      mem_sdiff.mpr ⟨mem_product.mpr ⟨hx, hy⟩, he⟩, rfl⟩)
  rw [← card_compl]
  by_cases hd : 2 * 1 < #D
  · exact MissingSums.cube 1 24576 (Or.inl ⟨rfl, rfl⟩) A B D h
      (MissingSums.rows_iff_degree.mp fun a ha b hb c hc' h₁ h₂ =>
        congrArg Prod.snd (hr (edge a b ha hb h₁) (edge a c ha hc' h₂) rfl))
      (MissingSums.rows_iff_degree.mp fun b hb a ha c hc' h₁ h₂ =>
        congrArg Prod.fst (hc (edge a b ha hb (add_comm b a ▸ h₁))
          (edge c b hc' hb (add_comm b c ▸ h₂)) rfl)) hd
  have := card_le_univ A
  have := card_le_univ B
  exact (Nat.pow_le_pow_left (show #D ≤ 2 by omega) 3).trans (by omega)

/-- For sets whose sizes sum to more than the group order, suppose each row and
column contains at most `r` pairs with sum in `D`. Then either there are at most
`2 * r` such labels or their count cubed is at most `3145728 * r ^ 2` times the
smaller side size. In particular this applies to the sums missing after deleting
any relation of maximum degree at most `r` on both sides. -/
public theorem haar_degree_cube {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B D : Finset G) (r : ℕ) (h : Fintype.card G < #A + #B)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ 2 * r ∨ #D ^ 3 ≤ 3145728 * r ^ 2 * min #A #B :=
  or_iff_not_imp_left.mpr fun hd =>
    MissingSums.cube r _ (Or.inr rfl) A B D h hab hba (not_le.mp hd)

/-- Let `D` consist of labels represented as sums from `A × B`. Suppose that
pairs with labels in `D` have degree at most `r` on both sides. The cube-root
bound on the number of such labels persists at the critical size threshold.
For deletions one takes the difference between the original and surviving
sumsets. Unrepresented labels must be excluded at equality. -/
public theorem haar_represented_degree_cube {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B D : Finset G) (r : ℕ) (h : Fintype.card G ≤ #A + #B)
    (hw : D ⊆ A + B) (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ 2 * r ∨ #D ^ 3 ≤ 3221225472 * r ^ 2 * min #A #B :=
  or_iff_not_imp_left.mpr fun hd =>
    MissingSums.critical_bound _ r A B D h hab hba hw (not_le.mp hd) le_rfl

end Cslib
