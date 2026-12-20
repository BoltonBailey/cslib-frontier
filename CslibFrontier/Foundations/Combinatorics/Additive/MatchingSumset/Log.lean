/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.Additive.MatchingSumset.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Logarithmic Bounds for Bounded-Degree Missing and Lost Sums in Bounded Exponent

Proves logarithmic bounds on bounded-degree label sets `D` in finite abelian groups annihilated
by `q > 0`, using greedy rank growth (`grow_rank`), coset lifting (`lift_coset_filter`), and a
seed-subgroup doubling argument (`seed_group`) starting at scale `r`.

## Main results

* `Cslib.haar_represented_degree_bound`
* `Cslib.haar_degree_bound`
-/

open Finset
open scoped Pointwise

namespace Cslib.MissingSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
private theorem extend_loss [Finite G] (A : Finset G) (q : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (H : AddSubgroup G) (x : G)
    (b : ℕ) (hb : ∀ g ∈ H, loss A g ≤ b) :
    ∀ g ∈ H ⊔ AddSubgroup.zmultiples x, loss A g ≤ b + q * loss A x := by
  have hmul (m : ℕ) : loss A (m • x) ≤ m * loss A x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, Nat.succ_mul]
      exact (loss_add _ _ _).trans (Nat.add_le_add_right ih _)
  intro g hg
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hg
  rw [← mem_multiples_iff_mem_zmultiples, AddSubmonoid.mem_multiples_iff] at hz
  obtain ⟨n, rfl⟩ := hz
  rw [nsmul_eq_mod_nsmul n (he x)]
  exact (loss_add A _ _).trans (add_le_add (hb y hy)
    ((hmul _).trans (Nat.mul_le_mul_right _ (Nat.mod_lt n hq).le)))

open scoped Classical in
private noncomputable def spread (H : AddSubgroup G) (S : Finset G) : Finset G :=
  univ.filter fun x => ∃ s ∈ S, x - s ∈ H

omit [DecidableEq G] in
private theorem mem_spread {H : AddSubgroup G} {S : Finset G} {x : G} :
    x ∈ spread H S ↔ ∃ s ∈ S, x - s ∈ H := by
  simp [spread]

private theorem spread_step (H : AddSubgroup G) (S : Finset G) (x : G)
    (hx : x ∉ spread H (S - S)) :
    2 * #(spread H S) ≤ #(spread (H ⊔ AddSubgroup.zmultiples x) S) := by
  let K := H ⊔ AddSubgroup.zmultiples x
  have h : spread H S ⊆ spread K S := fun y hy => by
    obtain ⟨s, hs, hys⟩ := mem_spread.mp hy
    exact mem_spread.mpr ⟨s, hs, (le_sup_left : H ≤ K) hys⟩
  rw [two_mul, ← card_sdiff_add_card_eq_card h]
  refine Nat.add_le_add_right (card_le_card_of_injOn (x + ·) (fun y hy => ?_)
    (add_right_injective x).injOn) _
  obtain ⟨s, hs, hys⟩ := mem_spread.mp hy
  refine mem_sdiff.mpr ⟨mem_spread.mpr ⟨s, hs, add_sub_assoc x y s ▸
    K.add_mem ((le_sup_right : AddSubgroup.zmultiples x ≤ K) (AddSubgroup.mem_zmultiples x))
      ((le_sup_left : H ≤ K) hys)⟩, fun hm => ?_⟩
  obtain ⟨t, ht, hxt⟩ := mem_spread.mp hm
  exact hx (mem_spread.mpr ⟨t - s, sub_mem_sub ht hs,
    (show x - (t - s) = x + y - t - (y - s) by grind) ▸ H.sub_mem hxt hys⟩)

private theorem seed_group (A S : Finset G) (q k r B : ℕ) (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (hr : 0 < r) (hs : r ≤ #S) (ha : 0 < #A)
    (hl : ∀ x ∈ S - S, loss A x ≤ B)
    (hb : 16 * (k * (q * (2 * B)) + B) ≤ #A)
    (hk : Fintype.card G < 2 ^ (k + 1) * r ∨ 2 * #A < 2 ^ k * r) :
    ∃ K : AddSubgroup G, r ≤ Nat.card K ∧ ∀ g ∈ K, 16 * loss A g ≤ #A := by
  classical
  obtain ⟨s, hs'⟩ := card_pos.mp (hr.trans_le hs)
  have hzero : (0 : G) ∈ S - S := sub_self s ▸ sub_mem_sub hs' hs'
  by_contra hn
  have aux (i : ℕ) (hi : i ≤ k + 1) :
      ∃ H : AddSubgroup G, 2 ^ i * r ≤ #(spread H S) ∧
        ∀ g ∈ H, loss A g ≤ i * (q * (2 * B)) := by
    induction i with
    | zero =>
      exact ⟨⊥, by simpa using hs.trans (card_le_card fun x hx => mem_spread.mpr ⟨x, hx, by simp⟩),
        fun g hg => by simp [AddSubgroup.mem_bot.mp hg]⟩
    | succ i ih =>
      obtain ⟨H, hh, hH⟩ := ih (by omega)
      let T := spread H (S - S)
      have hex : ∃ u ∈ S - S, ∃ v ∈ S - S, u + v ∉ T := by
        by_contra! h
        let K := AddAction.stabilizer G T
        have hsub (u : G) (hu : u ∈ S - S) : u ∈ K :=
          AddAction.mem_stabilizer_finset'.mpr fun y hy => by
            obtain ⟨v, hv, hv'⟩ := mem_spread.mp hy
            obtain ⟨w, hw, hw'⟩ := mem_spread.mp (h u hu v hv)
            exact mem_spread.mpr ⟨w, hw, (show u + y - w = y - v + (u + v - w) by grind) ▸
              H.add_mem hv' hw'⟩
        let _ := Fintype.ofFinite K
        refine hn ⟨K, (by
          simpa [Nat.card_eq_fintype_card] using hs.trans (card_le_card_of_injOn (· - s)
            (fun _ hx => Set.mem_toFinset.mpr (hsub _ (sub_mem_sub hx hs')))
            sub_left_injective.injOn)), fun g hg => ?_⟩
        obtain ⟨u, hu, hu'⟩ := mem_spread.mp (show g ∈ T by
          simpa using AddAction.mem_stabilizer_finset'.mp hg
            (show (0 : G) ∈ T from mem_spread.mpr ⟨0, hzero, by simp⟩))
        have := sub_add_cancel g u ▸ (loss_add A (g - u) u).trans (add_le_add (hH _ hu') (hl u hu))
        have := Nat.mul_le_mul_right (q * (2 * B)) (show i ≤ k by omega)
        omega
      obtain ⟨u, hu, v, hv, hn'⟩ := hex
      have hx' := (loss_add A u v).trans (add_le_add (hl _ hu) (hl _ hv))
      refine ⟨H ⊔ AddSubgroup.zmultiples (u + v), ?_,
        fun g hg => (extend_loss A q hq he H _ _ hH g hg).trans ?_⟩
      · rw [pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left 2 hh).trans (spread_step H S _ hn')
      · nlinarith only [hx', hq]
  rcases hk with hk | hk
  · obtain ⟨_, hh, _⟩ := aux (k + 1) le_rfl
    exact hk.not_ge (hh.trans (card_le_univ _))
  obtain ⟨H, hh, hH⟩ := aux k (by omega)
  rw [← card_image_of_injective (spread H S) (sub_left_injective (b := s))] at hh
  refine hk.not_ge (hh.trans (few_shifts A _ ha fun g hg => ?_))
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
  obtain ⟨y, hy, hy'⟩ := mem_spread.mp hx
  have := sub_add_sub_cancel x y s ▸
    (loss_add A (x - y) (y - s)).trans (add_le_add (hH _ hy') (hl _ (sub_mem_sub hy hs')))
  omega

private theorem start_rank (A B D : Finset G) (q r k p c : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B) (hr : 0 < r) (ha : 0 < #A)
    (hab : Deg A B D r) (hc : (p = 1 ∧ c = 16) ∨ (p = r ∧ c = 128))
    (hbig : c * q * r * (k + 1) < #D)
    (hk : Fintype.card G < 2 ^ (k + 1) * p ∨ 2 * #A < 2 ^ k * p) :
    ∃ (K : AddSubgroup G) (e : ℕ), p ≤ Nat.card K ∧ (∀ g ∈ K, loss A g ≤ e) ∧
      16 * #A + 8 * c * e ≤ c * #A := by
  classical
  rcases hc with ⟨rfl, rfl⟩ | ⟨hpr, rfl⟩
  · exact ⟨⊥, 0, by simp, fun g hg => by simp [AddSubgroup.mem_bot.mp hg], by omega⟩
  subst p
  obtain ⟨S, _, hs, hl⟩ := many_small_shifts A B D r h hab
  let b := 4 * (r * #A) / #D
  have hcost : ∀ x ∈ S - S, loss A x ≤ b := fun x hx => by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (mul_comm (loss A (u - v)) #D ▸ hl _ hu _ hv)
  have hb : 16 * (k * (q * (2 * b)) + b) ≤ #A := by
    have h₁ : 128 * q * r * (k + 1) * b ≤ 4 * (r * #A) :=
      (Nat.mul_le_mul_right b hbig.le).trans (Nat.mul_div_le _ _)
    nlinarith only [h₁, Nat.mul_le_mul_right (r * b) hq, hr]
  obtain ⟨K, hh, hK⟩ := seed_group A S q k r b hq he hr
    (by nlinarith only [hbig, Nat.mul_le_mul_right r hq, hs]) ha hcost hb hk
  exact ⟨K, #A / 16, hh, fun g hg => (Nat.le_div_iff_mul_le (by decide)).mpr
    (mul_comm (loss A g) 16 ▸ hK g hg), by omega⟩

private theorem period_size (A B : Finset G) (z : G) (H : AddSubgroup G)
    (ha : 0 < #A) (hab : #A ≤ #B) (hz : 2 * reps A B z ≤ #A)
    (hl : ∀ g ∈ H, 8 * loss A g ≤ #A) :
    2 * Nat.card H ≤ Fintype.card G ∧ Nat.card H ≤ 2 * #A := by
  classical
  refine ⟨two_mul_card_le_of_ne_top fun htop => ?_, ?_⟩
  · have := holes_bound A B z
    have := small_side A #A 4 fun g => hl g (htop.symm ▸ trivial)
    omega
  · let _ := Fintype.ofFinite H
    simpa [Nat.card_eq_fintype_card] using few_shifts A (H : Set G).toFinset ha fun g hg => by
      have := hl g (Set.mem_toFinset.mp hg)
      omega

open scoped Classical in
private theorem force_large (A B D : Finset G) (q r k p c : ℕ) (hq : 0 < q)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B) (hr : 0 < r) (hA : 0 < #A)
    (ha : #A ≤ #B) (hab : Deg A B D r) (hc : (p = 1 ∧ c = 16) ∨ (p = r ∧ c = 128))
    (hk : Fintype.card G < 2 ^ (k + 1) * p ∨ 2 * #A < 2 ^ k * p)
    (hbig : c * q * r * (k + 1) < #D)
    (hsparse : ∀ i < k, ∀ H : AddSubgroup G, Nat.card H < 2 ^ (i + 1) * p →
      ∀ z, #{x ∈ D | x - z ∈ H} ≤ c * q * r * (i + 1)) :
    False := by
  classical
  have hd : 2 * r ≤ #D := by
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nlinarith only [hbig, Nat.mul_le_mul_right r hq]
  have ht := total_reps A B D r hab
  obtain ⟨z, _, hhalf, hmin⟩ := light_center A B D r (by omega) hd ht
  have htotal : (∑ x ∈ D, q * loss A (x - z)) ≤ q * (2 * (r * #A)) := by
    rw [← mul_sum]
    refine Nat.mul_le_mul_left q ?_
    have hu := sum_le_sum (s := D) fun x _ => shift_loss A B h x z
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hu
    omega
  obtain ⟨J, e, hJ, heJ, hec⟩ := start_rank A B D q r k p c hq he h hr hA hab hc hbig hk
  obtain ⟨H, b, hs, hb, hl⟩ := grow_rank D z (c * q * r) k p J (fun x => q * loss A (x - z))
    (fun _ H b => ∀ g ∈ H, loss A g ≤ e + b) hJ (by simpa) (fun _ _ _ _ h => h)
    (fun _ _ H _ h _ _ _ => add_assoc e _ _ ▸ extend_loss A q hq he H _ _ h)
    fun i hi H hh => by
      have := hsparse i hi H hh z
      have := card_filter_add_card_filter_not (s := D) (fun x => x - z ∈ H)
      rw [show k + 1 = i + 1 + (k - i) by omega, mul_add] at hbig
      omega
  obtain ⟨h₁, h₂⟩ := period_size A B z H hA ha hhalf fun g hg => by
    have hpos : 0 < c * q * r := Nat.mul_pos (Nat.mul_pos (by omega) hq) hr
    nlinarith only [Nat.mul_le_mul_left (c * q * r) (hl g hg), hb, htotal,
      Nat.mul_le_mul_left (q * r) hec, hpos]
  rw [pow_succ', mul_assoc] at hk
  omega

private theorem log_bound (k q r p c : ℕ) (hq : 0 < q) (A B D : Finset G)
    (he : ∀ x : G, q • x = 0) (h : Fintype.card G ≤ #A + #B)
    (hab : Deg A B D r) (hba : Deg B A D r) (hw : D ⊆ A + B)
    (hc : (p = 1 ∧ c = 16) ∨ (p = r ∧ c = 128))
    (H : AddSubgroup G) (hd : ∀ i ∈ D, ∀ j ∈ D, i - j ∈ H)
    (hk : Nat.card H < 2 ^ (k + 1) * p ∨ 2 * min #A #B < 2 ^ k * p) :
    #D ≤ c * q * r * (k + 1) := by
  classical
  induction k using Nat.strong_induction_on generalizing D H with
  | ind k ih =>
    by_contra! hbig
    let _ := Fintype.ofFinite H
    obtain ⟨s, hs⟩ := card_pos.mp (show 0 < #D by omega)
    obtain ⟨a, ha, b, hb, heq⟩ := mem_add.mp (hw hs)
    have hr : 0 < r := (card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, heq.symm ▸ hs⟩⟩).trans_le (hab a ha)
    obtain ⟨x, hxy, hx, hy, h₁, h₂, ht⟩ := good_slices A B D r 0 h hab hba H s
      (fun i hi => hd i hi s hs) (by decide) (fun _ => mem_add.mp (hw hs))
    have hsparse (i : ℕ) (hi : i < k) (K : AddSubgroup H) (hh : Nat.card K < 2 ^ (i + 1) * p)
        (z : H) : #{u ∈ slice H D s | u - z ∈ K} ≤ c * q * r * (i + 1) := by
      obtain ⟨J, W, _, hj, hu, hW, hd'⟩ := lift_coset_filter H D s K z
      exact hW ▸ ih i hi W (deg_subset hab hu) (deg_subset hba hu) (hu.trans hw) J hd'
        (Or.inl (hj.trans_lt hh))
    have := slice_card_le H A x
    have := slice_card_le H B (s - x)
    have hex : ∀ y : H, q • y = 0 := fun y => Subtype.ext (he y.val)
    rw [Nat.card_eq_fintype_card] at hk
    rw [← ht] at hbig
    rcases le_total #(slice H A x) #(slice H B (s - x)) with hl | hl
    · exact force_large _ _ _ q r k p c hq hex hxy hr hx hl h₁ hc (by omega) hbig hsparse
    · exact force_large _ _ _ q r k p c hq hex (by omega) hr hy hl h₂ hc (by omega) hbig hsparse

end Cslib.MissingSums

namespace Cslib

/-- The logarithmic estimate also holds at half the vertices, provided every
label occurs on at least one induced edge. This includes all sums lost after
a deletion of maximum degree at most `r` on both sides. The second bound
uses the ratio of the smaller side size to the degree cap inside the logarithm. -/
public theorem haar_represented_degree_bound {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A B D : Finset G) (q r : ℕ) (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (h : Fintype.card G ≤ #A + #B) (hw : D ⊆ A + B)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ min (16 * q * r * (Nat.log 2 (2 * min #A #B) + 2))
      (128 * q * r * (Nat.log 2 (2 * min #A #B / r) + 2)) := by
  have h₁ := MissingSums.log_bound (Nat.log 2 (2 * min #A #B) + 1) q r 1 16 hq A B D he h hab hba
      hw (Or.inl ⟨rfl, rfl⟩) ⊤ (by simp)
      (Or.inr (by simpa only [mul_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
  refine le_min h₁ ?_
  by_cases hr : 0 < r
  · exact MissingSums.log_bound (Nat.log 2 (2 * min #A #B / r) + 1) q r r 128 hq A B D he h hab
      hba hw (Or.inr ⟨rfl, rfl⟩) ⊤ (by simp)
      (Or.inr ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)))
  simpa only [show r = 0 by omega, mul_zero, zero_mul] using h₁

/-- In the bipartite graph on two copies of a finite abelian group with edges
`a + b ∈ D`, suppose more than half the vertices induce maximum degree at most `r`.
If `q > 0` annihilates the group, its original degree is at most logarithmic in
the smaller selected side for fixed `q` and `r`. Negating the first copy gives
the equivalent Haar graph convention `b - a ∈ D`. -/
public theorem haar_degree_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B D : Finset G) (q r : ℕ) (hq : 0 < q) (he : ∀ x : G, q • x = 0)
    (h : Fintype.card G < #A + #B)
    (hab : ∀ a ∈ A, #{b ∈ B | a + b ∈ D} ≤ r)
    (hba : ∀ b ∈ B, #{a ∈ A | b + a ∈ D} ≤ r) :
    #D ≤ 16 * q * r * (Nat.log 2 (2 * min #A #B) + 2) :=
  (haar_represented_degree_bound A B D q r hq he h.le (fun z _ => by
    obtain ⟨a, ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (MissingSums.holes_lt A B h z))
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_add.mpr ⟨a, ha, z - a, hb, add_sub_cancel _ _⟩) hab hba).trans (min_le_left _ _)

end Cslib
