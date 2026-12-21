/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Tactic.Abel

/-!
# Vosper's Complete Inverse Cauchy–Davenport Theorem in `ZMod p`

Defines arithmetic progressions `IsFinsetAP` in an additive commutative monoid and proves Vosper's
(1956) complete inverse Cauchy–Davenport characterizations in `ZMod p`:

* exact sumset cardinality `#(A + B) = min p (#A + #B - 1)` for common-step arithmetic progressions,
* translated-complement characterization at `#(A + B) = p - 1`,
* common-step arithmetic-progression characterization at `#(A + B) ≤ p - 2`, and
* the `p ≥ 7` `{0, 1, 3}` sharpness witness at `#(A + B) = p - 1`.

## Main definitions

* `Cslib.Combinatorics.Additive.IsFinsetAP`: predicate that `A : Finset G` is an arithmetic
  progression `{a₀ + i • d | i < #A}`.

## Main results

* `Cslib.Combinatorics.Additive.card_add_of_isFinsetAP_zmod`: sumset size of common-step APs.
* `Cslib.Combinatorics.Additive.vosper_card_add_eq_pred_iff`: Vosper's `#(A + B) = p - 1`
  complement characterization.
* `Cslib.Combinatorics.Additive.vosper_zmod_iff`: Vosper's `#(A + B) ≤ p - 2` AP characterization.
* `Cslib.Combinatorics.Additive.exists_vosper_pred_non_ap_zmod`: `p ≥ 7` sharpness at `p - 1`.

## References

* A. G. Vosper, *The critical pairs of subsets of a group of prime order*, J. London Math. Soc.
  31 (1956), 200–205 (addendum pp. 280–282).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped Pointwise

universe u

/-- `A` is an arithmetic progression in `G` with initial term `a₀` and common difference `d`. -/
@[expose] def IsFinsetAP {G : Type u} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (a₀ d : G) : Prop :=
  A = (Finset.range #A).image fun i => a₀ + i • d

private theorem card_eq_one_of_isFinsetAP_zero {G : Type u} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {a₀ : G} (hA : A.Nonempty) (hAp : IsFinsetAP A a₀ 0) : #A = 1 :=
  le_antisymm ((card_le_card fun _ hx => by
    obtain ⟨_, _, rfl⟩ := mem_image.mp (hAp ▸ hx)
    simp).trans_eq (card_singleton a₀)) hA.card_pos

private theorem isFinsetAP_pair_zero {G : Type u} [AddCommMonoid G] [DecidableEq G]
    {d : G} (hd : d ≠ 0) : IsFinsetAP ({0, d} : Finset G) 0 d := by
  rw [IsFinsetAP, card_pair hd.symm, show Finset.range 2 = {0, 1} by decide]
  simp

private theorem ap_injOn_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) (a₀ : ZMod p) :
    Set.InjOn (fun i : ℕ => a₀ + i • d) (Finset.range k) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro i₁ hi₁ i₂ hi₂ heq
  rw [mem_coe, mem_range] at hi₁ hi₂
  have hv := congrArg ZMod.val <| mul_right_cancel₀ hd <| by
    simpa only [nsmul_eq_mul] using add_left_cancel heq
  rwa [ZMod.val_natCast_of_lt (hi₁.trans_le hk), ZMod.val_natCast_of_lt (hi₂.trans_le hk)] at hv

private theorem card_ap_image_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) (a₀ : ZMod p) :
    #((Finset.range k).image fun i => a₀ + i • d) = k := by
  rw [card_image_of_injOn (ap_injOn_zmod hd hk a₀), card_range]

private theorem ap_image_add_ap_image {G : Type u} [AddCommGroup G] [DecidableEq G]
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (a₀ b₀ d : G) :
    ((Finset.range r).image fun i => a₀ + i • d) +
      ((Finset.range s).image fun j => b₀ + j • d) =
      (Finset.range (r + s - 1)).image fun k => (a₀ + b₀) + k • d := by
  ext z
  simp only [mem_add, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨i + j, by omega, by rw [add_nsmul, add_add_add_comm]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨a₀ + min k (r - 1) • d, ⟨min k (r - 1), by omega, rfl⟩,
      b₀ + (k - min k (r - 1)) • d, ⟨k - min k (r - 1), by omega, rfl⟩, by
        rw [add_add_add_comm, ← add_nsmul, Nat.add_sub_of_le (min_le_left _ _)]⟩

/-- Exact sumset cardinality `#(A + B) = min p (#A + #B - 1)` for nonempty arithmetic progressions
`A, B : Finset (ZMod p)` sharing a common difference `d`. -/
theorem card_add_of_isFinsetAP_zmod {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {a₀ b₀ d : ZMod p} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAp : IsFinsetAP A a₀ d) (hBp : IsFinsetAP B b₀ d) :
    #(A + B) = min p (#A + #B - 1) := by
  conv_lhs => rw [hAp, hBp, ap_image_add_ap_image hA.card_pos hB.card_pos a₀ b₀ d]
  by_cases hd : d = 0
  · have := card_eq_one_of_isFinsetAP_zero hA (hd ▸ hAp)
    have := card_eq_one_of_isFinsetAP_zero hB (hd ▸ hBp)
    have := (Fact.out : p.Prime).two_le
    rw [show #A + #B - 1 = 1 by omega, Finset.range_one, image_singleton, card_singleton]
    omega
  · by_cases hMp : #A + #B - 1 ≤ p
    · rw [card_ap_image_zmod hd hMp, Nat.min_eq_right hMp]
    · have := (card_ap_image_zmod hd le_rfl (a₀ + b₀)).symm.le.trans
        (card_le_card (image_subset_image (range_subset_range.mpr (by omega : p ≤ #A + #B - 1))))
      have := (card_le_univ ((range (#A + #B - 1)).image fun k => (a₀ + b₀) + k • d)).trans_eq
        (ZMod.card p)
      omega

private theorem card_sdiff_univ_zmod {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    #(univ \ S) = p - #S := by
  rw [card_sdiff_of_subset (subset_univ S), card_univ, ZMod.card p]

private theorem ap_step {G : Type u} [AddCommGroup G] (s₀ d : G) {j : ℕ} (hj : 1 ≤ j) :
    (s₀ + (j - 1) • d) + d = s₀ + j • d := by
  rw [add_assoc, ← succ_nsmul, Nat.sub_add_cancel hj]

private theorem ap_lt_of_mem_zmod {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {s₀ d : ZMod p}
    (hd : d ≠ 0) (hAp : IsFinsetAP S s₀ d) {t : ℕ} (ht : t < p) (hm : s₀ + t • d ∈ S) :
    t < #S := by
  have hSle : #S ≤ p := (card_le_univ S).trans_eq (ZMod.card p)
  obtain ⟨j, hj, heq⟩ := mem_image.mp (by rwa [← hAp] : s₀ + t • d ∈ _)
  exact ap_injOn_zmod hd le_rfl s₀ (mem_range.mpr ((mem_range.mp hj).trans_le hSle))
    (mem_range.mpr ht) heq ▸ mem_range.mp hj

/-- **Vosper's Theorem, Part 1 (`#(A + B) = p - 1` complement characterization):** for nonempty
`A, B : Finset (ZMod p)` with `#A + #B = p`, `#(A + B) = p - 1` iff `B = univ \ (z - A)` for some
`z : ZMod p`. -/
theorem vosper_card_add_eq_pred_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hsum : #A + #B = p) :
    #(A + B) = p - 1 ↔ ∃ z : ZMod p, B = univ \ A.image (fun a => z - a) := by
  have hmiss (z : ZMod p) : z ∉ A + B ↔ B = univ \ A.image (fun a => z - a) :=
    ⟨fun hnot => eq_of_subset_of_card_le (fun b hb => mem_sdiff.mpr ⟨mem_univ b, fun hm =>
        (mem_image.mp hm).elim fun a ⟨ha, hza⟩ =>
          hnot (mem_add.mpr ⟨a, ha, b, hb, by rw [← hza, add_sub_cancel]⟩)⟩)
      (by
        rw [card_sdiff_univ_zmod, card_image_of_injective A sub_right_injective]
        omega),
    fun hBeq hzAB => (mem_add.mp hzAB).elim fun a ⟨ha, b, hb, hab⟩ =>
      (mem_sdiff.mp (hBeq ▸ hb)).2 (mem_image.mpr ⟨a, ha, by rw [← hab, add_sub_cancel_left]⟩)⟩
  refine ⟨fun hcard => ?_, fun ⟨z, hBeq⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      rw [card_sdiff_univ_zmod, hcard]
      have := (Fact.out : p.Prime).pos
      omega : 0 < #(univ \ (A + B)))
    exact ⟨z, (hmiss z).mp (mem_sdiff.mp hz).2⟩
  · have hle : #(A + B) ≤ p - 1 := (card_le_card (t := univ.erase z) fun w hw =>
      mem_erase.mpr ⟨fun h => (hmiss z).mpr hBeq (h ▸ hw), mem_univ w⟩).trans_eq
      (by rw [card_erase_of_mem (mem_univ z), card_univ, ZMod.card p])
    have := ZMod.cauchy_davenport Fact.out hA hB
    omega

private theorem exists_add_notMem_of_lt_prime {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {c : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (hc : c ≠ 0) :
    ∃ s ∈ S, s + c ∉ S := by
  by_contra! hall
  have hsub : S + {0, c} ⊆ S := add_subset_iff.mpr fun s hs t ht => by
    rcases mem_insert.mp ht with rfl | htc
    · simpa only [add_zero] using hs
    · exact mem_singleton.mp htc ▸ hall s hs
  have hcd := ZMod.cauchy_davenport Fact.out hS ⟨0, mem_insert_self 0 {c}⟩
  rw [card_pair hc.symm] at hcd
  have := card_le_card hsub
  omega

private theorem isFinsetAP_of_card_add_pair {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {d : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (hd : d ≠ 0)
    (hadd : #(S + {0, d}) ≤ #S + 1) :
    ∃ s₀ : ZMod p, IsFinsetAP S s₀ d := by
  obtain ⟨s₀, hs₀, hs₀_prev⟩ := exists_add_notMem_of_lt_prime hS hSlt (neg_ne_zero.mpr hd)
  suffices hsub : ((Finset.range #S).image fun i => s₀ + i • d) ⊆ S from
    ⟨s₀, (eq_of_subset_of_card_le hsub (by rw [card_ap_image_zmod hd hSlt.le s₀])).symm⟩
  by_contra hnot
  have hex : ∃ i, i < #S ∧ s₀ + i • d ∉ S := by_contra fun hall =>
    hnot fun _ hx => (mem_image.mp hx).elim fun i ⟨hi, h⟩ =>
      h ▸ not_not.mp (not_and.mp (not_exists.mp hall i) (mem_range.mp hi))
  obtain ⟨k, hk_lt, hk_not, hlt⟩ : ∃ k < #S, s₀ + k • d ∉ S ∧ ∀ i < k, s₀ + i • d ∈ S :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun i hi => by_contra fun h => Nat.find_min hex hi ⟨hi.trans (Nat.find_spec hex).1, h⟩⟩
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => hk_not (by simpa [h] using hs₀)
  have hsd1 : #((S + {0, d}) \ S) ≤ 1 :=
    (card_sdiff_of_subset (subset_add_left S (mem_insert_self 0 {d}))).trans_le (by omega)
  have hsd_mem : s₀ + k • d ∈ (S + {0, d}) \ S := mem_sdiff.mpr ⟨ap_step s₀ d hk1 ▸
    mem_add.mpr ⟨_, hlt (k - 1) (by omega), d, by simp, rfl⟩, hk_not⟩
  set T := (Finset.range k).image fun i => s₀ + i • d
  have hUne : (S \ T).Nonempty := Finset.card_pos.mp (by
    rw [card_sdiff_of_subset fun _ hx => (mem_image.mp hx).elim fun i hi =>
        hi.2 ▸ hlt i (mem_range.mp hi.1), card_ap_image_zmod hd (by omega) s₀]
    omega)
  obtain ⟨x, hxU, hxdU⟩ := exists_add_notMem_of_lt_prime hUne
    ((card_le_card sdiff_subset).trans_lt hSlt) hd
  obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hxU
  have ⟨i, hi, heq⟩ : ∃ i < k + 1, s₀ + i • d = x + d := by
    by_cases hxdS : x + d ∈ S
    · obtain ⟨i, hi, h⟩ := mem_image.mp (by_contra fun h => hxdU (mem_sdiff.mpr ⟨hxdS, h⟩) : _ ∈ T)
      exact ⟨i, (mem_range.mp hi).trans (Nat.lt_succ_self k), h⟩
    · exact ⟨k, Nat.lt_succ_self k, card_le_one.mp hsd1 _ hsd_mem _
        (mem_sdiff.mpr ⟨mem_add.mpr ⟨x, hxS, d, by simp, rfl⟩, hxdS⟩)⟩
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact hs₀_prev (add_neg_eq_of_eq_add (by simpa only [zero_nsmul, add_zero] using heq) ▸ hxS)
  · exact hxT ((add_right_cancel ((ap_step s₀ d hipos).trans heq)).symm ▸
      mem_image.mpr ⟨i - 1, mem_range.mpr (by omega), rfl⟩)

private theorem isFinsetAP_sdiff_univ_zmod {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {s₀ d : ZMod p} (hd : d ≠ 0) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (univ \ S) (s₀ + #S • d) d := by
  have hcard := card_sdiff_univ_zmod S
  rw [IsFinsetAP, hcard]
  refine (eq_of_subset_of_card_le (fun _ hxT => mem_sdiff.mpr ⟨mem_univ _, fun hxS => ?_⟩)
    (by rw [hcard, card_ap_image_zmod hd (Nat.sub_le p #S)])).symm
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hxT
  have hSle : #S ≤ p := (card_le_univ S).trans_eq (ZMod.card p)
  have := ap_lt_of_mem_zmod hd hAp (Nat.add_lt_of_lt_sub' (mem_range.mp hj))
    (by rwa [add_nsmul, ← add_assoc] : s₀ + (#S + j) • d ∈ S)
  omega

private theorem isFinsetAP_neg {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (hS : S.Nonempty) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (-S) (-(s₀ + (#S - 1) • d)) d := by
  have hk := hS.card_pos
  have hrev {i : ℕ} (hi : i < #S) : -(s₀ + (#S - 1) • d) + i • d = -(s₀ + (#S - 1 - i) • d) := by
    rw [show (#S - 1) • d = (#S - 1 - i) • d + i • d by
      rw [← add_nsmul, Nat.sub_add_cancel (by omega)]]
    abel
  rw [IsFinsetAP, card_neg]
  ext x
  conv_lhs => rw [mem_neg', hAp]
  simp only [mem_image, mem_range]
  exact ⟨fun ⟨i, hi, heq⟩ => ⟨#S - 1 - i, by omega, by
      rw [hrev (by omega), Nat.sub_sub_self (by omega : i ≤ #S - 1), heq, neg_neg]⟩,
    fun ⟨j, hj, heq⟩ => ⟨#S - 1 - j, by omega, by rw [← heq, hrev hj, neg_neg]⟩⟩

private theorem isFinsetAP_vadd {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (x : G) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (x +ᵥ S) (x + s₀) d := by
  rw [IsFinsetAP, card_vadd_finset, vadd_finset_def]
  conv_lhs => rw [hAp, image_image]
  exact image_congr fun i _ => (add_assoc x s₀ (i • d)).symm

private theorem isFinsetAP_of_add_isFinsetAP_eq_zmod {p : ℕ} [Fact p.Prime]
    {A C : Finset (ZMod p)} {c₀ d : ZMod p} (hA : A.Nonempty) (hC : 2 ≤ #C) (hd : d ≠ 0)
    (hApC : IsFinsetAP C c₀ d) (hAC_lt : #(A + C) < p) (hAC_eq : #(A + C) = #A + #C - 1) :
    ∃ a₀ : ZMod p, IsFinsetAP A a₀ d := by
  set C' := (Finset.range (#C - 1)).image fun j => c₀ + j • d
  have hsumC : ({0, d} : Finset (ZMod p)) + C' = C := by
    conv_lhs => rw [isFinsetAP_pair_zero hd, card_pair hd.symm]
    rw [ap_image_add_ap_image (by omega) (by omega), zero_add, show 2 + (#C - 1) - 1 = #C by omega]
    exact hApC.symm
  have hC'_card : #C' = #C - 1 :=
    card_ap_image_zmod hd ((Nat.sub_le #C 1).trans ((card_le_univ C).trans_eq (ZMod.card p))) c₀
  have hcd := ZMod.cauchy_davenport Fact.out
    (hA.add ⟨0, mem_insert_self 0 {d}⟩) (Finset.card_pos.mp (by omega) : C'.Nonempty)
  rw [add_assoc, hsumC, hC'_card] at hcd
  exact isFinsetAP_of_card_add_pair hA (by omega) hd (by omega)

private theorem vosper_of_sumset_isFinsetAP {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {s₀ d : ZMod p} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2)
    (heq : #(A + B) = #A + #B - 1) (hd : d ≠ 0) (hApS : IsFinsetAP (A + B) s₀ d) :
    (∃ a₀ : ZMod p, IsFinsetAP A a₀ d) ∧ (∃ b₀ : ZMod p, IsFinsetAP B b₀ d) := by
  have hp2 := (Fact.out : p.Prime).two_le
  set U := univ \ (A + B)
  have hU_card : #U = p - #(A + B) := card_sdiff_univ_zmod (A + B)
  have hC_ap : IsFinsetAP (-U) (-(s₀ + #(A + B) • d + (#U - 1) • d)) d :=
    isFinsetAP_neg (Finset.card_pos.mp (by omega)) (isFinsetAP_sdiff_univ_zmod hd hApS)
  have hhalf {X Y : Finset (ZMod p)} (hXne : X.Nonempty) (hY2 : 2 ≤ #Y)
      (hXY : X + Y = A + B) (heqXY : #X + #Y - 1 = #(A + B)) : ∃ x₀, IsFinsetAP X x₀ d := by
    have hdisj : Disjoint (X + -U) (-Y) := disjoint_left.mpr fun _ hwXC hwY => by
      obtain ⟨x, hx, c, hc, rfl⟩ := mem_add.mp hwXC
      exact (mem_sdiff.mp (mem_neg'.mp hc)).2 <|
        hXY ▸ mem_add.mpr ⟨x, hx, _, mem_neg'.mp hwY, by abel⟩
    have hXC_ub : #(X + -U) + #Y ≤ p := card_neg Y ▸
      (card_union_of_disjoint hdisj).symm.trans_le ((card_le_univ _).trans_eq (ZMod.card p))
    have hC_card : #(-U) = #U := card_neg U
    have hXC_cd := ZMod.cauchy_davenport Fact.out hXne (card_pos.mp (by omega) : (-U).Nonempty)
    exact isFinsetAP_of_add_isFinsetAP_eq_zmod hXne (by omega) hd hC_ap (by omega) (by omega)
  exact ⟨hhalf (Finset.card_pos.mp (by omega)) hB rfl heq.symm,
    hhalf (Finset.card_pos.mp (by omega)) hA (add_comm B A) (by omega)⟩

private theorem not_erase_add_two_steps_zmod {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {e_star b₁ b₂ : ZMod p} (hA : 2 ≤ #A) (hAlt : #A < p)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hne : b₁ ≠ b₂)
    (hstep : ∀ a ∈ A.erase e_star, a + b₁ ∈ A ∧ a + b₂ ∈ A) : False := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsub : A + {0, b₁} ⊆ insert (e_star + b₁) A := add_subset_iff.mpr fun a ha c hc =>
    (mem_insert.mp hc).elim (fun h => by simpa only [h, add_zero] using mem_insert_of_mem ha)
      fun hcb => (mem_singleton.mp hcb).symm ▸ if hae : a = e_star then hae ▸ mem_insert_self _ _
        else mem_insert_of_mem (hstep a (mem_erase.mpr ⟨hae, ha⟩)).1
  obtain ⟨s₁, hAp⟩ := isFinsetAP_of_card_add_pair (Finset.card_pos.mp (by omega)) hAlt hb₁
    ((card_le_card hsub).trans (card_insert_le _ _))
  set k := #A
  have he_star_eq : e_star = s₁ + (k - 1) • b₁ := by_contra fun hne' =>
    lt_irrefl k <| ap_lt_of_mem_zmod hb₁ hAp hAlt <| ap_step s₁ b₁ (j := k) (by omega) ▸
      (hstep _ (mem_erase.mpr ⟨Ne.symm hne',
        hAp.symm ▸ mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩⟩)).1
  set r := (b₂ * b₁⁻¹).val
  have hr_lt : r < p := ZMod.val_lt _
  have hb₂r : b₂ = r • b₁ := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hb₁]
  have hr2 : 2 ≤ r := by_contra fun h => by
    rcases (by omega : r = 0 ∨ r = 1) with h0 | h1 <;> simp_all
  have := ap_lt_of_mem_zmod hb₁ hAp (t := k - r + r) (by omega) (by
    rw [add_nsmul, ← add_assoc, ← hb₂r]
    exact (hstep _ (mem_erase.mpr ⟨fun h => absurd (ap_injOn_zmod hb₁ le_rfl s₁
      (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (h.trans he_star_eq)) (by omega),
      hAp.symm ▸ mem_image.mpr ⟨k - r, mem_range.mpr (by omega), rfl⟩⟩)).2)
  omega

private theorem eq_of_vadd_eq_of_lt_prime {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {e₁ e₂ : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (heq : e₁ +ᵥ S = e₂ +ᵥ S) : e₁ = e₂ :=
  by_contra fun hne => by
    obtain ⟨b, hb, hnot⟩ := exists_add_notMem_of_lt_prime hS hSlt (sub_ne_zero.mpr hne)
    obtain ⟨b', hb', hb'_eq⟩ := mem_vadd_finset.mp (heq ▸ vadd_mem_vadd_finset (a := e₁) hb)
    exact hnot ((by grind [vadd_eq_add] : b + (e₁ - e₂) = b') ▸ hb')

private theorem vosper_sumset_ap_aux {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (h0B : 0 ∈ B) (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hAB : #(A + B) ≤ p - 2) (hcard_eq : #(A + B) = #A + #B - 1) :
    ∃ s₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP (A + B) s₀ d := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases eq_or_lt_of_le hB with hB2 | hB3
  · obtain ⟨d, hdB⟩ := card_eq_one.mp (by rw [card_erase_of_mem h0B, ← hB2] : #(B.erase 0) = 1)
    have hd0 : d ≠ 0 := (mem_erase.mp (hdB.symm ▸ mem_singleton_self d)).1
    have hB_eq : B = {0, d} := by rw [← insert_erase h0B, hdB]
    obtain ⟨a₀, hApA⟩ := isFinsetAP_of_card_add_pair hAne (by omega) hd0
      (hB_eq ▸ by omega : #(A + {0, d}) ≤ #A + 1)
    refine ⟨a₀ + 0, d, hd0, ?_⟩
    rw [IsFinsetAP, hcard_eq, hB_eq]
    conv_lhs => rw [hApA, isFinsetAP_pair_zero hd0]
    exact ap_image_add_ap_image hAne.card_pos (Finset.insert_nonempty 0 {d}).card_pos a₀ 0 d
  · let B' : ZMod p → Finset (ZMod p) := fun e => (Finset.addDysonETransform e (A, B)).2
    have h0Be {e : ZMod p} (heA : e ∈ A) : (0 : ZMod p) ∈ B' e :=
      mem_inter.mpr ⟨h0B, mem_vadd_finset.mpr ⟨e, heA, neg_add_cancel e⟩⟩
    by_cases hmid : ∃ e ∈ A, 2 ≤ #(B' e) ∧ #(B' e) < #B
    · obtain ⟨e, heA, he2, helt⟩ := hmid
      set A' := (Finset.addDysonETransform e (A, B)).1
      have hsum_e : #A' + #(B' e) = #A + #B := Finset.addDysonETransform.card e (A, B)
      have hAe2 : 2 ≤ #A' := hA.trans (card_le_card subset_union_left)
      have := ZMod.cauchy_davenport Fact.out (card_pos.mp (by omega) : A'.Nonempty) ⟨0, h0Be heA⟩
      have heq : A' + B' e = A + B :=
        eq_of_subset_of_card_le (Finset.addDysonETransform.subset e (A, B)) (by omega)
      exact heq ▸ vosper_sumset_ap_aux (h0Be heA) hAe2 he2 (heq.symm ▸ hAB) (heq.symm ▸ by omega)
    · have hBpos : #(B.erase 0) = #B - 1 := card_erase_of_mem h0B
      push Not at hmid
      obtain ⟨e_star, he_starA, he_star_not⟩ : ∃ e ∈ A, ¬ e +ᵥ B ⊆ A := by_contra fun hall =>
        absurd (card_le_card (add_subset_iff_left.mpr (by
          simpa only [not_exists, not_and, not_not] using hall))) (by omega)
      have hcoset {e} (heA : e ∈ A) (henot : ¬ e +ᵥ B ⊆ A) : e +ᵥ B.erase 0 = (A + B) \ A :=
        eq_of_subset_of_card_le (fun _ hx => by
          obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.mp hx
          exact mem_sdiff.mpr ⟨mem_add.mpr ⟨e, heA, b, (mem_erase.mp hb).2, rfl⟩, fun hA' =>
            henot <| vadd_finset_subset_iff.mpr <|
              (eq_of_subset_of_card_le inter_subset_left (hmid e heA <| one_lt_card.mpr
                ⟨0, h0Be heA, b, mem_inter.mpr ⟨(mem_erase.mp hb).2,
                  mem_vadd_finset.mpr ⟨e + b, hA', by simp [vadd_eq_add]⟩⟩,
                  (mem_erase.mp hb).1.symm⟩)) ▸
                inter_subset_right⟩)
          (by
            rw [card_vadd_finset, hBpos, card_sdiff_of_subset (subset_add_left A h0B)]
            omega)
      obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < #(B.erase 0))
      exact False.elim <| not_erase_add_two_steps_zmod (e_star := e_star) hA (by omega)
        (mem_erase.mp hb₁).1 (mem_erase.mp hb₂).1 hbne fun a ha =>
          have hsub : a +ᵥ B ⊆ A := by_contra fun hnot => (mem_erase.mp ha).1 <|
            eq_of_vadd_eq_of_lt_prime (Finset.card_pos.mp (by omega)) (by omega)
              ((hcoset (mem_erase.mp ha).2 hnot).trans (hcoset he_starA he_star_not).symm)
          ⟨hsub (vadd_mem_vadd_finset (mem_erase.mp hb₁).2),
            hsub (vadd_mem_vadd_finset (mem_erase.mp hb₂).2)⟩
termination_by #B

/-- **Vosper's Inverse Cauchy–Davenport Theorem (1956):** for `A, B : Finset (ZMod p)` with
`2 ≤ #A`, `2 ≤ #B`, and `#(A + B) ≤ p - 2`, equality `#(A + B) = #A + #B - 1` holds if and only if
`A` and `B` are arithmetic progressions with a common nonzero step `d : ZMod p`. -/
theorem vosper_zmod_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2) :
    #(A + B) = #A + #B - 1 ↔
      ∃ a₀ b₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP A a₀ d ∧ IsFinsetAP B b₀ d := by
  have hp2 := (Fact.out : p.Prime).two_le
  refine ⟨fun heq => ?_, fun ⟨_, _, _, _, hApA, hApB⟩ => by
    have := card_add_of_isFinsetAP_zmod (card_pos.mp (by omega)) (card_pos.mp (by omega)) hApA hApB
    omega⟩
  obtain ⟨b₀, hb₀⟩ := card_pos.mp (by omega : 0 < #B)
  set B₁ := (-b₀) +ᵥ B
  have hAB₁_eq : A + B₁ = (-b₀) +ᵥ (A + B) := by simp only [B₁, ← singleton_add, add_left_comm]
  have hB₁_card : #B₁ = #B := card_vadd_finset (-b₀) B
  have hAB₁_card : #(A + B₁) = #(A + B) := by rw [hAB₁_eq, card_vadd_finset]
  obtain ⟨_, d, hd, hAp₁⟩ := vosper_sumset_ap_aux (B := B₁)
    (mem_vadd_finset.mpr ⟨b₀, hb₀, neg_add_cancel b₀⟩) hA (by omega) (by omega) (by omega)
  obtain ⟨⟨a₀, hApA⟩, ⟨b₀', hApB⟩⟩ := vosper_of_sumset_isFinsetAP hA hB hAB heq hd <|
    (show A + B = b₀ +ᵥ (A + B₁) by rw [hAB₁_eq, vadd_vadd, add_neg_cancel, zero_vadd]) ▸
      isFinsetAP_vadd b₀ hAp₁
  exact ⟨a₀, b₀', d, hd, hApA, hApB⟩

/-- Unit-exact necessity of `#(A + B) ≤ p - 2` in Vosper's theorem: for every prime `p ≥ 7`,
`A = {0, 1, 3}` and `B = univ \ {0, -1, -3}` satisfy `2 ≤ #A`, `2 ≤ #B`, and
`#(A + B) = p - 1 = #A + #B - 1`, yet neither `A` nor `B` is an arithmetic progression. -/
theorem exists_vosper_pred_non_ap_zmod {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∃ A B : Finset (ZMod p),
      2 ≤ #A ∧ 2 ≤ #B ∧ #(A + B) = p - 1 ∧ #(A + B) = #A + #B - 1 ∧
      (∀ a₀ d : ZMod p, ¬ IsFinsetAP A a₀ d) ∧
      (∀ b₀ d : ZMod p, ¬ IsFinsetAP B b₀ d) := by
  have hne {m n : ℕ} (h : m < n) (hn : n < 7) : (m : ZMod p) ≠ n := fun heq => by
    have := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    omega
  have h03 : (0 : ZMod p) ≠ 3 := by simpa using hne (m := 0) (n := 3) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by simpa using hne (m := 1) (n := 3) (by omega) (by omega)
  set A : Finset (ZMod p) := {0, 1, 3}
  set B : Finset (ZMod p) := univ \ (-A)
  have hAcard : #A = 3 := by simp [A, h03, h13]
  have hBcard : #B = p - 3 := by rw [card_sdiff_univ_zmod, card_neg, hAcard]
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_ap_A : ∀ a₀ d : ZMod p, ¬ IsFinsetAP A a₀ d := fun a₀ d hAp => by
    by_cases hd : d = 0
    · exact absurd (card_eq_one_of_isFinsetAP_zero hAne (hd ▸ hAp)) (by omega)
    rw [IsFinsetAP, hAcard] at hAp
    have hmid : 3 * (a₀ + d) = 4 := by
      have h := congrArg (∑ x ∈ ·, x) hAp
      rw [sum_image (ap_injOn_zmod hd (by omega) a₀), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at h
      simp only [A, sum_insert (by simp [h03] : (0 : ZMod p) ∉ ({1, 3} : Finset (ZMod p))),
        sum_pair h13, zero_nsmul, one_nsmul, two_nsmul] at h
      grind
    rcases (by simpa only [A, mem_insert, mem_singleton] using (hAp.symm ▸
        mem_image.mpr ⟨1, mem_range.mpr (by decide), congrArg (a₀ + ·) (one_nsmul d)⟩ :
        a₀ + d ∈ A) : a₀ + d = 0 ∨ a₀ + d = 1 ∨ a₀ + d = 3) with h | h | h
    · exact hne (m := 0) (n := 4) (by omega) (by omega) (by simpa [h] using hmid)
    · exact hne (m := 3) (n := 4) (by omega) (by omega) (by simpa [h] using hmid)
    · exact (hne (m := 0) (n := 5) (by omega) (by omega)).symm (by grind)
  have hnot_ap_B : ∀ b₀ d : ZMod p, ¬ IsFinsetAP B b₀ d := fun b₀ d hBp =>
    if hd : d = 0 then absurd (card_eq_one_of_isFinsetAP_zero hBne (hd ▸ hBp)) (by omega)
    else hnot_ap_A _ d (neg_neg A ▸ isFinsetAP_neg hAne.neg
      (Finset.sdiff_sdiff_eq_self (subset_univ (-A)) ▸ isFinsetAP_sdiff_univ_zmod hd hBp))
  have hAB_pred : #(A + B) = p - 1 := (vosper_card_add_eq_pred_iff hAne hBne (by omega)).mpr
    ⟨0, by simp [B, ← Finset.image_neg_eq_neg]⟩
  exact ⟨A, B, by omega, by omega, hAB_pred, by omega, hnot_ap_A, hnot_ap_B⟩

end Cslib.Combinatorics.Additive
