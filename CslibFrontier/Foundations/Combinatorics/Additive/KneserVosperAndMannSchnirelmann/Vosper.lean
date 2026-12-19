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

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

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
    {A : Finset G} {a₀ : G} (hA : A.Nonempty) (hAp : IsFinsetAP A a₀ 0) : #A = 1 := by
  have hsub : A ⊆ {a₀} := fun x hx => by
    obtain ⟨_, _, rfl⟩ := mem_image.mp (hAp ▸ hx)
    simp
  exact le_antisymm ((card_le_card hsub).trans_eq (card_singleton a₀)) hA.card_pos

private theorem isFinsetAP_pair_zero {G : Type u} [AddCommMonoid G] [DecidableEq G]
    {d : G} (hd : d ≠ 0) : IsFinsetAP ({0, d} : Finset G) 0 d := by
  rw [IsFinsetAP, card_pair hd.symm, show Finset.range 2 = {0, 1} by decide,
    image_insert, image_singleton]
  simp

private theorem ap_injOn_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) (a₀ : ZMod p) :
    Set.InjOn (fun i : ℕ => a₀ + i • d) (Finset.range k) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro i₁ hi₁ i₂ hi₂ heq
  rw [mem_coe, mem_range] at hi₁ hi₂
  have hmul : (i₁ : ZMod p) * d = (i₂ : ZMod p) * d := by
    simpa only [nsmul_eq_mul] using add_left_cancel heq
  have hv := congrArg ZMod.val (mul_right_cancel₀ hd hmul)
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hi₁ hk),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hi₂ hk)] at hv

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
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    rw [mem_range] at hi hj
    refine mem_image.mpr ⟨i + j, mem_range.mpr (by omega), ?_⟩
    rw [add_nsmul]
    abel
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    rw [mem_range] at hk
    set i := min k (r - 1)
    set j := k - i
    refine mem_add.mpr ⟨a₀ + i • d, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
      b₀ + j • d, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [← show i + j = k by omega, add_nsmul]
    abel

private theorem isFinsetAP_add_of_card_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {a₀ b₀ d : G} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAp : IsFinsetAP A a₀ d) (hBp : IsFinsetAP B b₀ d) (hcard : #(A + B) = #A + #B - 1) :
    IsFinsetAP (A + B) (a₀ + b₀) d := by
  rw [IsFinsetAP, hcard]
  conv_lhs => rw [hAp, hBp]
  exact ap_image_add_ap_image hA.card_pos hB.card_pos a₀ b₀ d

/-- Exact sumset cardinality `#(A + B) = min p (#A + #B - 1)` for nonempty arithmetic progressions
`A, B : Finset (ZMod p)` sharing a common difference `d`. -/
theorem card_add_of_isFinsetAP_zmod {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {a₀ b₀ d : ZMod p} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAp : IsFinsetAP A a₀ d) (hBp : IsFinsetAP B b₀ d) :
    #(A + B) = min p (#A + #B - 1) := by
  set M := #A + #B - 1
  have hAB_eq : A + B = (Finset.range M).image fun k => (a₀ + b₀) + k • d := by
    conv_lhs => rw [hAp, hBp]
    exact ap_image_add_ap_image hA.card_pos hB.card_pos a₀ b₀ d
  rw [hAB_eq]
  by_cases hd : d = 0
  · subst hd
    have hA1 := card_eq_one_of_isFinsetAP_zero hA hAp
    have hB1 := card_eq_one_of_isFinsetAP_zero hB hBp
    have hp2 := (Fact.out : p.Prime).two_le
    rw [show M = 1 by omega, Finset.range_one, image_singleton, zero_nsmul, add_zero,
      card_singleton]
    omega
  · by_cases hMp : M ≤ p
    · rw [card_ap_image_zmod hd hMp, Nat.min_eq_right hMp]
    · have hpM : p ≤ M := by omega
      have hge : p ≤ #((Finset.range M).image fun k => (a₀ + b₀) + k • d) :=
        (card_ap_image_zmod hd le_rfl (a₀ + b₀)).symm.le.trans
          (card_le_card (image_subset_image (Finset.range_subset_range.mpr hpM)))
      have hle : #((Finset.range M).image fun k => (a₀ + b₀) + k • d) ≤ p :=
        (card_le_univ _).trans_eq (ZMod.card p)
      rw [Nat.min_eq_left hpM]
      omega

/-- **Vosper's Theorem, Part 1 (`#(A + B) = p - 1` complement characterization):** for nonempty
`A, B : Finset (ZMod p)` with `#A + #B = p`, `#(A + B) = p - 1` iff `B = univ \ (z - A)` for some
`z : ZMod p`. -/
theorem vosper_card_add_eq_pred_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hsum : #A + #B = p) :
    #(A + B) = p - 1 ↔ ∃ z : ZMod p, B = univ \ A.image (fun a => z - a) := by
  have hp_prime : p.Prime := Fact.out
  have hmiss (z : ZMod p) : z ∉ A + B ↔ B = univ \ A.image (fun a => z - a) := by
    have hcomp : #(univ \ A.image fun a => z - a) = #B := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p,
        card_image_of_injective A sub_right_injective]
      omega
    refine ⟨fun hnot => eq_of_subset_of_card_le
        (fun b hb => mem_sdiff.mpr ⟨mem_univ b, fun hm => ?_⟩) hcomp.le,
      fun hBeq hzAB => ?_⟩
    · obtain ⟨a, ha, hza⟩ := mem_image.mp hm
      exact hnot (mem_add.mpr ⟨a, ha, b, hb, by rw [← hza, add_sub_cancel]⟩)
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp hzAB
      exact (mem_sdiff.mp (hBeq ▸ hb)).2 (mem_image.mpr ⟨a, ha, by rw [← hab, add_sub_cancel_left]⟩)
  refine ⟨fun hcard => ?_, fun ⟨z, hBeq⟩ => ?_⟩
  · have hne : (univ \ (A + B)).Nonempty := Finset.card_pos.mp (by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p, hcard]
      have := hp_prime.pos
      omega)
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, (hmiss z).mp (mem_sdiff.mp hz).2⟩
  · have hsub : A + B ⊆ univ.erase z := fun w hw =>
      mem_erase.mpr ⟨fun h => (hmiss z).mpr hBeq (h ▸ hw), mem_univ w⟩
    have hle : #(A + B) ≤ p - 1 := by
      have := ZMod.card p
      finset_card [A + B, univ, {z}]
    have hge := ZMod.cauchy_davenport hp_prime hA hB
    rw [hsum, Nat.min_eq_right (by omega)] at hge
    omega

private theorem exists_add_notMem_of_lt_prime {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {c : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (hc : c ≠ 0) :
    ∃ s ∈ S, s + c ∉ S := by
  by_contra! hall
  have hsub : S + {0, c} ⊆ S := fun x hx => by
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_add.mp hx
    rcases mem_insert.mp ht with rfl | htc
    · simpa only [add_zero] using hs
    · exact mem_singleton.mp htc ▸ hall s hs
  have hcd := ZMod.cauchy_davenport Fact.out hS ⟨0, mem_insert_self 0 {c}⟩
  rw [card_pair hc.symm] at hcd
  have hle := card_le_card hsub
  omega

private theorem isFinsetAP_of_card_add_pair {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {d : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (hd : d ≠ 0)
    (hadd : #(S + {0, d}) ≤ #S + 1) :
    ∃ s₀ : ZMod p, IsFinsetAP S s₀ d := by
  obtain ⟨s₀, hs₀, hs₀_prev⟩ := exists_add_notMem_of_lt_prime hS hSlt (neg_ne_zero.mpr hd)
  suffices hsub : ((Finset.range #S).image fun i => s₀ + i • d) ⊆ S by
    exact ⟨s₀, (eq_of_subset_of_card_le hsub (by rw [card_ap_image_zmod hd hSlt.le s₀])).symm⟩
  by_contra hnot
  set Bad := (Finset.range #S).filter fun i => s₀ + i • d ∉ S
  have hBad_ne : Bad.Nonempty := by_contra fun hemp => hnot fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact by_contra fun hni => notMem_empty i
      (not_nonempty_iff_eq_empty.mp hemp ▸ mem_filter.mpr ⟨hi, hni⟩)
  set k := Bad.min' hBad_ne
  have ⟨hk_lt, hk_not⟩ : k < #S ∧ s₀ + k • d ∉ S := by
    simpa only [Bad, mem_filter, mem_range] using min'_mem Bad hBad_ne
  have hlt_mem {i : ℕ} (hi : i < k) : s₀ + i • d ∈ S := by_contra fun hni => by
    have := min'_le Bad i (mem_filter.mpr ⟨mem_range.mpr (by omega), hni⟩)
    omega
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h =>
    hk_not (by simpa only [h, zero_nsmul, add_zero] using hs₀)
  have hstep : s₀ + k • d = (s₀ + (k - 1) • d) + d := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos]
    rw [succ_nsmul]
    abel
  have hsd_mem : s₀ + k • d ∈ (S + {0, d}) \ S := mem_sdiff.mpr ⟨hstep ▸
    mem_add.mpr ⟨_, hlt_mem (by omega), d, mem_insert_of_mem (mem_singleton_self d), rfl⟩, hk_not⟩
  have hsd_eq : (S + {0, d}) \ S = {s₀ + k • d} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsd_mem) (by
      rw [card_singleton, card_sdiff_of_subset (subset_add_left S (mem_insert_self 0 {d}))]
      omega)).symm
  set T := (Finset.range k).image fun i => s₀ + i • d
  have hTsub : T ⊆ S := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hlt_mem (mem_range.mp hi)
  have hUne : (S \ T).Nonempty := Finset.card_pos.mp (by
    rw [card_sdiff_of_subset hTsub, card_ap_image_zmod hd (by omega) s₀]
    omega)
  obtain ⟨x, hxU, hxdU⟩ :=
    exists_add_notMem_of_lt_prime hUne ((card_le_card sdiff_subset).trans_lt hSlt) hd
  obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hxU
  by_cases hxdS : x + d ∈ S
  · obtain ⟨i, hi, heq⟩ := mem_image.mp (by_contra fun h => hxdU (mem_sdiff.mpr ⟨hxdS, h⟩) :
      x + d ∈ T)
    rw [mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [zero_nsmul, add_zero] at heq
      exact hs₀_prev (by rwa [heq, add_neg_cancel_right])
    · have hxeq : x = s₀ + (i - 1) • d := add_right_cancel (b := d) (by
        rw [← heq]
        conv_lhs => rw [← Nat.sub_add_cancel hipos]
        rw [succ_nsmul]
        abel)
      exact hxT (hxeq ▸ mem_image.mpr ⟨i - 1, mem_range.mpr (by omega), rfl⟩)
  · have hxd_eq : x + d = s₀ + k • d := mem_singleton.mp (hsd_eq ▸ mem_sdiff.mpr
      ⟨mem_add.mpr ⟨x, hxS, d, mem_insert_of_mem (mem_singleton_self d), rfl⟩, hxdS⟩)
    exact hxT ((add_right_cancel (b := d) (hxd_eq.trans hstep) : x = s₀ + (k - 1) • d) ▸
      mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩)

private theorem isFinsetAP_sdiff_univ_zmod {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {s₀ d : ZMod p} (hd : d ≠ 0) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (univ \ S) (s₀ + #S • d) d := by
  have hSle : #S ≤ p := by simpa only [ZMod.card p] using card_le_univ S
  have hsdiff_card : #(univ \ S) = p - #S := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, ZMod.card p]
  set T := (Finset.range (p - #S)).image fun j => (s₀ + #S • d) + j • d
  have hdisj : Disjoint S T := disjoint_left.mpr fun x hxS hxT => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hAp ▸ hxS)
    obtain ⟨j, hj, heq⟩ := mem_image.mp hxT
    rw [mem_range] at hi hj
    have heq' : s₀ + (#S + j) • d = s₀ + i • d := by
      rw [add_nsmul, ← add_assoc]
      exact heq
    have := ap_injOn_zmod hd le_rfl s₀ (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq'
    omega
  have hunion : S ∪ T = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ, ZMod.card p, card_union_of_disjoint hdisj, card_ap_image_zmod hd (by omega)]
    omega)
  have hsdiff_eq : univ \ S = T := by
    ext x
    rw [← hunion, mem_sdiff, mem_union]
    exact ⟨fun ⟨hu, hnotS⟩ => hu.resolve_left hnotS,
      fun hxT => ⟨Or.inr hxT, disjoint_right.mp hdisj hxT⟩⟩
  rw [IsFinsetAP, hsdiff_card, hsdiff_eq]

private theorem isFinsetAP_neg {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (hS : S.Nonempty) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (-S) (-(s₀ + (#S - 1) • d)) d := by
  have hkpos := hS.card_pos
  rw [IsFinsetAP, card_neg]
  ext x
  rw [mem_neg']
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨i, hi, heq⟩ := mem_image.mp (hAp ▸ hx)
    rw [mem_range] at hi
    refine mem_image.mpr ⟨#S - 1 - i, mem_range.mpr (by omega), ?_⟩
    have hsplit : (#S - 1) • d = (#S - 1 - i) • d + i • d := by
      rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
    rw [hsplit, show x = -(s₀ + i • d) by rw [heq, neg_neg]]
    abel
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hj
    have hsplit : (#S - 1) • d = (#S - 1 - j) • d + j • d := by
      rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
    have hmem : s₀ + (#S - 1 - j) • d ∈ S := by
      set m := #S with hm
      rw [hAp, ← hm]
      exact mem_image.mpr ⟨m - 1 - j, mem_range.mpr (by omega), rfl⟩
    have heq : -(-(s₀ + (#S - 1) • d) + j • d) = s₀ + (#S - 1 - j) • d := by
      rw [hsplit]
      abel
    exact heq ▸ hmem

private theorem isFinsetAP_vadd {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (x : G) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (x +ᵥ S) (x + s₀) d := by
  rw [IsFinsetAP, card_vadd_finset]
  ext y
  rw [mem_vadd_finset]
  refine ⟨fun ⟨s, hs, hxs⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp (hAp ▸ hs)
    refine mem_image.mpr ⟨i, hi, ?_⟩
    rw [← hxs, vadd_eq_add]
    abel
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    refine ⟨s₀ + i • d, hAp.symm ▸ mem_image.mpr ⟨i, hi, rfl⟩, ?_⟩
    rw [vadd_eq_add]
    abel

private theorem isFinsetAP_of_add_isFinsetAP_eq_zmod {p : ℕ} [Fact p.Prime]
    {A C : Finset (ZMod p)} {c₀ d : ZMod p} (hA : A.Nonempty) (hC : 2 ≤ #C) (hd : d ≠ 0)
    (hApC : IsFinsetAP C c₀ d) (hAC_lt : #(A + C) < p) (hAC_eq : #(A + C) = #A + #C - 1) :
    ∃ a₀ : ZMod p, IsFinsetAP A a₀ d := by
  set C' := (Finset.range (#C - 1)).image fun j => c₀ + j • d
  have hsumC : ({0, d} : Finset (ZMod p)) + C' = C := by
    have hp := isFinsetAP_pair_zero hd
    rw [IsFinsetAP, card_pair hd.symm] at hp
    rw [hp]
    have heq := ap_image_add_ap_image (r := 2) (s := #C - 1) (by omega) (by omega) (0 : ZMod p) c₀ d
    rw [zero_add, show 2 + (#C - 1) - 1 = #C by omega] at heq
    exact heq.trans hApC.symm
  have hCle : #C ≤ p := by simpa only [ZMod.card p] using card_le_univ C
  have hC'_card : #C' = #C - 1 := card_ap_image_zmod hd (by omega) c₀
  have hcd := ZMod.cauchy_davenport Fact.out
    (hA.add ⟨0, mem_insert_self 0 {d}⟩) (Finset.card_pos.mp (by omega) : C'.Nonempty)
  rw [add_assoc, hsumC, hC'_card] at hcd
  exact isFinsetAP_of_card_add_pair hA (by omega) hd (by omega)

private theorem vosper_of_sumset_isFinsetAP {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {s₀ d : ZMod p} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2)
    (heq : #(A + B) = #A + #B - 1) (hd : d ≠ 0) (hApS : IsFinsetAP (A + B) s₀ d) :
    (∃ a₀ : ZMod p, IsFinsetAP A a₀ d) ∧ (∃ b₀ : ZMod p, IsFinsetAP B b₀ d) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 := hp_prime.two_le
  set U := univ \ (A + B)
  have hU_card : #U = p - #(A + B) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p]
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  set C := -U
  have hC_card : #C = #U := card_neg U
  have hC_ap : IsFinsetAP C (-(s₀ + #(A + B) • d + (#U - 1) • d)) d :=
    isFinsetAP_neg hU_ne (isFinsetAP_sdiff_univ_zmod hd hApS)
  have hhalf {X Y : Finset (ZMod p)} (hXne : X.Nonempty) (hY2 : 2 ≤ #Y)
      (hXY : X + Y = A + B) (heqXY : #X + #Y - 1 = #(A + B)) :
      ∃ x₀ : ZMod p, IsFinsetAP X x₀ d := by
    have hdisj : Disjoint (X + C) (-Y) := disjoint_left.mpr fun w hwXC hwY => by
      obtain ⟨x, hx, c, hc, rfl⟩ := mem_add.mp hwXC
      have huU : -c ∈ U := mem_neg'.mp hc
      have huAB : -c ∈ A + B := hXY ▸ (show -c = x + -(x + c) by abel) ▸
        mem_add.mpr ⟨x, hx, -(x + c), mem_neg'.mp hwY, rfl⟩
      exact (mem_sdiff.mp huU).2 huAB
    have hXC_ub : #(X + C) + #Y ≤ p := by
      rw [← card_neg Y, ← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (ZMod.card p)
    have hXC_cd := ZMod.cauchy_davenport hp_prime hXne (Finset.card_pos.mp (by omega) : C.Nonempty)
    exact isFinsetAP_of_add_isFinsetAP_eq_zmod hXne (by omega) hd hC_ap (by omega) (by omega)
  exact ⟨hhalf (Finset.card_pos.mp (by omega)) hB rfl heq.symm,
    hhalf (Finset.card_pos.mp (by omega)) hA (add_comm B A) (by omega)⟩

private theorem not_erase_add_two_steps_zmod {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {e_star b₁ b₂ : ZMod p} (hA : 2 ≤ #A) (hAlt : #A < p)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hne : b₁ ≠ b₂)
    (hstep : ∀ a ∈ A.erase e_star, a + b₁ ∈ A ∧ a + b₂ ∈ A) : False := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hsub : A + {0, b₁} ⊆ insert (e_star + b₁) A := fun x hx => by
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp hx
    rcases mem_insert.mp hc with rfl | hcb
    · simpa only [add_zero] using mem_insert_of_mem ha
    · rw [mem_singleton.mp hcb]
      exact if hae : a = e_star then hae ▸ mem_insert_self _ _
        else mem_insert_of_mem (hstep a (mem_erase.mpr ⟨hae, ha⟩)).1
  obtain ⟨s₁, hAp⟩ := isFinsetAP_of_card_add_pair (Finset.card_pos.mp (by omega)) hAlt hb₁
    ((card_le_card hsub).trans (card_insert_le _ _))
  set k := #A
  have hmem_lt {t : ℕ} (ht : t < p) (hm : s₁ + t • b₁ ∈ A) : t < k := by
    obtain ⟨j, hj, heq⟩ := mem_image.mp (hAp ▸ hm)
    have hjk := mem_range.mp hj
    have := ap_injOn_zmod hb₁ le_rfl s₁ (mem_range.mpr (hjk.trans hAlt)) (mem_range.mpr ht) heq
    omega
  have he_star_eq : e_star = s₁ + (k - 1) • b₁ := by_contra fun hne' => by
    have hlast : s₁ + (k - 1) • b₁ ∈ A :=
      hAp.symm ▸ mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
    have hrew : (s₁ + (k - 1) • b₁) + b₁ = s₁ + k • b₁ := by
      rw [add_assoc, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
    exact absurd (hmem_lt hAlt (hrew ▸ (hstep _ (mem_erase.mpr ⟨Ne.symm hne', hlast⟩)).1))
      (lt_irrefl k)
  set r := (b₂ * b₁⁻¹).val
  have hr_lt : r < p := ZMod.val_lt _
  have hb₂_eq : b₂ = r • b₁ := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hb₁]
  have hr2 : 2 ≤ r := by
    have : r ≠ 0 := fun h => hb₂ (by rw [hb₂_eq, h, zero_nsmul])
    have : r ≠ 1 := fun h => hne (by rw [hb₂_eq, h, one_nsmul])
    omega
  have hshift {i : ℕ} (hi : i < k - 1) : s₁ + (i + r) • b₁ ∈ A := by
    have hine : s₁ + i • b₁ ≠ e_star := fun h => by
      have := ap_injOn_zmod hb₁ le_rfl s₁ (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (h.trans he_star_eq)
      omega
    rw [add_nsmul, ← add_assoc, ← hb₂_eq]
    exact (hstep _ (mem_erase.mpr
      ⟨hine, hAp.symm ▸ mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩⟩)).2
  by_cases hkr : k ≤ r
  · exact absurd (hmem_lt hr_lt (by simpa only [zero_add] using hshift (by omega : 0 < k - 1)))
      (by omega)
  · have hkr' := hshift (i := k - r) (by omega)
    rw [Nat.sub_add_cancel (by omega : r ≤ k)] at hkr'
    exact absurd (hmem_lt hAlt hkr') (lt_irrefl k)

private theorem eq_of_vadd_eq_of_lt_prime {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {e₁ e₂ : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (heq : e₁ +ᵥ S = e₂ +ᵥ S) : e₁ = e₂ :=
  by_contra fun hne => by
    obtain ⟨b, hb, hnot⟩ := exists_add_notMem_of_lt_prime hS hSlt (sub_ne_zero.mpr hne)
    obtain ⟨b', hb', hb'_eq⟩ := mem_vadd_finset.mp (heq ▸ vadd_mem_vadd_finset (a := e₁) hb)
    rw [vadd_eq_add, vadd_eq_add] at hb'_eq
    have hdiff : b + (e₁ - e₂) = b' := add_left_cancel (a := e₂) (by
      rw [hb'_eq]
      abel)
    exact hnot (hdiff ▸ hb')

private theorem vosper_sumset_ap_aux {p : ℕ} [Fact p.Prime] :
    ∀ m : ℕ, ∀ {A B : Finset (ZMod p)}, 0 ∈ B → 2 ≤ #A → #B = m → 2 ≤ m →
      #(A + B) ≤ p - 2 → #(A + B) = #A + #B - 1 →
      ∃ s₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP (A + B) s₀ d := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B h0B hA hm hm2 hAB hcard_eq
    have hp_prime : p.Prime := Fact.out
    have hp2 := hp_prime.two_le
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    rcases eq_or_lt_of_le hm2 with hm_eq2 | hm_gt2
    · obtain ⟨d, hdB⟩ := card_eq_one.mp (by rw [card_erase_of_mem h0B, hm, ← hm_eq2] :
        #(B.erase 0) = 1)
      have hd0 : d ≠ 0 := (mem_erase.mp (hdB.symm ▸ mem_singleton_self d)).1
      have hB_eq : B = {0, d} := by rw [← insert_erase h0B, hdB]
      obtain ⟨a₀, hApA⟩ := isFinsetAP_of_card_add_pair hAne (by omega) hd0
        (hB_eq ▸ by omega : #(A + {0, d}) ≤ #A + 1)
      exact ⟨a₀ + 0, d, hd0, isFinsetAP_add_of_card_eq hAne ⟨0, h0B⟩ hApA
        (hB_eq ▸ isFinsetAP_pair_zero hd0) hcard_eq⟩
    · let B' : ZMod p → Finset (ZMod p) := fun e => (Finset.addDysonETransform e (A, B)).2
      have h0Be {e : ZMod p} (heA : e ∈ A) : (0 : ZMod p) ∈ B' e :=
        mem_inter.mpr ⟨h0B, mem_vadd_finset.mpr ⟨e, heA, neg_add_cancel e⟩⟩
      by_cases hmid : ∃ e ∈ A, 2 ≤ #(B' e) ∧ #(B' e) < m
      · obtain ⟨e, heA, he2, helt⟩ := hmid
        set A_e := (Finset.addDysonETransform e (A, B)).1
        have hsum_e : #A_e + #(B' e) = #A + #B := Finset.addDysonETransform.card e (A, B)
        have hsub_e : A_e + B' e ⊆ A + B := Finset.addDysonETransform.subset e (A, B)
        have hAe2 : 2 ≤ #A_e := hA.trans (card_le_card subset_union_left)
        have hcd_e := ZMod.cauchy_davenport hp_prime
          (Finset.card_pos.mp (by omega) : A_e.Nonempty) ⟨0, h0Be heA⟩
        have heq_e : A_e + B' e = A + B :=
          eq_of_subset_of_card_le hsub_e (by finset_card [A_e + B' e, A + B])
        obtain ⟨s₁, d, hd, hAp_e⟩ := ih #(B' e) helt (h0Be heA) hAe2 rfl he2
          (heq_e.symm ▸ hAB) (heq_e.symm ▸ (by omega : #(A + B) = #A_e + #(B' e) - 1))
        exact ⟨s₁, d, hd, heq_e ▸ hAp_e⟩
      · exfalso
        push Not at hmid
        set A₀ := A.filter fun e => e +ᵥ B ⊆ A
        have hBe_dichot {e : ZMod p} (he : e ∈ A \ A₀) : B' e = {0} := by
          obtain ⟨heA, henotA₀⟩ := mem_sdiff.mp he
          have hlt : #(B' e) < m := hm ▸ card_lt_card ⟨inter_subset_left, fun hsub =>
            henotA₀ <| mem_filter.mpr
              ⟨heA, vadd_finset_subset_iff.mpr (hsub.trans inter_subset_right)⟩⟩
          have hle1 : #(B' e) ≤ 1 := by_contra fun h => not_lt.mpr (hmid e heA (by omega)) hlt
          exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (h0Be heA))
            (card_singleton 0 ▸ hle1)).symm
        have hAsdiff_ne : (A \ A₀).Nonempty := by_contra fun hemp => by
          have hsub : A + B ⊆ A := add_subset_iff_left.mpr fun a ha =>
            (mem_filter.mp
              (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hemp) ha)).2
          exact absurd (card_le_card hsub) (by omega)
        set Bpos := B.erase 0
        have hBpos_card : #Bpos = m - 1 := by rw [card_erase_of_mem h0B, hm]
        have hcoset {e : ZMod p} (he : e ∈ A \ A₀) : e +ᵥ Bpos = (A + B) \ A := by
          refine eq_of_subset_of_card_le (fun x hx => ?_) (by
            rw [card_vadd_finset, hBpos_card, card_sdiff_of_subset (subset_add_left A h0B),
              hcard_eq, hm]
            omega)
          obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.mp hx
          obtain ⟨hb0, hbB⟩ := mem_erase.mp hb
          refine mem_sdiff.mpr
            ⟨mem_add.mpr ⟨e, (mem_sdiff.mp he).1, b, hbB, rfl⟩, fun hA' => hb0 ?_⟩
          exact mem_singleton.mp (hBe_dichot he ▸ mem_inter.mpr ⟨hbB,
            mem_vadd_finset.mpr ⟨e + b, hA', by simp [vadd_eq_add]⟩⟩)
        obtain ⟨e_star, he_star⟩ := hAsdiff_ne
        obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < #Bpos)
        refine not_erase_add_two_steps_zmod (e_star := e_star) hA (by omega)
          (mem_erase.mp hb₁).1 (mem_erase.mp hb₂).1 hbne fun a ha => ?_
        obtain ⟨hane, haA⟩ := mem_erase.mp ha
        have hsub := (mem_filter.mp (by_contra fun hnot => hane (eq_of_vadd_eq_of_lt_prime
          (Finset.card_pos.mp (by omega)) (by omega)
          ((hcoset (mem_sdiff.mpr ⟨haA, hnot⟩)).trans (hcoset he_star).symm)) : a ∈ A₀)).2
        exact ⟨hsub (vadd_mem_vadd_finset (mem_erase.mp hb₁).2),
          hsub (vadd_mem_vadd_finset (mem_erase.mp hb₂).2)⟩

/-- **Vosper's Inverse Cauchy–Davenport Theorem (1956):** for `A, B : Finset (ZMod p)` with
`2 ≤ #A`, `2 ≤ #B`, and `#(A + B) ≤ p - 2`, equality `#(A + B) = #A + #B - 1` holds if and only if
`A` and `B` are arithmetic progressions with a common nonzero step `d : ZMod p`. -/
theorem vosper_zmod_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2) :
    #(A + B) = #A + #B - 1 ↔
      ∃ a₀ b₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP A a₀ d ∧ IsFinsetAP B b₀ d := by
  have hp2 := (Fact.out : p.Prime).two_le
  refine ⟨fun heq => ?_, fun ⟨a₀, b₀, d, _, hApA, hApB⟩ => ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < #B)
    set B₁ := (-b₀) +ᵥ B
    have h0B₁ : (0 : ZMod p) ∈ B₁ := mem_vadd_finset.mpr ⟨b₀, hb₀, neg_add_cancel b₀⟩
    have hAB₁_eq : A + B₁ = (-b₀) +ᵥ (A + B) := by
      simp only [B₁, ← singleton_add]
      abel
    have hB₁_card : #B₁ = #B := card_vadd_finset (-b₀) B
    have hAB₁_card : #(A + B₁) = #(A + B) := by rw [hAB₁_eq, card_vadd_finset]
    obtain ⟨s₁, d, hd, hAp₁⟩ :=
      vosper_sumset_ap_aux #B h0B₁ hA hB₁_card hB (by omega) (by omega)
    have hback : A + B = b₀ +ᵥ (A + B₁) := by rw [hAB₁_eq, vadd_vadd, add_neg_cancel, zero_vadd]
    obtain ⟨⟨a₀, hApA⟩, ⟨b₀', hApB⟩⟩ :=
      vosper_of_sumset_isFinsetAP hA hB hAB heq hd (hback ▸ isFinsetAP_vadd b₀ hAp₁)
    exact ⟨a₀, b₀', d, hd, hApA, hApB⟩
  · have hc := card_add_of_isFinsetAP_zmod (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega)) hApA hApB
    omega

/-- Unit-exact necessity of `#(A + B) ≤ p - 2` in Vosper's theorem: for every prime `p ≥ 7`,
`A = {0, 1, 3}` and `B = univ \ {0, -1, -3}` satisfy `2 ≤ #A`, `2 ≤ #B`, and
`#(A + B) = p - 1 = #A + #B - 1`, yet neither `A` nor `B` is an arithmetic progression. -/
theorem exists_vosper_pred_non_ap_zmod {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∃ A B : Finset (ZMod p),
      2 ≤ #A ∧ 2 ≤ #B ∧ #(A + B) = p - 1 ∧ #(A + B) = #A + #B - 1 ∧
      (∀ a₀ d : ZMod p, ¬ IsFinsetAP A a₀ d) ∧
      (∀ b₀ d : ZMod p, ¬ IsFinsetAP B b₀ d) := by
  have hnz {n : ℕ} (h0 : 0 < n) (h7 : n < 7) : (n : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).mp h)
    omega
  set A : Finset (ZMod p) := {0, 1, 3}
  set B : Finset (ZMod p) := univ \ A.image (fun a => 0 - a)
  have h13 : (1 : ZMod p) ≠ 3 := fun h => hnz (by decide : 0 < 2) (by decide) (by
    rw [Nat.cast_ofNat, show (2 : ZMod p) = 3 - 1 by ring, ← h, sub_self])
  have h0not : (0 : ZMod p) ∉ ({1, 3} : Finset (ZMod p)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨Ne.symm (by simpa only [Nat.cast_one] using hnz (by decide : 0 < 1) (by decide)),
      Ne.symm (by simpa only [Nat.cast_ofNat] using hnz (by decide : 0 < 3) (by decide))⟩
  have hAcard : #A = 3 := by rw [card_insert_of_notMem h0not, card_pair h13]
  have hBcard : #B = p - 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p,
      card_image_of_injective A sub_right_injective, hAcard]
  have hAne : A.Nonempty := ⟨0, mem_insert_self 0 _⟩
  have hBne : B.Nonempty := by finset_card [B]
  have hAB_pred : #(A + B) = p - 1 :=
    (vosper_card_add_eq_pred_iff hAne hBne (by omega)).mpr ⟨0, rfl⟩
  have hnot_ap_A : ∀ a₀ d : ZMod p, ¬ IsFinsetAP A a₀ d := fun a₀ d hAp => by
    by_cases hd : d = 0
    · have := card_eq_one_of_isFinsetAP_zero hAne (hd ▸ hAp)
      omega
    rw [IsFinsetAP, hAcard] at hAp
    have hmid_eq : 3 * (a₀ + d) = (4 : ZMod p) := by
      have hsumA : ∑ x ∈ A, x = (4 : ZMod p) := by
        rw [sum_insert h0not, sum_pair h13]
        ring
      have hsumR : (∑ x ∈ (Finset.range 3).image (fun i => a₀ + i • d), x) = 3 * (a₀ + d) := by
        rw [sum_image (ap_injOn_zmod hd (by omega) a₀), show Finset.range 3 = {0, 1, 2} by decide,
          sum_insert (by decide), sum_pair (by decide), zero_nsmul, one_nsmul, two_nsmul]
        ring
      rw [← hsumR, ← hAp, hsumA]
    have hmid_mem : a₀ + d ∈ A :=
      hAp.symm ▸ mem_image.mpr ⟨1, mem_range.mpr (by decide), by rw [one_nsmul]⟩
    simp only [A, mem_insert, mem_singleton] at hmid_mem
    rcases hmid_mem with h | h | h
    · exact hnz (by decide : 0 < 4) (by decide) (by rw [Nat.cast_ofNat, ← hmid_eq, h, mul_zero])
    · exact hnz (by decide : 0 < 1) (by decide) (by
        rw [Nat.cast_one, show (1 : ZMod p) = 4 - 3 * 1 by ring, ← h, ← hmid_eq, sub_self])
    · exact hnz (by decide : 0 < 5) (by decide) (by
        rw [h] at hmid_eq
        rw [Nat.cast_ofNat, show (5 : ZMod p) = 3 * 3 - 4 by ring, hmid_eq, sub_self])
  have hnot_ap_B : ∀ b₀ d : ZMod p, ¬ IsFinsetAP B b₀ d := fun b₀ d hBp => by
    by_cases hd : d = 0
    · have := card_eq_one_of_isFinsetAP_zero hBne (hd ▸ hBp)
      omega
    have hcomp_eq : univ \ B = -A := by
      ext x
      simp only [B, mem_sdiff, mem_univ, true_and, Classical.not_not, mem_image, zero_sub, mem_neg']
      refine ⟨fun ⟨a, ha, h⟩ => ?_, fun hx => ⟨-x, hx, neg_neg x⟩⟩
      rw [← h, neg_neg]
      exact ha
    exact hnot_ap_A _ d
      (neg_neg A ▸ isFinsetAP_neg hAne.neg (hcomp_eq ▸ isFinsetAP_sdiff_univ_zmod hd hBp))
  exact ⟨A, B, by omega, by omega, hAB_pred, by omega, hnot_ap_A, hnot_ap_B⟩

end Cslib.Combinatorics.Additive
