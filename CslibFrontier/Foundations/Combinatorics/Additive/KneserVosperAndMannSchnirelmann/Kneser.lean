/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.Defs

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Tactic.Abel

/-!
# Sumset Stabilizer and Kneser's Addition Theorem

Defines the computable `Finset` stabilizer `sumsetStabilizer S`, bridges it to Mathlib's
`AddAction.stabilizer G S`, and proves Kneser's (1953/1955) binary and `k`-fold addition theorems
over every (finite or infinite) abelian group via a self-contained two-coset stabilizer descent
without quotient-group machinery.

## Main definitions

* `Cslib.Combinatorics.Additive.sumsetStabilizer`: computable `Finset` stabilizer
  `{g ∈ S - S | ∀ s ∈ S, g + s ∈ S}`.

## Main results

* `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff`,
  `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff_mem_addActionStabilizer`,
  `Cslib.Combinatorics.Additive.sumsetStabilizer_add_eq`: membership characterization, equivalence
  with `AddAction.stabilizer G S`, invariance `S + sumsetStabilizer S = S`, and Lagrange
  divisibility `#(sumsetStabilizer S) ∣ #S`.
* `Cslib.Combinatorics.Additive.kneser_add_le`,
  `Cslib.Combinatorics.Additive.kneser_card_add_le`,
  `Cslib.Combinatorics.Additive.two_le_card_sumsetStabilizer_of_lt`: Kneser's binary addition
  theorem and nontrivial-stabilizer consequence.
* `Cslib.Combinatorics.Additive.kneser_sum_finset_le`: `k`-fold Kneser addition theorem.

## References

* M. Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953),
  459–484, and *Ein Satz über abelsche Gruppen mit Anwendungen auf die Geometrie der Zahlen*,
  Math. Z. 61 (1955), 429–434.
* M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, in *Combinatorial and
  Additive Number Theory — CANT 2011 and 2012*, Springer Proc. Math. Stat. **101** (2014), 39–41
  (arXiv:1303.3539, DOI `10.1007/978-1-4939-1601-6_3`).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

/-- Computable `Finset` stabilizer `{g ∈ S - S | ∀ s ∈ S, g + s ∈ S}` of a finite subset `S`.
Whenever `S` is nonempty, its elements coincide with `AddAction.stabilizer G S`. -/
@[expose] def sumsetStabilizer {G : Type u} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) : Finset G :=
  (S - S).filter fun g => ∀ s ∈ S, g + s ∈ S

/-- Membership in `sumsetStabilizer S` for a nonempty finite subset `S` is equivalent to
stabilizing `S` under left addition. -/
theorem mem_sumsetStabilizer_iff {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) {g : G} :
    g ∈ sumsetStabilizer S ↔ ∀ s ∈ S, g + s ∈ S := by
  rw [sumsetStabilizer, mem_filter]
  refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
  obtain ⟨s₀, hs₀⟩ := hS
  exact mem_sub.mpr ⟨g + s₀, h s₀ hs₀, s₀, hs₀, add_sub_cancel_right g s₀⟩

/-- For a nonempty finite subset `S`, membership in the computable `Finset` stabilizer
`sumsetStabilizer S` coincides with membership in the pointwise subgroup
`AddAction.stabilizer G S`. -/
theorem mem_sumsetStabilizer_iff_mem_addActionStabilizer {G : Type u} [AddCommGroup G]
    [DecidableEq G] {S : Finset G} (hS : S.Nonempty) {g : G} :
    g ∈ sumsetStabilizer S ↔ g ∈ AddAction.stabilizer G S := by
  rw [mem_sumsetStabilizer_iff hS, AddAction.mem_stabilizer_finset']
  rfl

private def IsFinAddSubgrp {G : Type u} [AddCommGroup G] (K : Finset G) : Prop :=
  0 ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ ∀ x ∈ K, -x ∈ K

private theorem isFinAddSubgrp_sumsetStabilizer {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) : IsFinAddSubgrp (sumsetStabilizer S) := by
  simp only [IsFinAddSubgrp, mem_sumsetStabilizer_iff_mem_addActionStabilizer hS]
  exact ⟨zero_mem _, fun _ hx _ hy => add_mem hx hy, fun _ hx => neg_mem hx⟩

private theorem isFinAddSubgrp_inter {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₁ K₂ : Finset G} (h₁ : IsFinAddSubgrp K₁) (h₂ : IsFinAddSubgrp K₂) :
    IsFinAddSubgrp (K₁ ∩ K₂) := by
  rcases h₁ with ⟨h0₁, ha₁, hn₁⟩
  rcases h₂ with ⟨h0₂, ha₂, hn₂⟩
  exact ⟨mem_inter.mpr ⟨h0₁, h0₂⟩,
    fun x hx y hy => mem_inter.mpr
      ⟨ha₁ x (mem_inter.mp hx).1 y (mem_inter.mp hy).1,
       ha₂ x (mem_inter.mp hx).2 y (mem_inter.mp hy).2⟩,
    fun x hx => mem_inter.mpr ⟨hn₁ x (mem_inter.mp hx).1, hn₂ x (mem_inter.mp hx).2⟩⟩

private theorem IsFinAddSubgrp.sub_mem {G : Type u} [AddCommGroup G] {K : Finset G}
    (hK : IsFinAddSubgrp K) {x y : G} (hx : x ∈ K) (hy : y ∈ K) : x - y ∈ K := by
  rw [sub_eq_add_neg]
  exact hK.2.1 x hx (-y) (hK.2.2 y hy)

private theorem IsFinAddSubgrp.card_pos {G : Type u} [AddCommGroup G] {K : Finset G}
    (hK : IsFinAddSubgrp K) : 1 ≤ #K :=
  Finset.card_pos.mpr ⟨0, hK.1⟩

private theorem add_eq_left_iff_of_zero_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {D K : Finset G} (h0 : 0 ∈ K) : D + K = D ↔ ∀ d ∈ D, ∀ k ∈ K, d + k ∈ D := by
  refine ⟨fun h d hd k hk => h ▸ mem_add.mpr ⟨d, hd, k, hk, rfl⟩,
    fun h => Subset.antisymm (fun z hz => ?_) (subset_add_left D h0)⟩
  obtain ⟨d, hd, k, hk, rfl⟩ := mem_add.mp hz
  exact h d hd k hk

private theorem add_self_of_isFinAddSubgrp {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) : K + K = K :=
  (add_eq_left_iff_of_zero_mem hK.1).mpr hK.2.1

private theorem add_eq_left_of_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {C K L : Finset G} (hK : IsFinAddSubgrp K) (hL : IsFinAddSubgrp L)
    (hLK : L ⊆ K) (hCK : C + K = C) : C + L = C :=
  (add_eq_left_iff_of_zero_mem hL.1).mpr fun c hc l hl =>
    (add_eq_left_iff_of_zero_mem hK.1).mp hCK c hc l (hLK hl)

private theorem mem_vadd_iff {G : Type u} [AddCommGroup G] [DecidableEq G]
    {x y : G} {K : Finset G} : y ∈ x +ᵥ K ↔ y - x ∈ K := by
  rw [← neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub]

private theorem vadd_subset_of_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {D K : Finset G} {x : G} (h0 : 0 ∈ K) (hD : D + K = D) (hx : x ∈ D) :
    x +ᵥ K ⊆ D := fun u hu => by
  obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.mp hu
  exact (add_eq_left_iff_of_zero_mem h0).mp hD x hx k hk

private theorem inter_coset_add_inter_coset_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K A B : Finset G} {a b : G} (hK : IsFinAddSubgrp K) :
    (A ∩ (a +ᵥ K)) + (B ∩ (b +ᵥ K)) ⊆ (a + b) +ᵥ K := fun w hw => by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw
  have hsum := hK.2.1 _ (mem_vadd_iff.mp (mem_inter.mp hu).2)
    _ (mem_vadd_iff.mp (mem_inter.mp hv).2)
  exact mem_vadd_iff.mpr ((show (u - a) + (v - b) = (u + v) - (a + b) by abel) ▸ hsum)

private theorem vadd_eq_of_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) {x y : G} (hy : y ∈ x +ᵥ K) :
    y +ᵥ K = x +ᵥ K := by
  have hyx : y - x ∈ K := mem_vadd_iff.mp hy
  ext z
  simp only [mem_vadd_iff]
  exact ⟨fun hzy => by simpa only [sub_add_sub_cancel] using hK.2.1 _ hzy _ hyx,
    fun hzx => by simpa only [sub_sub_sub_cancel_right] using hK.sub_mem hzx hyx⟩

private theorem disjoint_vadd_of_notMem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) {x y : G} (hy : y ∉ x +ᵥ K) :
    Disjoint (x +ᵥ K) (y +ᵥ K) := disjoint_left.mpr fun z hzx hzy => by
  apply hy
  rw [← vadd_eq_of_mem hK hzx, vadd_eq_of_mem hK hzy]
  exact mem_vadd_iff.mpr (by simpa only [sub_self] using hK.1)

private theorem sdiff_add_eq_of_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {E C K : Finset G} (hK : IsFinAddSubgrp K) (hE : E + K = E) (hC : C + K = C) :
    (E \ C) + K = E \ C := by
  rw [add_eq_left_iff_of_zero_mem hK.1]
  intro d hd k hk
  obtain ⟨hdE, hdC⟩ := mem_sdiff.mp hd
  refine mem_sdiff.mpr ⟨(add_eq_left_iff_of_zero_mem hK.1).mp hE d hdE k hk, fun hdk => hdC ?_⟩
  simpa only [add_neg_cancel_right] using
    (add_eq_left_iff_of_zero_mem hK.1).mp hC (d + k) hdk (-k) (hK.2.2 k hk)

private theorem card_dvd_of_add_eq_left {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) :
    ∀ n : ℕ, ∀ {D : Finset G}, #D = n → D + K = D → #K ∣ #D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hcard hD
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [card_empty, dvd_zero]
    · have hsub : x +ᵥ K ⊆ D := vadd_subset_of_add_eq hK.1 hD hx
      have hcoset : (x +ᵥ K) + K = x +ᵥ K := by
        rw [← singleton_add, add_assoc, add_self_of_isFinAddSubgrp hK]
      have hle : #K ≤ #D := card_vadd_finset x K ▸ card_le_card hsub
      have hlt : #(D \ (x +ᵥ K)) < n := by
        have := card_vadd_finset x K
        have := hK.card_pos
        finset_card [x +ᵥ K, D]
      have hdvd := ih _ hlt rfl (sdiff_add_eq_of_add_eq hK hD hcoset)
      rw [card_sdiff_of_subset hsub, card_vadd_finset] at hdvd
      exact (Nat.dvd_sub_iff_left hle (dvd_refl #K)).mp hdvd

/-- Any nonempty finite set `S` is invariant under adding `sumsetStabilizer S`, whose cardinality
is positive and divides `#S`. -/
theorem sumsetStabilizer_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) :
    S + sumsetStabilizer S = S ∧ #(sumsetStabilizer S) ∣ #S ∧ 1 ≤ #(sumsetStabilizer S) := by
  have hK := isFinAddSubgrp_sumsetStabilizer hS
  have hinv : S + sumsetStabilizer S = S :=
    (add_eq_left_iff_of_zero_mem hK.1).mpr fun s hs g hg =>
      add_comm g s ▸ (mem_sumsetStabilizer_iff hS).mp hg s hs
  exact ⟨hinv, card_dvd_of_add_eq_left hK #S rfl hinv, hK.card_pos⟩

private theorem two_mul_le_of_dvd_of_lt {a b : ℕ} (hdvd : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 2 ≤ m := by_contra fun h => by
    have := Nat.mul_le_mul_left a (show m ≤ 1 by omega)
    omega
  exact (Nat.mul_comm 2 a).le.trans (Nat.mul_le_mul_left a hm)

private theorem card_coset_inter_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₂ K₃ : Finset G} (hK₂ : IsFinAddSubgrp K₂) (hK₃ : IsFinAddSubgrp K₃) (x y : G) :
    #((x +ᵥ K₂) ∩ (y +ᵥ K₃)) ≤ #(K₂ ∩ K₃) := by
  rcases ((x +ᵥ K₂) ∩ (y +ᵥ K₃)).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · rw [hemp, card_empty]
    exact Nat.zero_le _
  · obtain ⟨hw₂, hw₃⟩ := mem_inter.mp hw
    rw [← vadd_eq_of_mem hK₂ hw₂, ← vadd_eq_of_mem hK₃ hw₃, ← vadd_finset_inter, card_vadd_finset]

private theorem exists_two_cosets_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K D : Finset G} (hK : IsFinAddSubgrp K) (hD : D + K = D) (hcard : 2 * #K ≤ #D) :
    ∃ x₁ x₂ : G, (x₁ +ᵥ K) ∪ (x₂ +ᵥ K) ⊆ D ∧ #((x₁ +ᵥ K) ∪ (x₂ +ᵥ K)) = 2 * #K := by
  have hkpos := hK.card_pos
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #D)
  have hsub₁ := vadd_subset_of_add_eq hK.1 hD hx₁
  have hsdiff_pos : 0 < #(D \ (x₁ +ᵥ K)) := by
    rw [card_sdiff_of_subset hsub₁, card_vadd_finset]
    omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hx₂D, hx₂not⟩ := mem_sdiff.mp hx₂
  refine ⟨x₁, x₂, union_subset hsub₁ (vadd_subset_of_add_eq hK.1 hD hx₂D), ?_⟩
  rw [card_union_of_disjoint (disjoint_vadd_of_notMem hK hx₂not),
    card_vadd_finset, card_vadd_finset, two_mul]

private theorem card_inter_add_le_card {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K K₂ K₃ C₂ C₃ : Finset G} {z : G}
    (hK : IsFinAddSubgrp K) (hK₂ : IsFinAddSubgrp K₂) (hK₃ : IsFinAddSubgrp K₃)
    (hK₂K : K₂ ⊆ K) (hK₃K : K₃ ⊆ K)
    (hC₂ : C₂ ⊆ z +ᵥ K) (hC₃ : C₃ ⊆ z +ᵥ K)
    (hinv₂ : C₂ + K₂ = C₂) (hinv₃ : C₃ + K₃ = C₃)
    (hlt₂ : #C₂ + #K₂ < #K) (hlt₃ : #C₃ + #K₃ < #K) :
    #(C₂ ∩ C₃) + #K₂ + #K₃ ≤ #K := by
  set Z := z +ᵥ K
  have hZcard : #Z = #K := card_vadd_finset z K
  have hZK : Z + K = Z := by
    dsimp only [Z]
    rw [← singleton_add, add_assoc, add_self_of_isFinAddSubgrp hK]
  have hsumZ : #(C₂ ∩ C₃) + #((Z \ C₂) ∪ (Z \ C₃)) = #K := by
    have hs := card_sdiff_add_card_eq_card (inter_subset_left.trans hC₂ : C₂ ∩ C₃ ⊆ Z)
    rw [show Z \ (C₂ ∩ C₃) = (Z \ C₂) ∪ (Z \ C₃) by
      ext w
      simp only [mem_sdiff, mem_inter, mem_union]
      grind, hZcard, add_comm] at hs
    exact hs
  suffices hgoal : #K₂ + #K₃ ≤ #((Z \ C₂) ∪ (Z \ C₃)) by omega
  have hD {L C : Finset G} (hL : IsFinAddSubgrp L) (hLK : L ⊆ K) (hCZ : C ⊆ Z)
      (hinv : C + L = C) (hlt : #C + #L < #K) : (Z \ C) + L = Z \ C ∧ 2 * #L ≤ #(Z \ C) := by
    have hDinv := sdiff_add_eq_of_add_eq hL (add_eq_left_of_subset hK hL hLK hZK) hinv
    refine ⟨hDinv, two_mul_le_of_dvd_of_lt (card_dvd_of_add_eq_left hL #(Z \ C) rfl hDinv) ?_⟩
    rw [card_sdiff_of_subset hCZ, hZcard]
    omega
  have ⟨hD₂inv, hD₂card⟩ := hD hK₂ hK₂K hC₂ hinv₂ hlt₂
  have ⟨hD₃inv, hD₃card⟩ := hD hK₃ hK₃K hC₃ hinv₃ hlt₃
  set K₀ := K₂ ∩ K₃
  have hK₀ : IsFinAddSubgrp K₀ := isFinAddSubgrp_inter hK₂ hK₃
  rcases eq_or_lt_of_le (card_le_card (inter_subset_left : K₀ ⊆ K₂)) with h_eq₂ | h_lt₂
  · have := card_le_card (inter_subset_right : K₀ ⊆ K₃)
    finset_card [Z \ C₂, Z \ C₃]
  · rcases eq_or_lt_of_le (card_le_card (inter_subset_right : K₀ ⊆ K₃)) with h_eq₃ | h_lt₃
    · finset_card [Z \ C₂, Z \ C₃]
    · have h2K₀ {L : Finset G} (hL : IsFinAddSubgrp L) (hK₀L : K₀ ⊆ L) (hlt : #K₀ < #L) :
          2 * #K₀ ≤ #L := two_mul_le_of_dvd_of_lt
        (card_dvd_of_add_eq_left hK₀ _ rfl
          (add_eq_left_of_subset hL hK₀ hK₀L (add_self_of_isFinAddSubgrp hL))) hlt
      have := h2K₀ hK₂ inter_subset_left h_lt₂
      have := h2K₀ hK₃ inter_subset_right h_lt₃
      obtain ⟨x₁, x₂, hU₂sub, hU₂card⟩ := exists_two_cosets_subset hK₂ hD₂inv hD₂card
      obtain ⟨y₁, y₂, hU₃sub, hU₃card⟩ := exists_two_cosets_subset hK₃ hD₃inv hD₃card
      set U₂ := (x₁ +ᵥ K₂) ∪ (x₂ +ᵥ K₂)
      set U₃ := (y₁ +ᵥ K₃) ∪ (y₂ +ᵥ K₃)
      have hpair (x : G) : #((x +ᵥ K₂) ∩ U₃) ≤ 2 * #K₀ := by
        rw [inter_union_distrib_left]
        have := card_union_le ((x +ᵥ K₂) ∩ (y₁ +ᵥ K₃)) ((x +ᵥ K₂) ∩ (y₂ +ᵥ K₃))
        have : #((x +ᵥ K₂) ∩ (y₁ +ᵥ K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x y₁
        have : #((x +ᵥ K₂) ∩ (y₂ +ᵥ K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x y₂
        omega
      have hinter_le : #(U₂ ∩ U₃) ≤ 4 * #K₀ := by
        rw [union_inter_distrib_right]
        have := card_union_le ((x₁ +ᵥ K₂) ∩ U₃) ((x₂ +ᵥ K₂) ∩ U₃)
        have := hpair x₁
        have := hpair x₂
        omega
      have := card_union_add_card_inter U₂ U₃
      have : #(U₂ ∪ U₃) ≤ #((Z \ C₂) ∪ (Z \ C₃)) := card_le_card (union_subset_union hU₂sub hU₃sub)
      omega

private theorem inter_vadd_eq_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K L : Finset G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K) (S : Finset G) (y : G) :
    (S + L) ∩ (y +ᵥ K) = (S ∩ (y +ᵥ K)) + L := by
  ext w
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨hwSL, hwy⟩ := mem_inter.mp hw
    obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hwSL
    have hsz := hK.sub_mem (mem_vadd_iff.mp hwy) (hLK hl)
    exact mem_add.mpr ⟨s, mem_inter.mpr
      ⟨hs, mem_vadd_iff.mpr ((show (s + l - y) - l = s - y by abel) ▸ hsz)⟩, l, hl, rfl⟩
  · obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hw
    obtain ⟨hsS, hsy⟩ := mem_inter.mp hs
    have hwz := hK.2.1 _ (mem_vadd_iff.mp hsy) _ (hLK hl)
    exact mem_inter.mpr ⟨mem_add.mpr ⟨s, hsS, l, hl, rfl⟩,
      mem_vadd_iff.mpr ((show (s - y) + l = (s + l) - y by abel) ▸ hwz)⟩

private theorem card_add_le_of_subset_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X K L Z : Finset G} (hLK : L ⊆ K) (hZ : Z ⊆ X + K) :
    #(X + L) + #Z ≤ #((X + L) ∩ Z) + #(X + K) := by
  have : X + L ⊆ X + K := add_subset_add_left hLK
  finset_card [X + L, X + K, Z]

private theorem card_add_subgrp_single_coset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X K L : Finset G} {a : G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K) (ha : a ∈ X) :
    #(X + L) + #K ≤ #((X ∩ (a +ᵥ K)) + L) + #(X + K) := by
  have h := card_add_le_of_subset_add hLK (vadd_finset_subset_add ha)
  rwa [card_vadd_finset, inter_vadd_eq_add hK hLK X a] at h

private theorem card_add_subgrp_two_coset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X K L : Finset G} {a b : G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K)
    (ha : a ∈ X) (hb : b ∈ X) (hdisj : Disjoint (a +ᵥ K) (b +ᵥ K)) :
    #(X + L) + 2 * #K ≤
      #((X ∩ (a +ᵥ K)) + L) + #((X ∩ (b +ᵥ K)) + L) + #(X + K) := by
  have h := card_add_le_of_subset_add hLK
    (union_subset (vadd_finset_subset_add ha) (vadd_finset_subset_add hb))
  rw [card_union_of_disjoint hdisj, card_vadd_finset, card_vadd_finset, ← two_mul,
    inter_union_distrib_left, inter_vadd_eq_add hK hLK X a, inter_vadd_eq_add hK hLK X b] at h
  exact h.trans (Nat.add_le_add_right (card_union_le _ _) _)

private theorem sumsetStabilizer_vadd {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (x : G) :
    sumsetStabilizer (x +ᵥ S) = sumsetStabilizer S := by
  ext g
  rw [mem_sumsetStabilizer_iff (hS.vadd_finset), mem_sumsetStabilizer_iff hS]
  refine ⟨fun h s hs => ?_, fun h u hu => ?_⟩
  · obtain ⟨t, ht, hxt⟩ := mem_vadd_finset.mp (h (x + s) (vadd_mem_vadd_finset hs))
    rw [vadd_eq_add] at hxt
    have hgs : g + s = t := add_left_cancel (a := x) (by
      rw [hxt]
      abel)
    exact hgs ▸ ht
  · obtain ⟨s, hs, rfl⟩ := mem_vadd_finset.mp hu
    refine mem_vadd_finset.mpr ⟨g + s, h s hs, ?_⟩
    rw [vadd_eq_add, vadd_eq_add]
    abel

private theorem sumsetStabilizer_subset_add_right {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) :
    sumsetStabilizer X ⊆ sumsetStabilizer (X + Y) := fun g hg =>
  (mem_sumsetStabilizer_iff (hX.add hY)).mpr fun s hs => by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
    exact mem_add.mpr ⟨g + x, (mem_sumsetStabilizer_iff hX).mp hg x hx, y, hy, add_assoc g x y⟩

private theorem kneser_subcoset_props {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁)))
    {S K C U V : Finset G} {z : G}
    (hN : #S = N) (hK : IsFinAddSubgrp K) (hCS : C ⊆ S) (hCK : C + K = C) (hCpos : 1 ≤ #C)
    (hnotSub : ¬ (z +ᵥ K ⊆ S)) (hdisjC : Disjoint (z +ᵥ K) C)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hUV_coset : U + V ⊆ z +ᵥ K) (hUV_S : U + V ⊆ S) :
    ∃ K' : Finset G,
      IsFinAddSubgrp K' ∧ (U + V) + K' = U + V ∧ K' ⊆ K ∧ #K' < #K ∧
      Disjoint C (U + V) ∧ #(U + K') + #(V + K') ≤ #(U + V) + #K' ∧
      (C ∪ (U + V)) + K' = C ∪ (U + V) := by
  let C' := U + V
  have hC'ne : C'.Nonempty := hUne.add hVne
  have hdisjCC' : Disjoint C C' := (hdisjC.mono_left hUV_coset).symm
  have hC'ltN : #C' < N := by finset_card [C, C', S]
  let K' := sumsetStabilizer C'
  have hK' : IsFinAddSubgrp K' := isFinAddSubgrp_sumsetStabilizer hC'ne
  have hC'inv : C' + K' = C' := (sumsetStabilizer_add_eq hC'ne).1
  have ⟨c, hc⟩ := hC'ne
  have hK'K : K' ⊆ K := fun g hg => by
    have hgc : g + c ∈ c +ᵥ K :=
      (vadd_eq_of_mem hK (hUV_coset hc)).symm ▸
        hUV_coset ((mem_sumsetStabilizer_iff hC'ne).mp hg c hc)
    simpa only [add_sub_cancel_right] using mem_vadd_iff.mp hgc
  have hK'ltK : #K' < #K := (card_vadd_finset c K' ▸
    card_le_card (vadd_subset_of_add_eq hK'.1 hC'inv hc)).trans_lt
      (card_vadd_finset z K ▸ card_lt_card ⟨hUV_coset, fun hsub => hnotSub (hsub.trans hUV_S)⟩)
  have hCK' : (C ∪ C') + K' = C ∪ C' := by
    rw [union_add, hC'inv, add_eq_left_of_subset hK hK' hK'K hCK]
  exact ⟨K', hK', hC'inv, hK'K, hK'ltK, hdisjCC', ihN hUne hVne hC'ltN, hCK'⟩

private theorem kneser_two_coset_branch {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁)))
    {A B' K C C₂ K₂ : Finset G} {a b : G}
    (hN : #(A + B') = N) (hK : IsFinAddSubgrp K)
    (hC₁C : (A ∩ B') + (A ∪ B') ⊆ C) (hCAB' : C ⊆ A + B') (hCK : C + K = C) (hCpos : 1 ≤ #C)
    (hbound : #A + #B' + #((A ∪ B') + K) ≤ #C + #K + #(A ∪ B'))
    (haA : a ∈ A) (hbB' : b ∈ B') (hba : b ∉ a +ᵥ K)
    (hnotSub : ¬ ((a + b) +ᵥ K ⊆ A + B')) (hdisjC : Disjoint ((a + b) +ᵥ K) C)
    (hK₂ : IsFinAddSubgrp K₂) (hC₂inv : C₂ + K₂ = C₂) (hK₂K : K₂ ⊆ K) (hK₂ltK : #K₂ < #K)
    (hdisjCC₂ : Disjoint C C₂) (hC₂coset : C₂ ⊆ (a + b) +ᵥ K) (hC₂AB' : C₂ ⊆ A + B')
    (hih₂ : #((A ∩ (a +ᵥ K)) + K₂) + #((B' ∩ (b +ᵥ K)) + K₂) ≤ #C₂ + #K₂)
    (hCK₂ : (C ∪ C₂) + K₂ = C ∪ C₂) :
    ∃ K' C' : Finset G, #K' < #K ∧ IsFinAddSubgrp K' ∧
      (A ∩ B') + (A ∪ B') ⊆ C' ∧ C' ⊆ A + B' ∧ C' + K' = C' ∧
      #A + #B' + #((A ∪ B') + K') ≤ #C' + #K' + #(A ∪ B') := by
  have hdisjab := disjoint_vadd_of_notMem hK hba
  have hXZ_K (x : G) {L : Finset G} (hLK : L ⊆ K) : #(((A ∪ B') ∩ (x +ᵥ K)) + L) ≤ #K := by
    rw [← inter_vadd_eq_add hK hLK (A ∪ B') x, ← card_vadd_finset x K]
    exact card_le_card inter_subset_right
  have hu_for (x : G) (L : Finset G) :
      #(((A ∪ B') ∩ (x +ᵥ K)) + L) ≤ #((A ∩ (x +ᵥ K)) + L) + #((B' ∩ (x +ᵥ K)) + L) := by
    rw [union_inter_distrib_right A B' (x +ᵥ K), union_add]
    exact card_union_le _ _
  have hfinish {L D : Finset G} (hLK : L ⊆ K) (hLlt : #L < #K) (hLg : IsFinAddSubgrp L)
      (hDAB' : D ⊆ A + B') (hDL : (C ∪ D) + L = C ∪ D) (hdisj : Disjoint C D)
      (hkey : #(((A ∪ B') ∩ (a +ᵥ K)) + L) + #(((A ∪ B') ∩ (b +ᵥ K)) + L) ≤ #K + #D + #L) :
      ∃ K' C' : Finset G, #K' < #K ∧ IsFinAddSubgrp K' ∧ (A ∩ B') + (A ∪ B') ⊆ C' ∧
        C' ⊆ A + B' ∧ C' + K' = C' ∧ #A + #B' + #((A ∪ B') + K') ≤ #C' + #K' + #(A ∪ B') := by
    have := card_add_subgrp_two_coset_le (X := A ∪ B') hK hLK
      (mem_union_left B' haA) (mem_union_right A hbB') hdisjab
    have := card_union_of_disjoint hdisj
    exact ⟨L, C ∪ D, hLlt, hLg, hC₁C.trans subset_union_left, union_subset hCAB' hDAB', hDL,
      by omega⟩
  by_cases hbranch₂ : #K ≤ #C₂ + #K₂ ∨
      #((B' ∩ (a +ᵥ K)) + K₂) ≤ #((B' ∩ (b +ᵥ K)) + K₂) ∨
      #((A ∩ (b +ᵥ K)) + K₂) ≤ #((A ∩ (a +ᵥ K)) + K₂)
  · refine hfinish hK₂K hK₂ltK hK₂ hC₂AB' hCK₂ hdisjCC₂ ?_
    have := hXZ_K a hK₂K
    have := hXZ_K b hK₂K
    have := hu_for a K₂
    have := hu_for b K₂
    rcases hbranch₂ with _ | _ | _ <;> omega
  · push Not at hbranch₂
    obtain ⟨hlt₂, hB₃gt, hA₃gt⟩ := hbranch₂
    have hne_of {S : Finset G} (hpos : 0 < #(S + K₂)) : S.Nonempty := by_contra fun hemp => by
      rw [not_nonempty_iff_eq_empty.mp hemp, empty_add, card_empty] at hpos
      omega
    set C₃ := (A ∩ (b +ᵥ K)) + (B' ∩ (a +ᵥ K))
    have hC₃coset : C₃ ⊆ (a + b) +ᵥ K := add_comm b a ▸ inter_coset_add_inter_coset_subset hK
    have hC₃AB' : C₃ ⊆ A + B' := add_subset_add inter_subset_left inter_subset_left
    obtain ⟨K₃, hK₃, hC₃inv, hK₃K, hK₃ltK, hdisjCC₃, hih₃, hCK₃⟩ :=
      kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC
        (hne_of (by omega)) (hne_of (by omega)) hC₃coset hC₃AB'
    by_cases hbranch₃ : #K ≤ #C₃ + #K₃
    · exact hfinish hK₃K hK₃ltK hK₃ hC₃AB' hCK₃ hdisjCC₃
        ((Nat.add_le_add (hXZ_K a hK₃K) (hXZ_K b hK₃K)).trans (by omega))
    · have hK₀ := isFinAddSubgrp_inter hK₂ hK₃
      have hK₀K : K₂ ∩ K₃ ⊆ K := inter_subset_left.trans hK₂K
      refine hfinish hK₀K ((card_le_card (inter_subset_left : K₂ ∩ K₃ ⊆ K₂)).trans_lt hK₂ltK)
        hK₀ (union_subset hC₂AB' hC₃AB')
        (by rw [union_add, union_add, add_eq_left_of_subset hK hK₀ hK₀K hCK,
          add_eq_left_of_subset hK₂ hK₀ inter_subset_left hC₂inv,
          add_eq_left_of_subset hK₃ hK₀ inter_subset_right hC₃inv])
        (disjoint_union_right.mpr ⟨hdisjCC₂, hdisjCC₃⟩) ?_
      have hu_inter (x : G) {L₁ L₂ : Finset G} (h₁ : K₂ ∩ K₃ ⊆ L₁) (h₂ : K₂ ∩ K₃ ⊆ L₂) :=
        (hu_for x (K₂ ∩ K₃)).trans (Nat.add_le_add
          (card_le_card (add_subset_add_left h₁)) (card_le_card (add_subset_add_left h₂)))
      have := hu_inter a inter_subset_left inter_subset_right
      have := hu_inter b inter_subset_right inter_subset_left
      have : #(C₂ ∩ C₃) + #K₂ + #K₃ ≤ #K := card_inter_add_le_card hK hK₂ hK₃ hK₂K hK₃K
        hC₂coset hC₃coset hC₂inv hC₃inv hlt₂ (by omega)
      have := card_union_add_card_inter C₂ C₃
      change _ ≤ #C₃ + _ at hih₃
      omega

private theorem kneser_descent_aux {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁)))
    {A B' : Finset G} (hAB'ne : (A + B').Nonempty) (hN : #(A + B') = N)
    (hC₁ne : ((A ∩ B') + (A ∪ B')).Nonempty) :
    ∀ k : ℕ, ∀ {K C : Finset G}, #K = k →
      IsFinAddSubgrp K → (A ∩ B') + (A ∪ B') ⊆ C → C ⊆ A + B' → C + K = C →
      #A + #B' + #((A ∪ B') + K) ≤ #C + #K + #(A ∪ B') →
      #A + #B' ≤ #(A + B') + #(sumsetStabilizer (A + B')) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihK =>
    intro K C hk hK hC₁C hCAB' hCK hbound
    by_cases hAB'K : (A + B') + K = A + B'
    · have hKsubH : K ⊆ sumsetStabilizer (A + B') := fun g hg =>
        (mem_sumsetStabilizer_iff hAB'ne).mpr fun s hs =>
          add_comm s g ▸ (add_eq_left_iff_of_zero_mem hK.1).mp hAB'K s hs g hg
      have hKle := card_le_card hKsubH
      have := subset_add_left (A ∪ B') hK.1
      finset_card [C, A + B', A ∪ B', (A ∪ B') + K]
    · have hnotall : ¬ ∀ s ∈ A + B', ∀ g ∈ K, s + g ∈ A + B' := fun h =>
        hAB'K ((add_eq_left_iff_of_zero_mem hK.1).mpr h)
      push Not at hnotall
      obtain ⟨s₀, hs₀, g₀, hg₀K, hnotAB'⟩ := hnotall
      obtain ⟨a, haA, b, hbB', rfl⟩ := mem_add.mp hs₀
      have hnotSub : ¬ ((a + b) +ᵥ K ⊆ A + B') := fun hsub =>
        hnotAB' (hsub (vadd_mem_vadd_finset hg₀K))
      have hdisjC : Disjoint ((a + b) +ᵥ K) C := disjoint_left.mpr fun w hwab hwC =>
        hnotSub (vadd_eq_of_mem hK hwab ▸ (vadd_subset_of_add_eq hK.1 hCK hwC).trans hCAB')
      have hA₂ne : (A ∩ (a +ᵥ K)).Nonempty :=
        ⟨a, mem_inter.mpr ⟨haA, mem_vadd_iff.mpr (by simpa only [sub_self] using hK.1)⟩⟩
      have hB₂ne : (B' ∩ (b +ᵥ K)).Nonempty :=
        ⟨b, mem_inter.mpr ⟨hbB', mem_vadd_iff.mpr (by simpa only [sub_self] using hK.1)⟩⟩
      have hC₂coset := inter_coset_add_inter_coset_subset (A := A) (B := B') (a := a) (b := b) hK
      have hC₂AB' : (A ∩ (a +ᵥ K)) + (B' ∩ (b +ᵥ K)) ⊆ A + B' :=
        add_subset_add inter_subset_left inter_subset_left
      have hCpos : 1 ≤ #C := Nat.le_trans (Finset.card_pos.mpr hC₁ne) (card_le_card hC₁C)
      obtain ⟨K₂, hK₂, hC₂inv, hK₂K, hK₂ltK, hdisjCC₂, hih₂, hCK₂⟩ :=
        kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC hA₂ne hB₂ne hC₂coset hC₂AB'
      by_cases hba : b ∈ a +ᵥ K
      · have hXZ_le : #(((A ∪ B') ∩ (a +ᵥ K)) + K₂) ≤
            #((A ∩ (a +ᵥ K)) + (B' ∩ (b +ᵥ K))) + #K₂ := by
          rw [union_inter_distrib_right, union_add]
          rw [vadd_eq_of_mem hK hba] at hih₂ ⊢
          exact (card_union_le _ _).trans hih₂
        have hsc := card_add_subgrp_single_coset_le (X := A ∪ B') hK hK₂K (mem_union_left B' haA)
        have hcu := card_union_of_disjoint hdisjCC₂
        exact ihK #K₂ (hk ▸ hK₂ltK) rfl hK₂ (hC₁C.trans subset_union_left)
          (union_subset hCAB' hC₂AB') hCK₂ (by omega)
      · obtain ⟨K', C', hK'lt, hK'grp, hC₁C', hC'AB', hC'K', hbound'⟩ :=
          kneser_two_coset_branch ihN hN hK hC₁C hCAB' hCK hCpos hbound haA hbB' hba
            hnotSub hdisjC hK₂ hC₂inv hK₂K hK₂ltK hdisjCC₂ hC₂coset hC₂AB' hih₂ hCK₂
        exact ihK #K' (hk ▸ hK'lt) rfl hK'grp hC₁C' hC'AB' hC'K' hbound'

private theorem kneser_step_of_lt {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁))) :
    ∀ m : ℕ, ∀ {A B : Finset G}, A.Nonempty → B.Nonempty → #(A + B) = N → #A = m →
      #A + #B ≤ #(A + B) + #(sumsetStabilizer (A + B)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihA =>
    intro A B hA hB hN hm
    by_cases hconv : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B, b + (a₂ - a₁) ∈ B
    · have ⟨a₁, ha₁⟩ := hA
      have hAsub : (-a₁) +ᵥ A ⊆ sumsetStabilizer (A + B) := fun g hg =>
        (mem_sumsetStabilizer_iff (hA.add hB)).mpr fun s hs => by
          obtain ⟨a₂, ha₂, rfl⟩ := mem_vadd_finset.mp hg
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
          refine mem_add.mpr ⟨a, ha, b + (a₂ - a₁), hconv a₁ ha₁ a₂ ha₂ b hb, ?_⟩
          rw [vadd_eq_add]
          abel
      exact (Nat.add_le_add (card_vadd_finset (-a₁) A ▸ card_le_card hAsub)
        (card_vadd_finset a₁ B ▸ card_le_card (vadd_finset_subset_add ha₁))).trans_eq
          (Nat.add_comm _ _)
    · push Not at hconv
      obtain ⟨a₁, ha₁, a₂, ha₂, b₀, hb₀, hb₀_not⟩ := hconv
      set B' := (a₁ - b₀) +ᵥ B
      have hB'card : #B' = #B := card_vadd_finset (a₁ - b₀) B
      have hAB'_eq : A + B' = (a₁ - b₀) +ᵥ (A + B) := by
        simp only [B', ← singleton_add]
        abel
      have hAB'card : #(A + B') = #(A + B) := by rw [hAB'_eq, card_vadd_finset]
      have hH_eq : sumsetStabilizer (A + B') = sumsetStabilizer (A + B) :=
        hAB'_eq ▸ sumsetStabilizer_vadd (hA.add hB) (a₁ - b₀)
      set A₁ := A ∩ B'
      set X := A ∪ B'
      have hA₁ne : A₁.Nonempty := ⟨a₁, mem_inter.mpr
        ⟨ha₁, mem_vadd_iff.mpr (by rwa [sub_sub_cancel])⟩⟩
      have hXne : X.Nonempty := hA.mono subset_union_left
      have ha₂notB' : a₂ ∉ B' := fun h =>
        hb₀_not ((show a₂ - (a₁ - b₀) = b₀ + (a₂ - a₁) by abel) ▸ mem_vadd_iff.mp h)
      have hA₁lt : #A₁ < m := hm ▸ card_lt_card
        ⟨inter_subset_left, fun hsub => ha₂notB' (mem_inter.mp (hsub ha₂)).2⟩
      have hcardAX : #X + #A₁ = #A + #B := hB'card ▸ card_union_add_card_inter A B'
      set C₁ := A₁ + X
      have hC₁sub : C₁ ⊆ A + B' := fun z hz => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
        obtain ⟨huA, huB'⟩ := mem_inter.mp hu
        exact (mem_union.mp hv).elim (fun hvA => add_comm v u ▸ mem_add.mpr ⟨v, hvA, u, huB', rfl⟩)
          (fun hvB' => mem_add.mpr ⟨u, huA, v, hvB', rfl⟩)
      rcases eq_or_lt_of_le (hN ▸ hAB'card ▸ card_le_card hC₁sub) with hC₁eq | hC₁lt
      · have hC₁_eq : C₁ = A + B' := eq_of_subset_of_card_le hC₁sub (by rw [hAB'card, hN, hC₁eq])
        have hstep : #A₁ + #X ≤ #C₁ + #(sumsetStabilizer C₁) :=
          ihA #A₁ hA₁lt hA₁ne hXne hC₁eq rfl
        rw [hC₁_eq, hAB'card, hH_eq] at hstep
        omega
      · set H₁ := sumsetStabilizer C₁
        have hC₁ne : C₁.Nonempty := hA₁ne.add hXne
        have hH₁sub := isFinAddSubgrp_sumsetStabilizer hC₁ne
        have hih₁ : #(A₁ + H₁) + #(X + H₁) ≤ #C₁ + #H₁ := ihN hA₁ne hXne hC₁lt
        have hA₁H₁ : #A₁ ≤ #(A₁ + H₁) := card_le_card (subset_add_left A₁ hH₁sub.1)
        have hbound₁ : #A + #B' + #((A ∪ B') + H₁) ≤ #C₁ + #H₁ + #(A ∪ B') := by
          change #A + #B' + #(X + H₁) ≤ #C₁ + #H₁ + #X
          omega
        have hdesc := kneser_descent_aux ihN (hA.add hB.vadd_finset) (hAB'card.trans hN) hC₁ne
          #H₁ rfl hH₁sub Subset.rfl hC₁sub (sumsetStabilizer_add_eq hC₁ne).1 hbound₁
        rwa [hB'card, hAB'card, hH_eq] at hdesc

private theorem kneser_add_le_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ N : ℕ, ∀ {A B : Finset G}, A.Nonempty → B.Nonempty → #(A + B) = N →
      #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) ≤
        #(A + B) + #(sumsetStabilizer (A + B)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro A B hA hB hN
    set H := sumsetStabilizer (A + B)
    have hK := isFinAddSubgrp_sumsetStabilizer (hA.add hB)
    have hHne : H.Nonempty := ⟨0, hK.1⟩
    have hsum_eq : (A + H) + (B + H) = A + B := by
      rw [show (A + H) + (B + H) = (A + B) + (H + H) by abel,
        add_self_of_isFinAddSubgrp hK, (sumsetStabilizer_add_eq (hA.add hB)).1]
    have hstep := kneser_step_of_lt (fun hA₁ hB₁ hlt => ihN _ hlt hA₁ hB₁ rfl)
      #(A + H) (hA.add hHne) (hB.add hHne) (hsum_eq.symm ▸ hN) rfl
    simpa only [hsum_eq] using hstep

/-- **Kneser's Addition Theorem (1953/1955)** over every abelian group `G`: for nonempty
`A, B : Finset G` with `H := sumsetStabilizer (A + B)`, `#(A + H) + #(B + H) ≤ #(A + B) + #H`. -/
theorem kneser_add_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) ≤
      #(A + B) + #(sumsetStabilizer (A + B)) :=
  kneser_add_le_aux #(A + B) hA hB rfl

/-- Unexpanded cardinality corollary of Kneser's addition theorem:
`#A + #B ≤ #(A + B) + #(sumsetStabilizer (A + B))`. -/
theorem kneser_card_add_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B ≤ #(A + B) + #(sumsetStabilizer (A + B)) := by
  have h0 : 0 ∈ sumsetStabilizer (A + B) := (isFinAddSubgrp_sumsetStabilizer (hA.add hB)).1
  exact (Nat.add_le_add (card_le_card (subset_add_left A h0))
    (card_le_card (subset_add_left B h0))).trans (kneser_add_le hA hB)

/-- Whenever `#(A + B) + 1 < #A + #B` for nonempty `A, B`, the sumset `A + B` has a nontrivial
periodic stabilizer of cardinality at least `2`. -/
theorem two_le_card_sumsetStabilizer_of_lt {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (hlt : #(A + B) + 1 < #A + #B) :
    2 ≤ #(sumsetStabilizer (A + B)) := by
  have := kneser_card_add_le hA hB
  omega

private theorem sum_fin_nonempty {G : Type u} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} {A : Fin k → Finset G}, (∀ i : Fin k, (A i).Nonempty) →
      (∑ i : Fin k, A i).Nonempty
  | 0, _, _ => by
    simp only [univ_eq_empty, sum_empty]
    exact singleton_nonempty 0
  | k + 1, A, hA => by
    rw [Fin.sum_univ_castSucc]
    exact (sum_fin_nonempty fun j => hA j.castSucc).add (hA (Fin.last k))

private theorem sum_fin_add_const_of_add_self {G : Type u} [AddCommGroup G] [DecidableEq G]
    {H : Finset G} (hH : H + H = H) :
    ∀ {m : ℕ} (A : Fin (m + 1) → Finset G),
      (∑ i : Fin (m + 1), (A i + H)) = (∑ i : Fin (m + 1), A i) + H
  | 0, A => by
    rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_castSucc (n := 0),
      Fin.sum_univ_zero, Fin.sum_univ_zero, zero_add, zero_add]
  | m + 1, A => by
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1),
      sum_fin_add_const_of_add_self hH (fun i => A i.castSucc)]
    rw [show ((∑ i : Fin (m + 1), A i.castSucc) + H) + (A (Fin.last (m + 1)) + H) =
      ((∑ i : Fin (m + 1), A i.castSucc) + A (Fin.last (m + 1))) + (H + H) by abel, hH]

private theorem kneser_sum_finset_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ {A : Fin (m + 1) → Finset G}, (∀ i : Fin (m + 1), (A i).Nonempty) →
      (∑ i : Fin (m + 1), #(A i + sumsetStabilizer (∑ j : Fin (m + 1), A j))) ≤
        #(∑ j : Fin (m + 1), A j) + m * #(sumsetStabilizer (∑ j : Fin (m + 1), A j))
  | 0, A, hA => by
    rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add, zero_mul, add_zero]
    have hsum1 : (∑ j : Fin (0 + 1), A j) = A (Fin.last 0) := by
      rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add]
    rw [hsum1, (sumsetStabilizer_add_eq (hA (Fin.last 0))).1]
  | m + 1, A, hA => by
    set S := ∑ j : Fin (m + 2), A j
    set H := sumsetStabilizer S
    have hSne : S.Nonempty := sum_fin_nonempty hA
    have hHgrp := isFinAddSubgrp_sumsetStabilizer hSne
    have hHH := add_self_of_isFinAddSubgrp hHgrp
    set B : Fin (m + 2) → Finset G := fun i => A i + H
    have hBne (i : Fin (m + 2)) : (B i).Nonempty := (hA i).add ⟨0, hHgrp.1⟩
    have hBH (i : Fin (m + 2)) : B i + H = B i := by
      dsimp only [B]
      rw [add_assoc, hHH]
    set T' := ∑ j : Fin (m + 1), B j.castSucc
    have hT'ne : T'.Nonempty := sum_fin_nonempty fun j => hBne j.castSucc
    have hT'_eq : T' = (∑ j : Fin (m + 1), A j.castSucc) + H :=
      sum_fin_add_const_of_add_self hHH (fun j => A j.castSucc)
    have hT'B_eq : T' + B (Fin.last (m + 1)) = S := by
      rw [hT'_eq, show ((∑ j : Fin (m + 1), A j.castSucc) + H) + (A (Fin.last (m + 1)) + H) =
        ((∑ j : Fin (m + 1), A j.castSucc) + A (Fin.last (m + 1))) + (H + H) by abel,
        ← Fin.sum_univ_castSucc A, hHH, (sumsetStabilizer_add_eq hSne).1]
    have hstab_sub : sumsetStabilizer T' ⊆ sumsetStabilizer S :=
      hT'B_eq ▸ sumsetStabilizer_subset_add_right hT'ne (hBne (Fin.last (m + 1)))
    have hstab_T' : sumsetStabilizer T' = H := Subset.antisymm hstab_sub
      fun g hg => (mem_sumsetStabilizer_iff hT'ne).mpr fun t ht =>
        add_comm t g ▸ (add_eq_left_iff_of_zero_mem hHgrp.1).mp (by rw [hT'_eq, add_assoc, hHH])
          t ht g hg
    have hih := kneser_sum_finset_aux m (A := fun j : Fin (m + 1) => B j.castSucc)
      (fun j => hBne j.castSucc)
    change (∑ i : Fin (m + 1), #(B i.castSucc + sumsetStabilizer T')) ≤
      #T' + m * #(sumsetStabilizer T') at hih
    rw [hstab_T'] at hih
    have hih' : (∑ i : Fin (m + 1), #(B i.castSucc)) ≤ #T' + m * #H := by
      simpa only [hBH] using hih
    have hbin := kneser_card_add_le hT'ne (hBne (Fin.last (m + 1)))
    rw [hT'B_eq] at hbin
    change #T' + #(B (Fin.last (m + 1))) ≤ #S + #H at hbin
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin (m + 1), #(B i.castSucc)) + #(B (Fin.last (m + 1))) ≤ #S + (m + 1) * #H
    have hmul : (m + 1) * #H = m * #H + #H := Nat.succ_mul m #H
    omega

/-- **`k`-fold Kneser Addition Theorem:** for `k ≥ 1` nonempty finsets `A i` with sumset
`S := ∑ i : Fin k, A i` and stabilizer `H := sumsetStabilizer S`,
`∑ i, #(A i + H) ≤ #S + (k - 1) * #H` and `∑ i, #(A i) ≤ #S + (k - 1) * #H`. -/
theorem kneser_sum_finset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) {A : Fin k → Finset G} (hA : ∀ i : Fin k, (A i).Nonempty) :
    let S := ∑ i : Fin k, A i
    let H := sumsetStabilizer S
    (∑ i : Fin k, #(A i + H)) ≤ #S + (k - 1) * #H ∧
      (∑ i : Fin k, #(A i)) ≤ #S + (k - 1) * #H := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  dsimp only
  have hmain := kneser_sum_finset_aux m hA
  have h0 : 0 ∈ sumsetStabilizer (∑ i : Fin (m + 1), A i) :=
    (isFinAddSubgrp_sumsetStabilizer (sum_fin_nonempty hA)).1
  have hle : (∑ i : Fin (m + 1), #(A i)) ≤
      ∑ i : Fin (m + 1), #(A i + sumsetStabilizer (∑ j : Fin (m + 1), A j)) :=
    Finset.sum_le_sum fun i _ => card_le_card (subset_add_left (A i) h0)
  rw [Nat.add_sub_cancel]
  exact ⟨hmain, hle.trans hmain⟩

end Cslib.Combinatorics.Additive
