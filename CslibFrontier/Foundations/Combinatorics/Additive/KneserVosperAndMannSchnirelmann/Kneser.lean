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
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Abel

/-!
# Sumset Stabilizer and Kneser's Addition Theorem

Defines the computable `Finset` stabilizer `sumsetStabilizer S`, bridges it to Mathlib's
`AddAction.stabilizer G S`, and proves Kneser's (1953/1955) binary and `k`-fold addition theorems
over every (finite or infinite) abelian group via DeVos's two-coset stabilizer descent.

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
  ∃ H : AddSubgroup G, (K : Set G) = H

private theorem isFinAddSubgrp_sumsetStabilizer {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) : IsFinAddSubgrp (sumsetStabilizer S) :=
  ⟨AddAction.stabilizer G S, Set.ext fun _ => mem_sumsetStabilizer_iff_mem_addActionStabilizer hS⟩

private theorem isFinAddSubgrp_inter {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₁ K₂ : Finset G} : IsFinAddSubgrp K₁ → IsFinAddSubgrp K₂ → IsFinAddSubgrp (K₁ ∩ K₂)
  | ⟨H₁, h₁⟩, ⟨H₂, h₂⟩ => ⟨H₁ ⊓ H₂, by rw [coe_inter, h₁, h₂, AddSubgroup.coe_inf]⟩

private theorem IsFinAddSubgrp.mem_iff {G : Type u} [AddCommGroup G] {K : Finset G}
    {H : AddSubgroup G} (hH : (K : Set G) = H) {x : G} : x ∈ K ↔ x ∈ H := by
  rw [← mem_coe, hH, SetLike.mem_coe]

private theorem IsFinAddSubgrp.zero_mem {G : Type u} [AddCommGroup G] {K : Finset G} :
    IsFinAddSubgrp K → 0 ∈ K
  | ⟨H, hH⟩ => (IsFinAddSubgrp.mem_iff hH).mpr H.zero_mem

private theorem IsFinAddSubgrp.add_mem {G : Type u} [AddCommGroup G] {K : Finset G} :
    IsFinAddSubgrp K → ∀ {x y : G}, x ∈ K → y ∈ K → x + y ∈ K
  | ⟨H, hH⟩, _, _, hx, hy =>
    (IsFinAddSubgrp.mem_iff hH).mpr
      (H.add_mem ((IsFinAddSubgrp.mem_iff hH).mp hx) ((IsFinAddSubgrp.mem_iff hH).mp hy))

private theorem IsFinAddSubgrp.neg_mem {G : Type u} [AddCommGroup G] {K : Finset G} :
    IsFinAddSubgrp K → ∀ {x : G}, x ∈ K → -x ∈ K
  | ⟨H, hH⟩, _, hx =>
    (IsFinAddSubgrp.mem_iff hH).mpr (H.neg_mem ((IsFinAddSubgrp.mem_iff hH).mp hx))

private theorem IsFinAddSubgrp.sub_mem {G : Type u} [AddCommGroup G] {K : Finset G} :
    IsFinAddSubgrp K → ∀ {x y : G}, x ∈ K → y ∈ K → x - y ∈ K
  | ⟨H, hH⟩, _, _, hx, hy =>
    (IsFinAddSubgrp.mem_iff hH).mpr
      (H.sub_mem ((IsFinAddSubgrp.mem_iff hH).mp hx) ((IsFinAddSubgrp.mem_iff hH).mp hy))

private theorem IsFinAddSubgrp.card_pos {G : Type u} [AddCommGroup G] {K : Finset G}
    (hK : IsFinAddSubgrp K) : 1 ≤ #K :=
  Finset.card_pos.mpr ⟨0, hK.zero_mem⟩

private theorem add_eq_left_iff_of_zero_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {D K : Finset G} (h0 : 0 ∈ K) : D + K = D ↔ ∀ d ∈ D, ∀ k ∈ K, d + k ∈ D :=
  ⟨fun h _ hd _ hk => h ▸ add_mem_add hd hk, fun h =>
    Subset.antisymm (fun _ hz =>
      let ⟨d, hd, k, hk, hEq⟩ := mem_add.mp hz
      hEq ▸ h d hd k hk) (subset_add_left D h0)⟩

private theorem add_self_of_isFinAddSubgrp {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} : IsFinAddSubgrp K → K + K = K
  | ⟨H, hH⟩ => coe_inj.mp <| by
    simpa only [coe_add, hH, AddAction.stabilizer_addSubgroup] using
      AddAction.add_stabilizer_self (H : Set G)

private theorem add_eq_left_of_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {C K L : Finset G} (hL : IsFinAddSubgrp L) (hLK : L ⊆ K) (hCK : C + K = C) : C + L = C :=
  Subset.antisymm (fun _ hx => hCK ▸ add_subset_add_left hLK hx) (subset_add_left C hL.zero_mem)

private theorem mem_vadd_iff {G : Type u} [AddCommGroup G] [DecidableEq G]
    {x y : G} {K : Finset G} : y ∈ x +ᵥ K ↔ y - x ∈ K := by
  rw [← neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub]

private theorem vadd_subset_of_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {D K : Finset G} {x : G} (h0 : 0 ∈ K) (hD : D + K = D) (hx : x ∈ D) :
    x +ᵥ K ⊆ D := fun _ hu =>
  let ⟨k, hk, hEq⟩ := mem_vadd_finset.mp hu
  hEq ▸ (add_eq_left_iff_of_zero_mem h0).mp hD x hx k hk

private theorem inter_coset_add_inter_coset_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K A B : Finset G} {a b : G} (hK : IsFinAddSubgrp K) :
    (A ∩ (a +ᵥ K)) + (B ∩ (b +ᵥ K)) ⊆ (a + b) +ᵥ K := fun _ hw => by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw
  have hsum := hK.add_mem (mem_vadd_iff.mp (mem_inter.mp hu).2)
    (mem_vadd_iff.mp (mem_inter.mp hv).2)
  exact mem_vadd_iff.mpr ((show (u - a) + (v - b) = (u + v) - (a + b) by abel) ▸ hsum)

private theorem vadd_eq_of_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} : IsFinAddSubgrp K → ∀ {x y : G}, y ∈ x +ᵥ K → y +ᵥ K = x +ᵥ K
  | ⟨H, hH⟩, x, _, hy => coe_inj.mp <| by
    rw [coe_vadd_finset, coe_vadd_finset, hH, eq_comm, leftAddCoset_eq_iff]
    exact (mem_leftAddCoset_iff x).mp (by rwa [← hH, ← coe_vadd_finset, mem_coe])

private theorem disjoint_vadd_of_notMem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) {x y : G} (hy : y ∉ x +ᵥ K) :
    Disjoint (x +ᵥ K) (y +ᵥ K) := disjoint_left.mpr fun _ hzx hzy =>
  hy ((vadd_eq_of_mem hK hzy).symm.trans (vadd_eq_of_mem hK hzx) ▸
    mem_vadd_iff.mpr (by simpa only [sub_self] using hK.zero_mem))

private theorem sdiff_add_eq_of_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {E C K : Finset G} (hK : IsFinAddSubgrp K) (hE : E + K = E) (hC : C + K = C) :
    (E \ C) + K = E \ C :=
  (add_eq_left_iff_of_zero_mem hK.zero_mem).mpr fun d hd k hk =>
    let ⟨hdE, hdC⟩ := mem_sdiff.mp hd
    mem_sdiff.mpr ⟨(add_eq_left_iff_of_zero_mem hK.zero_mem).mp hE d hdE k hk, fun hdk => hdC <| by
      simpa only [add_neg_cancel_right] using
        (add_eq_left_iff_of_zero_mem hK.zero_mem).mp hC (d + k) hdk (-k) (hK.neg_mem hk)⟩

private theorem card_dvd_of_add_eq_left {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K D : Finset G} : IsFinAddSubgrp K → D + K = D → #K ∣ #D
  | ⟨H, hH⟩, hD => by
    have h := AddSubgroup.card_add_eq_card_addSubgroup_add_card_quotient H (D : Set G)
    rw [← hH, ← coe_add, hD, Nat.subtype_card D fun _ => mem_coe.symm,
      Nat.subtype_card K fun _ => IsFinAddSubgrp.mem_iff hH] at h
    exact ⟨_, h⟩

private theorem card_dvd_of_subset {G : Type u} [AddCommGroup G]
    {K L : Finset G} : IsFinAddSubgrp K → IsFinAddSubgrp L → K ⊆ L → #K ∣ #L
  | ⟨HK, hHK⟩, ⟨HL, hHL⟩, hsub => by
    have hle : HK ≤ HL := SetLike.coe_subset_coe.mp (hHK ▸ hHL ▸ coe_subset.mpr hsub)
    simpa only [Nat.subtype_card K fun _ => IsFinAddSubgrp.mem_iff hHK,
      Nat.subtype_card L fun _ => IsFinAddSubgrp.mem_iff hHL] using
      AddSubgroup.card_dvd_of_le hle

/-- Any nonempty finite set `S` is invariant under adding `sumsetStabilizer S`, whose cardinality
is positive and divides `#S`. -/
theorem sumsetStabilizer_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) :
    S + sumsetStabilizer S = S ∧ #(sumsetStabilizer S) ∣ #S ∧ 1 ≤ #(sumsetStabilizer S) := by
  have hK := isFinAddSubgrp_sumsetStabilizer hS
  have hinv : S + sumsetStabilizer S = S := coe_inj.mp <| by
    rw [coe_add, Set.ext fun _ => mem_sumsetStabilizer_iff_mem_addActionStabilizer hS,
      ← AddAction.stabilizer_coe_finset, AddAction.add_stabilizer_self]
  exact ⟨hinv, card_dvd_of_add_eq_left hK hinv, hK.card_pos⟩

private theorem two_mul_le_of_dvd_of_lt {a b : ℕ} (hdvd : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  obtain ⟨m, rfl⟩ := hdvd
  rcases m with _ | _ | m
  · simp at hlt
  · simp at hlt
  · exact (Nat.mul_comm 2 a).le.trans (Nat.mul_le_mul_left a (Nat.le_add_left 2 m))

private theorem card_coset_inter_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₂ K₃ : Finset G} (hK₂ : IsFinAddSubgrp K₂) (hK₃ : IsFinAddSubgrp K₃) (x y : G) :
    #((x +ᵥ K₂) ∩ (y +ᵥ K₃)) ≤ #(K₂ ∩ K₃) := by
  rcases ((x +ᵥ K₂) ∩ (y +ᵥ K₃)).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · simp [hemp]
  · obtain ⟨hw₂, hw₃⟩ := mem_inter.mp hw
    rw [← vadd_eq_of_mem hK₂ hw₂, ← vadd_eq_of_mem hK₃ hw₃, ← vadd_finset_inter, card_vadd_finset]

private theorem exists_two_cosets_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K D : Finset G} (hK : IsFinAddSubgrp K) (hD : D + K = D) (hcard : 2 * #K ≤ #D) :
    ∃ x₁ x₂ : G, (x₁ +ᵥ K) ∪ (x₂ +ᵥ K) ⊆ D ∧ #((x₁ +ᵥ K) ∪ (x₂ +ᵥ K)) = 2 * #K := by
  have hkpos := hK.card_pos
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #D)
  have hsub₁ := vadd_subset_of_add_eq hK.zero_mem hD hx₁
  have hcard₁ := card_vadd_finset x₁ K
  obtain ⟨x₂, hx₂D, hx₂not⟩ : ∃ x₂ ∈ D, x₂ ∉ x₁ +ᵥ K := by finset_card [x₁ +ᵥ K, D]
  refine ⟨x₁, x₂, union_subset hsub₁ (vadd_subset_of_add_eq hK.zero_mem hD hx₂D), ?_⟩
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
  suffices hgoal : #K₂ + #K₃ ≤ #((Z \ C₂) ∪ (Z \ C₃)) by finset_card [Z, C₂, C₃]
  have hD {L C : Finset G} (hL : IsFinAddSubgrp L) (hLK : L ⊆ K) (hCZ : C ⊆ Z)
      (hinv : C + L = C) (hlt : #C + #L < #K) : (Z \ C) + L = Z \ C ∧ 2 * #L ≤ #(Z \ C) := by
    have hDinv := sdiff_add_eq_of_add_eq hL (add_eq_left_of_subset hL hLK hZK) hinv
    exact ⟨hDinv, two_mul_le_of_dvd_of_lt (card_dvd_of_add_eq_left hL hDinv)
      (by finset_card [Z, C])⟩
  have ⟨hD₂inv, hD₂card⟩ := hD hK₂ hK₂K hC₂ hinv₂ hlt₂
  have ⟨hD₃inv, hD₃card⟩ := hD hK₃ hK₃K hC₃ hinv₃ hlt₃
  set K₀ := K₂ ∩ K₃
  have hK₀ : IsFinAddSubgrp K₀ := isFinAddSubgrp_inter hK₂ hK₃
  rcases eq_or_lt_of_le (card_le_card (inter_subset_left : K₀ ⊆ K₂)) with h_eq₂ | h_lt₂
  · have := card_le_card (inter_subset_right : K₀ ⊆ K₃)
    finset_card [Z \ C₂, Z \ C₃]
  · rcases eq_or_lt_of_le (card_le_card (inter_subset_right : K₀ ⊆ K₃)) with h_eq₃ | h_lt₃
    · finset_card [Z \ C₂, Z \ C₃]
    · have := two_mul_le_of_dvd_of_lt (card_dvd_of_subset hK₀ hK₂ inter_subset_left) h_lt₂
      have := two_mul_le_of_dvd_of_lt (card_dvd_of_subset hK₀ hK₃ inter_subset_right) h_lt₃
      obtain ⟨x₁, x₂, hU₂sub, hU₂card⟩ := exists_two_cosets_subset hK₂ hD₂inv hD₂card
      obtain ⟨y₁, y₂, hU₃sub, hU₃card⟩ := exists_two_cosets_subset hK₃ hD₃inv hD₃card
      set U₂ := (x₁ +ᵥ K₂) ∪ (x₂ +ᵥ K₂)
      set U₃ := (y₁ +ᵥ K₃) ∪ (y₂ +ᵥ K₃)
      have hpair (x : G) : #((x +ᵥ K₂) ∩ U₃) ≤ 2 * #K₀ :=
        (inter_union_distrib_left (x +ᵥ K₂) (y₁ +ᵥ K₃) (y₂ +ᵥ K₃) ▸ card_union_le _ _).trans <|
          (Nat.add_le_add (card_coset_inter_le hK₂ hK₃ x y₁)
            (card_coset_inter_le hK₂ hK₃ x y₂)).trans_eq (two_mul _).symm
      have hinter_le : #(U₂ ∩ U₃) ≤ 4 * #K₀ :=
        (union_inter_distrib_right (x₁ +ᵥ K₂) (x₂ +ᵥ K₂) U₃ ▸ card_union_le _ _).trans <|
          (Nat.add_le_add (hpair x₁) (hpair x₂)).trans_eq (by omega)
      have : U₂ ∪ U₃ ⊆ (Z \ C₂) ∪ (Z \ C₃) := union_subset_union hU₂sub hU₃sub
      finset_card [U₂, U₃, (Z \ C₂) ∪ (Z \ C₃)]

private theorem inter_vadd_eq_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K L : Finset G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K) (S : Finset G) (y : G) :
    (S + L) ∩ (y +ᵥ K) = (S ∩ (y +ᵥ K)) + L := by
  ext w
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨hwSL, hwy⟩ := mem_inter.mp hw
    obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hwSL
    exact mem_add.mpr ⟨s, mem_inter.mpr ⟨hs, mem_vadd_iff.mpr
      ((show (s + l - y) - l = s - y by abel) ▸ hK.sub_mem (mem_vadd_iff.mp hwy) (hLK hl))⟩,
      l, hl, rfl⟩
  · obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hw
    obtain ⟨hsS, hsy⟩ := mem_inter.mp hs
    exact mem_inter.mpr ⟨add_mem_add hsS hl, mem_vadd_iff.mpr
      ((show (s - y) + l = (s + l) - y by abel) ▸ hK.add_mem (mem_vadd_iff.mp hsy) (hLK hl))⟩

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
  rw [mem_sumsetStabilizer_iff_mem_addActionStabilizer hS.vadd_finset,
    mem_sumsetStabilizer_iff_mem_addActionStabilizer hS, AddAction.stabilizer_vadd_eq_right]

private theorem sumsetStabilizer_subset_add_right {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) :
    sumsetStabilizer X ⊆ sumsetStabilizer (X + Y) := fun g hg => by
  rw [mem_sumsetStabilizer_iff_mem_addActionStabilizer (hX.add hY), AddAction.mem_stabilizer_iff,
    ← singleton_add, ← add_assoc, singleton_add,
    ((mem_sumsetStabilizer_iff_mem_addActionStabilizer hX).mp hg : g +ᵥ X = X)]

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
      (IsFinAddSubgrp K' ∧ (U + V) + K' = U + V ∧ K' ⊆ K ∧ #K' < #K) ∧
      (Disjoint C (U + V) ∧ #(U + K') + #(V + K') ≤ #(U + V) + #K' ∧
        (C ∪ (U + V)) + K' = C ∪ (U + V)) := by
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
    card_le_card (vadd_subset_of_add_eq hK'.zero_mem hC'inv hc)).trans_lt
      (card_vadd_finset z K ▸ card_lt_card ⟨hUV_coset, fun hsub => hnotSub (hsub.trans hUV_S)⟩)
  exact ⟨K', ⟨hK', hC'inv, hK'K, hK'ltK⟩, hdisjCC', ihN hUne hVne hC'ltN,
    by rw [union_add, hC'inv, add_eq_left_of_subset hK' hK'K hCK]⟩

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
  have hXZ_K (x : G) {L : Finset G} (hLK : L ⊆ K) : #(((A ∪ B') ∩ (x +ᵥ K)) + L) ≤ #K :=
    (inter_vadd_eq_add hK hLK (A ∪ B') x ▸ card_vadd_finset x K ▸ card_le_card inter_subset_right)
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
      simp [not_nonempty_iff_eq_empty.mp hemp] at hpos
    set C₃ := (A ∩ (b +ᵥ K)) + (B' ∩ (a +ᵥ K)) with hC₃_def
    have hC₃coset : C₃ ⊆ (a + b) +ᵥ K := add_comm b a ▸ inter_coset_add_inter_coset_subset hK
    have hC₃AB' : C₃ ⊆ A + B' := add_subset_add inter_subset_left inter_subset_left
    obtain ⟨K₃, hK₃p, hC₃p⟩ := kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC
      (hne_of (by omega)) (hne_of (by omega)) hC₃coset hC₃AB'
    obtain ⟨hK₃, hC₃inv, hK₃K, hK₃ltK⟩ := hK₃p
    obtain ⟨hdisjCC₃, hih₃, hCK₃⟩ := hC₃p
    by_cases hbranch₃ : #K ≤ #C₃ + #K₃
    · exact hfinish hK₃K hK₃ltK hK₃ hC₃AB' hCK₃ hdisjCC₃
        ((Nat.add_le_add (hXZ_K a hK₃K) (hXZ_K b hK₃K)).trans (by omega))
    · have hK₀ := isFinAddSubgrp_inter hK₂ hK₃
      have hK₀K : K₂ ∩ K₃ ⊆ K := inter_subset_left.trans hK₂K
      refine hfinish hK₀K ((card_le_card (inter_subset_left : K₂ ∩ K₃ ⊆ K₂)).trans_lt hK₂ltK)
        hK₀ (union_subset hC₂AB' hC₃AB')
        (by rw [union_add, union_add, add_eq_left_of_subset hK₀ hK₀K hCK,
          add_eq_left_of_subset hK₀ inter_subset_left hC₂inv,
          add_eq_left_of_subset hK₀ inter_subset_right hC₃inv])
        (disjoint_union_right.mpr ⟨hdisjCC₂, hdisjCC₃⟩) ?_
      have hu_inter (x : G) {L₁ L₂ : Finset G} (h₁ : K₂ ∩ K₃ ⊆ L₁) (h₂ : K₂ ∩ K₃ ⊆ L₂) :=
        (hu_for x (K₂ ∩ K₃)).trans (Nat.add_le_add
          (card_le_card (add_subset_add_left h₁)) (card_le_card (add_subset_add_left h₂)))
      have := hu_inter a inter_subset_left inter_subset_right
      have := hu_inter b inter_subset_right inter_subset_left
      have : #(C₂ ∩ C₃) + #K₂ + #K₃ ≤ #K := card_inter_add_le_card hK hK₂ hK₃ hK₂K hK₃K
        hC₂coset hC₃coset hC₂inv hC₃inv hlt₂ (Nat.lt_of_not_ge hbranch₃)
      have := card_union_add_card_inter C₂ C₃
      rw [← hC₃_def] at hih₃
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
          add_comm s g ▸ (add_eq_left_iff_of_zero_mem hK.zero_mem).mp hAB'K s hs g hg
      have hKle := card_le_card hKsubH
      have := subset_add_left (A ∪ B') hK.zero_mem
      finset_card [C, A + B', A ∪ B', (A ∪ B') + K]
    · have hnotall : ¬ ∀ s ∈ A + B', ∀ g ∈ K, s + g ∈ A + B' := fun h =>
        hAB'K ((add_eq_left_iff_of_zero_mem hK.zero_mem).mpr h)
      push Not at hnotall
      obtain ⟨s₀, hs₀, g₀, hg₀K, hnotAB'⟩ := hnotall
      obtain ⟨a, haA, b, hbB', rfl⟩ := mem_add.mp hs₀
      have hnotSub : ¬ ((a + b) +ᵥ K ⊆ A + B') := fun hsub =>
        hnotAB' (hsub (vadd_mem_vadd_finset hg₀K))
      have hdisjC : Disjoint ((a + b) +ᵥ K) C := disjoint_left.mpr fun w hwab hwC =>
        hnotSub (vadd_eq_of_mem hK hwab ▸ (vadd_subset_of_add_eq hK.zero_mem hCK hwC).trans hCAB')
      have hmemK {x : G} {S : Finset G} (hx : x ∈ S) : (S ∩ (x +ᵥ K)).Nonempty :=
        ⟨x, mem_inter.mpr ⟨hx, mem_vadd_iff.mpr (by simpa only [sub_self] using hK.zero_mem)⟩⟩
      have hC₂coset := inter_coset_add_inter_coset_subset (A := A) (B := B') (a := a) (b := b) hK
      have hC₂AB' : (A ∩ (a +ᵥ K)) + (B' ∩ (b +ᵥ K)) ⊆ A + B' :=
        add_subset_add inter_subset_left inter_subset_left
      have hCpos : 1 ≤ #C := Nat.le_trans (Finset.card_pos.mpr hC₁ne) (card_le_card hC₁C)
      obtain ⟨K₂, hK₂p, hC₂p⟩ := kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC
        (hmemK haA) (hmemK hbB') hC₂coset hC₂AB'
      obtain ⟨hK₂, hC₂inv, hK₂K, hK₂ltK⟩ := hK₂p
      obtain ⟨hdisjCC₂, hih₂, hCK₂⟩ := hC₂p
      by_cases hba : b ∈ a +ᵥ K
      · have hXZ_le : #(((A ∪ B') ∩ (a +ᵥ K)) + K₂) ≤
            #((A ∩ (a +ᵥ K)) + (B' ∩ (b +ᵥ K))) + #K₂ := by
          rw [union_inter_distrib_right, union_add]
          rw [vadd_eq_of_mem hK hba] at hih₂ ⊢
          exact (card_union_le _ _).trans hih₂
        have := card_add_subgrp_single_coset_le (X := A ∪ B') hK hK₂K (mem_union_left B' haA)
        have := card_union_of_disjoint hdisjCC₂
        exact ihK #K₂ (hk ▸ hK₂ltK) rfl hK₂ (hC₁C.trans subset_union_left)
          (union_subset hCAB' hC₂AB') hCK₂ (by omega)
      · obtain ⟨K', C', hK'lt, hK'grp, hrest⟩ :=
          kneser_two_coset_branch ihN hN hK hC₁C hCAB' hCK hCpos hbound haA hbB' hba
            hnotSub hdisjC hK₂ hC₂inv hK₂K hK₂ltK hdisjCC₂ hC₂coset hC₂AB' hih₂ hCK₂
        obtain ⟨hC₁C', hC'AB', hC'K', hbound'⟩ := hrest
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
      have hAsub : (-a₁) +ᵥ A ⊆ sumsetStabilizer (A + B) := fun _ hg =>
        (mem_sumsetStabilizer_iff (hA.add hB)).mpr fun _ hs => by
          obtain ⟨a₂, ha₂, rfl⟩ := mem_vadd_finset.mp hg
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
          refine mem_add.mpr ⟨a, ha, b + (a₂ - a₁), hconv a₁ ha₁ a₂ ha₂ b hb, ?_⟩
          rw [vadd_eq_add]
          abel
      exact (Nat.add_le_add (card_vadd_finset (-a₁) A ▸ card_le_card hAsub)
        (card_vadd_finset a₁ B ▸ card_le_card (vadd_finset_subset_add ha₁))).trans_eq
          (Nat.add_comm _ _)
    · push Not at hconv
      obtain ⟨a₁, ha₁, a₂, ha₂, hrest⟩ := hconv
      obtain ⟨b₀, hb₀, hb₀_not⟩ := hrest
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
      have hC₁sub : C₁ ⊆ A + B' := fun _ hz => by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
        obtain ⟨huA, huB'⟩ := mem_inter.mp hu
        exact (mem_union.mp hv).elim (fun hvA => add_comm v u ▸ add_mem_add hvA huB')
          (fun hvB' => add_mem_add huA hvB')
      rcases eq_or_lt_of_le (hN ▸ hAB'card ▸ card_le_card hC₁sub) with hC₁eq | hC₁lt
      · have hC₁_eq : C₁ = A + B' := eq_of_subset_of_card_le hC₁sub (by rw [hAB'card, hN, hC₁eq])
        have hstep : #A₁ + #X ≤ #C₁ + #(sumsetStabilizer C₁) :=
          ihA #A₁ hA₁lt hA₁ne hXne hC₁eq rfl
        rwa [hC₁_eq, hAB'card, hH_eq, add_comm, hcardAX] at hstep
      · set H₁ := sumsetStabilizer C₁
        have hC₁ne : C₁.Nonempty := hA₁ne.add hXne
        have hH₁sub := isFinAddSubgrp_sumsetStabilizer hC₁ne
        have hih₁ : #(A₁ + H₁) + #(X + H₁) ≤ #C₁ + #H₁ := ihN hA₁ne hXne hC₁lt
        have hA₁H₁ : #A₁ ≤ #(A₁ + H₁) := card_le_card (subset_add_left A₁ hH₁sub.zero_mem)
        have hbound₁ : #A + #B' + #(X + H₁) ≤ #C₁ + #H₁ + #X := by omega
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
    have hHne : H.Nonempty := ⟨0, hK.zero_mem⟩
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
  have h0 : 0 ∈ sumsetStabilizer (A + B) := (isFinAddSubgrp_sumsetStabilizer (hA.add hB)).zero_mem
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
  | k + 1, A, hA =>
    Fin.sum_univ_castSucc A ▸ (sum_fin_nonempty fun j => hA j.castSucc).add (hA (Fin.last k))

private theorem sum_fin_add_const_of_add_self {G : Type u} [AddCommGroup G] [DecidableEq G]
    {H : Finset G} (hH : H + H = H) :
    ∀ {m : ℕ} (A : Fin (m + 1) → Finset G),
      (∑ i : Fin (m + 1), (A i + H)) = (∑ i : Fin (m + 1), A i) + H
  | 0, A => by
    rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_castSucc (n := 0),
      Fin.sum_univ_zero, Fin.sum_univ_zero, zero_add, zero_add]
  | m + 1, A => by
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1),
      sum_fin_add_const_of_add_self hH (fun i => A i.castSucc),
      show ((∑ i : Fin (m + 1), A i.castSucc) + H) + (A (Fin.last (m + 1)) + H) =
        ((∑ i : Fin (m + 1), A i.castSucc) + A (Fin.last (m + 1))) + (H + H) by abel, hH]

private theorem kneser_sum_finset_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ {A : Fin (m + 1) → Finset G}, (∀ i : Fin (m + 1), (A i).Nonempty) →
      (∑ i : Fin (m + 1), #(A i + sumsetStabilizer (∑ j : Fin (m + 1), A j))) ≤
        #(∑ j : Fin (m + 1), A j) + m * #(sumsetStabilizer (∑ j : Fin (m + 1), A j))
  | 0, A, hA => by
    rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add, zero_mul, add_zero,
      show (∑ j : Fin (0 + 1), A j) = A (Fin.last 0) by
        rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add],
      (sumsetStabilizer_add_eq (hA (Fin.last 0))).1]
  | m + 1, A, hA => by
    set S := ∑ j : Fin (m + 2), A j
    set H := sumsetStabilizer S
    have hSne : S.Nonempty := sum_fin_nonempty hA
    have hHgrp := isFinAddSubgrp_sumsetStabilizer hSne
    have hHH := add_self_of_isFinAddSubgrp hHgrp
    set B : Fin (m + 2) → Finset G := fun i => A i + H
    have hBne (i : Fin (m + 2)) : (B i).Nonempty := (hA i).add ⟨0, hHgrp.zero_mem⟩
    have hBH (i : Fin (m + 2)) : B i + H = B i := by rw [add_assoc, hHH]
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
        add_comm t g ▸ (add_eq_left_iff_of_zero_mem hHgrp.zero_mem).mp
          (by rw [hT'_eq, add_assoc, hHH]) t ht g hg
    have hih : (∑ i : Fin (m + 1), #(B i.castSucc + sumsetStabilizer T')) ≤
        #T' + m * #(sumsetStabilizer T') :=
      kneser_sum_finset_aux m (A := fun j : Fin (m + 1) => B j.castSucc) (fun j => hBne j.castSucc)
    simp only [hstab_T', hBH] at hih
    have hbin : #T' + #(B (Fin.last (m + 1))) ≤ #S + #H := by
      simpa only [hT'B_eq] using kneser_card_add_le hT'ne (hBne (Fin.last (m + 1)))
    have hmul : (m + 1) * #H = m * #H + #H := Nat.succ_mul m #H
    rw [Fin.sum_univ_castSucc]
    dsimp only [B, S, H] at hih hbin hmul ⊢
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
  have h0 := (isFinAddSubgrp_sumsetStabilizer (sum_fin_nonempty hA)).zero_mem
  rw [Nat.add_sub_cancel]
  exact ⟨hmain, (Finset.sum_le_sum fun i _ =>
    card_le_card (subset_add_left (A i) h0)).trans hmain⟩

end Cslib.Combinatorics.Additive
