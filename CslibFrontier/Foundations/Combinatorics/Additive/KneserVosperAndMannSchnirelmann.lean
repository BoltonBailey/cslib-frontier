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
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

/-!
# Kneser's Addition Theorem, Vosper's Theorem, Scherk's Theorem, and Schnirelmann Density

This module develops inverse additive combinatorics and sumset density bounds using purely
elementary group-theoretic and `ℕ`-combinatorial proofs (with zero `Real` or `Complex` imports):

1. **Sumset stabilizer and Kneser's addition theorem** (`sumsetStabilizer`,
   `mem_sumsetStabilizer_iff`, `mem_sumsetStabilizer_iff_mem_addActionStabilizer`,
   `sumsetStabilizer_add_eq`, `kneser_add_le`, `kneser_card_add_le`,
   `two_le_card_sumsetStabilizer_of_lt`, `kneser_sum_finset_le`): proves Kneser's binary and
   `k`-fold addition theorems over every (finite or infinite) abelian group via a self-contained
   two-coset stabilizer descent, without quotient-group machinery. (In Mathlib,
   `Mathlib.Combinatorics.Additive.CauchyDavenport` and
   `Mathlib.Combinatorics.Additive.ETransform` provide `ZMod.cauchy_davenport` and
   `Finset.addDysonETransform`—reused below in Vosper's and Scherk's proofs—without Kneser's
   addition theorem; `Mathlib.Algebra.Pointwise.Stabilizer` characterizes the pointwise subgroup
   `AddAction.stabilizer G S`, to which the computable `Finset` stabilizer `sumsetStabilizer S` is
   bridged for nonempty `S`; and `Mathlib.Combinatorics.Schnirelmann` defines Schnirelmann density
   over `Real`, where Mann's theorem remains a `TODO`.)
2. **Composite coset sharpness and non-abelian `S₃` / `S₄` failures**
   (`exists_kneser_coset_ap_eq_zmod`, `exists_nonabelian_twoSided_kneser_failure_perm3`,
   `exists_nonabelian_left_right_kneser_failure_perm4`): unit-exact attainment of Kneser's bound by
   coset progressions in `ZMod (q * d)`, alongside explicit counterexamples showing that two-sided,
   coset-expanded, left-stabilizer, and right-stabilizer analogues of Kneser's inequality fail in
   non-abelian symmetric groups `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 4)`.
3. **Vosper's complete inverse Cauchy–Davenport theorem** (`IsFinsetAP`,
   `card_add_of_isFinsetAP_zmod`, `vosper_card_add_eq_pred_iff`, `vosper_zmod_iff`,
   `exists_vosper_pred_non_ap_zmod`): characterizes critical pairs in `ZMod p` at both
   `#(A + B) = p - 1` (via translated complements) and `#(A + B) ≤ p - 2` (common-step arithmetic
   progressions), together with the `p ≥ 7` `{0, 1, 3}` sharpness witness at `#(A + B) = p - 1`.
4. **Scherk's unique-sum theorem and Dyson–Mann Schnirelmann density**
   (`scherk_card_add_le_of_unique_add`, `dyson_mann_schnirelmann_unified`,
   `mann_schnirelmann_density`, `mann_schnirelmann_kFold_and_cover`,
   `exists_mann_schnirelmann_periodic_exact`): proves `#A + #B ≤ #(A + B) + 1` from a single unique
   sum in any abelian group, and proves the unified Dyson–Mann and binary/`k`-fold Mann
   Schnirelmann density theorems `σ(A + B) ≥ min(1, σ(A) + σ(B))` and finite additive-basis cover
   in exact division-free `ℕ`, paired with periodic sharpness on `Icc 1 (d * k)`.

## Main definitions

* `Cslib.Combinatorics.Additive.sumsetStabilizer`: computable `Finset` stabilizer
  `{g ∈ S - S | ∀ s ∈ S, g + s ∈ S}`.
* `Cslib.Combinatorics.Additive.IsFinsetAP`: predicate that `A : Finset G` is an arithmetic
  progression `{a₀ + i • d | i < #A}`.

## Main results

* `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff`,
  `Cslib.Combinatorics.Additive.mem_sumsetStabilizer_iff_mem_addActionStabilizer`,
  `Cslib.Combinatorics.Additive.sumsetStabilizer_add_eq`: membership characterization, equivalence
  with `AddAction.stabilizer G S`, invariance `S + sumsetStabilizer S = S`, and Lagrange
  divisibility `#(sumsetStabilizer S) ∣ #S` for nonempty finite subsets `S`.
* `Cslib.Combinatorics.Additive.kneser_add_le`,
  `Cslib.Combinatorics.Additive.kneser_card_add_le`,
  `Cslib.Combinatorics.Additive.two_le_card_sumsetStabilizer_of_lt`: Kneser's binary addition
  theorem and nontrivial-stabilizer consequence over any `AddCommGroup`.
* `Cslib.Combinatorics.Additive.kneser_sum_finset_le`: `k`-fold Kneser addition theorem.
* `Cslib.Combinatorics.Additive.exists_kneser_coset_ap_eq_zmod`: unit-exact coset-progression
  attainment of Kneser's bound in `ZMod (q * d)`.
* `Cslib.Combinatorics.Additive.exists_nonabelian_twoSided_kneser_failure_perm3`,
  `Cslib.Combinatorics.Additive.exists_nonabelian_left_right_kneser_failure_perm4`: failures of
  two-sided, coset, left, and right Kneser inequalities in `S₃` and `S₄`.
* `Cslib.Combinatorics.Additive.card_add_of_isFinsetAP_zmod`,
  `Cslib.Combinatorics.Additive.vosper_card_add_eq_pred_iff`,
  `Cslib.Combinatorics.Additive.vosper_zmod_iff`,
  `Cslib.Combinatorics.Additive.exists_vosper_pred_non_ap_zmod`: Vosper's complete inverse
  Cauchy–Davenport characterizations and `p ≥ 7` sharpness at `#(A + B) = p - 1`.
* `Cslib.Combinatorics.Additive.scherk_card_add_le_of_unique_add`: Scherk's unique-sum bound.
* `Cslib.Combinatorics.Additive.dyson_mann_schnirelmann_unified`,
  `Cslib.Combinatorics.Additive.mann_schnirelmann_density`,
  `Cslib.Combinatorics.Additive.mann_schnirelmann_kFold_and_cover`,
  `Cslib.Combinatorics.Additive.exists_mann_schnirelmann_periodic_exact`: Dyson–Mann and Mann
  Schnirelmann density bounds, finite additive-basis cover, and periodic sharpness.

## References

* M. Kneser, *Abschätzung der asymptotischen Dichte von Summenmengen*, Math. Z. 58 (1953),
  459–484, and *Ein Satz über abelsche Gruppen mit Anwendungen auf die Geometrie der Zahlen*,
  Math. Z. 61 (1955), 429–434.
* M. DeVos, *A short proof of Kneser's addition theorem for abelian groups*, in *Combinatorial and
  Additive Number Theory — CANT 2011 and 2012*, Springer Proc. Math. Stat. **101** (2014), 39–41
  (arXiv:1303.3539, DOI `10.1007/978-1-4939-1601-6_3`).
* A. G. Vosper, *The critical pairs of subsets of a group of prime order*, J. London Math. Soc.
  31 (1956), 200–205 (addendum pp. 280–282).
* P. Scherk, *Distinct elements in a set of sums*, Amer. Math. Monthly 62 (1955), 46–47.
* H. B. Mann, *A proof of the fundamental theorem on the density of sums of sets of positive
  integers*, Ann. of Math. (2) 43 (1942), 523–527.
* F. J. Dyson, *A theorem on the densities of sets of integers*, J. London Math. Soc. 20 (1945),
  8–14.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

/-! ### Part 1. Sumset Stabilizer & Kneser's (1953/1955) Addition Theorem in Every Abelian Group -/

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
  refine ⟨(mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mpr
      (AddAction.stabilizer G S).zero_mem, ?_, ?_⟩
  · intro x hx y hy
    exact (mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mpr
      ((AddAction.stabilizer G S).add_mem
        ((mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mp hx)
        ((mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mp hy))
  · intro x hx
    exact (mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mpr
      ((AddAction.stabilizer G S).neg_mem
        ((mem_sumsetStabilizer_iff_mem_addActionStabilizer hS).mp hx))

private theorem isFinAddSubgrp_inter {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₁ K₂ : Finset G} (h₁ : IsFinAddSubgrp K₁) (h₂ : IsFinAddSubgrp K₂) :
    IsFinAddSubgrp (K₁ ∩ K₂) := by
  rcases h₁ with ⟨h0₁, ha₁, hn₁⟩
  rcases h₂ with ⟨h0₂, ha₂, hn₂⟩
  refine ⟨mem_inter.mpr ⟨h0₁, h0₂⟩, ?_, ?_⟩
  · intro x hx y hy
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
    exact mem_inter.mpr ⟨ha₁ x hx₁ y hy₁, ha₂ x hx₂ y hy₂⟩
  · intro x hx
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    exact mem_inter.mpr ⟨hn₁ x hx₁, hn₂ x hx₂⟩

private theorem IsFinAddSubgrp.sub_mem {G : Type u} [AddCommGroup G] {K : Finset G}
    (hK : IsFinAddSubgrp K) {x y : G} (hx : x ∈ K) (hy : y ∈ K) : x - y ∈ K := by
  rcases hK with ⟨_, ha, hn⟩
  rw [sub_eq_add_neg]
  exact ha x hx (-y) (hn y hy)

private theorem IsFinAddSubgrp.card_pos {G : Type u} [AddCommGroup G] {K : Finset G}
    (hK : IsFinAddSubgrp K) : 1 ≤ #K :=
  Finset.card_pos.mpr ⟨0, hK.left⟩

private theorem add_eq_left_iff_of_zero_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {D K : Finset G} (h0 : 0 ∈ K) : D + K = D ↔ ∀ d ∈ D, ∀ k ∈ K, d + k ∈ D := by
  refine ⟨fun h d hd k hk => h ▸ mem_add.mpr ⟨d, hd, k, hk, rfl⟩, fun h => ?_⟩
  refine Subset.antisymm ?_ (subset_add_left D h0)
  intro z hz
  obtain ⟨d, hd, k, hk, rfl⟩ := mem_add.mp hz
  exact h d hd k hk

private theorem add_self_of_isFinAddSubgrp {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) : K + K = K :=
  (add_eq_left_iff_of_zero_mem hK.left).mpr hK.right.left

private theorem add_eq_left_of_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {C K L : Finset G} (hK : IsFinAddSubgrp K) (hL : IsFinAddSubgrp L)
    (hLK : L ⊆ K) (hCK : C + K = C) : C + L = C :=
  (add_eq_left_iff_of_zero_mem hL.left).mpr fun c hc l hl =>
    (add_eq_left_iff_of_zero_mem hK.left).mp hCK c hc l (hLK hl)

private theorem mem_singleton_add_iff {G : Type u} [AddCommGroup G] [DecidableEq G]
    {x y : G} {K : Finset G} : y ∈ {x} + K ↔ y - x ∈ K := by
  simp only [mem_add, mem_singleton, exists_eq_left]
  exact ⟨fun ⟨k, hk, hxk⟩ => by rw [← hxk, add_sub_cancel_left]; exact hk,
    fun h => ⟨y - x, h, add_sub_cancel x y⟩⟩

private theorem inter_coset_add_inter_coset_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K A B : Finset G} {a b : G} (hK : IsFinAddSubgrp K) :
    (A ∩ ({a} + K)) + (B ∩ ({b} + K)) ⊆ {a + b} + K := by
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hw
  refine mem_singleton_add_iff.mpr ?_
  have hsum := hK.right.left _ (mem_singleton_add_iff.mp (mem_inter.mp hu).right)
    _ (mem_singleton_add_iff.mp (mem_inter.mp hv).right)
  rwa [show (u - a) + (v - b) = (u + v) - (a + b) by abel] at hsum

private theorem singleton_add_subset_iff {G : Type u} [AddCommGroup G] [DecidableEq G]
    {e : G} {A B : Finset G} : {e} + B ⊆ A ↔ B ⊆ {-e} + A := by
  refine ⟨fun h b hb => ?_, fun h x hx => ?_⟩
  · exact mem_add.mpr ⟨-e, mem_singleton_self _, e + b,
      h (mem_add.mpr ⟨e, mem_singleton_self _, b, hb, rfl⟩), neg_add_cancel_left e b⟩
  · obtain ⟨b, hb, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hx
    obtain ⟨a, ha, hnea⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using h hb
    exact (show e + b = a by rw [← hnea, add_neg_cancel_left]) ▸ ha

private theorem singleton_add_eq_of_mem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) {x y : G} (hy : y ∈ {x} + K) :
    {y} + K = {x} + K := by
  have hyx : y - x ∈ K := mem_singleton_add_iff.mp hy
  ext z
  simp only [mem_singleton_add_iff]
  refine ⟨fun hzy => ?_, fun hzx => ?_⟩
  · have hsum : (z - y) + (y - x) ∈ K := hK.right.left _ hzy _ hyx
    simpa only [sub_add_sub_cancel] using hsum
  · have hdiff : (z - x) - (y - x) ∈ K := hK.sub_mem hzx hyx
    simpa only [sub_sub_sub_cancel_right] using hdiff

private theorem disjoint_singleton_add_of_notMem {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) {x y : G} (hy : y ∉ {x} + K) :
    Disjoint ({x} + K) ({y} + K) := by
  rw [disjoint_left]
  intro z hzx hzy
  apply hy
  rw [← singleton_add_eq_of_mem hK hzx, singleton_add_eq_of_mem hK hzy]
  exact mem_singleton_add_iff.mpr (by simpa only [sub_self] using hK.left)

private theorem sdiff_add_eq_of_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {E C K : Finset G} (hK : IsFinAddSubgrp K) (hE : E + K = E) (hC : C + K = C) :
    (E \ C) + K = E \ C := by
  rw [add_eq_left_iff_of_zero_mem hK.left]
  intro d hd k hk
  rw [mem_sdiff] at hd ⊢
  refine ⟨(add_eq_left_iff_of_zero_mem hK.left).mp hE d hd.left k hk, fun hdk => hd.right ?_⟩
  have hback := (add_eq_left_iff_of_zero_mem hK.left).mp hC (d + k) hdk (-k) (hK.right.right k hk)
  simpa only [add_neg_cancel_right] using hback

private theorem card_dvd_of_add_eq_left {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K : Finset G} (hK : IsFinAddSubgrp K) :
    ∀ n : ℕ, ∀ {D : Finset G}, #D = n → D + K = D → #K ∣ #D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hcard hD
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [card_empty, dvd_zero]
    · have hsub : {x} + K ⊆ D := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hy
        exact (add_eq_left_iff_of_zero_mem hK.left).mp hD x hx k hk
      have hcoset : ({x} + K) + K = {x} + K := by
        rw [add_assoc, add_self_of_isFinAddSubgrp hK]
      have hsdiff_inv : (D \ ({x} + K)) + K = D \ ({x} + K) :=
        sdiff_add_eq_of_add_eq hK hD hcoset
      have hcx : #({x} + K) = #K := card_singleton_add x K
      have hle : #K ≤ #D := hcx ▸ card_le_card hsub
      have hlt : #(D \ ({x} + K)) < n := by
        rw [card_sdiff_of_subset hsub, hcx, hcard]
        have hkpos := hK.card_pos
        omega
      have hdvd : #K ∣ #(D \ ({x} + K)) := ih _ hlt rfl hsdiff_inv
      rw [card_sdiff_of_subset hsub, hcx] at hdvd
      exact (Nat.dvd_sub_iff_left hle (dvd_refl #K)).mp hdvd

/-- Any nonempty finite set `S` is invariant under adding `sumsetStabilizer S`, whose cardinality
is positive and divides `#S`. -/
theorem sumsetStabilizer_add_eq {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) :
    S + sumsetStabilizer S = S ∧ #(sumsetStabilizer S) ∣ #S ∧ 1 ≤ #(sumsetStabilizer S) := by
  have hK := isFinAddSubgrp_sumsetStabilizer hS
  have hinv : S + sumsetStabilizer S = S := by
    rw [add_eq_left_iff_of_zero_mem hK.left]
    intro s hs g hg
    rw [add_comm]
    exact (mem_sumsetStabilizer_iff hS).mp hg s hs
  exact ⟨hinv, card_dvd_of_add_eq_left hK #S rfl hinv, hK.card_pos⟩

private theorem two_mul_le_of_dvd_of_lt {a b : ℕ} (hdvd : a ∣ b) (hlt : a < b) : 2 * a ≤ b := by
  rcases hdvd with ⟨m, rfl⟩
  have hm : 2 ≤ m := by
    by_contra hm
    have hm1 : m ≤ 1 := by omega
    have hle : a * m ≤ a * 1 := Nat.mul_le_mul_left a hm1
    omega
  calc
    2 * a = a * 2 := Nat.mul_comm 2 a
    _ ≤ a * m := Nat.mul_le_mul_left a hm

private theorem card_coset_inter_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K₂ K₃ : Finset G} (hK₂ : IsFinAddSubgrp K₂) (hK₃ : IsFinAddSubgrp K₃) (x y : G) :
    #(({x} + K₂) ∩ ({y} + K₃)) ≤ #(K₂ ∩ K₃) := by
  rcases (({x} + K₂) ∩ ({y} + K₃)).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · rw [hemp, card_empty]
    exact Nat.zero_le _
  · rcases mem_inter.mp hw with ⟨hw₂, hw₃⟩
    rw [← singleton_add_eq_of_mem hK₂ hw₂, ← singleton_add_eq_of_mem hK₃ hw₃]
    have hsub : (({w} + K₂) ∩ ({w} + K₃)) ⊆ {w} + (K₂ ∩ K₃) := by
      intro u hu
      rcases mem_inter.mp hu with ⟨hu₂, hu₃⟩
      exact mem_singleton_add_iff.mpr
        (mem_inter.mpr ⟨mem_singleton_add_iff.mp hu₂, mem_singleton_add_iff.mp hu₃⟩)
    exact (card_le_card hsub).trans_eq (card_singleton_add w (K₂ ∩ K₃))

private theorem exists_two_cosets_subset {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K D : Finset G} (hK : IsFinAddSubgrp K) (hD : D + K = D) (hcard : 2 * #K ≤ #D) :
    ∃ x₁ x₂ : G, ({x₁} + K) ∪ ({x₂} + K) ⊆ D ∧ #(({x₁} + K) ∪ ({x₂} + K)) = 2 * #K := by
  have hkpos := hK.card_pos
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₁, hx₁⟩ := hDne
  have hsub₁ : {x₁} + K ⊆ D := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    exact (add_eq_left_iff_of_zero_mem hK.left).mp hD x₁ hx₁ k hk
  have hsdiff_pos : 0 < #(D \ ({x₁} + K)) := by
    rw [card_sdiff_of_subset hsub₁, card_singleton_add]
    omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hsdiff_pos
  rcases mem_sdiff.mp hx₂ with ⟨hx₂D, hx₂not⟩
  have hsub₂ : {x₂} + K ⊆ D := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    exact (add_eq_left_iff_of_zero_mem hK.left).mp hD x₂ hx₂D k hk
  have hdisj := disjoint_singleton_add_of_notMem hK hx₂not
  refine ⟨x₁, x₂, union_subset hsub₁ hsub₂, ?_⟩
  rw [card_union_of_disjoint hdisj, card_singleton_add, card_singleton_add, two_mul]

private theorem card_inter_add_le_card {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K K₂ K₃ C₂ C₃ : Finset G} {z : G}
    (hK : IsFinAddSubgrp K) (hK₂ : IsFinAddSubgrp K₂) (hK₃ : IsFinAddSubgrp K₃)
    (hK₂K : K₂ ⊆ K) (hK₃K : K₃ ⊆ K)
    (hC₂ : C₂ ⊆ {z} + K) (hC₃ : C₃ ⊆ {z} + K)
    (hinv₂ : C₂ + K₂ = C₂) (hinv₃ : C₃ + K₃ = C₃)
    (hlt₂ : #C₂ + #K₂ < #K) (hlt₃ : #C₃ + #K₃ < #K) :
    #(C₂ ∩ C₃) + #K₂ + #K₃ ≤ #K := by
  set Z := {z} + K
  have hZcard : #Z = #K := card_singleton_add z K
  have hZK : Z + K = Z := by rw [add_assoc, add_self_of_isFinAddSubgrp hK]
  set D₂ := Z \ C₂
  set D₃ := Z \ C₃
  have hsumZ : #(C₂ ∩ C₃) + #(D₂ ∪ D₃) = #K := by
    have hpart : Z \ (C₂ ∩ C₃) = D₂ ∪ D₃ := by
      ext w
      simp only [D₂, D₃, mem_sdiff, mem_inter, mem_union]
      tauto
    have hs := card_sdiff_add_card_eq_card (inter_subset_left.trans hC₂ : C₂ ∩ C₃ ⊆ Z)
    rw [hpart, hZcard, add_comm] at hs
    exact hs
  suffices hgoal : #K₂ + #K₃ ≤ #(D₂ ∪ D₃) by omega
  have hD_props : ∀ {L C : Finset G}, IsFinAddSubgrp L → L ⊆ K → C ⊆ Z → C + L = C →
      #C + #L < #K → (Z \ C) + L = Z \ C ∧ 2 * #L ≤ #(Z \ C) := fun {L C} hL hLK hCZ hinv hlt => by
    have hDinv := sdiff_add_eq_of_add_eq hL (add_eq_left_of_subset hK hL hLK hZK) hinv
    refine ⟨hDinv, two_mul_le_of_dvd_of_lt (card_dvd_of_add_eq_left hL #(Z \ C) rfl hDinv) ?_⟩
    rw [card_sdiff_of_subset hCZ, hZcard]
    omega
  have ⟨hD₂inv, hD₂card⟩ := hD_props hK₂ hK₂K hC₂ hinv₂ hlt₂
  have ⟨hD₃inv, hD₃card⟩ := hD_props hK₃ hK₃K hC₃ hinv₃ hlt₃
  change D₂ + K₂ = D₂ at hD₂inv
  change 2 * #K₂ ≤ #D₂ at hD₂card
  change D₃ + K₃ = D₃ at hD₃inv
  change 2 * #K₃ ≤ #D₃ at hD₃card
  set K₀ := K₂ ∩ K₃
  have hK₀ : IsFinAddSubgrp K₀ := isFinAddSubgrp_inter hK₂ hK₃
  have hK₀_le₂ : #K₀ ≤ #K₂ := card_le_card inter_subset_left
  have hK₀_le₃ : #K₀ ≤ #K₃ := card_le_card inter_subset_right
  rcases eq_or_lt_of_le hK₀_le₂ with h_eq₂ | h_lt₂
  · have hsub : #D₃ ≤ #(D₂ ∪ D₃) := card_le_card subset_union_right
    omega
  · rcases eq_or_lt_of_le hK₀_le₃ with h_eq₃ | h_lt₃
    · have hsub : #D₂ ≤ #(D₂ ∪ D₃) := card_le_card subset_union_left
      omega
    · have h2K₀_of : ∀ {L : Finset G}, IsFinAddSubgrp L → K₀ ⊆ L → #K₀ < #L → 2 * #K₀ ≤ #L :=
        fun hL hK₀L hlt => two_mul_le_of_dvd_of_lt
          (card_dvd_of_add_eq_left hK₀ _ rfl
            (add_eq_left_of_subset hL hK₀ hK₀L (add_self_of_isFinAddSubgrp hL))) hlt
      have h2K₀₂ := h2K₀_of hK₂ inter_subset_left h_lt₂
      have h2K₀₃ := h2K₀_of hK₃ inter_subset_right h_lt₃
      obtain ⟨x₁, x₂, hU₂sub, hU₂card⟩ := exists_two_cosets_subset hK₂ hD₂inv hD₂card
      obtain ⟨y₁, y₂, hU₃sub, hU₃card⟩ := exists_two_cosets_subset hK₃ hD₃inv hD₃card
      set U₂ := ({x₁} + K₂) ∪ ({x₂} + K₂)
      set U₃ := ({y₁} + K₃) ∪ ({y₂} + K₃)
      have hinter_le : #(U₂ ∩ U₃) ≤ 4 * #K₀ := by
        have hpair : ∀ x : G, #(({x} + K₂) ∩ U₃) ≤ 2 * #K₀ := fun x => by
          rw [inter_union_distrib_left]
          have hu := card_union_le (({x} + K₂) ∩ ({y₁} + K₃)) (({x} + K₂) ∩ ({y₂} + K₃))
          have h1 : #(({x} + K₂) ∩ ({y₁} + K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x y₁
          have h2 : #(({x} + K₂) ∩ ({y₂} + K₃)) ≤ #K₀ := card_coset_inter_le hK₂ hK₃ x y₂
          omega
        rw [union_inter_distrib_right]
        have hu := card_union_le (({x₁} + K₂) ∩ U₃) (({x₂} + K₂) ∩ U₃)
        have h1 := hpair x₁
        have h2 := hpair x₂
        omega
      have hu_eq := card_union_add_card_inter U₂ U₃
      have hU_sub : #(U₂ ∪ U₃) ≤ #(D₂ ∪ D₃) :=
        card_le_card (union_subset_union hU₂sub hU₃sub)
      omega

private theorem inter_singleton_add_eq_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {K L : Finset G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K) (S : Finset G) (y : G) :
    (S + L) ∩ ({y} + K) = (S ∩ ({y} + K)) + L := by
  ext w
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rcases mem_inter.mp hw with ⟨hwSL, hwy⟩
    obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hwSL
    refine mem_add.mpr ⟨s, mem_inter.mpr ⟨hs, ?_⟩, l, hl, rfl⟩
    have hwz : (s + l) - y ∈ K := mem_singleton_add_iff.mp hwy
    have hsz : ((s + l) - y) - l ∈ K := hK.sub_mem hwz (hLK hl)
    have heq : (s + l - y) - l = s - y := by abel
    exact mem_singleton_add_iff.mpr (heq ▸ hsz)
  · obtain ⟨s, hs, l, hl, rfl⟩ := mem_add.mp hw
    rcases mem_inter.mp hs with ⟨hsS, hsy⟩
    refine mem_inter.mpr ⟨mem_add.mpr ⟨s, hsS, l, hl, rfl⟩, ?_⟩
    have hsz : s - y ∈ K := mem_singleton_add_iff.mp hsy
    have hwz : (s - y) + l ∈ K := hK.right.left _ hsz _ (hLK hl)
    have heq : (s - y) + l = (s + l) - y := by abel
    exact mem_singleton_add_iff.mpr (heq ▸ hwz)

private theorem card_add_subgrp_single_coset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X K L : Finset G} {a : G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K) (ha : a ∈ X) :
    #(X + L) + #K ≤ #((X ∩ ({a} + K)) + L) + #(X + K) := by
  have hZsub : {a} + K ⊆ (X + K) ∩ ({a} + K) := by
    intro u hu
    refine mem_inter.mpr ⟨?_, hu⟩
    obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    exact mem_add.mpr ⟨a, ha, k, hk, rfl⟩
  have hXKZ : #((X + K) ∩ ({a} + K)) = #K := by
    rw [Subset.antisymm inter_subset_right hZsub]
    exact card_singleton_add a K
  have hsdiff : #((X + L) \ ({a} + K)) ≤ #((X + K) \ ({a} + K)) :=
    card_le_card (sdiff_subset_sdiff (add_subset_add_left hLK) Subset.rfl)
  have hsplitL := card_inter_add_card_sdiff (X + L) ({a} + K)
  have hsplitK := card_inter_add_card_sdiff (X + K) ({a} + K)
  rw [inter_singleton_add_eq_add hK hLK X a] at hsplitL
  omega

private theorem card_add_subgrp_two_coset_le {G : Type u} [AddCommGroup G] [DecidableEq G]
    {X K L : Finset G} {a b : G} (hK : IsFinAddSubgrp K) (hLK : L ⊆ K)
    (ha : a ∈ X) (hb : b ∈ X) (hdisj : Disjoint ({a} + K) ({b} + K)) :
    #(X + L) + 2 * #K ≤
      #((X ∩ ({a} + K)) + L) + #((X ∩ ({b} + K)) + L) + #(X + K) := by
  set Z := ({a} + K) ∪ ({b} + K)
  have hZsub : Z ⊆ (X + K) ∩ Z := by
    intro u hu
    refine mem_inter.mpr ⟨?_, hu⟩
    rcases mem_union.mp hu with hua | hub
    · obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hua
      exact mem_add.mpr ⟨a, ha, k, hk, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hub
      exact mem_add.mpr ⟨b, hb, k, hk, rfl⟩
  have hXKZ : #((X + K) ∩ Z) = 2 * #K := by
    rw [Subset.antisymm inter_subset_right hZsub, card_union_of_disjoint hdisj,
      card_singleton_add, card_singleton_add, two_mul]
  have hXLZ_eq : (X + L) ∩ Z = ((X + L) ∩ ({a} + K)) ∪ ((X + L) ∩ ({b} + K)) :=
    inter_union_distrib_left _ _ _
  have hXLZ_le : #((X + L) ∩ Z) ≤ #((X ∩ ({a} + K)) + L) + #((X ∩ ({b} + K)) + L) := by
    rw [hXLZ_eq, inter_singleton_add_eq_add hK hLK X a, inter_singleton_add_eq_add hK hLK X b]
    exact card_union_le _ _
  have hsdiff : #((X + L) \ Z) ≤ #((X + K) \ Z) :=
    card_le_card (sdiff_subset_sdiff (add_subset_add_left hLK) Subset.rfl)
  have hsplitL := card_inter_add_card_sdiff (X + L) Z
  have hsplitK := card_inter_add_card_sdiff (X + K) Z
  omega

private theorem sumsetStabilizer_singleton_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (x : G) :
    sumsetStabilizer ({x} + S) = sumsetStabilizer S := by
  have hxS : ({x} + S).Nonempty := (singleton_nonempty x).add hS
  ext g
  rw [mem_sumsetStabilizer_iff hxS, mem_sumsetStabilizer_iff hS]
  refine ⟨fun h s hs => ?_, fun h u hu => ?_⟩
  · have hmem : g + (x + s) ∈ {x} + S :=
      h (x + s) (mem_add.mpr ⟨x, mem_singleton_self x, s, hs, rfl⟩)
    obtain ⟨t, ht, hxt⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hmem
    have hgs : g + s = t := add_left_cancel (a := x) (by rw [hxt]; abel)
    exact hgs ▸ ht
  · obtain ⟨s, hs, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
    refine mem_add.mpr ⟨x, mem_singleton_self x, g + s, h s hs, by abel⟩

private theorem kneser_subcoset_props {G : Type u} [AddCommGroup G] [DecidableEq G] {N : ℕ}
    (ihN : ∀ {A₁ B₁ : Finset G}, A₁.Nonempty → B₁.Nonempty → #(A₁ + B₁) < N →
      #(A₁ + sumsetStabilizer (A₁ + B₁)) + #(B₁ + sumsetStabilizer (A₁ + B₁)) ≤
        #(A₁ + B₁) + #(sumsetStabilizer (A₁ + B₁)))
    {S K C U V : Finset G} {z : G}
    (hN : #S = N) (hK : IsFinAddSubgrp K) (hCS : C ⊆ S) (hCK : C + K = C) (hCpos : 1 ≤ #C)
    (hnotSub : ¬ ({z} + K ⊆ S)) (hdisjC : Disjoint ({z} + K) C)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hUV_coset : U + V ⊆ {z} + K) (hUV_S : U + V ⊆ S) :
    ∃ K' : Finset G,
      IsFinAddSubgrp K' ∧ (U + V) + K' = U + V ∧ K' ⊆ K ∧ #K' < #K ∧
      Disjoint C (U + V) ∧ #(U + K') + #(V + K') ≤ #(U + V) + #K' ∧
      (C ∪ (U + V)) + K' = C ∪ (U + V) := by
  let C' := U + V
  have hC'ne : C'.Nonempty := hUne.add hVne
  have hdisjCC' : Disjoint C C' := (hdisjC.mono_left hUV_coset).symm
  have hCC'le : #C + #C' ≤ N := by
    rw [← card_union_of_disjoint hdisjCC', ← hN]
    exact card_le_card (union_subset hCS hUV_S)
  have hC'ltN : #C' < N := by omega
  let K' := sumsetStabilizer C'
  have hK' : IsFinAddSubgrp K' := isFinAddSubgrp_sumsetStabilizer hC'ne
  have hC'inv : C' + K' = C' := (sumsetStabilizer_add_eq hC'ne).left
  have hK'K : K' ⊆ K := by
    have ⟨c, hc⟩ := hC'ne
    have hccoset : {c} + K = {z} + K := singleton_add_eq_of_mem hK (hUV_coset hc)
    intro g hg
    have hgc : g + c ∈ {c} + K :=
      hccoset.symm ▸ hUV_coset ((mem_sumsetStabilizer_iff hC'ne).mp hg c hc)
    have hg_sub : (g + c) - c ∈ K := mem_singleton_add_iff.mp hgc
    rwa [add_sub_cancel_right] at hg_sub
  have hC'ltK : #C' < #K := by
    rw [← card_singleton_add z K]
    refine card_lt_card ⟨hUV_coset, fun hsub => hnotSub (hsub.trans hUV_S)⟩
  have hK'ltK : #K' < #K := by
    have ⟨c, hc⟩ := hC'ne
    have hcK' : {c} + K' ⊆ C' := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
      exact (add_eq_left_iff_of_zero_mem hK'.left).mp hC'inv c hc g hg
    have hle : #K' ≤ #C' := card_singleton_add c K' ▸ card_le_card hcK'
    omega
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
    (haA : a ∈ A) (hbB' : b ∈ B') (hba : b ∉ {a} + K)
    (hnotSub : ¬ ({a + b} + K ⊆ A + B')) (hdisjC : Disjoint ({a + b} + K) C)
    (hK₂ : IsFinAddSubgrp K₂) (hC₂inv : C₂ + K₂ = C₂) (hK₂K : K₂ ⊆ K) (hK₂ltK : #K₂ < #K)
    (hdisjCC₂ : Disjoint C C₂) (hC₂coset : C₂ ⊆ {a + b} + K) (hC₂AB' : C₂ ⊆ A + B')
    (hih₂ : #((A ∩ ({a} + K)) + K₂) + #((B' ∩ ({b} + K)) + K₂) ≤ #C₂ + #K₂)
    (hCK₂ : (C ∪ C₂) + K₂ = C ∪ C₂) :
    ∃ K' C' : Finset G, #K' < #K ∧ IsFinAddSubgrp K' ∧
      (A ∩ B') + (A ∪ B') ⊆ C' ∧ C' ⊆ A + B' ∧ C' + K' = C' ∧
      #A + #B' + #((A ∪ B') + K') ≤ #C' + #K' + #(A ∪ B') := by
  have hdisjab : Disjoint ({a} + K) ({b} + K) := disjoint_singleton_add_of_notMem hK hba
  have hXZ_K : ∀ (x : G) {L : Finset G}, L ⊆ K → #(((A ∪ B') ∩ ({x} + K)) + L) ≤ #K :=
    fun x {_L} hLK => by
      rw [← inter_singleton_add_eq_add hK hLK (A ∪ B') x, ← card_singleton_add x K]
      exact card_le_card inter_subset_right
  have hu_for : ∀ (x : G) (L : Finset G),
      #(((A ∪ B') ∩ ({x} + K)) + L) ≤ #((A ∩ ({x} + K)) + L) + #((B' ∩ ({x} + K)) + L) :=
    fun x L => by
      rw [union_inter_distrib_right A B' ({x} + K), union_add]
      exact card_union_le _ _
  by_cases hbranch₂ : #K ≤ #C₂ + #K₂ ∨
      #((B' ∩ ({a} + K)) + K₂) ≤ #((B' ∩ ({b} + K)) + K₂) ∨
      #((A ∩ ({b} + K)) + K₂) ≤ #((A ∩ ({a} + K)) + K₂)
  · have hsum_le :
        #(((A ∪ B') ∩ ({a} + K)) + K₂) + #(((A ∪ B') ∩ ({b} + K)) + K₂) ≤
          #K + #C₂ + #K₂ := by
      have h1k := hXZ_K a hK₂K
      have h2k := hXZ_K b hK₂K
      have h1u := hu_for a K₂
      have h2u := hu_for b K₂
      rcases hbranch₂ with hK_le | hB₃_le | hA₃_le <;> omega
    have htc := card_add_subgrp_two_coset_le (X := A ∪ B') hK hK₂K
      (mem_union_left B' haA) (mem_union_right A hbB') hdisjab
    have hcu := card_union_of_disjoint hdisjCC₂
    exact ⟨K₂, C ∪ C₂, hK₂ltK, hK₂, hC₁C.trans subset_union_left,
      union_subset hCAB' hC₂AB', hCK₂, by omega⟩
  · push Not at hbranch₂
    rcases hbranch₂ with ⟨hlt₂, hB₃gt, hA₃gt⟩
    have hne_of : ∀ {S : Finset G}, 0 < #(S + K₂) → S.Nonempty := fun {S} hpos =>
      by_contra fun hemp => by
        rw [not_nonempty_iff_eq_empty.mp hemp, empty_add, card_empty] at hpos
        omega
    have hB₃ne : (B' ∩ ({a} + K)).Nonempty := hne_of (by omega)
    have hA₃ne : (A ∩ ({b} + K)).Nonempty := hne_of (by omega)
    have hC₃coset : (A ∩ ({b} + K)) + (B' ∩ ({a} + K)) ⊆ {a + b} + K := by
      rw [add_comm a b]
      exact inter_coset_add_inter_coset_subset hK
    have hC₃AB' : (A ∩ ({b} + K)) + (B' ∩ ({a} + K)) ⊆ A + B' :=
      add_subset_add inter_subset_left inter_subset_left
    obtain ⟨K₃, hK₃, hC₃inv, hK₃K, hK₃ltK, hdisjCC₃, hih₃, hCK₃⟩ :=
      kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC hA₃ne hB₃ne hC₃coset hC₃AB'
    let C₃ := (A ∩ ({b} + K)) + (B' ∩ ({a} + K))
    by_cases hbranch₃ : #K ≤ #C₃ + #K₃
    · have h1k := hXZ_K a hK₃K
      have h2k := hXZ_K b hK₃K
      have htc := card_add_subgrp_two_coset_le (X := A ∪ B') hK hK₃K
        (mem_union_left B' haA) (mem_union_right A hbB') hdisjab
      have hcu : #(C ∪ C₃) = #C + #C₃ := card_union_of_disjoint hdisjCC₃
      exact ⟨K₃, C ∪ C₃, hK₃ltK, hK₃, hC₁C.trans subset_union_left,
        union_subset hCAB' hC₃AB', hCK₃, by omega⟩
    · have hK₀ : IsFinAddSubgrp (K₂ ∩ K₃) := isFinAddSubgrp_inter hK₂ hK₃
      have hK₀K : K₂ ∩ K₃ ⊆ K := inter_subset_left.trans hK₂K
      have h1u : #(((A ∪ B') ∩ ({a} + K)) + (K₂ ∩ K₃)) ≤
          #((A ∩ ({a} + K)) + K₂) + #((B' ∩ ({a} + K)) + K₃) :=
        (hu_for a (K₂ ∩ K₃)).trans (Nat.add_le_add
          (card_le_card (add_subset_add_left inter_subset_left))
          (card_le_card (add_subset_add_left inter_subset_right)))
      have h2u : #(((A ∪ B') ∩ ({b} + K)) + (K₂ ∩ K₃)) ≤
          #((A ∩ ({b} + K)) + K₃) + #((B' ∩ ({b} + K)) + K₂) :=
        (hu_for b (K₂ ∩ K₃)).trans (Nat.add_le_add
          (card_le_card (add_subset_add_left inter_subset_right))
          (card_le_card (add_subset_add_left inter_subset_left)))
      have hlt₃ : #C₃ + #K₃ < #K := by omega
      have hcomp : #(C₂ ∩ C₃) + #K₂ + #K₃ ≤ #K := card_inter_add_le_card hK hK₂ hK₃ hK₂K hK₃K
        hC₂coset hC₃coset hC₂inv hC₃inv hlt₂ hlt₃
      have hC₂C₃u := card_union_add_card_inter C₂ C₃
      have hcu : #(C ∪ (C₂ ∪ C₃)) = #C + #(C₂ ∪ C₃) :=
        card_union_of_disjoint (disjoint_union_right.mpr ⟨hdisjCC₂, hdisjCC₃⟩)
      have hCK₀ : (C ∪ (C₂ ∪ C₃)) + (K₂ ∩ K₃) = C ∪ (C₂ ∪ C₃) := by
        rw [union_add, union_add, add_eq_left_of_subset hK hK₀ hK₀K hCK,
          add_eq_left_of_subset hK₂ hK₀ inter_subset_left hC₂inv,
          add_eq_left_of_subset hK₃ hK₀ inter_subset_right hC₃inv]
      have htc := card_add_subgrp_two_coset_le (X := A ∪ B') hK hK₀K
        (mem_union_left B' haA) (mem_union_right A hbB') hdisjab
      have hih₃' : #((A ∩ ({b} + K)) + K₃) + #((B' ∩ ({a} + K)) + K₃) ≤ #C₃ + #K₃ := hih₃
      exact ⟨K₂ ∩ K₃, C ∪ (C₂ ∪ C₃),
        (card_le_card (inter_subset_left : K₂ ∩ K₃ ⊆ K₂)).trans_lt hK₂ltK,
        hK₀, hC₁C.trans subset_union_left,
        union_subset hCAB' (union_subset hC₂AB' hC₃AB'), hCK₀, by omega⟩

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
    · have hKsubH : K ⊆ sumsetStabilizer (A + B') := by
        intro g hg
        rw [mem_sumsetStabilizer_iff hAB'ne]
        intro s hs
        rw [add_comm g s]
        exact (add_eq_left_iff_of_zero_mem hK.left).mp hAB'K s hs g hg
      have hKle : #K ≤ #(sumsetStabilizer (A + B')) := card_le_card hKsubH
      have hCle : #C ≤ #(A + B') := card_le_card hCAB'
      have hXle : #(A ∪ B') ≤ #((A ∪ B') + K) :=
        card_le_card (subset_add_left (A ∪ B') hK.left)
      omega
    · have hnotall : ¬ ∀ s ∈ A + B', ∀ g ∈ K, s + g ∈ A + B' := fun h =>
        hAB'K ((add_eq_left_iff_of_zero_mem hK.left).mpr h)
      push Not at hnotall
      obtain ⟨s₀, hs₀, g₀, hg₀K, hnotAB'⟩ := hnotall
      obtain ⟨a, haA, b, hbB', rfl⟩ := mem_add.mp hs₀
      have hnotSub : ¬ ({a + b} + K ⊆ A + B') := fun hsub =>
        hnotAB' (hsub (mem_add.mpr ⟨a + b, mem_singleton_self _, g₀, hg₀K, rfl⟩))
      have hdisjC : Disjoint ({a + b} + K) C := by
        rw [disjoint_left]
        intro w hwab hwC
        apply hnotSub
        rw [← singleton_add_eq_of_mem hK hwab]
        intro u hu
        obtain ⟨g, hg, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hu
        exact hCAB' ((add_eq_left_iff_of_zero_mem hK.left).mp hCK w hwC g hg)
      have haZ : a ∈ {a} + K :=
        mem_add.mpr ⟨a, mem_singleton_self a, 0, hK.left, add_zero a⟩
      have hbZ : b ∈ {b} + K :=
        mem_add.mpr ⟨b, mem_singleton_self b, 0, hK.left, add_zero b⟩
      have hA₂ne : (A ∩ ({a} + K)).Nonempty := ⟨a, mem_inter.mpr ⟨haA, haZ⟩⟩
      have hB₂ne : (B' ∩ ({b} + K)).Nonempty := ⟨b, mem_inter.mpr ⟨hbB', hbZ⟩⟩
      have hC₂coset : (A ∩ ({a} + K)) + (B' ∩ ({b} + K)) ⊆ {a + b} + K :=
        inter_coset_add_inter_coset_subset hK
      have hC₂AB' : (A ∩ ({a} + K)) + (B' ∩ ({b} + K)) ⊆ A + B' :=
        add_subset_add inter_subset_left inter_subset_left
      have hCpos : 1 ≤ #C := Nat.le_trans (Finset.card_pos.mpr hC₁ne) (card_le_card hC₁C)
      obtain ⟨K₂, hK₂, hC₂inv, hK₂K, hK₂ltK, hdisjCC₂, hih₂, hCK₂⟩ :=
        kneser_subcoset_props ihN hN hK hCAB' hCK hCpos hnotSub hdisjC hA₂ne hB₂ne hC₂coset hC₂AB'
      by_cases hba : b ∈ {a} + K
      · have hcos_eq : {b} + K = {a} + K := singleton_add_eq_of_mem hK hba
        have hXZ : (A ∪ B') ∩ ({a} + K) = (A ∩ ({a} + K)) ∪ (B' ∩ ({b} + K)) := by
          rw [hcos_eq, union_inter_distrib_right]
        have hXZ_le : #(((A ∪ B') ∩ ({a} + K)) + K₂) ≤
            #((A ∩ ({a} + K)) + (B' ∩ ({b} + K))) + #K₂ := by
          rw [hXZ, union_add]
          exact (card_union_le _ _).trans hih₂
        have hsc := card_add_subgrp_single_coset_le (X := A ∪ B') hK hK₂K
          (mem_union_left B' haA)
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
      have hABne : (A + B).Nonempty := hA.add hB
      have hAsub : A.image (fun a => a - a₁) ⊆ sumsetStabilizer (A + B) := by
        intro g hg
        obtain ⟨a₂, ha₂, rfl⟩ := mem_image.mp hg
        rw [mem_sumsetStabilizer_iff hABne]
        intro s hs
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
        have hmem : b + (a₂ - a₁) ∈ B := hconv a₁ ha₁ a₂ ha₂ b hb
        refine mem_add.mpr ⟨a, ha, b + (a₂ - a₁), hmem, by abel⟩
      have hBsub : B.image (fun b => a₁ + b) ⊆ A + B := by
        intro u hu
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
        exact mem_add.mpr ⟨a₁, ha₁, b, hb, rfl⟩
      have hAle : #A ≤ #(sumsetStabilizer (A + B)) := by
        rw [← card_image_of_injective A (sub_left_injective)]
        exact card_le_card hAsub
      have hBle : #B ≤ #(A + B) := by
        rw [← card_image_of_injective B (add_right_injective a₁)]
        exact card_le_card hBsub
      omega
    · push Not at hconv
      obtain ⟨a₁, ha₁, a₂, ha₂, b₀, hb₀, hb₀_not⟩ := hconv
      set B' := {a₁ - b₀} + B
      have hB'ne : B'.Nonempty := (singleton_nonempty (a₁ - b₀)).add hB
      have hB'card : #B' = #B := card_singleton_add (a₁ - b₀) B
      have hAB'_eq : A + B' = {a₁ - b₀} + (A + B) := by
        dsimp only [B']
        abel
      have hAB'ne : (A + B').Nonempty := hA.add hB'ne
      have hAB'card : #(A + B') = #(A + B) := by
        rw [hAB'_eq, card_singleton_add]
      have hH_eq : sumsetStabilizer (A + B') = sumsetStabilizer (A + B) := by
        rw [hAB'_eq, sumsetStabilizer_singleton_add (hA.add hB)]
      set A₁ := A ∩ B'
      set X := A ∪ B'
      have ha₁A₁ : a₁ ∈ A₁ := mem_inter.mpr ⟨ha₁,
        mem_add.mpr ⟨a₁ - b₀, mem_singleton_self _, b₀, hb₀, sub_add_cancel a₁ b₀⟩⟩
      have ha₂notB' : a₂ ∉ B' := fun ha₂B' => by
        obtain ⟨b, hb, heq⟩ := by
          simpa only [B', mem_add, mem_singleton, exists_eq_left] using ha₂B'
        exact hb₀_not ((show b = b₀ + (a₂ - a₁) by rw [← heq]; abel) ▸ hb)
      have hA₁ne : A₁.Nonempty := ⟨a₁, ha₁A₁⟩
      have hXne : X.Nonempty := hA.mono subset_union_left
      have hA₁lt : #A₁ < m := hm ▸ card_lt_card
        ⟨inter_subset_left, fun hsub => ha₂notB' (mem_inter.mp (hsub ha₂)).right⟩
      have hcardAX : #A₁ + #X = #A + #B := by
        have hu : #X + #A₁ = #A + #B' := card_union_add_card_inter A B'
        rw [hB'card] at hu
        omega
      set C₁ := A₁ + X
      have hC₁sub : C₁ ⊆ A + B' := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
        rcases mem_inter.mp hu with ⟨huA, huB'⟩
        rcases mem_union.mp hv with hvA | hvB'
        · rw [add_comm u v]
          exact mem_add.mpr ⟨v, hvA, u, huB', rfl⟩
        · exact mem_add.mpr ⟨u, huA, v, hvB', rfl⟩
      have hC₁le : #C₁ ≤ N := hN ▸ hAB'card ▸ card_le_card hC₁sub
      rcases eq_or_lt_of_le hC₁le with hC₁eq | hC₁lt
      · have hC₁_eq_AB' : C₁ = A + B' :=
          eq_of_subset_of_card_le hC₁sub (by rw [hAB'card, hN, hC₁eq])
        have hstep : #A₁ + #X ≤ #C₁ + #(sumsetStabilizer C₁) :=
          ihA #A₁ hA₁lt hA₁ne hXne hC₁eq rfl
        rw [hC₁_eq_AB', hAB'card, hH_eq] at hstep
        omega
      · set H₁ := sumsetStabilizer C₁
        have hC₁ne : C₁.Nonempty := hA₁ne.add hXne
        have hH₁sub : IsFinAddSubgrp H₁ := isFinAddSubgrp_sumsetStabilizer hC₁ne
        have hC₁inv : C₁ + H₁ = C₁ := (sumsetStabilizer_add_eq hC₁ne).left
        have hih₁ : #(A₁ + H₁) + #(X + H₁) ≤ #C₁ + #H₁ := ihN hA₁ne hXne hC₁lt
        have hA₁H₁ : #A₁ ≤ #(A₁ + H₁) :=
          card_le_card (subset_add_left A₁ hH₁sub.left)
        have hbound₁ : #A + #B' + #((A ∪ B') + H₁) ≤ #C₁ + #H₁ + #(A ∪ B') := by
          change #A + #B' + #(X + H₁) ≤ #C₁ + #H₁ + #X
          omega
        have hdesc := kneser_descent_aux ihN hAB'ne (hAB'card.trans hN) hC₁ne
          #H₁ rfl hH₁sub Subset.rfl hC₁sub hC₁inv hbound₁
        rw [hB'card, hAB'card, hH_eq] at hdesc
        exact hdesc

private theorem kneser_add_le_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ N : ℕ, ∀ {A B : Finset G}, A.Nonempty → B.Nonempty → #(A + B) = N →
      #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) ≤
        #(A + B) + #(sumsetStabilizer (A + B)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro A B hA hB hN
    set H := sumsetStabilizer (A + B)
    have hABne : (A + B).Nonempty := hA.add hB
    have hK : IsFinAddSubgrp H := isFinAddSubgrp_sumsetStabilizer hABne
    have hABH : (A + B) + H = A + B := (sumsetStabilizer_add_eq hABne).left
    have hHne : H.Nonempty := ⟨0, hK.left⟩
    have hsum_eq : (A + H) + (B + H) = A + B := by
      calc
        (A + H) + (B + H) = (A + B) + (H + H) := by abel
        _ = (A + B) + H := by rw [add_self_of_isFinAddSubgrp hK]
        _ = A + B := hABH
    have hstep := kneser_step_of_lt
      (fun hA₁ hB₁ hlt => ihN _ hlt hA₁ hB₁ rfl)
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
  have h0 : 0 ∈ sumsetStabilizer (A + B) :=
    (isFinAddSubgrp_sumsetStabilizer (hA.add hB)).left
  exact (Nat.add_le_add (card_le_card (subset_add_left A h0))
    (card_le_card (subset_add_left B h0))).trans (kneser_add_le hA hB)

/-- Whenever `#(A + B) + 1 < #A + #B` for nonempty `A, B`, the sumset `A + B` has a nontrivial
periodic stabilizer of cardinality at least `2`. -/
theorem two_le_card_sumsetStabilizer_of_lt {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (hlt : #(A + B) + 1 < #A + #B) :
    2 ≤ #(sumsetStabilizer (A + B)) := by
  have hk := kneser_card_add_le hA hB
  omega

private theorem sum_fin_nonempty {G : Type u} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} {A : Fin k → Finset G}, (∀ i : Fin k, (A i).Nonempty) →
      (∑ i : Fin k, A i).Nonempty
  | 0, _, _ => by simp only [univ_eq_empty, sum_empty]; exact singleton_nonempty 0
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
    calc
      ((∑ i : Fin (m + 1), A i.castSucc) + H) + (A (Fin.last (m + 1)) + H)
        = ((∑ i : Fin (m + 1), A i.castSucc) + A (Fin.last (m + 1))) + (H + H) := by abel
      _ = ((∑ i : Fin (m + 1), A i.castSucc) + A (Fin.last (m + 1))) + H := by rw [hH]

private theorem kneser_sum_finset_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ {A : Fin (m + 1) → Finset G}, (∀ i : Fin (m + 1), (A i).Nonempty) →
      (∑ i : Fin (m + 1), #(A i + sumsetStabilizer (∑ j : Fin (m + 1), A j))) ≤
        #(∑ j : Fin (m + 1), A j) + m * #(sumsetStabilizer (∑ j : Fin (m + 1), A j))
  | 0, A, hA => by
    rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add, zero_mul, add_zero]
    have hsum1 : (∑ j : Fin (0 + 1), A j) = A (Fin.last 0) := by
      rw [Fin.sum_univ_castSucc (n := 0), Fin.sum_univ_zero, zero_add]
    rw [hsum1, (sumsetStabilizer_add_eq (hA (Fin.last 0))).left]
  | m + 1, A, hA => by
    set S := ∑ j : Fin (m + 2), A j
    set H := sumsetStabilizer S
    have hSne : S.Nonempty := sum_fin_nonempty hA
    have hHgrp : IsFinAddSubgrp H := isFinAddSubgrp_sumsetStabilizer hSne
    have hHH : H + H = H := add_self_of_isFinAddSubgrp hHgrp
    have hHne : H.Nonempty := ⟨0, hHgrp.left⟩
    set B : Fin (m + 2) → Finset G := fun i => A i + H
    have hBne : ∀ i : Fin (m + 2), (B i).Nonempty := fun i => (hA i).add hHne
    have hBH : ∀ i : Fin (m + 2), B i + H = B i := fun i => by
      dsimp only [B]
      rw [add_assoc, hHH]
    set T' := ∑ j : Fin (m + 1), B j.castSucc
    have hT'ne : T'.Nonempty := sum_fin_nonempty fun j => hBne j.castSucc
    have hT'_eq : T' = (∑ j : Fin (m + 1), A j.castSucc) + H :=
      sum_fin_add_const_of_add_self hHH (fun j => A j.castSucc)
    have hT'H : T' + H = T' := by rw [hT'_eq, add_assoc, hHH]
    have hT'B_eq : T' + B (Fin.last (m + 1)) = S := by
      have hSsplit : S = (∑ j : Fin (m + 1), A j.castSucc) + A (Fin.last (m + 1)) :=
        Fin.sum_univ_castSucc A
      calc
        T' + B (Fin.last (m + 1))
          = ((∑ j : Fin (m + 1), A j.castSucc) + H) + (A (Fin.last (m + 1)) + H) := by
            rw [hT'_eq]
        _ = ((∑ j : Fin (m + 1), A j.castSucc) + A (Fin.last (m + 1))) + (H + H) := by abel
        _ = S + H := by rw [← hSsplit, hHH]
        _ = S := (sumsetStabilizer_add_eq hSne).left
    have hstab_T' : sumsetStabilizer T' = H := by
      ext g
      rw [mem_sumsetStabilizer_iff hT'ne, mem_sumsetStabilizer_iff hSne]
      refine ⟨fun hg s hs => ?_, fun hg t ht => ?_⟩
      · have hs' : s ∈ T' + B (Fin.last (m + 1)) := hT'B_eq.symm ▸ hs
        obtain ⟨t, ht, b, hb, rfl⟩ := mem_add.mp hs'
        exact hT'B_eq ▸ mem_add.mpr ⟨g + t, hg t ht, b, hb, add_assoc g t b⟩
      · rw [add_comm g t]
        exact (add_eq_left_iff_of_zero_mem hHgrp.left).mp hT'H t ht g
          ((mem_sumsetStabilizer_iff hSne).mpr hg)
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
    (isFinAddSubgrp_sumsetStabilizer (sum_fin_nonempty hA)).left
  have hle : (∑ i : Fin (m + 1), #(A i)) ≤
      ∑ i : Fin (m + 1), #(A i + sumsetStabilizer (∑ j : Fin (m + 1), A j)) :=
    Finset.sum_le_sum fun i _ => card_le_card (subset_add_left (A i) h0)
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub]
  exact ⟨hmain, hle.trans hmain⟩

/-! ### Part 2. Unit-Exact Composite Coset-AP Sharpness & Non-Abelian `S₃` / `S₄` Failures -/

private def cosetAP (q d k : ℕ) : Finset (ZMod (q * d)) :=
  (Finset.range k ×ˢ Finset.range d).image fun p => ((p.fst + p.snd * q : ℕ) : ZMod (q * d))

private theorem val_add_mod_left_zmod {q d : ℕ} [NeZero (q * d)] (x y : ZMod (q * d)) :
    (x + y).val % q = (x.val % q + y.val % q) % q := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right q d), Nat.add_mod]

private theorem card_cosetAP {q d k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q) :
    #(cosetAP q d k) = k * d := by
  have hqpos : 0 < q := by omega
  rw [cosetAP, card_image_of_injOn, card_product, card_range, card_range]
  intro p₁ hp₁ p₂ hp₂ heq
  rcases mem_product.mp hp₁ with ⟨hi₁, ht₁⟩
  rcases mem_product.mp hp₂ with ⟨hi₂, ht₂⟩
  rw [mem_range] at hi₁ ht₁ hi₂ ht₂
  have hlt₁ : p₁.fst + p₁.snd * q < q * d := by
    calc
      p₁.fst + p₁.snd * q < q + p₁.snd * q := Nat.add_lt_add_right (lt_of_lt_of_le hi₁ hk) _
      _ = (p₁.snd + 1) * q := by ring
      _ ≤ d * q := Nat.mul_le_mul_right q ht₁
      _ = q * d := Nat.mul_comm d q
  have hlt₂ : p₂.fst + p₂.snd * q < q * d := by
    calc
      p₂.fst + p₂.snd * q < q + p₂.snd * q := Nat.add_lt_add_right (lt_of_lt_of_le hi₂ hk) _
      _ = (p₂.snd + 1) * q := by ring
      _ ≤ d * q := Nat.mul_le_mul_right q ht₂
      _ = q * d := Nat.mul_comm d q
  have hnat : p₁.fst + p₁.snd * q = p₂.fst + p₂.snd * q := by
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
  have hfst : p₁.fst = p₂.fst := by
    have hm := congrArg (· % q) hnat
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi₁ hk),
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi₂ hk)] at hm
  have hsnd : p₁.snd = p₂.snd := by
    have hdiv := congrArg (· / q) hnat
    rwa [Nat.add_mul_div_right _ _ hqpos, Nat.add_mul_div_right _ _ hqpos,
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hi₁ hk)),
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hi₂ hk)),
      zero_add, zero_add] at hdiv
  exact Prod.ext hfst hsnd

private theorem mem_cosetAP_iff {q d k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q)
    [NeZero (q * d)] (x : ZMod (q * d)) :
    x ∈ cosetAP q d k ↔ x.val % q < k := by
  have hqpos : 0 < q := by omega
  rw [cosetAP, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rcases mem_product.mp hp with ⟨hi, ht⟩
    rw [mem_range] at hi ht
    have hlt : p.fst + p.snd * q < q * d := by
      calc
        p.fst + p.snd * q < q + p.snd * q := Nat.add_lt_add_right (lt_of_lt_of_le hi hk) _
        _ = (p.snd + 1) * q := by ring
        _ ≤ d * q := Nat.mul_le_mul_right q ht
        _ = q * d := Nat.mul_comm d q
    rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hi hk)]
    exact hi
  · intro hxmod
    refine ⟨(x.val % q, x.val / q), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_range.mpr hxmod, mem_range.mpr ?_⟩
      exact (Nat.div_lt_iff_lt_mul hqpos).mpr (Nat.mul_comm q d ▸ ZMod.val_lt x)
    · dsimp only
      have hdiv : x.val % q + (x.val / q) * q = x.val := by
        rw [Nat.mul_comm (x.val / q) q, Nat.mod_add_div]
      rw [hdiv, ZMod.natCast_zmod_val]

private theorem natCast_mem_cosetAP {q d m j : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm : m ≤ q) (hj : j < m) [NeZero (q * d)] :
    ((j : ZMod (q * d)).val % q = j) ∧ ((j : ZMod (q * d)) ∈ cosetAP q d m) := by
  have hj_qd : j < q * d := lt_of_lt_of_le (lt_of_lt_of_le hj hm)
    (Nat.le_mul_of_pos_right q (by omega))
  have hval : (j : ZMod (q * d)).val % q = j := by
    rw [ZMod.val_natCast_of_lt hj_qd, Nat.mod_eq_of_lt (lt_of_lt_of_le hj hm)]
  exact ⟨hval, (mem_cosetAP_iff hq hm (j : ZMod (q * d))).mpr (by omega)⟩

private theorem cosetAP_add {q d r s : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ q + 1) :
    cosetAP q d r + cosetAP q d s = cosetAP q d (r + s - 1) := by
  have : NeZero (q * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  have hrq : r ≤ q := by omega
  have hsq : s ≤ q := by omega
  have hrsq : r + s - 1 ≤ q := by omega
  ext x
  rw [mem_add, mem_cosetAP_iff hq hrsq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hamod := (mem_cosetAP_iff hq hrq a).mp ha
    have hbmod := (mem_cosetAP_iff hq hsq b).mp hb
    rw [val_add_mod_left_zmod, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hxmod
    set u := x.val % q
    set i := min u (r - 1)
    have hi_r : i < r := by omega
    set a : ZMod (q * d) := (i : ZMod (q * d))
    have ⟨haval, ha⟩ : a.val % q = i ∧ a ∈ cosetAP q d r :=
      natCast_mem_cosetAP hq hd hrq hi_r
    refine ⟨a, ha, x - a, ?_, add_sub_cancel a x⟩
    rw [mem_cosetAP_iff hq hsq]
    have hsum : (a + (x - a)).val % q = u := by
      rw [add_sub_cancel]
    rw [val_add_mod_left_zmod, haval] at hsum
    have hb_lt_q : (x - a).val % q < q := Nat.mod_lt _ (by omega)
    have hi_le_u : i ≤ u := Nat.min_le_left u (r - 1)
    have hbmod_eq : (x - a).val % q = u - i := by
      by_cases hwrap : i + (x - a).val % q < q
      · rw [Nat.mod_eq_of_lt hwrap] at hsum
        omega
      · have hwrap' : (i + (x - a).val % q) % q = i + (x - a).val % q - q := by
          have hsub_lt : i + (x - a).val % q - q < q := by omega
          have heq : i + (x - a).val % q = (i + (x - a).val % q - q) + 1 * q := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
        rw [hwrap'] at hsum
        omega
    omega

private theorem sumsetStabilizer_cosetAP {q d m : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm₁ : 1 ≤ m) (hmq : m < q) :
    sumsetStabilizer (cosetAP q d m) = cosetAP q d 1 := by
  have : NeZero (q * d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  have hml : m ≤ q := by omega
  have h1q : 1 ≤ q := by omega
  have hne : (cosetAP q d m).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_cosetAP hq hml]
    exact Nat.mul_pos (by omega) (by omega)
  ext g
  rw [mem_sumsetStabilizer_iff hne, mem_cosetAP_iff hq h1q]
  refine ⟨?_, ?_⟩
  · intro hg
    by_contra hgnz
    set c := g.val % q
    have hc_lt : c < q := Nat.mod_lt _ (by omega)
    set j := min (m - 1) (q - 1 - c)
    have hj_lt_m : j < m := by omega
    set x : ZMod (q * d) := (j : ZMod (q * d))
    have ⟨hxval, hxmem⟩ : x.val % q = j ∧ x ∈ cosetAP q d m :=
      natCast_mem_cosetAP hq hd hml hj_lt_m
    have hgx := (mem_cosetAP_iff hq hml (g + x)).mp (hg x hxmem)
    rw [val_add_mod_left_zmod, hxval] at hgx
    have hcj_lt_q : c + j < q := by omega
    rw [Nat.mod_eq_of_lt hcj_lt_q] at hgx
    omega
  · intro hg0 x hx
    rw [mem_cosetAP_iff hq hml] at hx ⊢
    have hg0' : g.val % q = 0 := by omega
    rw [val_add_mod_left_zmod, hg0', zero_add, Nat.mod_mod]
    exact hx

/-- Unit-exact attainment of Kneser's inequality (and strict `d - 1` failure of Cauchy–Davenport)
by unions of cosets of the order-`d` subgroup of `ZMod (q * d)` for all `d ≥ 2`, `r, s ≥ 1`, and
`r + s ≤ q`. -/
theorem exists_kneser_coset_ap_eq_zmod {q d r s : ℕ} (hd : 2 ≤ d)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s ≤ q) :
    ∃ A B : Finset (ZMod (q * d)),
      #A = r * d ∧ #B = s * d ∧ #(A + B) = (r + s - 1) * d ∧
      #(sumsetStabilizer (A + B)) = d ∧
      #(A + sumsetStabilizer (A + B)) + #(B + sumsetStabilizer (A + B)) =
        #(A + B) + #(sumsetStabilizer (A + B)) ∧
      #(A + B) + 1 < #A + #B := by
  have hq : 2 ≤ q := by omega
  have hadd := cosetAP_add hq hd hr hs (by omega)
  have hsplit : (r + s - 1) * d + d = r * d + s * d := by
    rw [show (r + s - 1) * d + d = (r + s - 1 + 1) * d by ring,
      Nat.sub_add_cancel (by omega), Nat.add_mul]
  refine ⟨cosetAP q d r, cosetAP q d s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact card_cosetAP hq (by omega)
  · exact card_cosetAP hq (by omega)
  · rw [hadd]
    exact card_cosetAP hq (by omega)
  · rw [hadd, sumsetStabilizer_cosetAP hq hd (by omega) (by omega),
      card_cosetAP hq (by omega), one_mul]
  · rw [hadd, sumsetStabilizer_cosetAP hq hd (by omega) (by omega),
      cosetAP_add hq hd hr (le_refl 1) (by omega),
      cosetAP_add hq hd hs (le_refl 1) (by omega),
      Nat.add_sub_cancel, Nat.add_sub_cancel,
      card_cosetAP hq (by omega), card_cosetAP hq (by omega),
      card_cosetAP hq (by omega), card_cosetAP hq (by omega), one_mul]
    exact hsplit.symm
  · rw [hadd, card_cosetAP hq (by omega), card_cosetAP hq (by omega),
      card_cosetAP hq (by omega)]
    omega

/-- Non-abelian failure in `S₃ = Equiv.Perm (Fin 3)` (order `6`): both two-sided stabilizer Kneser
(`4 + 1 < 2 + 4`) and right-coset expansion by the left stabilizer `HL` (`4 + 2 < 2 + 6`) fail. -/
theorem exists_nonabelian_twoSided_kneser_failure_perm3 :
    ∃ A B : Finset (Equiv.Perm (Fin 3)),
      A.Nonempty ∧ B.Nonempty ∧
      let HL := univ.filter fun g : Equiv.Perm (Fin 3) => ∀ s ∈ A * B, g * s ∈ A * B
      let H2 := univ.filter fun g : Equiv.Perm (Fin 3) =>
        (∀ s ∈ A * B, g * s ∈ A * B) ∧ (∀ s ∈ A * B, s * g ∈ A * B)
      #H2 = 1 ∧ #(A * B) + #H2 < #A + #B ∧ #(A * B) + #HL < #(A * HL) + #(B * HL) := by
  refine ⟨{1, Equiv.swap 0 1}, univ.filter fun σ : Equiv.Perm (Fin 3) => σ 0 ≠ 2, ?_⟩
  decide

/-- Non-abelian failure of single-sided Kneser in `S₄ = Equiv.Perm (Fin 4)` (order `24`): there
exist nonempty `A, B` with trivial left stabilizer `#HL = 1` yet `#(A * B) + #HL < #A + #B`
(`6 + 1 < 6 + 2`), and symmetrically with trivial right stabilizer `#HR = 1`. -/
theorem exists_nonabelian_left_right_kneser_failure_perm4 :
    (∃ A B : Finset (Equiv.Perm (Fin 4)),
      A.Nonempty ∧ B.Nonempty ∧
      #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, g * s ∈ A * B} = 1 ∧
      #(A * B) + #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, g * s ∈ A * B} < #A + #B) ∧
    (∃ A B : Finset (Equiv.Perm (Fin 4)),
      A.Nonempty ∧ B.Nonempty ∧
      #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, s * g ∈ A * B} = 1 ∧
      #(A * B) + #{g : Equiv.Perm (Fin 4) | ∀ s ∈ A * B, s * g ∈ A * B} < #A + #B) := by
  let A₀ : Finset (Equiv.Perm (Fin 4)) :=
    univ.filter fun σ =>
      (σ 2 = 1 ∧ σ 3 = 0) ∨ (σ 2 = 0 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 3)
  let B₀ : Finset (Equiv.Perm (Fin 4)) := {1, Equiv.swap 0 1}
  have hB₀_card : #B₀ = 2 := card_pair (by decide)
  have hB₀_ne : B₀.Nonempty := ⟨1, mem_insert_self _ _⟩
  have hA₀B₀ : A₀ * B₀ = A₀ := by
    refine Subset.antisymm ?_ fun σ hσ => mem_mul.mpr ⟨σ, hσ, 1, mem_insert_self _ _, mul_one σ⟩
    intro x hx
    obtain ⟨σ, hσ, τ, hτ, rfl⟩ := mem_mul.mp hx
    have hτ23 : τ 2 = 2 ∧ τ 3 = 3 :=
      (mem_insert.mp hτ).elim (fun h => h ▸ ⟨rfl, rfl⟩) fun h => mem_singleton.mp h ▸ by decide
    simpa only [A₀, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, hτ23.1, hτ23.2] using hσ
  let p10 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let p02 : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 0 2
  have hp10v : p10 2 = 1 ∧ p10 3 = 0 := by decide
  have hp02v : p02 2 = 0 ∧ p02 3 = 2 := by decide
  have hp10 : p10 ∈ A₀ := mem_filter.mpr ⟨mem_univ _, Or.inl hp10v⟩
  have hp02 : p02 ∈ A₀ := mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl hp02v)⟩
  have hp1 : (1 : Equiv.Perm (Fin 4)) ∈ A₀ :=
    mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hA₀_ne : A₀.Nonempty := ⟨1, hp1⟩
  have hHL : univ.filter (fun g : Equiv.Perm (Fin 4) => ∀ s ∈ A₀, g * s ∈ A₀) = {1} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hg => ?_, fun h => h ▸ fun s hs => by rwa [one_mul]⟩
    have h10 := (mem_filter.mp (hg p10 hp10)).right
    have h02 := (mem_filter.mp (hg p02 hp02)).right
    have h23 := (mem_filter.mp (hg 1 hp1)).right
    simp only [Equiv.Perm.mul_apply, hp10v.1, hp10v.2] at h10
    simp only [Equiv.Perm.mul_apply, hp02v.1, hp02v.2] at h02
    simp only [mul_one] at h23
    have hvals : g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2 ∧ g 3 = 3 := by
      rcases h10 with ⟨h1, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
      · rcases h02 with ⟨h, _⟩ | ⟨_, h2⟩ | ⟨h, _⟩
        · exact absurd (h0.symm.trans h) (by decide)
        · rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h3⟩
          · exact absurd (h2.symm.trans h) (by decide)
          · exact absurd (h2.symm.trans h) (by decide)
          · exact ⟨h0, h1, h2, h3⟩
        · exact absurd (h0.symm.trans h) (by decide)
      · rcases h02 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2⟩
        · exact absurd (h0.symm.trans h) (by decide)
        · exact absurd (h0.symm.trans h) (by decide)
        · rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (h2.symm.trans h) (by decide)
      · rcases h02 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd (h0.symm.trans h) (by decide)
    exact Equiv.ext fun x => by
      fin_cases x
      exacts [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]
  have hB₀_inv : B₀.image (·⁻¹) = B₀ := by
    simp only [B₀, image_insert, image_singleton, inv_one, Equiv.swap_inv]
  have hBA : B₀ * A₀.image (·⁻¹) = A₀.image (·⁻¹) := by
    have hmul_inv : B₀.image (·⁻¹) * A₀.image (·⁻¹) = (A₀ * B₀).image (·⁻¹) := by
      ext x
      simp only [mem_mul, mem_image]
      refine ⟨fun ⟨_, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, h⟩ =>
          ⟨a * b, ⟨a, ha, b, hb, rfl⟩, h ▸ mul_inv_rev a b⟩,
        fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ =>
          ⟨b⁻¹, ⟨b, hb, rfl⟩, a⁻¹, ⟨a, ha, rfl⟩, h ▸ (mul_inv_rev a b).symm⟩⟩
    rw [← hB₀_inv, hmul_inv, hA₀B₀]
  have hHR : univ.filter (fun g : Equiv.Perm (Fin 4) =>
      ∀ s ∈ A₀.image (·⁻¹), s * g ∈ A₀.image (·⁻¹)) = {1} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hg => inv_eq_one.mp (mem_singleton.mp
        (hHL ▸ mem_filter.mpr ⟨mem_univ _, fun s hs => ?_⟩)),
      fun h => h ▸ fun s hs => by rwa [mul_one]⟩
    obtain ⟨t, ht, htg⟩ := mem_image.mp (hg s⁻¹ (mem_image_of_mem _ hs))
    exact (by simpa only [mul_inv_rev, inv_inv] using congrArg (·⁻¹) htg : t = g⁻¹ * s) ▸ ht
  refine ⟨⟨A₀, B₀, hA₀_ne, hB₀_ne, ?_, ?_⟩,
    ⟨B₀, A₀.image (·⁻¹), hB₀_ne, hA₀_ne.image _, ?_, ?_⟩⟩
  · rw [hA₀B₀, hHL, card_singleton]
  · rw [hA₀B₀, hHL, card_singleton, hB₀_card]
    omega
  · rw [hBA, hHR, card_singleton]
  · rw [hBA, hHR, card_singleton, hB₀_card]
    omega

/-! ### Part 3. Vosper's (1956) Complete Inverse Cauchy–Davenport Theorem in `ZMod p` -/

/-- `A` is an arithmetic progression in `G` with initial term `a₀` and common difference `d`. -/
@[expose] def IsFinsetAP {G : Type u} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) (a₀ d : G) : Prop :=
  A = (Finset.range #A).image fun i => a₀ + i • d

private theorem card_eq_one_of_isFinsetAP_zero {G : Type u} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {a₀ : G} (hA : A.Nonempty) (hAp : IsFinsetAP A a₀ 0) : #A = 1 := by
  have hsub : A ⊆ {a₀} := by
    rw [hAp]
    intro x hx
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx
    simp
  exact le_antisymm ((card_le_card hsub).trans_eq (card_singleton a₀)) hA.card_pos

private theorem sumsetStabilizer_eq_zero_zmod_of_lt {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hlt : #S < p) :
    sumsetStabilizer S = {0} := by
  have hp_prime : p.Prime := Fact.out
  set H := sumsetStabilizer S
  have hH : IsFinAddSubgrp H := isFinAddSubgrp_sumsetStabilizer hS
  have huniv_inv : (univ : Finset (ZMod p)) + H = univ :=
    (add_eq_left_iff_of_zero_mem hH.left).mpr fun _ _ _ _ => mem_univ _
  have hdvd_p : #H ∣ p := by
    have hd := card_dvd_of_add_eq_left hH #(univ : Finset (ZMod p)) rfl huniv_inv
    rwa [card_univ, ZMod.card p] at hd
  have hdvd_S : #H ∣ #S := (sumsetStabilizer_add_eq hS).right.left
  have hSpos : 0 < #S := Finset.card_pos.mpr hS
  have hH_le_S : #H ≤ #S := Nat.le_of_dvd hSpos hdvd_S
  rcases hp_prime.eq_one_or_self_of_dvd #H hdvd_p with h1 | hp_eq
  · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hH.left)
      (by rw [card_singleton]; omega)).symm
  · omega

private theorem ap_injOn_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {k : ℕ} (hk : k ≤ p) (a₀ : ZMod p) :
    Set.InjOn (fun i : ℕ => a₀ + i • d) (Finset.range k) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  intro i₁ hi₁ i₂ hi₂ heq
  rw [mem_coe, mem_range] at hi₁ hi₂
  have hmul : (i₁ : ZMod p) * d = (i₂ : ZMod p) * d := by
    simpa only [nsmul_eq_mul] using add_left_cancel heq
  have hcast : (i₁ : ZMod p) = (i₂ : ZMod p) := mul_right_cancel₀ hd hmul
  have hv := congrArg ZMod.val hcast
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
    have hij : i + j = k := by omega
    refine mem_add.mpr ⟨a₀ + i • d, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩,
      b₀ + j • d, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [← hij, add_nsmul]
    abel

/-- Exact sumset cardinality `#(A + B) = min p (#A + #B - 1)` for nonempty arithmetic progressions
`A, B : Finset (ZMod p)` sharing a common difference `d`. -/
theorem card_add_of_isFinsetAP_zmod {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {a₀ b₀ d : ZMod p} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAp : IsFinsetAP A a₀ d) (hBp : IsFinsetAP B b₀ d) :
    #(A + B) = min p (#A + #B - 1) := by
  have hr : 1 ≤ #A := Finset.card_pos.mpr hA
  have hs : 1 ≤ #B := Finset.card_pos.mpr hB
  set M := #A + #B - 1
  have hAB_eq : A + B = (Finset.range M).image fun k => (a₀ + b₀) + k • d := by
    conv_lhs => rw [hAp, hBp]
    exact ap_image_add_ap_image hr hs a₀ b₀ d
  rw [hAB_eq]
  by_cases hd : d = 0
  · subst hd
    have hA1 : #A = 1 := card_eq_one_of_isFinsetAP_zero hA hAp
    have hB1 : #B = 1 := card_eq_one_of_isFinsetAP_zero hB hBp
    have hM1 : M = 1 := by omega
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rw [hM1, Finset.range_one, image_singleton, zero_nsmul, add_zero, card_singleton]
    omega
  · by_cases hMp : M ≤ p
    · rw [card_ap_image_zmod hd hMp, Nat.min_eq_right hMp]
    · have hpM : p ≤ M := by omega
      have hsub : ((Finset.range p).image fun k => (a₀ + b₀) + k • d) ⊆
          (Finset.range M).image fun k => (a₀ + b₀) + k • d :=
        image_subset_image (Finset.range_subset_range.mpr hpM)
      have hge : p ≤ #((Finset.range M).image fun k => (a₀ + b₀) + k • d) :=
        (card_ap_image_zmod hd (le_refl p) (a₀ + b₀)).symm.le.trans (card_le_card hsub)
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
  have hp_pos : 0 < p := hp_prime.pos
  have hmiss_iff : ∀ z : ZMod p, z ∉ A + B ↔ B = univ \ A.image (fun a => z - a) := by
    intro z
    have himg_card : #(A.image fun a => z - a) = #A :=
      card_image_of_injective A (sub_right_injective)
    have hcomp_card : #(univ \ A.image fun a => z - a) = #B := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p, himg_card]
      omega
    refine ⟨fun hnot => ?_, fun hBeq hzAB => ?_⟩
    · have hBsub : B ⊆ univ \ A.image fun a => z - a := by
        intro b hb
        rw [mem_sdiff]
        refine ⟨mem_univ b, fun hmem => hnot ?_⟩
        obtain ⟨a, ha, hza⟩ := mem_image.mp hmem
        exact mem_add.mpr ⟨a, ha, b, hb, by rw [← hza, add_sub_cancel]⟩
      exact eq_of_subset_of_card_le hBsub (by rw [hcomp_card])
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp hzAB
      rw [hBeq, mem_sdiff] at hb
      exact hb.right (mem_image.mpr ⟨a, ha, by rw [← hab, add_sub_cancel_left]⟩)
  refine ⟨fun hcard => ?_, fun ⟨z, hBeq⟩ => ?_⟩
  · have hsdiff_pos : 0 < #(univ \ (A + B)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p, hcard]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
    exact ⟨z, (hmiss_iff z).mp (mem_sdiff.mp hz).right⟩
  · have hznot : z ∉ A + B := (hmiss_iff z).mpr hBeq
    have hsub : A + B ⊆ univ.erase z := by
      intro w hw
      exact mem_erase.mpr ⟨fun hwz => hznot (hwz ▸ hw), mem_univ w⟩
    have hle : #(A + B) ≤ p - 1 := by
      have hc := card_le_card hsub
      rwa [card_erase_of_mem (mem_univ z), card_univ, ZMod.card p] at hc
    have hge := ZMod.cauchy_davenport hp_prime hA hB
    rw [hsum, Nat.min_eq_right (by omega)] at hge
    omega

private theorem ap_range_univ_zmod {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    (a₀ : ZMod p) :
    ((Finset.range p).image fun i => a₀ + i • d) = univ :=
  eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ, ZMod.card p, card_ap_image_zmod hd (le_refl p) a₀])

private theorem range_card_subset_of_card_exit_le_one {Idx : Finset ℕ}
    (h0 : 0 ∈ Idx) (hexit : #(Idx.filter fun i => i + 1 ∉ Idx) ≤ 1) :
    Finset.range #Idx ⊆ Idx := by
  by_contra hnot
  have hne : (Finset.range #Idx \ Idx).Nonempty := sdiff_nonempty.mpr hnot
  set j := (Finset.range #Idx \ Idx).min' hne
  have hj_mem : j ∈ Finset.range #Idx \ Idx := min'_mem _ hne
  rcases mem_sdiff.mp hj_mem with ⟨hj_range, hj_not⟩
  rw [mem_range] at hj_range
  have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h => hj_not (h.symm ▸ h0)
  have hj1_Idx : j - 1 ∈ Idx := by_contra fun hj1_not => by
    have hle := min'_le (Finset.range #Idx \ Idx) (j - 1)
      (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hj1_not⟩)
    omega
  have hj1_Exit : j - 1 ∈ Idx.filter fun i => i + 1 ∉ Idx :=
    mem_filter.mpr ⟨hj1_Idx, by rwa [Nat.sub_add_cancel hj_pos]⟩
  set imax := Idx.max' ⟨0, h0⟩
  have himax_Exit : imax ∈ Idx.filter fun i => i + 1 ∉ Idx :=
    mem_filter.mpr ⟨max'_mem Idx ⟨0, h0⟩, fun h =>
      Nat.not_succ_le_self imax (le_max' Idx (imax + 1) h)⟩
  have hne_exit : j - 1 ≠ imax := fun heq => by
    have hsub : Idx ⊆ Finset.range j := fun t ht =>
      mem_range.mpr (Nat.lt_of_le_of_lt (le_max' Idx t ht) (by omega))
    have hc := card_le_card hsub
    rw [card_range] at hc
    omega
  have hpair : {j - 1, imax} ⊆ Idx.filter fun i => i + 1 ∉ Idx :=
    insert_subset hj1_Exit (singleton_subset_iff.mpr himax_Exit)
  have hc := card_le_card hpair
  rw [card_pair hne_exit] at hc
  omega

private theorem isFinsetAP_of_card_add_pair {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {d : ZMod p} (hS : S.Nonempty) (hSlt : #S < p) (hd : d ≠ 0)
    (hadd : #(S + {0, d}) ≤ #S + 1) :
    ∃ s₀ : ZMod p, IsFinsetAP S s₀ d := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsdiff_u : 0 < #(univ \ S) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hsdiff_u
  have hunot : u ∉ S := (mem_sdiff.mp hu).right
  obtain ⟨s_any, hs_any⟩ := hS
  obtain ⟨k_any, hk_any, huks⟩ := mem_image.mp (ap_range_univ_zmod hd u ▸ mem_univ s_any)
  set I := (Finset.range p).filter fun k => u + k • d ∈ S
  have hIne : I.Nonempty := ⟨k_any, mem_filter.mpr ⟨hk_any, huks.symm ▸ hs_any⟩⟩
  set m₀ := I.min' hIne
  have hm₀I : m₀ ∈ I := min'_mem I hIne
  rcases mem_filter.mp hm₀I with ⟨hm₀_lt, hs₀_mem⟩
  rw [mem_range] at hm₀_lt
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra hm₀0
    have hm₀z : m₀ = 0 := by omega
    rw [hm₀z, zero_nsmul, add_zero] at hs₀_mem
    exact hunot hs₀_mem
  set s₀ := u + m₀ • d
  have hs₀_prev_not : s₀ - d ∉ S := by
    have hprev_notI : m₀ - 1 ∉ I := fun hmem => by
      have hle := min'_le I (m₀ - 1) hmem
      omega
    have heq : s₀ - d = u + (m₀ - 1) • d := by
      dsimp only [s₀]
      conv_lhs => rw [← Nat.sub_add_cancel hm₀_pos]
      rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]
    exact fun hmem => hprev_notI (mem_filter.mpr ⟨mem_range.mpr (by omega), heq ▸ hmem⟩)
  let φ : ℕ → ZMod p := fun i => s₀ + i • d
  have hφ_inj : Set.InjOn φ (Finset.range p) := ap_injOn_zmod hd (le_refl p) s₀
  have hφ_univ : (Finset.range p).image φ = univ := ap_range_univ_zmod hd s₀
  set Idx := (Finset.range p).filter fun i => φ i ∈ S
  have hIdx_img : Idx.image φ = S := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).right
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp (hφ_univ.symm ▸ mem_univ x)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩, rfl⟩
  have hIdx_card : #Idx = #S := by
    rw [← hIdx_img, card_image_of_injOn (hφ_inj.mono (filter_subset _ _))]
  have h0_Idx : 0 ∈ Idx :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [φ, zero_nsmul, add_zero] using hs₀_mem⟩
  have hpred_not_Idx : p - 1 ∉ Idx := fun hp_mem => by
    have hφp_eq : φ (p - 1) = s₀ - d := by
      dsimp only [φ]
      rw [← add_sub_cancel_right (s₀ + (p - 1) • d) d, add_assoc, ← succ_nsmul,
        Nat.sub_add_cancel (by omega), nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, add_zero]
    exact hs₀_prev_not (hφp_eq ▸ (mem_filter.mp hp_mem).right)
  have hsdiff_le : #((S + {0, d}) \ S) ≤ 1 := by
    rw [card_sdiff_of_subset (subset_add_left S (mem_insert_self 0 {d}))]
    omega
  set Exit := Idx.filter fun i => i + 1 ∉ Idx
  have hExit_le : #Exit ≤ 1 := by
    have hlt_pred : ∀ {i : ℕ}, i ∈ Idx → i < p - 1 := fun {i} hi => by
      have hr := mem_range.mp (mem_filter.mp hi).left
      have hne : i ≠ p - 1 := fun h => hpred_not_Idx (h ▸ hi)
      omega
    have hmap : Exit.image (fun i => φ (i + 1)) ⊆ (S + {0, d}) \ S := fun y hy => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rcases mem_filter.mp hi with ⟨hiIdx, hi1_not⟩
      have hi_lt := hlt_pred hiIdx
      have hφi1_eq : φ (i + 1) = φ i + d := by
        dsimp only [φ]
        rw [succ_nsmul]
        abel
      refine mem_sdiff.mpr ⟨hφi1_eq ▸ mem_add.mpr ⟨φ i, (mem_filter.mp hiIdx).right, d,
        mem_insert.mpr (Or.inr (mem_singleton_self d)), rfl⟩, fun hmem =>
        hi1_not (mem_filter.mpr ⟨mem_range.mpr (by omega), hmem⟩)⟩
    have hinj : Set.InjOn (fun i => φ (i + 1)) Exit := fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 := hlt_pred (mem_filter.mp hi₁).left
      have h2 := hlt_pred (mem_filter.mp hi₂).left
      have h12 := hφ_inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq
      omega
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hmap).trans hsdiff_le
  have hsub_range : Finset.range #S ⊆ Idx :=
    hIdx_card ▸ range_card_subset_of_card_exit_le_one h0_Idx hExit_le
  have hIdx_eq : Idx = Finset.range #S :=
    (eq_of_subset_of_card_le hsub_range (by rw [hIdx_card, card_range])).symm
  refine ⟨s₀, ?_⟩
  rw [IsFinsetAP, ← hIdx_eq, hIdx_img]

private theorem isFinsetAP_sdiff_univ_zmod {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {s₀ d : ZMod p} (hd : d ≠ 0) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (univ \ S) (s₀ + #S • d) d := by
  have hSle : #S ≤ p := by simpa only [ZMod.card p] using card_le_univ S
  have hsdiff_card : #(univ \ S) = p - #S := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, ZMod.card p]
  set T := (Finset.range (p - #S)).image fun j => (s₀ + #S • d) + j • d
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro x hxS hxT
    rw [hAp] at hxS
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hxS
    obtain ⟨j, hj, heq⟩ := mem_image.mp hxT
    rw [mem_range] at hi hj
    have heq' : s₀ + (#S + j) • d = s₀ + i • d := by
      rw [add_nsmul, ← add_assoc]
      exact heq
    have hinj := ap_injOn_zmod hd (le_refl p) s₀
      (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq'
    omega
  have hTcard : #T = p - #S := card_ap_image_zmod hd (by omega) _
  have hunion : S ∪ T = univ :=
    eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ, ZMod.card p, card_union_of_disjoint hdisj, hTcard]; omega)
  have hsdiff_eq : univ \ S = T := by
    ext x
    rw [← hunion, mem_sdiff, mem_union]
    exact ⟨fun ⟨hu, hnotS⟩ => hu.resolve_left hnotS,
      fun hxT => ⟨Or.inr hxT, disjoint_right.mp hdisj hxT⟩⟩
  rw [IsFinsetAP, hsdiff_card, hsdiff_eq]

private theorem isFinsetAP_image_neg {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (hS : S.Nonempty) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP (S.image Neg.neg) (-(s₀ + (#S - 1) • d)) d := by
  have hkpos : 1 ≤ #S := Finset.card_pos.mpr hS
  have hcard : #(S.image Neg.neg) = #S := card_image_of_injective S neg_injective
  rw [IsFinsetAP, hcard]
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hAp] at hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi
    refine mem_image.mpr ⟨#S - 1 - i, mem_range.mpr (by omega), ?_⟩
    have hsplit : (#S - 1) • d = (#S - 1 - i) • d + i • d := by
      rw [← add_nsmul]
      congr 1
      omega
    rw [hsplit]
    abel
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hj
    set m := #S with hm
    have hj_lt : m - 1 - j < m := by omega
    have hyS : s₀ + (m - 1 - j) • d ∈ S := by
      rw [hAp, ← hm]
      exact mem_image.mpr ⟨m - 1 - j, mem_range.mpr hj_lt, rfl⟩
    refine mem_image.mpr ⟨s₀ + (m - 1 - j) • d, hyS, ?_⟩
    have hsplit : (m - 1) • d = (m - 1 - j) • d + j • d := by
      rw [← add_nsmul]
      congr 1
      omega
    rw [hsplit]
    abel

private theorem isFinsetAP_singleton_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} {s₀ d : G} (x : G) (hAp : IsFinsetAP S s₀ d) :
    IsFinsetAP ({x} + S) (x + s₀) d := by
  rw [IsFinsetAP, card_singleton_add]
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := by simpa only [mem_add, mem_singleton, exists_eq_left] using hy
    rw [hAp] at hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨i, hi, by abel⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    refine mem_add.mpr ⟨x, mem_singleton_self x, s₀ + i • d, ?_, by abel⟩
    rw [hAp]
    exact mem_image.mpr ⟨i, hi, rfl⟩

private theorem isFinsetAP_of_add_isFinsetAP_eq_zmod {p : ℕ} [Fact p.Prime]
    {A C : Finset (ZMod p)} {c₀ d : ZMod p} (hA : A.Nonempty) (hC : 2 ≤ #C) (hd : d ≠ 0)
    (hApC : IsFinsetAP C c₀ d) (hAC_lt : #(A + C) < p) (hAC_eq : #(A + C) = #A + #C - 1) :
    ∃ a₀ : ZMod p, IsFinsetAP A a₀ d := by
  set C' := (Finset.range (#C - 1)).image fun j => c₀ + j • d
  have hpair_eq : ({0, d} : Finset (ZMod p)) =
      (Finset.range 2).image fun i => (0 : ZMod p) + i • d := by
    have hr2 : Finset.range 2 = {0, 1} := by decide
    rw [hr2, image_insert, image_singleton, zero_nsmul, one_nsmul, add_zero, zero_add]
  have hsumC : ({0, d} : Finset (ZMod p)) + C' = C := by
    rw [hpair_eq]
    have heq := ap_image_add_ap_image (r := 2) (s := #C - 1) (by omega) (by omega) (0 : ZMod p) c₀ d
    have hlen : 2 + (#C - 1) - 1 = #C := by omega
    rw [zero_add, hlen] at heq
    exact heq.trans hApC.symm
  have hC'_le_p : #C - 1 ≤ p := by
    have hCle : #C ≤ p := by simpa only [ZMod.card p] using card_le_univ C
    omega
  have hC'_card : #C' = #C - 1 := card_ap_image_zmod hd hC'_le_p c₀
  have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  have hpair_ne : ({0, d} : Finset (ZMod p)).Nonempty := ⟨0, mem_insert_self 0 {d}⟩
  have hassoc : (A + {0, d}) + C' = A + C := by rw [add_assoc, hsumC]
  have hcd := ZMod.cauchy_davenport Fact.out (hA.add hpair_ne) hC'_ne
  rw [hassoc, hC'_card] at hcd
  have hA_lt_p : #A < p := by omega
  have hadd_le : #(A + {0, d}) ≤ #A + 1 := by omega
  exact isFinsetAP_of_card_add_pair hA hA_lt_p hd hadd_le

private theorem vosper_of_sumset_isFinsetAP {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {s₀ d : ZMod p} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2)
    (heq : #(A + B) = #A + #B - 1) (hd : d ≠ 0) (hApS : IsFinsetAP (A + B) s₀ d) :
    (∃ a₀ : ZMod p, IsFinsetAP A a₀ d) ∧ (∃ b₀ : ZMod p, IsFinsetAP B b₀ d) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  set U := univ \ (A + B)
  have hU_card : #U = p - #(A + B) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p]
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hU_ap : IsFinsetAP U (s₀ + #(A + B) • d) d := isFinsetAP_sdiff_univ_zmod hd hApS
  set C := U.image Neg.neg
  have hC_card : #C = #U := card_image_of_injective U neg_injective
  have hC_ge2 : 2 ≤ #C := by omega
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hC_ap : IsFinsetAP C (-(s₀ + #(A + B) • d + (#U - 1) • d)) d :=
    isFinsetAP_image_neg hU_ne hU_ap
  have hhalf : ∀ {X Y : Finset (ZMod p)}, X.Nonempty → 2 ≤ #Y → X + Y = A + B →
      #X + #Y - 1 = #(A + B) → ∃ x₀ : ZMod p, IsFinsetAP X x₀ d := by
    intro X Y hXne hY2 hXY heqXY
    have hdisj : Disjoint (X + C) (Y.image Neg.neg) := by
      rw [disjoint_left]
      intro w hwXC hwY
      obtain ⟨x, hx, c, hc, rfl⟩ := mem_add.mp hwXC
      obtain ⟨u, huU, rfl⟩ := mem_image.mp hc
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hwY
      have hu_eq : u = x + y := by
        calc
          u = -(-y - x) := by
            have h1 : -u = -y - x := eq_sub_iff_add_eq'.mpr hxy.symm
            rw [← neg_neg u, h1]
          _ = x + y := by abel
      have huAB : u ∈ A + B := hXY ▸ hu_eq ▸ mem_add.mpr ⟨x, hx, y, hy, rfl⟩
      exact (mem_sdiff.mp huU).right huAB
    have hYneg_card : #(Y.image Neg.neg) = #Y := card_image_of_injective Y neg_injective
    have hXC_ub : #(X + C) + #Y ≤ p := by
      rw [← hYneg_card, ← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (ZMod.card p)
    have hXC_cd := ZMod.cauchy_davenport hp_prime hXne hC_ne
    have hXC_lt : #(X + C) < p := by omega
    have hXC_eq : #(X + C) = #X + #C - 1 := by omega
    exact isFinsetAP_of_add_isFinsetAP_eq_zmod hXne hC_ge2 hd hC_ap hXC_lt hXC_eq
  exact ⟨hhalf hAne hB rfl heq.symm, hhalf hBne hA (add_comm B A) (by omega)⟩

private theorem vosper_sumset_ap_aux {p : ℕ} [Fact p.Prime] :
    ∀ m : ℕ, ∀ {A B : Finset (ZMod p)}, 2 ≤ #A → #B = m → 2 ≤ m →
      #(A + B) ≤ p - 2 → #(A + B) = #A + #B - 1 →
      ∃ s₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP (A + B) s₀ d := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B hA hm hm2 hAB hcard_eq
    have hp_prime : p.Prime := Fact.out
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    rcases eq_or_lt_of_le hm2 with hm_eq2 | hm_gt2
    · obtain ⟨b₁, b₂, hbne, hBpair⟩ := Finset.card_eq_two.mp (hm.trans hm_eq2.symm)
      set d := b₂ - b₁
      have hd : d ≠ 0 := sub_ne_zero.mpr hbne.symm
      have hB_shift : B = {b₁} + {0, d} := by
        rw [hBpair]
        ext x
        simp [mem_add, d, eq_comm]
      have hAB_shift : A + B = {b₁} + (A + {0, d}) := by
        rw [hB_shift]
        abel
      have hadd_card : #(A + {0, d}) = #A + 1 := by
        have hc : #(A + B) = #(A + {0, d}) := by rw [hAB_shift, card_singleton_add]
        omega
      obtain ⟨a₀, hApA⟩ := isFinsetAP_of_card_add_pair hAne (by omega) hd (by omega)
      have hB_img : B = (Finset.range 2).image fun j => b₁ + j • d := by
        rw [hBpair, show Finset.range 2 = {0, 1} by decide, image_insert, image_singleton]
        simp [d]
      refine ⟨a₀ + b₁, d, hd, ?_⟩
      rw [IsFinsetAP, hcard_eq, hm, ← hm_eq2]
      conv_lhs => rw [hApA, hB_img]
      exact ap_image_add_ap_image (r := #A) (s := 2) (by omega) (by decide) a₀ b₁ d
    · obtain ⟨b₀, hb₀⟩ := hBne
      set B₁ := {-b₀} + B
      have h0B₁ : (0 : ZMod p) ∈ B₁ :=
        mem_add.mpr ⟨-b₀, mem_singleton_self _, b₀, hb₀, neg_add_cancel b₀⟩
      have hB₁_card : #B₁ = m := (card_singleton_add (-b₀) B).trans hm
      have hAB₁_eq : A + B₁ = {-b₀} + (A + B) := by
        dsimp only [B₁]
        abel
      have hAB₁_card : #(A + B₁) = #(A + B) := by rw [hAB₁_eq, card_singleton_add]
      suffices hB₁_ap : ∃ s₁ d : ZMod p, d ≠ 0 ∧ IsFinsetAP (A + B₁) s₁ d by
        obtain ⟨s₁, d, hd, hAp₁⟩ := hB₁_ap
        have hback : A + B = {b₀} + (A + B₁) := by
          rw [hAB₁_eq, ← add_assoc, singleton_add_singleton, add_neg_cancel,
            singleton_zero, zero_add]
        exact ⟨b₀ + s₁, d, hd, hback ▸ isFinsetAP_singleton_add b₀ hAp₁⟩
      let B' : ZMod p → Finset (ZMod p) := fun e => B₁ ∩ ({-e} + A)
      by_cases hmid : ∃ e ∈ A, 2 ≤ #(B' e) ∧ #(B' e) < m
      · obtain ⟨e, _, he2, helt⟩ := hmid
        set A_e := A ∪ ({e} + B₁)
        have hsum_e : #A_e + #(B' e) = #A + #B₁ := by
          simpa only [A_e, B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
            using Finset.addDysonETransform.card e (A, B₁)
        have hsub_e : A_e + B' e ⊆ A + B₁ := by
          simpa only [A_e, B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
            using Finset.addDysonETransform.subset e (A, B₁)
        have hAe2 : 2 ≤ #A_e := hA.trans (card_le_card subset_union_left)
        have hle_e : #(A_e + B' e) ≤ #(A + B₁) := card_le_card hsub_e
        have hcd_e := ZMod.cauchy_davenport hp_prime
          (Finset.card_pos.mp (by omega) : A_e.Nonempty)
          (Finset.card_pos.mp (by omega) : (B' e).Nonempty)
        have heq_set_e : A_e + B' e = A + B₁ := eq_of_subset_of_card_le hsub_e (by omega)
        obtain ⟨s₁, d, hd, hAp_e⟩ := ih #(B' e) helt hAe2 rfl he2 (by omega) (by omega)
        exact ⟨s₁, d, hd, heq_set_e ▸ hAp_e⟩
      · exfalso
        push Not at hmid
        set A₀ := A.filter fun e => {e} + B₁ ⊆ A
        have h0_Be : ∀ e ∈ A, (0 : ZMod p) ∈ B' e := fun e he =>
          mem_inter.mpr ⟨h0B₁, mem_add.mpr ⟨-e, mem_singleton_self _, e, he, neg_add_cancel e⟩⟩
        have hBe_dichot : ∀ e ∈ A \ A₀, B' e = {0} := fun e he => by
          rcases mem_sdiff.mp he with ⟨heA, henotA₀⟩
          have hBe_lt : #(B' e) < m := hB₁_card ▸ card_lt_card
            ⟨inter_subset_left, fun hsub => henotA₀ <| mem_filter.mpr
              ⟨heA, singleton_add_subset_iff.mpr (hsub.trans inter_subset_right)⟩⟩
          have hle1 : #(B' e) ≤ 1 := by_contra fun hge2 =>
            not_lt.mpr (hmid e heA (by omega)) hBe_lt
          exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (h0_Be e heA))
            (card_singleton (0 : ZMod p) ▸ hle1)).symm
        have hAsdiff_ne : (A \ A₀).Nonempty := by_contra fun hemp => by
          have hAsubA₀ : A ⊆ A₀ := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hemp)
          have hAB₁_sub : A + B₁ ⊆ A := fun x hx => by
            obtain ⟨a, haA, b, hbB₁, rfl⟩ := mem_add.mp hx
            exact (mem_filter.mp (hAsubA₀ haA)).right
              (mem_add.mpr ⟨a, mem_singleton_self a, b, hbB₁, rfl⟩)
          have hleA : #(A + B₁) ≤ #A := card_le_card hAB₁_sub
          omega
        set Bpos := B₁.erase 0
        have hBpos_card : #Bpos = m - 1 := by rw [card_erase_of_mem h0B₁, hB₁_card]
        have hAB₁_sdiff_card : #((A + B₁) \ A) = m - 1 := by
          rw [card_sdiff_of_subset (subset_add_left A h0B₁), hAB₁_card, hcard_eq, hm]
          omega
        have hcoset_eq_sdiff : ∀ e ∈ A \ A₀, {e} + Bpos = (A + B₁) \ A := fun e he => by
          have heA : e ∈ A := (mem_sdiff.mp he).left
          have hsub : {e} + Bpos ⊆ (A + B₁) \ A := fun x hx => by
            obtain ⟨b, hb, rfl⟩ := by
              simpa only [singleton_add, mem_vadd_finset, vadd_eq_add] using hx
            rcases mem_erase.mp hb with ⟨hb_ne0, hbB₁⟩
            refine mem_sdiff.mpr ⟨mem_add.mpr ⟨e, heA, b, hbB₁, rfl⟩, fun hebA => hb_ne0 ?_⟩
            have hb_in : b ∈ B' e := mem_inter.mpr ⟨hbB₁,
              mem_add.mpr ⟨-e, mem_singleton_self _, e + b, hebA, neg_add_cancel_left e b⟩⟩
            exact mem_singleton.mp (hBe_dichot e he ▸ hb_in)
          exact eq_of_subset_of_card_le hsub
            (by rw [card_singleton_add, hBpos_card, hAB₁_sdiff_card])
        have hBpos_ne : Bpos.Nonempty := Finset.card_pos.mp (by omega)
        have hBpos_stab : sumsetStabilizer Bpos = {0} :=
          sumsetStabilizer_eq_zero_zmod_of_lt hBpos_ne (by omega)
        obtain ⟨e_star, he_star⟩ := hAsdiff_ne
        have hAsdiff_sing : A \ A₀ = {e_star} := by
          ext e
          refine ⟨fun he => mem_singleton.mpr ?_, fun he => (mem_singleton.mp he) ▸ he_star⟩
          have heq_coset : {e} + Bpos = {e_star} + Bpos :=
            (hcoset_eq_sdiff e he).trans (hcoset_eq_sdiff e_star he_star).symm
          have hstab_mem : e - e_star ∈ sumsetStabilizer Bpos :=
            (mem_sumsetStabilizer_iff hBpos_ne).mpr fun b hb => by
              have hmem : e + b ∈ {e_star} + Bpos :=
                heq_coset ▸ mem_add.mpr ⟨e, mem_singleton_self e, b, hb, rfl⟩
              obtain ⟨b', hb', hb'_eq⟩ := by
                simpa only [singleton_add, mem_vadd_finset, vadd_eq_add] using hmem
              have hdiff : e - e_star + b = b' := add_left_cancel (a := e_star) (by
                rw [hb'_eq]
                abel)
              exact hdiff ▸ hb'
          rw [hBpos_stab, mem_singleton] at hstab_mem
          exact sub_eq_zero.mp hstab_mem
        have hA_decomp : A = insert e_star A₀ := by
          rw [← union_sdiff_of_subset (filter_subset (fun e => {e} + B₁ ⊆ A) A), hAsdiff_sing,
            union_singleton]
        obtain ⟨b₁, hb₁, b₂, hb₂_Bpos, hb₁_ne_b₂⟩ := Finset.one_lt_card.mp (by omega : 1 < #Bpos)
        rcases mem_erase.mp hb₁ with ⟨hb₁_ne0, hb₁_B₁⟩
        rcases mem_erase.mp hb₂_Bpos with ⟨hb₂_ne0, hb₂_B₁⟩
        have hA_b₁_sub : A + {0, b₁} ⊆ insert (e_star + b₁) A := fun x hx => by
          obtain ⟨a, haA, c, hc, rfl⟩ := mem_add.mp hx
          rcases mem_insert.mp hc with rfl | hcb₁
          · simpa only [add_zero] using mem_insert_of_mem haA
          · rw [mem_singleton.mp hcb₁]
            rcases mem_insert.mp (hA_decomp ▸ haA) with rfl | haA₀
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem ((mem_filter.mp haA₀).right
                (mem_add.mpr ⟨a, mem_singleton_self a, b₁, hb₁_B₁, rfl⟩))
        obtain ⟨s₁, hApA⟩ := isFinsetAP_of_card_add_pair hAne (by omega) hb₁_ne0
          ((card_le_card hA_b₁_sub).trans (card_insert_le _ _))
        set k := #A
        have hmem_lt : ∀ t < p, s₁ + t • b₁ ∈ A → t < k := fun t ht hmem => by
          obtain ⟨j, hj, heq⟩ := mem_image.mp (hApA ▸ hmem)
          rw [mem_range] at hj
          have hinj := ap_injOn_zmod hb₁_ne0 (le_refl p) s₁
            (mem_range.mpr (by omega)) (mem_range.mpr ht) heq
          omega
        have hlast_notA : (s₁ + (k - 1) • b₁) + b₁ ∉ A := fun hmem => by
          have hrew : (s₁ + (k - 1) • b₁) + b₁ = s₁ + k • b₁ := by
            rw [add_assoc, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
          exact absurd (hmem_lt k (by omega) (hrew ▸ hmem)) (lt_irrefl k)
        have he_star_eq : e_star = s₁ + (k - 1) • b₁ := by
          have hlast_A : s₁ + (k - 1) • b₁ ∈ A :=
            hApA.symm ▸ mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
          have hlast_notA₀ : s₁ + (k - 1) • b₁ ∉ A₀ := fun hlA₀ =>
            hlast_notA ((mem_filter.mp hlA₀).right
              (mem_add.mpr ⟨_, mem_singleton_self _, b₁, hb₁_B₁, rfl⟩))
          exact (mem_singleton.mp (hAsdiff_sing ▸ mem_sdiff.mpr ⟨hlast_A, hlast_notA₀⟩)).symm
        have hinit_in_A₀ : ∀ i < k - 1, s₁ + i • b₁ ∈ A₀ := fun i hi => by_contra fun hnotA₀ => by
          have hiA : s₁ + i • b₁ ∈ A :=
            hApA.symm ▸ mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
          have heq_star : s₁ + i • b₁ = s₁ + (k - 1) • b₁ :=
            (mem_singleton.mp (hAsdiff_sing ▸ mem_sdiff.mpr ⟨hiA, hnotA₀⟩)).trans he_star_eq
          have hinj := ap_injOn_zmod hb₁_ne0 (le_refl p) s₁
            (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) heq_star
          omega
        have : NeZero p := ⟨hp_prime.ne_zero⟩
        set r := (b₂ * b₁⁻¹).val
        have hr_lt_p : r < p := ZMod.val_lt _
        have hb₂_eq : b₂ = r • b₁ := by
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hb₁_ne0]
        have hr_ge2 : 2 ≤ r := by
          have hr0 : r ≠ 0 := fun h => hb₂_ne0 (by rw [hb₂_eq, h, zero_nsmul])
          have hr1 : r ≠ 1 := fun h => hb₁_ne_b₂ (by rw [hb₂_eq, h, one_nsmul])
          omega
        have hshift_b₂ : ∀ i < k - 1, s₁ + (i + r) • b₁ ∈ A := fun i hi => by
          rw [add_nsmul, ← add_assoc, ← hb₂_eq]
          exact (mem_filter.mp (hinit_in_A₀ i hi)).right
            (mem_add.mpr ⟨_, mem_singleton_self _, b₂, hb₂_B₁, rfl⟩)
        by_cases hkr : k ≤ r
        · exact absurd (hmem_lt r hr_lt_p (by simpa only [zero_add] using hshift_b₂ 0 (by omega)))
            (by omega)
        · exact absurd (hmem_lt k (by omega)
            (by simpa only [Nat.sub_add_cancel (by omega : r ≤ k)] using
              hshift_b₂ (k - r) (by omega))) (lt_irrefl k)

/-- **Vosper's Inverse Cauchy–Davenport Theorem (1956):** for `A, B : Finset (ZMod p)` with
`2 ≤ #A`, `2 ≤ #B`, and `#(A + B) ≤ p - 2`, equality `#(A + B) = #A + #B - 1` holds if and only if
`A` and `B` are arithmetic progressions with a common nonzero step `d : ZMod p`. -/
theorem vosper_zmod_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : #(A + B) ≤ p - 2) :
    #(A + B) = #A + #B - 1 ↔
      ∃ a₀ b₀ d : ZMod p, d ≠ 0 ∧ IsFinsetAP A a₀ d ∧ IsFinsetAP B b₀ d := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  refine ⟨fun heq => ?_, fun ⟨a₀, b₀, d, _, hApA, hApB⟩ => ?_⟩
  · obtain ⟨s₀, d, hd, hApS⟩ := vosper_sumset_ap_aux #B hA rfl hB hAB heq
    obtain ⟨⟨a₀, hApA⟩, ⟨b₀, hApB⟩⟩ := vosper_of_sumset_isFinsetAP hA hB hAB heq hd hApS
    exact ⟨a₀, b₀, d, hd, hApA, hApB⟩
  · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hc := card_add_of_isFinsetAP_zmod hAne hBne hApA hApB
    omega

/-- Unit-exact necessity of `#(A + B) ≤ p - 2` in Vosper's theorem: for every prime `p ≥ 7`,
`A = {0, 1, 3}` and `B = univ \ {0, -1, -3}` satisfy `2 ≤ #A`, `2 ≤ #B`, and
`#(A + B) = p - 1 = #A + #B - 1`, yet neither `A` nor `B` is an arithmetic progression. -/
theorem exists_vosper_pred_non_ap_zmod {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ∃ A B : Finset (ZMod p),
      2 ≤ #A ∧ 2 ≤ #B ∧ #(A + B) = p - 1 ∧ #(A + B) = #A + #B - 1 ∧
      (∀ a₀ d : ZMod p, ¬ IsFinsetAP A a₀ d) ∧
      (∀ b₀ d : ZMod p, ¬ IsFinsetAP B b₀ d) := by
  have : NeZero p := ⟨by omega⟩
  set A : Finset (ZMod p) := {0, 1, 3}
  set B : Finset (ZMod p) := univ \ A.image (fun a => 0 - a)
  have hnat_ne : ∀ (u v : ℕ), u < 7 → v < 7 → u ≠ v → ((u : ZMod p) ≠ (v : ZMod p)) :=
    fun u v hu hv huv heq => huv (by
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      hnat_ne 1 3 (by decide) (by decide) (by decide)
  have h0not : (0 : ZMod p) ∉ ({1, 3} : Finset (ZMod p)) := by
    rw [mem_insert, mem_singleton]
    exact fun h => h.elim
      (by simpa only [Nat.cast_zero, Nat.cast_one] using
        hnat_ne 0 1 (by decide) (by decide) (by decide))
      (by simpa only [Nat.cast_zero, Nat.cast_ofNat] using
        hnat_ne 0 3 (by decide) (by decide) (by decide))
  have hAcard : #A = 3 := by
    dsimp only [A]
    rw [card_insert_of_notMem h0not, card_pair h13]
  have hBcard : #B = p - 3 := by
    dsimp only [B]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card p,
      card_image_of_injective A sub_right_injective, hAcard]
  have hAne : A.Nonempty := ⟨0, mem_insert_self 0 _⟩
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hAB_pred : #(A + B) = p - 1 :=
    (vosper_card_add_eq_pred_iff hAne hBne (by omega)).mpr ⟨0, rfl⟩
  have hnot_ap_A : ∀ a₀ d : ZMod p, ¬ IsFinsetAP A a₀ d := fun a₀ d hAp => by
    by_cases hd : d = 0
    · have := card_eq_one_of_isFinsetAP_zero hAne (hd ▸ hAp)
      omega
    rw [IsFinsetAP, hAcard] at hAp
    have hmid_eq : 3 * (a₀ + d) = (4 : ZMod p) := by
      have hsumA : ∑ x ∈ A, x = (4 : ZMod p) := by
        dsimp only [A]
        rw [sum_insert h0not, sum_pair h13]
        ring
      have hsumR : (∑ x ∈ (Finset.range 3).image (fun i => a₀ + i • d), x) = 3 * (a₀ + d) := by
        rw [sum_image (ap_injOn_zmod hd (by omega) a₀), show Finset.range 3 = {0, 1, 2} by decide,
          sum_insert (by decide), sum_pair (by decide), zero_nsmul, one_nsmul, two_nsmul]
        ring
      rw [← hsumR, ← hAp, hsumA]
    have hmid_mem : a₀ + d ∈ A :=
      hAp.symm ▸ mem_image.mpr ⟨1, mem_range.mpr (by decide), by rw [one_nsmul]⟩
    dsimp only [A] at hmid_mem
    rcases mem_insert.mp hmid_mem with hm0 | hm13
    · rw [hm0, mul_zero] at hmid_eq
      exact (show (0 : ZMod p) ≠ 4 by
        simpa only [Nat.cast_zero, Nat.cast_ofNat] using
          hnat_ne 0 4 (by decide) (by decide) (by decide)) hmid_eq
    · rcases mem_insert.mp hm13 with hm1 | hm3
      · rw [hm1, mul_one] at hmid_eq
        exact (show (3 : ZMod p) ≠ 4 by
          simpa only [Nat.cast_ofNat] using
            hnat_ne 3 4 (by decide) (by decide) (by decide)) hmid_eq
      · rw [mem_singleton.mp hm3] at hmid_eq
        have h50 : (5 : ZMod p) = 0 := by
          rw [show (5 : ZMod p) = 3 * 3 - 4 by ring, hmid_eq, sub_self]
        exact (show (5 : ZMod p) ≠ 0 by
          simpa only [Nat.cast_ofNat, Nat.cast_zero] using
            hnat_ne 5 0 (by decide) (by decide) (by decide)) h50
  have hnot_ap_B : ∀ b₀ d : ZMod p, ¬ IsFinsetAP B b₀ d := fun b₀ d hBp => by
    by_cases hd : d = 0
    · have := card_eq_one_of_isFinsetAP_zero hBne (hd ▸ hBp)
      omega
    have hcomp_eq : univ \ B = A.image Neg.neg := by
      ext x
      simp only [B, mem_sdiff, mem_univ, true_and, Classical.not_not, mem_image, zero_sub]
    have hneg_ap := isFinsetAP_image_neg (hAne.image _)
      (hcomp_eq ▸ isFinsetAP_sdiff_univ_zmod hd hBp)
    have hneg_neg : (A.image Neg.neg).image Neg.neg = A := by
      ext x
      simp [mem_image]
    exact hnot_ap_A _ d (hneg_neg ▸ hneg_ap)
  exact ⟨A, B, by omega, by omega, hAB_pred, by omega, hnot_ap_A, hnot_ap_B⟩

/-! ### Part 4. Scherk's (1955) Unique-Sum Theorem & Mann's (1942) Schnirelmann Density Theorem -/

private theorem scherk_zero_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ {A B : Finset G}, 0 ∈ A → 0 ∈ B → #B = m →
      (∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) →
      #A + #B ≤ #(A + B) + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B h0A h0B hm huniq
    by_cases hall : ∀ e ∈ A, {e} + B ⊆ A
    · have hBsub : B ⊆ {0} := by
        intro b hbB
        have hb_stab : b ∈ AddAction.stabilizer G A := by
          rw [AddAction.mem_stabilizer_finset']
          intro a haA
          change b + a ∈ A
          rw [add_comm b a]
          exact hall a haA (mem_add.mpr ⟨a, mem_singleton_self a, b, hbB, rfl⟩)
        have hnegb_stab : -b ∈ AddAction.stabilizer G A :=
          (AddAction.stabilizer G A).neg_mem hb_stab
        have hnegb_A : -b ∈ A := by
          simpa only [vadd_eq_add, add_zero] using
            (AddAction.mem_stabilizer_finset'.mp hnegb_stab) h0A
        exact mem_singleton.mpr (huniq (-b) hnegb_A b hbB (neg_add_cancel b)).right
      have hBeq0 : B = {0} :=
        Subset.antisymm hBsub (singleton_subset_iff.mpr h0B)
      have hAB_card : #(A + B) = #A := by
        rw [hBeq0, add_comm A {0}]
        exact card_singleton_add 0 A
      rw [hAB_card, hBeq0, card_singleton]
    · push Not at hall
      obtain ⟨e, heA, hnot_sub⟩ := hall
      set A' := A ∪ ({e} + B)
      set B' := B ∩ ({-e} + A)
      have hsum_eq : #A' + #B' = #A + #B := by
        simpa only [A', B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
          using Finset.addDysonETransform.card e (A, B)
      have hsub_AB : A' + B' ⊆ A + B := by
        simpa only [A', B', addDysonETransform_fst, addDysonETransform_snd, ← singleton_add]
          using Finset.addDysonETransform.subset e (A, B)
      have h0A' : 0 ∈ A' := subset_union_left h0A
      have h0B' : 0 ∈ B' :=
        mem_inter.mpr ⟨h0B, mem_add.mpr ⟨-e, mem_singleton_self (-e), e, heA, neg_add_cancel e⟩⟩
      have hB'lt : #B' < m := hm ▸ card_lt_card
        ⟨inter_subset_left, fun hsub =>
          hnot_sub (singleton_add_subset_iff.mpr (hsub.trans inter_subset_right))⟩
      have huniq' : ∀ u ∈ A', ∀ v ∈ B', u + v = 0 → u = 0 ∧ v = 0 := by
        intro u hu v hv huv
        rcases mem_inter.mp hv with ⟨hvB, hvnegA⟩
        obtain ⟨a₁, ha₁A, hnea₁⟩ := by
          simpa only [mem_add, mem_singleton, exists_eq_left] using hvnegA
        rcases mem_union.mp hu with huA | hueB
        · exact huniq u huA v hvB huv
        · obtain ⟨b₂, hb₂B, rfl⟩ := by
            simpa only [mem_add, mem_singleton, exists_eq_left] using hueB
          have ha₁b₂ : a₁ + b₂ = 0 := by
            have h1 : a₁ + b₂ = (e + b₂) + (-e + a₁) := by abel
            rw [h1, hnea₁, huv]
          rcases huniq a₁ ha₁A b₂ hb₂B ha₁b₂ with ⟨ha₁0, hb₂0⟩
          have hev : e + v = 0 := by rw [← hnea₁, add_neg_cancel_left, ha₁0]
          rcases huniq e heA v hvB hev with ⟨he0, hv0⟩
          exact ⟨by rw [he0, hb₂0, add_zero], hv0⟩
      have hih := ih #B' hB'lt h0A' h0B' rfl huniq'
      have hAB'_le : #(A' + B') ≤ #(A + B) := card_le_card hsub_AB
      omega

/-- **Scherk's Theorem (1955):** in any abelian group `G`, if `a₀ + b₀` has the unique
representation `(a₀, b₀)` in `A ×ˢ B`, then `#A + #B ≤ #(A + B) + 1`. -/
theorem scherk_card_add_le_of_unique_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a + b = a₀ + b₀ → a = a₀ ∧ b = b₀) :
    #A + #B ≤ #(A + B) + 1 := by
  set A₁ := {-a₀} + A
  set B₁ := {-b₀} + B
  have h0A₁ : 0 ∈ A₁ := mem_add.mpr ⟨-a₀, mem_singleton_self _, a₀, ha₀, neg_add_cancel a₀⟩
  have h0B₁ : 0 ∈ B₁ := mem_add.mpr ⟨-b₀, mem_singleton_self _, b₀, hb₀, neg_add_cancel b₀⟩
  have hA₁_card : #A₁ = #A := card_singleton_add (-a₀) A
  have hB₁_card : #B₁ = #B := card_singleton_add (-b₀) B
  have hAB₁_eq : A₁ + B₁ = {-(a₀ + b₀)} + (A + B) := by
    dsimp only [A₁, B₁]
    rw [neg_add, ← singleton_add_singleton]
    abel
  have hAB₁_card : #(A₁ + B₁) = #(A + B) := by rw [hAB₁_eq, card_singleton_add]
  have huniq₁ : ∀ u ∈ A₁, ∀ v ∈ B₁, u + v = 0 → u = 0 ∧ v = 0 := by
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := by simpa only [A₁, mem_add, mem_singleton, exists_eq_left] using hu
    obtain ⟨b, hb, rfl⟩ := by simpa only [B₁, mem_add, mem_singleton, exists_eq_left] using hv
    have hab : a + b = a₀ + b₀ := by
      have h1 : a + b = (a₀ + b₀) + ((-a₀ + a) + (-b₀ + b)) := by abel
      rw [h1, huv, add_zero]
    rcases huniq a ha b hb hab with ⟨ha_eq, hb_eq⟩
    rw [ha_eq, hb_eq]
    exact ⟨neg_add_cancel a₀, neg_add_cancel b₀⟩
  have hres := scherk_zero_aux #B₁ h0A₁ h0B₁ rfl huniq₁
  omega

private theorem card_inter_Icc_split (S : Finset ℕ) {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) :
    #(S ∩ Icc 1 g₂) = #(S ∩ Icc 1 g₁) + #(S ∩ Icc (g₁ + 1) g₂) := by
  have hdisj : Disjoint (S ∩ Icc 1 g₁) (S ∩ Icc (g₁ + 1) g₂) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    have h₁ := mem_Icc.mp (mem_inter.mp hx₁).right
    have h₂ := mem_Icc.mp (mem_inter.mp hx₂).right
    omega
  have hunion : (S ∩ Icc 1 g₁) ∪ (S ∩ Icc (g₁ + 1) g₂) = S ∩ Icc 1 g₂ := by
    ext x
    simp only [mem_union, mem_inter, mem_Icc]
    exact ⟨fun h => by rcases h with ⟨hx, _, _⟩ | ⟨hx, _, _⟩ <;> exact ⟨hx, by omega, by omega⟩,
      fun ⟨hx, h1, hg₂⟩ => by
        by_cases hle₁ : x ≤ g₁
        · exact Or.inl ⟨hx, h1, hle₁⟩
        · exact Or.inr ⟨hx, by omega, hg₂⟩⟩
  rw [← hunion, card_union_of_disjoint hdisj]

private theorem card_inter_Icc_zero_split {S : Finset ℕ} (h0 : 0 ∈ S) (m : ℕ) :
    #(S ∩ Icc 0 m) = 1 + #(S ∩ Icc 1 m) := by
  have h0not : 0 ∉ S ∩ Icc 1 m := by
    intro h
    have h1 := (mem_Icc.mp (mem_inter.mp h).right).left
    omega
  have hins : S ∩ Icc 0 m = insert 0 (S ∩ Icc 1 m) := by
    ext x
    simp only [mem_inter, mem_Icc, mem_insert, zero_le, true_and]
    exact ⟨fun ⟨hxS, hxm⟩ => by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨hxS, by omega, hxm⟩,
      fun h => by
        rcases h with rfl | ⟨hxS, _, hxm⟩
        · exact ⟨h0, Nat.zero_le m⟩
        · exact ⟨hxS, hxm⟩⟩
  rw [hins, card_insert_of_notMem h0not, Nat.add_comm]

private theorem add_mul_mem_of_closed {A : Finset ℕ} {b N : ℕ}
    (hclosed : ∀ a ∈ A, a + b ≤ N → a + b ∈ A) :
    ∀ k : ℕ, ∀ {a : ℕ}, a ∈ A → a + k * b ≤ N → a + k * b ∈ A
  | 0, a, ha, _ => by simpa only [zero_mul, add_zero] using ha
  | k + 1, a, ha, hle => by
    have hprev : a + k * b ∈ A :=
      add_mul_mem_of_closed hclosed k ha
        ((Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_succ k)) a).trans hle)
    have heq : a + (k + 1) * b = (a + k * b) + b := by ring
    rw [heq] at hle ⊢
    exact hclosed (a + k * b) hprev hle

private theorem add_inter_Icc_eq_left {A B : Finset ℕ} {k : ℕ} (hB0 : 0 ∈ B)
    (hclosed : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ k → a + b ∈ A) :
    (A + B) ∩ Icc 1 k = A ∩ Icc 1 k := by
  refine Subset.antisymm (fun x hx => ?_) (inter_subset_inter (subset_add_left A hB0) Subset.rfl)
  rcases mem_inter.mp hx with ⟨hxAB, hxIcc⟩
  obtain ⟨u, huA, v, hvB, rfl⟩ := mem_add.mp hxAB
  by_cases hv0 : v = 0
  · rw [hv0, add_zero] at hxIcc ⊢
    exact mem_inter.mpr ⟨huA, hxIcc⟩
  · exact mem_inter.mpr ⟨hclosed u huA v hvB (by omega) (mem_Icc.mp hxIcc).right, hxIcc⟩

/-- **Unified Dyson–Mann Schnirelmann Theorem (1942/1945)** in exact division-free `ℕ`: if
`0 ∈ A`, `0 ∈ B`, `p ≤ q`, and `p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))` for all
`m ∈ Icc 1 n`, then `p * m ≤ q * #((A + B) ∩ Icc 1 m)` for all `m ∈ Icc 1 n`. -/
theorem dyson_mann_schnirelmann_unified {n p q : ℕ} (hpq : p ≤ q) {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hden : ∀ m ∈ Icc 1 n, p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))) :
    ∀ m ∈ Icc 1 n, p * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  suffices hmain : ∀ m : ℕ, ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B →
      (∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t))) →
      p * m ≤ q * #((A + B) ∩ Icc 1 m) from
    fun m hm => hmain m hA0 hB0 fun t ht =>
      hden t (Icc_subset_Icc_right (mem_Icc.mp hm).right ht)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihN =>
    intro A B hA0 hB0 hden
    suffices hinner : ∀ bn : ℕ, ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B →
        #(B ∩ Icc 1 m) = bn →
        (∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t))) →
        p * m ≤ q * #((A + B) ∩ Icc 1 m) from hinner #(B ∩ Icc 1 m) hA0 hB0 rfl hden
    clear hA0 hB0 hden A B
    intro bn
    induction bn using Nat.strong_induction_on with
    | ind bn ihB =>
      intro A B hA0 hB0 hbn hden
      have hih_closed : ∀ {u : ℕ}, u < m →
          (∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ u → a + b ∈ A) →
          p * u ≤ q * #(A ∩ Icc 1 u) := fun {u} hu hcl => by
        have hih := ihN u hu hA0 hB0 fun t ht => hden t (Icc_subset_Icc_right hu.le ht)
        rwa [add_inter_Icc_eq_left hB0 hcl] at hih
      set D := (A ∩ Icc 0 m).filter fun a => ∃ b ∈ B ∩ Icc 1 m, a + b ≤ m ∧ a + b ∉ A
      rcases D.eq_empty_or_nonempty with hDemp | hDne
      · have hclosed : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A :=
          fun a ha b hb hb1 hab_le => by_contra fun hab_not =>
            notMem_empty a <| hDemp ▸ mem_filter.mpr
              ⟨mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩⟩,
                b, mem_inter.mpr ⟨hb, mem_Icc.mpr ⟨hb1, by omega⟩⟩, hab_le, hab_not⟩
        refine le_trans ?_ (Nat.mul_le_mul_left q <|
          card_le_card (inter_subset_inter (subset_add_left A hB0) Subset.rfl))
        set Gaps := Icc 1 m \ A
        rcases Gaps.eq_empty_or_nonempty with hGemp | hGne
        · have hA_all : #(A ∩ Icc 1 m) = m := by
            rw [inter_eq_right.mpr (sdiff_eq_empty_iff_subset.mp hGemp), Nat.card_Icc]
            omega
          exact hA_all.symm ▸ Nat.mul_le_mul_right m hpq
        · set g := Gaps.max' hGne
          have ⟨⟨hg1, hgm⟩, hg_notA⟩ : (1 ≤ g ∧ g ≤ m) ∧ g ∉ A := by
            simpa only [Gaps, mem_sdiff, mem_Icc] using max'_mem Gaps hGne
          have htail_card : #(A ∩ Icc (g + 1) m) = m - g := by
            rw [inter_eq_right.mpr fun x hx => by_contra fun hx_notA => by
              have ⟨_, hxm⟩ := mem_Icc.mp hx
              have := le_max' Gaps x (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hxm⟩, hx_notA⟩)
              omega, Nat.card_Icc]
            omega
          suffices hpg : p * g ≤ q * #(A ∩ Icc 1 g) by
            rw [card_inter_Icc_split A hgm, htail_card, Nat.mul_add,
              show p * m = p * g + p * (m - g) by rw [← Nat.mul_add, Nat.add_sub_cancel' hgm]]
            exact Nat.add_le_add hpg (Nat.mul_le_mul_right (m - g) hpq)
          rcases (B ∩ Icc 1 g).eq_empty_or_nonempty with hBg_emp | hBg_ne
          · simpa only [hBg_emp, card_empty, add_zero] using hden g (mem_Icc.mpr ⟨hg1, hgm⟩)
          · set b := (B ∩ Icc 1 g).min' hBg_ne
            have ⟨hbB, hb1, hbg⟩ : b ∈ B ∧ 1 ≤ b ∧ b ≤ g := by
              simpa only [mem_inter, mem_Icc] using min'_mem (B ∩ Icc 1 g) hBg_ne
            have hb2 : 2 ≤ b := by_contra fun hb_lt2 => by
              have hb1' : b = 1 := by omega
              have := add_mul_mem_of_closed
                (fun a ha hle => hclosed a ha 1 (hb1' ▸ hbB) (le_refl 1) hle) g hA0
                (by simpa only [mul_one, zero_add] using hgm)
              exact hg_notA (by simpa only [mul_one, zero_add] using this)
            have hBb1_zero : #(B ∩ Icc 1 (b - 1)) = 0 :=
              card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr fun x hx => by
                have ⟨hxB, hx1, hxb1⟩ : x ∈ B ∧ 1 ≤ x ∧ x ≤ b - 1 := by
                  simpa only [mem_inter, mem_Icc] using hx
                have := min'_le (B ∩ Icc 1 g) x (mem_inter.mpr ⟨hxB, mem_Icc.mpr ⟨hx1, by omega⟩⟩)
                omega
            have hden_b1 : p * (b - 1) ≤ q * #(A ∩ Icc 1 (b - 1)) := by
              simpa only [hBb1_zero, add_zero] using
                hden (b - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
            let ψ : ℕ → ℕ := fun a => a + ((g - a) / b) * b
            set S₀ := A ∩ Icc 0 (b - 1)
            have hψ_sub : S₀.image ψ ⊆ A ∩ Icc (g - b + 1) g := fun y hy => by
              obtain ⟨a, haS₀, rfl⟩ := mem_image.mp hy
              have ⟨haA, _, ha_lt⟩ : a ∈ A ∧ 0 ≤ a ∧ a ≤ b - 1 := by
                simpa only [S₀, mem_inter, mem_Icc] using haS₀
              have hmul_le : ((g - a) / b) * b ≤ g - a := Nat.div_mul_le_self (g - a) b
              have hlt_succ : g - a < ((g - a) / b) * b + b := by
                rw [← Nat.succ_mul, Nat.mul_comm]
                exact Nat.lt_mul_div_succ (g - a) (by omega)
              have hψ_A : ψ a ∈ A :=
                add_mul_mem_of_closed (fun u hu hle => hclosed u hu b hbB hb1 hle)
                  ((g - a) / b) haA (by omega)
              refine mem_inter.mpr ⟨hψ_A, mem_Icc.mpr ?_⟩
              dsimp only [ψ]
              omega
            have hψ_inj : Set.InjOn ψ S₀ := fun a₁ ha₁ a₂ ha₂ heq => by
              have hlt {a : ℕ} (ha : a ∈ S₀) : a < b :=
                Nat.lt_of_le_pred hb1 (mem_Icc.mp (mem_inter.mp ha).right).right
              have hm := congrArg (· % b) heq
              dsimp only [ψ] at hm
              rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (hlt ha₁), Nat.mod_eq_of_lt (hlt ha₂)] at hm
            have hblock_ge : 1 + #(A ∩ Icc 1 (b - 1)) ≤ #(A ∩ Icc (g - b + 1) g) := by
              rw [← card_inter_Icc_zero_split hA0 (b - 1), ← card_image_of_injOn hψ_inj]
              exact card_le_card hψ_sub
            have hpb : p * b ≤ q * #(A ∩ Icc (g - b + 1) g) := by
              have hqb := Nat.mul_le_mul_left q hblock_ge
              rw [Nat.mul_add, mul_one] at hqb
              rw [show p * b = p * (b - 1) + p by rw [← Nat.mul_add_one, Nat.sub_add_cancel hb1]]
              omega
            have hpgb : p * (g - b) ≤ q * #(A ∩ Icc 1 (g - b)) :=
              hih_closed (by omega) fun u hu v hv hv1 huv => hclosed u hu v hv hv1 (by omega)
            rw [card_inter_Icc_split A (Nat.sub_le g b), Nat.mul_add,
              show p * g = p * (g - b) + p * b by rw [← Nat.mul_add, Nat.sub_add_cancel hbg]]
            omega
      · set e := D.min' hDne
        rcases mem_filter.mp (min'_mem D hDne) with ⟨heAIcc, b₀, hb₀Icc, _, heb₀_notA⟩
        have heA : e ∈ A := (mem_inter.mp heAIcc).left
        have hmin_e : ∀ a ∈ A, a < e → ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A :=
          fun a ha hale b hb hb1 hab_le => by_contra fun hab_not => by
            have := min'_le D a (mem_filter.mpr
              ⟨mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩⟩,
                b, mem_inter.mpr ⟨hb, mem_Icc.mpr ⟨hb1, by omega⟩⟩, hab_le, hab_not⟩)
            omega
        set A' := A ∪ B.image (· + e)
        set B' := B.filter (· + e ∈ A)
        have hAB'_sub : A' + B' ⊆ A + B := fun z hz => by
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
          rcases mem_filter.mp hv with ⟨hvB, hveA⟩
          rcases mem_union.mp hu with huA | huBe
          · exact mem_add.mpr ⟨u, huA, v, hvB, rfl⟩
          · obtain ⟨b, hbB, rfl⟩ := mem_image.mp huBe
            exact mem_add.mpr ⟨v + e, hveA, b, hbB, by omega⟩
        have hB'_lt_bn : #(B' ∩ Icc 1 m) < bn := hbn ▸ card_lt_card
          ⟨inter_subset_inter (filter_subset _ _) Subset.rfl, fun hsub =>
            heb₀_notA <| Nat.add_comm b₀ e ▸
              (mem_filter.mp (mem_inter.mp (hsub hb₀Icc)).left).right⟩
        have hA_sub_A' : A ⊆ A' := subset_union_left
        have hB'_sub : B' ⊆ B := filter_subset _ B
        have hsub_split : ∀ {S T : Finset ℕ}, S ⊆ T → ∀ u,
            #(T ∩ Icc 1 u) = #(S ∩ Icc 1 u) + #((T \ S) ∩ Icc 1 u) := fun hST u => by
          rw [← card_union_of_disjoint
            (disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left),
            ← union_inter_distrib_right, union_sdiff_of_subset hST]
        have hden' : ∀ t ∈ Icc 1 m, p * t ≤ q * (#(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t)) :=
          fun t htIcc => by
            have ⟨ht1, htm⟩ := mem_Icc.mp htIcc
            have hA_split_t := hsub_split hA_sub_A' t
            have hshift_le_of : ∀ u : ℕ, (∀ b ∈ (B \ B') ∩ Icc 1 u, b + e ≤ t) →
                #((B \ B') ∩ Icc 1 u) ≤ #((A' \ A) ∩ Icc 1 t) := fun u hbound => by
              rw [← card_image_of_injective _ (add_left_injective e)]
              refine card_le_card fun y hy => ?_
              obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
              have ⟨⟨hbB, hbnotB'⟩, hb1, _⟩ : (b ∈ B ∧ b ∉ B') ∧ 1 ≤ b ∧ b ≤ u := by
                simpa only [mem_inter, mem_sdiff, mem_Icc] using hb
              exact mem_inter.mpr
                ⟨mem_sdiff.mpr ⟨subset_union_right (mem_image.mpr ⟨b, hbB, rfl⟩),
                  fun hmem => hbnotB' (mem_filter.mpr ⟨hbB, hmem⟩)⟩,
                  mem_Icc.mpr ⟨by omega, hbound b hb⟩⟩
            set T₂ := ((B \ B') ∩ Icc 1 t).filter (t < · + e)
            rcases T₂.eq_empty_or_nonempty with hT₂emp | hT₂ne
            · have hshift := hshift_le_of t fun b hb => by_contra fun hgt =>
                notMem_empty b (hT₂emp ▸ mem_filter.mpr ⟨hb, by omega⟩)
              have hBt := hsub_split hB'_sub t
              exact (hden t htIcc).trans (Nat.mul_le_mul_left q (by omega))
            · set b_star := T₂.min' hT₂ne
              have ⟨⟨⟨hb_starB, _⟩, hb_star1, hb_star_le_t⟩, ht_lt_be⟩ :
                  ((b_star ∈ B ∧ b_star ∉ B') ∧ 1 ≤ b_star ∧ b_star ≤ t) ∧ t < b_star + e := by
                simpa only [T₂, mem_filter, mem_inter, mem_sdiff, mem_Icc] using min'_mem T₂ hT₂ne
              set m₀ := b_star - 1
              set k := t - b_star
              have hshift_m₀ := hshift_le_of m₀ fun b hb => by_contra fun hgt => by
                have ⟨hb_sdiff, hb1, hbm₀⟩ : b ∈ B \ B' ∧ 1 ≤ b ∧ b ≤ m₀ := by
                  simpa only [mem_inter, mem_Icc] using hb
                have := min'_le T₂ b (mem_filter.mpr
                  ⟨mem_inter.mpr ⟨hb_sdiff, mem_Icc.mpr ⟨hb1, by omega⟩⟩, by omega⟩)
                omega
              have hBm₀ := hsub_split hB'_sub m₀
              have hB'_mono : #(B' ∩ Icc 1 m₀) ≤ #(B' ∩ Icc 1 t) :=
                card_le_card (inter_subset_inter Subset.rfl (Icc_subset_Icc_right (by omega)))
              have hden_m₀ : p * m₀ ≤ q * (#(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀)) := by
                rcases Nat.eq_zero_or_pos m₀ with hm₀0 | hm₀1
                · simp [hm₀0]
                · exact hden m₀ (mem_Icc.mpr ⟨hm₀1, by omega⟩)
              have hAk_card : 1 + #(A ∩ Icc 1 k) ≤ #(A ∩ Icc (m₀ + 1) t) := by
                rw [← card_inter_Icc_zero_split hA0 k,
                  ← card_image_of_injective _ (add_left_injective b_star)]
                refine card_le_card fun y hy => ?_
                obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
                have ⟨haA, _, ha_le_k⟩ : a ∈ A ∧ 0 ≤ a ∧ a ≤ k := by
                  simpa only [mem_inter, mem_Icc] using ha
                exact mem_inter.mpr ⟨hmin_e a haA (by omega) b_star hb_starB hb_star1 (by omega),
                  mem_Icc.mpr ⟨by omega, by omega⟩⟩
              have hsplit_At := card_inter_Icc_split A (show m₀ ≤ t by omega)
              have hpk : p * k ≤ q * #(A ∩ Icc 1 k) :=
                hih_closed (by omega) fun u hu v hv hv1 huv =>
                  hmin_e u hu (by omega) v hv hv1 (by omega)
              have hq_comb := Nat.mul_le_mul_left q (show #(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀) +
                #(A ∩ Icc 1 k) + 1 ≤ #(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t) by omega)
              rw [Nat.mul_add, Nat.mul_add, mul_one] at hq_comb
              rw [show p * t = p * m₀ + p * k + p by rw [show t = m₀ + k + 1 by omega]; ring]
              omega
        exact (ihB #(B' ∩ Icc 1 m) hB'_lt_bn (subset_union_left hA0)
          (mem_filter.mpr ⟨hB0, by simpa only [zero_add] using heA⟩) rfl hden').trans
          (Nat.mul_le_mul_left q (card_le_card (inter_subset_inter hAB'_sub Subset.rfl)))

/-- **Mann's Schnirelmann Density Theorem (1942)** (`σ(A + B) ≥ min(1, σ(A) + σ(B))`) in exact
division-free `ℕ`. -/
theorem mann_schnirelmann_density {n pA pB q : ℕ} {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hA : ∀ m ∈ Icc 1 n, pA * m ≤ q * #(A ∩ Icc 1 m))
    (hB : ∀ m ∈ Icc 1 n, pB * m ≤ q * #(B ∩ Icc 1 m)) :
    ∀ m ∈ Icc 1 n, min q (pA + pB) * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  refine dyson_mann_schnirelmann_unified (Nat.min_le_left q (pA + pB)) hA0 hB0 ?_
  intro m hm
  have hAm := hA m hm
  have hBm := hB m hm
  have hle : min q (pA + pB) * m ≤ pA * m + pB * m := by
    calc
      min q (pA + pB) * m ≤ (pA + pB) * m := Nat.mul_le_mul_right m (Nat.min_le_right q _)
      _ = pA * m + pB * m := Nat.add_mul pA pB m
  have hq_add : q * #(A ∩ Icc 1 m) + q * #(B ∩ Icc 1 m) =
      q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m)) := (Nat.mul_add q _ _).symm
  omega

private theorem zero_mem_sum_fin {G : Type u} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} (h0 : 0 ∈ A) : ∀ k : ℕ, 0 ∈ (∑ _ : Fin k, A)
  | 0 => by simp only [univ_eq_empty, sum_empty]; exact Finset.zero_mem_zero
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    exact mem_add.mpr ⟨0, zero_mem_sum_fin h0 k, 0, h0, zero_add 0⟩

/-- **`k`-fold Mann–Schnirelmann density & finite additive-basis theorem:** for the `k`-fold
Minkowski sumset `∑ _ : Fin k, A`, `σ(∑ _ : Fin k, A) ≥ min(1, k * σ(A))`, and
`Icc 0 n ⊆ ∑ _ : Fin k, A` whenever `1 ≤ q ≤ k * p`. -/
theorem mann_schnirelmann_kFold_and_cover {n k p q : ℕ} {A : Finset ℕ}
    (hA0 : 0 ∈ A) (hA : ∀ m ∈ Icc 1 n, p * m ≤ q * #(A ∩ Icc 1 m)) :
    (∀ m ∈ Icc 1 n, min q (k * p) * m ≤ q * #(((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 m)) ∧
      (1 ≤ q → q ≤ k * p → Icc 0 n ⊆ (∑ _ : Fin k, A)) := by
  have hden_k : ∀ j : ℕ, ∀ m ∈ Icc 1 n,
      min q (j * p) * m ≤ q * #(((∑ _ : Fin j, A) : Finset ℕ) ∩ Icc 1 m) := by
    intro j
    induction j with
    | zero =>
      intro m _
      simp only [zero_mul, Nat.min_zero]
      exact Nat.zero_le _
    | succ j ih =>
      intro m hm
      rw [Fin.sum_univ_castSucc]
      have hstep := mann_schnirelmann_density (zero_mem_sum_fin hA0 j) hA0 ih hA m hm
      have hmin_eq : min q (min q (j * p) + p) = min q ((j + 1) * p) := by
        rw [Nat.succ_mul]
        omega
      rwa [hmin_eq] at hstep
  refine ⟨hden_k k, fun hq1 hq_le x hx => ?_⟩
  rcases mem_Icc.mp hx with ⟨_, hxn⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem_sum_fin hA0 k
  · have hxIcc : x ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hxn⟩
    have hdx := hden_k k x hxIcc
    rw [Nat.min_eq_left hq_le] at hdx
    have hx_le : x ≤ #(((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 x) :=
      Nat.le_of_mul_le_mul_left hdx (by omega)
    have hIcc_card : #(Icc 1 x) = x := by
      rw [Nat.card_Icc]
      omega
    have heq : ((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 x = Icc 1 x :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hxx : x ∈ Icc 1 x := mem_Icc.mpr ⟨by omega, le_rfl⟩
    exact (mem_inter.mp (heq ▸ hxx)).left

private def periodicSet (d t k : ℕ) : Finset ℕ :=
  insert 0 ((Icc 1 (d * k)).filter fun x => 1 ≤ x % d ∧ x % d ≤ t)

private theorem periodicSet_density {d t k : ℕ} (htd : t < d) :
    ∀ m ∈ Icc 1 (d * k), t * m ≤ d * #(periodicSet d t k ∩ Icc 1 m) := by
  intro m hmIcc
  rcases mem_Icc.mp hmIcc with ⟨hm1, hmdk⟩
  have hd_pos : 0 < d := by omega
  set qm := m / d
  set rem := m % d
  have hm_div : d * qm + rem = m := Nat.div_add_mod m d
  have hrem_lt : rem < d := Nat.mod_lt m hd_pos
  set L₁ := (Finset.range qm ×ˢ Icc 1 t).image fun p => p.fst * d + p.snd
  set L₂ := (Icc 1 (min t rem)).image fun j => qm * d + j
  have hL₁_card : #L₁ = qm * t := by
    rw [card_image_of_injOn, card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have ⟨_, _, hj₁_le⟩ : p₁.fst < qm ∧ 1 ≤ p₁.snd ∧ p₁.snd ≤ t := by
      simpa only [mem_coe, mem_product, mem_range, mem_Icc] using hp₁
    have ⟨_, _, hj₂_le⟩ : p₂.fst < qm ∧ 1 ≤ p₂.snd ∧ p₂.snd ≤ t := by
      simpa only [mem_coe, mem_product, mem_range, mem_Icc] using hp₂
    have hsnd : p₁.snd = p₂.snd := by
      have hmod := congrArg (· % d) heq
      rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact Prod.ext
      (Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_right_cancel (hsnd ▸ heq))) hsnd
  have hL₂_card : #L₂ = min t rem := by
    rw [card_image_of_injective _ (add_right_injective (qm * d)), Nat.card_Icc]
    omega
  have hle_qm_of : ∀ {i j : ℕ}, i < qm → j ≤ t → i * d + j ≤ qm * d := fun {i j} hi hj =>
    (Nat.add_lt_add_left (by omega : j < d) (i * d)).le.trans <|
      (show i * d + d = (i + 1) * d by ring) ▸ Nat.mul_le_mul_right d hi
  have hdisj : Disjoint L₁ L₂ := disjoint_left.mpr fun x hx₁ hx₂ => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx₁
    obtain ⟨j, hj, heq⟩ := mem_image.mp hx₂
    have ⟨hi, _, hj₁_le⟩ : p.fst < qm ∧ 1 ≤ p.snd ∧ p.snd ≤ t := by
      simpa only [mem_product, mem_range, mem_Icc] using hp
    have ⟨hj1, _⟩ := mem_Icc.mp hj
    have := hle_qm_of hi hj₁_le
    omega
  have hmem_of : ∀ {q' j : ℕ}, 1 ≤ j → j ≤ t → q' * d + j ≤ m →
      q' * d + j ∈ periodicSet d t k ∩ Icc 1 m := fun {q' j} hj1 hjt hle_m => by
    have hmod : (q' * d + j) % d = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    refine mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega, hle_m.trans hmdk⟩, ?_⟩), mem_Icc.mpr ⟨by omega, hle_m⟩⟩
    rw [hmod]
    exact ⟨hj1, hjt⟩
  have hunion_sub : L₁ ∪ L₂ ⊆ periodicSet d t k ∩ Icc 1 m := fun x hx => by
    have hqm_comm : qm * d = d * qm := Nat.mul_comm qm d
    rcases mem_union.mp hx with hx₁ | hx₂
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx₁
      have ⟨hi, hj1, hjt⟩ : p.fst < qm ∧ 1 ≤ p.snd ∧ p.snd ≤ t := by
        simpa only [mem_product, mem_range, mem_Icc] using hp
      have := hle_qm_of hi hjt
      exact hmem_of hj1 hjt (by omega)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx₂
      rcases mem_Icc.mp hj with ⟨hj1, hjmin⟩
      exact hmem_of hj1 (by omega) (by omega)
  have hcard_ge : qm * t + min t rem ≤ #(periodicSet d t k ∩ Icc 1 m) := by
    rw [← hL₁_card, ← hL₂_card, ← card_union_of_disjoint hdisj]
    exact card_le_card hunion_sub
  have htm_eq : t * m = d * (qm * t) + t * rem := by
    rw [← hm_div]
    ring
  have hrem_ineq : t * rem ≤ d * min t rem := by
    by_cases htr : t ≤ rem
    · rw [Nat.min_eq_left htr, Nat.mul_comm d t]
      exact Nat.mul_le_mul_left t hrem_lt.le
    · rw [Nat.min_eq_right (by omega)]
      exact Nat.mul_le_mul_right rem htd.le
  have hd_ge := Nat.mul_le_mul_left d hcard_ge
  rw [Nat.mul_add] at hd_ge
  omega

/-- Unit-exact attainment of Mann's Schnirelmann bound at `N = d * k` for all `r ≤ d` and `s ≤ d`
(realized by periodic sets when `r + s < d` and by `Icc 0 (d * k)` when `d ≤ r + s`, exercising
both branches of `min d (r + s)`). -/
theorem exists_mann_schnirelmann_periodic_exact {d r s k : ℕ}
    (hr : r ≤ d) (hs : s ≤ d) :
    ∃ A B : Finset ℕ,
      0 ∈ A ∧ 0 ∈ B ∧
      (∀ m ∈ Icc 1 (d * k), r * m ≤ d * #(A ∩ Icc 1 m)) ∧
      (∀ m ∈ Icc 1 (d * k), s * m ≤ d * #(B ∩ Icc 1 m)) ∧
      d * #((A + B) ∩ Icc 1 (d * k)) = min d (r + s) * (d * k) := by
  by_cases hrs : r + s < d
  · set A := periodicSet d r k
    set B := periodicSet d s k
    have h0A : 0 ∈ A := mem_insert_self 0 _
    have h0B : 0 ∈ B := mem_insert_self 0 _
    have hdenA := periodicSet_density (by omega : r < d) (k := k)
    have hdenB := periodicSet_density (by omega : s < d) (k := k)
    refine ⟨A, B, h0A, h0B, hdenA, hdenB, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hdk_pos : 1 ≤ d * k := Nat.mul_pos (by omega) hk
      have hlb :=
        mann_schnirelmann_density h0A h0B hdenA hdenB (d * k) (mem_Icc.mpr ⟨hdk_pos, le_rfl⟩)
      have hmem_mod : ∀ {t x : ℕ}, x ∈ periodicSet d t k →
          (x = 0 ∧ x % d = 0) ∨ (1 ≤ x % d ∧ x % d ≤ t) := fun hx =>
        (mem_insert.mp hx).elim (fun h => Or.inl ⟨h, h.symm ▸ Nat.zero_mod d⟩)
          (fun h => Or.inr (mem_filter.mp h).right)
      have hub_sub : (A + B) ∩ Icc 1 (d * k) ⊆
          (Finset.range k ×ˢ Icc 1 (r + s)).image fun p => p.fst * d + p.snd := fun x hx => by
        rcases mem_inter.mp hx with ⟨hxAB, hxIcc⟩
        rcases mem_Icc.mp hxIcc with ⟨hx1, hxdk⟩
        obtain ⟨a, haA, b, hbB, rfl⟩ := mem_add.mp hxAB
        have ha_mod := hmem_mod haA
        have hb_mod := hmem_mod hbB
        have hab_mod_bounds : 1 ≤ (a + b) % d ∧ (a + b) % d ≤ r + s := by
          have hsum_lt : a % d + b % d < d := by
            rcases ha_mod with ⟨_, ha0⟩ | ⟨_, har⟩ <;>
              rcases hb_mod with ⟨_, hb0⟩ | ⟨_, hbs⟩ <;> omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt hsum_lt]
          rcases ha_mod with ⟨rfl, ha0⟩ | ⟨ha1, har⟩ <;>
            rcases hb_mod with ⟨rfl, hb0⟩ | ⟨hb1, hbs⟩ <;> omega
        have hdiv_lt : (a + b) / d < k := by_contra fun hge => by
          have hmul_le := Nat.mul_le_mul_left d (by omega : k ≤ (a + b) / d)
          have hdiv_mod := Nat.div_add_mod (a + b) d
          omega
        refine mem_image.mpr ⟨((a + b) / d, (a + b) % d),
          mem_product.mpr ⟨mem_range.mpr hdiv_lt, mem_Icc.mpr hab_mod_bounds⟩, ?_⟩
        dsimp only
        rw [Nat.mul_comm ((a + b) / d) d, Nat.div_add_mod]
      have hub_card : #((A + B) ∩ Icc 1 (d * k)) ≤ k * (r + s) :=
        (card_le_card hub_sub).trans <| card_image_le.trans_eq <| by
          rw [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]
      have hub : d * #((A + B) ∩ Icc 1 (d * k)) ≤ min d (r + s) * (d * k) := by
        rw [Nat.min_eq_right hrs.le, show (r + s) * (d * k) = d * (k * (r + s)) by ring]
        exact Nat.mul_le_mul_left d hub_card
      omega
  · have h0 : 0 ∈ Icc 0 (d * k) := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    have hden : ∀ {t : ℕ}, t ≤ d → ∀ m ∈ Icc 1 (d * k), t * m ≤ d * #(Icc 0 (d * k) ∩ Icc 1 m) :=
      fun ht m hm => by
        rw [inter_eq_right.mpr (Icc_subset_Icc (Nat.zero_le 1) (mem_Icc.mp hm).right),
          Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_right m ht
    refine ⟨Icc 0 (d * k), Icc 0 (d * k), h0, h0, hden hr, hden hs, ?_⟩
    have hsub : Icc 1 (d * k) ⊆ Icc 0 (d * k) + Icc 0 (d * k) :=
      (Icc_subset_Icc (Nat.zero_le 1) le_rfl).trans (subset_add_left _ h0)
    rw [inter_eq_right.mpr hsub, Nat.card_Icc, Nat.add_sub_cancel,
      Nat.min_eq_left (by omega : d ≤ r + s)]

end Cslib.Combinatorics.Additive
