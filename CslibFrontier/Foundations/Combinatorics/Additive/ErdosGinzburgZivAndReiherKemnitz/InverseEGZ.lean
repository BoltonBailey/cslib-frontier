/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.ZeroSumCore
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

/-!
# Erdős–Ginzburg–Ziv and Complete Inverse EGZ / Cyclic Davenport Theorems

Self-contained, zero-`Real` / zero-`Complex` formalization of:

* `erdos_ginzburg_ziv` and `exists_no_card_zero_sum_zmod`: exact `2 * n - 1` vs `2 * n - 2`
  threshold for length-`n` zero-sums in `ZMod n` (Erdős–Ginzburg–Ziv, 1961).
* `erdos_ginzburg_ziv_inverse_iff`: complete prime and composite characterization for all `n ≥ 2`
  of length-`(2 * n - 2)` sequences avoiding length-`n` zero-sums as `n - 1` copies of `a` and
  `n - 1` copies of `b` with `IsUnit (b - a)` (Peterson–Yuster 1984; Bialostocki–Dierker 1992).
* `inverse_davenport_zmod_iff`: complete characterization for all `n ≥ 2` of zero-sum-free
  length-`(n - 1)` sequences in `ZMod n` as constant unit sequences.

## Main results

* `Cslib.Combinatorics.Additive.erdos_ginzburg_ziv`
* `Cslib.Combinatorics.Additive.erdos_ginzburg_ziv_inverse_iff`
* `Cslib.Combinatorics.Additive.exists_no_card_zero_sum_zmod`
* `Cslib.Combinatorics.Additive.inverse_davenport_zmod_iff`
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Additive

open Finset ZeroSumCore Cslib.ForMathlib.Fin
open scoped BigOperators Pointwise Cslib.ForMathlib.Fin

universe u

/-! ### Prime-modulus Inverse EGZ via pair matching and Cauchy–Davenport -/

/-- A `(2 * n - 2)`-element family decomposes into two `(n - 1)`-element fibers at unit gap. -/
private def HasTwoUnitFibers {n : ℕ} {α : Type*} (S : Finset α) (s : α → ZMod n) : Prop :=
  ∃ a b : ZMod n, IsUnit (b - a) ∧
    #(S.filter fun i => s i = a) = n - 1 ∧ #(S.filter fun i => s i = b) = n - 1

private theorem disjoint_filter_eq {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    {a b : β} (hab : a ≠ b) :
    _root_.Disjoint (S.filter fun i => f i = a) (S.filter fun i => f i = b) :=
  disjoint_filter.mpr fun _ _ ha hb => hab (ha.symm.trans hb)

private theorem sum_const_zmod_eq_zero {α : Type*} {n : ℕ} {I : Finset α} {f : α → ZMod n}
    {v : ZMod n} (hcard : #I = n) (hconst : ∀ i ∈ I, f i = v) :
    ∑ i ∈ I, f i = 0 := by
  rw [sum_congr rfl hconst, sum_const, hcard, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

private theorem cover_of_two_fibers {n : ℕ} (hn : 2 ≤ n) {α : Type*}
    {S : Finset α} (hS : #S = 2 * n - 2) {f : α → ZMod n} {a b : ZMod n}
    (hu : IsUnit (b - a))
    (ha : #(S.filter fun i => f i = a) = n - 1)
    (hb : #(S.filter fun i => f i = b) = n - 1) :
    ∀ x ∈ S, f x = a ∨ f x = b := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hab : a ≠ b := fun h => not_isUnit_zero (by rwa [h, sub_self] at hu)
  have hu_eq : (S.filter fun i => f i = a) ∪ (S.filter fun i => f i = b) = S :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
      rw [card_union_of_disjoint (disjoint_filter_eq S f hab), ha, hb, hS]
      omega)
  intro x hx
  rw [← hu_eq, mem_union, mem_filter, mem_filter] at hx
  exact hx.imp And.right And.right

private theorem card_fiber_drop_of_notMem {α β : Type*} [DecidableEq β]
    {S S' : Finset α} (hsub : S' ⊆ S) (s : α → β) {x : α} (hxS : x ∈ S) (hxNot : x ∉ S') :
    #(S'.filter fun i => s i = s x) + 1 ≤ #(S.filter fun i => s i = s x) := by
  classical
  have hsub' : S'.filter (fun i => s i = s x) ⊆ (S.filter fun i => s i = s x).erase x :=
    fun y hy => mem_erase.mpr ⟨fun h => hxNot (h ▸ (mem_filter.mp hy).1),
      mem_filter.mpr ⟨hsub (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩⟩
  have hx_in : x ∈ S.filter fun i => s i = s x := mem_filter.mpr ⟨hxS, rfl⟩
  finset_card

private theorem sum_card_fibers_le {α β : Type*} [DecidableEq β] (S : Finset α) (s : α → β)
    (V : Finset β) : ∑ v ∈ V, #(S.filter fun i => s i = v) ≤ #S := by
  classical
  rw [← card_biUnion fun _ _ _ _ hne => disjoint_filter_eq S s hne]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

private theorem exists_section_of_subset_image {α β : Type*} [DecidableEq β]
    {S : Finset α} {s : α → β} {V : Finset β} (hV : V ⊆ S.image s) :
    ∃ T₀ : Finset α, T₀ ⊆ S ∧ T₀.image s = V ∧ #T₀ = #V ∧
      ∀ v ∈ V, ∃ x ∈ T₀, s x = v := by
  classical
  have hpick : ∀ v ∈ V, ∃ x ∈ S, s x = v := fun v hv => mem_image.mp (hV hv)
  let T₀ : Finset α := V.attach.image fun v => Classical.choose (hpick v.val v.property)
  have hT₀img : T₀.image s = V := by
    ext w
    simp only [T₀, image_image, mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change s (Classical.choose (hpick v hv)) ∈ V
      rwa [(Classical.choose_spec (hpick v hv)).2]
    · exact fun hw => ⟨w, hw, (Classical.choose_spec (hpick w hw)).2⟩
  refine ⟨T₀, fun x hx => by
      obtain ⟨v, -, rfl⟩ := mem_image.mp hx
      exact (Classical.choose_spec (hpick v.val v.property)).1,
    hT₀img, le_antisymm (card_image_le.trans_eq card_attach) (hT₀img ▸ card_image_le),
    fun v hv => ⟨Classical.choose (hpick v hv), mem_image.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩,
      (Classical.choose_spec (hpick v hv)).2⟩⟩

private theorem exists_disjoint_pairs_of_max_mult_le {α β : Type*} [DecidableEq β] (s : α → β) :
    ∀ (k : ℕ) (S : Finset α), #S = 2 * k →
      (∀ v : β, #(S.filter fun i => s i = v) ≤ k) →
      ∃ L : List (Finset α), L.length = k ∧ L.Pairwise _root_.Disjoint ∧
        ∀ T ∈ L, T ⊆ S ∧ #(T.image s) = 2 := by
  classical
  intro k
  induction k with
  | zero => exact fun _ _ _ => ⟨[], rfl, List.Pairwise.nil, fun _ hT => nomatch hT⟩
  | succ k ih =>
    intro S hS hmult
    let f : α → ℕ := fun i => #(S.filter fun j => s j = s i)
    obtain ⟨a, haS, hamax⟩ := S.exists_max_image f (card_pos.mp (by omega))
    let Sother := S.filter fun i => s i ≠ s a
    have hSother_ne : Sother.Nonempty := by
      have := hmult (s a)
      have hsum := card_filter_add_card_filter_not (s := S) fun i => s i = s a
      change #(S.filter fun i => s i = s a) + #Sother = #S at hsum
      exact card_pos.mp (by omega)
    obtain ⟨b, hbother, hbmax⟩ := Sother.exists_max_image f hSother_ne
    have hbS : b ∈ S := (mem_filter.mp hbother).1
    have hsba : s b ≠ s a := (mem_filter.mp hbother).2
    have hba : b ≠ a := fun h => hsba (congrArg s h)
    let S' := (S.erase a).erase b
    have hS'sub : S' ⊆ S := (erase_subset b _).trans (erase_subset a S)
    have hS'card : #((S.erase a).erase b) = 2 * k := by finset_card
    have hS'mult : ∀ v : β, #(S'.filter fun i => s i = v) ≤ k := fun v => by
      have hdrop_x : ∀ x ∈ S, x ∉ S' → #(S'.filter fun i => s i = s x) ≤ k := fun x hxS hxNot => by
        have := card_fiber_drop_of_notMem hS'sub s hxS hxNot
        have := hmult (s x)
        omega
      by_cases hva : v = s a
      · exact hva ▸ hdrop_x a haS fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl
      · by_cases hvb : v = s b
        · exact hvb ▸ hdrop_x b hbS fun hm => (mem_erase.mp hm).1 rfl
        · by_contra hgt
          have hvle := card_le_card (filter_subset_filter (fun i => s i = v) hS'sub)
          obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < #(S.filter fun i => s i = v))
          have hcm := mem_filter.mp hc
          have hfa : #(S.filter fun j => s j = v) ≤ #(S.filter fun j => s j = s a) :=
            hcm.2 ▸ hamax c hcm.1
          have hfb : #(S.filter fun j => s j = v) ≤ #(S.filter fun j => s j = s b) :=
            hcm.2 ▸ hbmax c (mem_filter.mpr ⟨hcm.1, hcm.2.symm ▸ hva⟩)
          have h3 := sum_card_fibers_le S s {s a, s b, v}
          rw [sum_insert (by simp [hsba.symm, Ne.symm hva]),
            sum_insert (by simp [Ne.symm hvb]), sum_singleton] at h3
          omega
    obtain ⟨L, hLlen, hLdisj, hL⟩ := ih S' hS'card hS'mult
    refine ⟨{a, b} :: L, by rw [List.length_cons, hLlen], List.pairwise_cons.mpr ⟨fun T hT =>
      disjoint_left.mpr fun x hxab hxT => (mem_insert.mp hxab).elim
        (fun h => (mem_erase.mp (mem_erase.mp ((hL T hT).1 hxT)).2).1 h)
        (fun h => (mem_erase.mp ((hL T hT).1 hxT)).1 (mem_singleton.mp h)),
      hLdisj⟩, fun T hT => (List.mem_cons.mp hT).elim (fun h => h ▸
        ⟨insert_subset haS (singleton_subset_iff.mpr hbS), by
          rw [image_insert, image_singleton, card_insert_of_notMem
            (mem_singleton.not.mpr hsba.symm), card_singleton]⟩)
        (fun h => ⟨(hL T h).1.trans hS'sub, (hL T h).2⟩)⟩

private def choiceSums {α : Type*} [DecidableEq α] {p : ℕ}
    (s : α → ZMod p) : List (Finset α) → Finset (ZMod p)
  | [] => {0}
  | T :: L => T.image s + choiceSums s L

private theorem choiceSums_nonempty {α : Type*} [DecidableEq α] {p : ℕ}
    (s : α → ZMod p) :
    ∀ L : List (Finset α), (∀ T ∈ L, T.Nonempty) → (choiceSums s L).Nonempty
  | [], _ => singleton_nonempty 0
  | T :: L, hne =>
    ((hne T (List.mem_cons_self ..)).image s).add
      (choiceSums_nonempty s L fun T' hT' => hne T' (List.mem_cons_of_mem _ hT'))

private theorem card_choiceSums_ge {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : α → ZMod p) :
    ∀ L : List (Finset α), (∀ T ∈ L, T.Nonempty) →
      min p (1 + (L.map fun T => #(T.image s) - 1).sum) ≤ #(choiceSums s L)
  | [], _ => by
    have := hp.two_le
    simp only [choiceSums, List.map_nil, List.sum_nil, add_zero, card_singleton]
    omega
  | T :: L, hne => by
    have hTne : (T.image s).Nonempty := (hne T (List.mem_cons_self ..)).image s
    have hcd := ZMod.cauchy_davenport hp hTne
      (choiceSums_nonempty s L fun T' hT' => hne T' (List.mem_cons_of_mem _ hT'))
    have hih := card_choiceSums_ge hp s L fun T' hT' => hne T' (List.mem_cons_of_mem _ hT')
    have hTpos : 1 ≤ #(T.image s) := card_pos.mpr hTne
    simp only [choiceSums, List.map_cons, List.sum_cons]
    omega

private theorem exists_subset_of_mem_choiceSums {α : Type*} [DecidableEq α] {p : ℕ}
    (s : α → ZMod p) :
    ∀ (L : List (Finset α)), L.Pairwise _root_.Disjoint →
      ∀ x ∈ choiceSums s L,
        ∃ I : Finset α, #I = L.length ∧ (∀ i ∈ I, ∃ T ∈ L, i ∈ T) ∧ ∑ i ∈ I, s i = x
  | [], _, x, hx => by
    rw [choiceSums, mem_singleton] at hx
    exact ⟨∅, rfl, fun i hi => absurd hi (notMem_empty i), by rw [sum_empty, hx]⟩
  | T :: L, hdisj, x, hx => by
    rw [List.pairwise_cons] at hdisj
    rw [choiceSums, mem_add] at hx
    obtain ⟨v, hv, y, hy, hvy⟩ := hx
    obtain ⟨a, haT, rfl⟩ := mem_image.mp hv
    obtain ⟨I, hIcard, hImem, hIsum⟩ := exists_subset_of_mem_choiceSums s L hdisj.2 y hy
    have haNotI : a ∉ I := fun haI =>
      let ⟨T', hT'L, haT'⟩ := hImem a haI
      Finset.disjoint_left.mp (hdisj.1 T' hT'L) haT haT'
    refine ⟨insert a I, by rw [card_insert_of_notMem haNotI, hIcard, List.length_cons],
      fun i hi => (mem_insert.mp hi).elim (fun h => ⟨T, List.mem_cons_self .., h ▸ haT⟩) fun h =>
        let ⟨T', hT'L, hiT'⟩ := hImem i h
        ⟨T', List.mem_cons_of_mem _ hT'L, hiT'⟩,
      by rw [sum_insert haNotI, hIsum, hvy]⟩

private theorem exists_choice_list_prime_ge_five {p : ℕ} (hp5 : 5 ≤ p)
    {α : Type*} (S : Finset α) (hS : #S = 2 * p - 2) (s : α → ZMod p)
    (hmult_le : ∀ v : ZMod p, #(S.filter fun i => s i = v) ≤ p - 1)
    (himg3 : 3 ≤ #(S.image s)) :
    ∃ L : List (Finset α), L.length = p - 2 ∧ L.Pairwise _root_.Disjoint ∧
      (∀ T ∈ L, T ⊆ S ∧ T.Nonempty) ∧
      p ≤ 1 + (L.map fun T => #(T.image s) - 1).sum := by
  classical
  let Big := (S.image s).filter fun v => p - 2 ≤ #(S.filter fun i => s i = v)
  have hBig_le : #Big ≤ 2 := by_contra fun hgt => by
    have hge : #Big * (p - 2) ≤ ∑ v ∈ Big, #(S.filter fun i => s i = v) := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => (mem_filter.mp hv).2
    have := hge.trans (sum_card_fibers_le S s Big)
    have := Nat.mul_le_mul_right (p - 2) (by omega : 3 ≤ #Big)
    omega
  have hBig_sub : Big ⊆ S.image s := filter_subset _ _
  obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq (s := (S.image s) \ Big) (n := 3 - #Big) (by
    rw [card_sdiff_of_subset hBig_sub]
    omega)
  have hVcard : #(Big ∪ W) = 3 := by
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right hWsub), hWcard]
    omega
  obtain ⟨T₀, hT₀sub, hT₀img, hT₀card, hT₀mem⟩ :=
    exists_section_of_subset_image (union_subset hBig_sub (hWsub.trans sdiff_subset))
  rw [hVcard] at hT₀card
  let S₁ := S \ T₀
  have hS₁card : #S₁ = 2 * p - 5 := by
    dsimp only [S₁]
    finset_card
  have hS₁mult_le : ∀ v : ZMod p, #(S₁.filter fun i => s i = v) ≤ p - 2 := fun v => by
    by_cases hv : p - 2 ≤ #(S.filter fun i => s i = v)
    · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(S.filter fun i => s i = v))
      obtain ⟨x₀, hx₀T₀, hsx₀⟩ := hT₀mem v <| mem_union_left W <|
        mem_filter.mpr ⟨mem_image.mpr ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩, hv⟩
      have hdrop : #(S₁.filter fun i => s i = v) + 1 ≤ #(S.filter fun i => s i = v) :=
        hsx₀ ▸ card_fiber_drop_of_notMem sdiff_subset s (hT₀sub hx₀T₀)
          fun hm => (mem_sdiff.mp hm).2 hx₀T₀
      have := hmult_le v
      omega
    · exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by omega)
  have huniq : ∀ {v₁ v₂ : ZMod p}, #(S₁.filter fun i => s i = v₁) = p - 2 →
      #(S₁.filter fun i => s i = v₂) = p - 2 → v₁ = v₂ := fun {v₁ v₂} h1 h2 =>
    by_contra fun hne => by
      have h2f := sum_card_fibers_le S₁ s {v₁, v₂}
      rw [sum_pair hne] at h2f
      omega
  obtain ⟨w, hwS₁, hwmax⟩ :=
    S₁.exists_max_image (fun i => #(S₁.filter fun j => s j = s i)) (card_pos.mp (by omega))
  let S₂ := S₁.erase w
  have hS₂mult : ∀ v : ZMod p, #(S₂.filter fun i => s i = v) ≤ p - 3 := fun v => by
    by_cases hvw : v = s w
    · have hdw : #(S₂.filter fun i => s i = s w) + 1 ≤ #(S₁.filter fun i => s i = s w) :=
        card_fiber_drop_of_notMem (erase_subset w S₁) s hwS₁ (notMem_erase w S₁)
      have := hS₁mult_le (s w)
      rw [hvw]
      omega
    · have hle_S₁ := hS₁mult_le v
      have hne_max : #(S₁.filter fun i => s i = v) ≠ p - 2 := fun hEq => by
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(S₁.filter fun i => s i = v))
        have hwx := (mem_filter.mp hx).2 ▸ hwmax x (mem_filter.mp hx).1
        exact hvw (huniq hEq (le_antisymm (hS₁mult_le (s w)) (hEq ▸ hwx)))
      exact (card_le_card (filter_subset_filter _ (erase_subset w S₁))).trans (by omega)
  have hS₂card : #(S₁.erase w) = 2 * (p - 3) := by finset_card
  obtain ⟨L', hL'len, hL'disj, hL'⟩ :=
    exists_disjoint_pairs_of_max_mult_le s (p - 3) S₂ hS₂card hS₂mult
  refine ⟨T₀ :: L', by
      rw [List.length_cons, hL'len]
      omega,
    List.pairwise_cons.mpr ⟨fun T hT =>
      disjoint_sdiff.mono_right ((hL' T hT).1.trans (erase_subset w S₁)), hL'disj⟩,
    fun T hT => (List.mem_cons.mp hT).elim (fun h => h ▸ ⟨hT₀sub, card_pos.mp (by omega)⟩) fun h =>
      ⟨((hL' T h).1.trans (erase_subset w S₁)).trans sdiff_subset,
        (card_pos.mp ((hL' T h).2 ▸ Nat.zero_lt_two)).of_image⟩, by
      rw [List.map_cons, List.sum_cons, hT₀img, hVcard,
        List.map_congr_left (g := fun _ => 1) fun T hT => by rw [(hL' T hT).2],
        List.map_const', List.sum_replicate, smul_eq_mul, mul_one, hL'len]
      omega⟩

private theorem inverse_egz_finset_prime {p : ℕ} (hp : p.Prime) {α : Type*}
    (S : Finset α) (hS : #S = 2 * p - 2) (s : α → ZMod p)
    (hno : ∀ I ⊆ S, #I = p → ∑ i ∈ I, s i ≠ 0) : HasTwoUnitFibers S s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hmult_le : ∀ v : ZMod p, #(S.filter fun i => s i = v) ≤ p - 1 := fun v => by
    by_contra hgt
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq (by omega : p ≤ #(S.filter fun i => s i = v))
    exact hno I (hIsub.trans (filter_subset _ _)) hIcard
      (sum_const_zmod_eq_zero hIcard fun i hi => (mem_filter.mp (hIsub hi)).2)
  by_cases himg : #(S.image s) ≤ 2
  · have hsum_fibers : ∑ v ∈ S.image s, #(S.filter fun i => s i = v) = #S :=
      (card_eq_sum_card_fiberwise (f := s) (t := S.image s) fun _ h => mem_image_of_mem s h).symm
    have himg2 : #(S.image s) = 2 := by
      have hle : #S ≤ #(S.image s) * (p - 1) := by
        rw [← hsum_fibers, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun v _ => hmult_le v
      by_contra hne2
      have := Nat.mul_le_mul_right (p - 1) (by omega : #(S.image s) ≤ 1)
      omega
    obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp himg2
    have hsum2 : #(S.filter fun i => s i = a) + #(S.filter fun i => s i = b) = 2 * p - 2 := by
      rw [← hS, ← hsum_fibers, hpair, sum_pair hab]
    have ha_le := hmult_le a
    have hb_le := hmult_le b
    exact ⟨a, b, Ne.isUnit (sub_ne_zero.mpr hab.symm), by omega, by omega⟩
  · exfalso
    have himg3 : 3 ≤ #(S.image s) := by omega
    have hp3 : 3 ≤ p := by
      have := (card_le_univ (S.image s)).trans_eq (ZMod.card p)
      omega
    have hpair_list :
        ∃ L : List (Finset α), L.length = p - 2 ∧ L.Pairwise _root_.Disjoint ∧
          (∀ T ∈ L, T ⊆ S ∧ T.Nonempty) ∧
          p ≤ 1 + (L.map fun T => #(T.image s) - 1).sum := by
      by_cases hp3_eq : p = 3
      · subst hp3_eq
        obtain ⟨V, hVsub, hVcard⟩ := exists_subset_card_eq himg3
        obtain ⟨T₀, hT₀sub, hT₀img, hT₀card, -⟩ := exists_section_of_subset_image hVsub
        exact ⟨[T₀], rfl, List.pairwise_singleton _ _,
          fun T hT => (List.mem_singleton.mp hT) ▸ ⟨hT₀sub, card_pos.mp (by omega)⟩, by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hT₀img,
              hVcard]
            omega⟩
      · have hne4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
        exact exists_choice_list_prime_ge_five (by omega) S hS s hmult_le himg3
    obtain ⟨L, hLlen, hLdisj, hLsub, hLsum⟩ := hpair_list
    have hcard_ge := card_choiceSums_ge hp s L fun T hT => (hLsub T hT).2
    have hcard_eq : #(choiceSums s L) = Fintype.card (ZMod p) := by
      have hle := card_le_univ (choiceSums s L)
      rw [ZMod.card p] at hle ⊢
      omega
    obtain ⟨J, hJcard, hJmem, hJsum⟩ := exists_subset_of_mem_choiceSums s L hLdisj _
      (eq_univ_of_card _ hcard_eq ▸ mem_univ (∑ i ∈ S, s i))
    have hJsub : J ⊆ S := fun i hi =>
      let ⟨T, hTL, hiT⟩ := hJmem i hi
      (hLsub T hTL).1 hiT
    apply hno (S \ J) sdiff_subset (by finset_card)
    rw [sum_sdiff_eq_sub hJsub, hJsum, sub_self]

/-! ### Composite Inverse EGZ via bundled normalized block context (`MulEGZCtx`) -/

private theorem swap_rigidity_zmod {b : ℕ} (hb : 2 ≤ b) {ι : Type*}
    (𝒜 : Finset ι) (h𝒜card : #𝒜 = 2 * b - 2) (I₀ : ι) (hI₀ : I₀ ∈ 𝒜) (q₁ q₂ : ι → ZMod b)
    (hagree : ∀ I ∈ 𝒜, I ≠ I₀ → q₂ I = q₁ I)
    (h1 : HasTwoUnitFibers 𝒜 q₁) (h2 : HasTwoUnitFibers 𝒜 q₂) :
    q₂ I₀ = q₁ I₀ := by
  classical
  have : NeZero b := ⟨by omega⟩
  have : Nontrivial (ZMod b) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨α, β, hu1, hα1, hβ1⟩ := h1
  obtain ⟨α', β', hu2, hα2, hβ2⟩ := h2
  have hcover1 := cover_of_two_fibers hb h𝒜card hu1 hα1 hβ1
  have hcover2 := cover_of_two_fibers hb h𝒜card hu2 hα2 hβ2
  have hmult2 : ∀ v : ZMod b, #(𝒜.filter fun I => q₂ I = v) = 0 ∨
      #(𝒜.filter fun I => q₂ I = v) = b - 1 := fun v => by
    by_cases hv1 : v = α'
    · exact Or.inr (hv1 ▸ hα2)
    · by_cases hv2 : v = β'
      · exact Or.inr (hv2 ▸ hβ2)
      · exact Or.inl <| card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun I hI hv =>
          (hcover2 I hI).elim (fun h => hv1 (hv.symm.trans h)) (fun h => hv2 (hv.symm.trans h))
  by_cases hb2 : b = 2
  · subst hb2
    obtain ⟨I₁, hI₁⟩ : (𝒜.erase I₀).Nonempty := by finset_card
    have hI₁mem := mem_erase.mp hI₁
    have hne : ∀ q : ι → ZMod 2, #(𝒜.filter fun I => q I = q I₀) ≤ 1 → q I₀ ≠ q I₁ :=
      fun q hle heq => by
        have : {I₀, I₁} ⊆ 𝒜.filter fun I => q I = q I₀ :=
          insert_subset (mem_filter.mpr ⟨hI₀, rfl⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hI₁mem.2, heq.symm⟩))
        have := (card_pair hI₁mem.1.symm).symm.trans_le (card_le_card this)
        omega
    have hq1 := hne q₁ (by rcases hcover1 I₀ hI₀ with h | h <;> rw [h] <;> omega)
    have hq2 := hne q₂ (by rcases hmult2 (q₂ I₀) with h | h <;> omega)
    rw [hagree I₁ hI₁mem.2 hI₁mem.1] at hq2
    exact (by decide : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y) _ _ _ hq2 hq1
  · have hq1_val : #(𝒜.filter fun I => q₁ I = q₁ I₀) = b - 1 := by
      rcases hcover1 I₀ hI₀ with h | h <;> rw [h] <;> assumption
    have herase_card : #((𝒜.erase I₀).filter fun I => q₁ I = q₁ I₀) = b - 2 := by
      have hmem : I₀ ∈ 𝒜.filter fun I => q₁ I = q₁ I₀ := mem_filter.mpr ⟨hI₀, rfl⟩
      rw [show (𝒜.erase I₀).filter (fun I => q₁ I = q₁ I₀) =
          (𝒜.filter fun I => q₁ I = q₁ I₀).erase I₀ by
        ext I
        grind]
      finset_card
    have hge : b - 2 ≤ #(𝒜.filter fun I => q₂ I = q₁ I₀) :=
      herase_card ▸ card_le_card fun I hI => by
        simp only [mem_filter, mem_erase] at hI ⊢
        exact ⟨hI.1.2, (hagree I hI.1.2 hI.1.1).trans hI.2⟩
    have hEq_b1 : #(𝒜.filter fun I => q₂ I = q₁ I₀) = b - 1 := by
      rcases hmult2 (q₁ I₀) with h | h <;> omega
    by_contra hne
    have hle : #(𝒜.filter fun I => q₂ I = q₁ I₀) ≤ #((𝒜.erase I₀).filter fun I => q₁ I = q₁ I₀) :=
      card_le_card fun I hI => by
        rw [mem_filter] at hI
        have hIne : I ≠ I₀ := fun h => hne (h ▸ hI.2)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hIne, hI.1⟩, (hagree I hI.1 hIne).symm.trans hI.2⟩
    omega

/-- Inductive hypothesis for composite Inverse EGZ at modulus `b`. -/
private def InverseEGZAt (b : ℕ) : Prop :=
  ∀ {β : Type u} (T : Finset β), #T = 2 * b - 2 → ∀ t : β → ZMod b,
    (∀ J ⊆ T, #J = b → ∑ j ∈ J, t j ≠ 0) → HasTwoUnitFibers T t

private theorem contra_of_b_blocks {p b : ℕ} (hp1 : 1 ≤ p) (hb1 : 1 ≤ b) {α : Type u}
    {S : Finset α} {s : α → ZMod (p * b)}
    (hno : ∀ I ⊆ S, #I = p * b → ∑ i ∈ I, s i ≠ 0) {𝒞 : Finset (Finset α)} (h𝒞card : #𝒞 = b)
    (h𝒞disj : (𝒞 : Set (Finset α)).Pairwise _root_.Disjoint)
    (h𝒞 : ∀ I ∈ 𝒞, I ⊆ S ∧ #I = p ∧
      ∑ i ∈ I, ZMod.castHom (dvd_mul_right p b) (ZMod p) (s i) = 0)
    (h𝒞sum : ∑ I ∈ 𝒞, (((∑ i ∈ I, (s i).val) / p : ℕ) : ZMod b) = 0) : False := by
  classical
  exact hno (𝒞.biUnion id) (biUnion_subset.mpr fun I hI => (h𝒞 I hI).1)
    (by rw [card_biUnion_const h𝒞disj (fun I hI => (h𝒞 I hI).2.1), h𝒞card, mul_comm])
    (zmod_mul_sum_biUnion_eq_zero hp1 hb1 𝒞 h𝒞disj s (fun I hI => (h𝒞 I hI).2.2) h𝒞sum)

private theorem contra_of_2b1_blocks {p b : ℕ} (hp1 : 1 ≤ p) (hb1 : 1 ≤ b) {α : Type u}
    {S : Finset α} {s : α → ZMod (p * b)}
    (hno : ∀ I ⊆ S, #I = p * b → ∑ i ∈ I, s i ≠ 0) {ℬ : Finset (Finset α)}
    (hℬcard : #ℬ = 2 * b - 1) (hℬdisj : (ℬ : Set (Finset α)).Pairwise _root_.Disjoint)
    (hℬ : ∀ I ∈ ℬ, I ⊆ S ∧ #I = p ∧
      ∑ i ∈ I, ZMod.castHom (dvd_mul_right p b) (ZMod p) (s i) = 0) : False := by
  obtain ⟨𝒞, h𝒞sub, h𝒞card, h𝒞sum⟩ := ZMod.erdos_ginzburg_ziv (s := ℬ)
    (fun I => (((∑ i ∈ I, (s i).val) / p : ℕ) : ZMod b)) (by rw [hℬcard])
  exact contra_of_b_blocks hp1 hb1 hno h𝒞card (hℬdisj.mono h𝒞sub)
    (fun I hI => hℬ I (h𝒞sub hI)) h𝒞sum

/-- Bundled normalized block decomposition for the composite Inverse EGZ step `p * b`. -/
private structure MulEGZCtx (p b : ℕ) (α : Type u) [DecidableEq α] where
  hp : p.Prime
  hb : 2 ≤ b
  S : Finset α
  hS : #S = 2 * (p * b) - 2
  𝒜 : Finset (Finset α)
  h𝒜card : #𝒜 = 2 * b - 2
  h𝒜disj : (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint
  s' : α → ZMod (p * b)
  hs'_no : ∀ I ⊆ S, #I = p * b → ∑ i ∈ I, s' i ≠ 0
  h𝒜 : ∀ I ∈ 𝒜, I ⊆ S ∧ #I = p ∧
    ∑ i ∈ I, ZMod.castHom (dvd_mul_right p b) (ZMod p) (s' i) = 0
  hR₀ : #((S \ 𝒜.biUnion id).filter fun i =>
    ZMod.castHom (dvd_mul_right p b) (ZMod p) (s' i) = 0) = p - 1
  hR₁ : #((S \ 𝒜.biUnion id).filter fun i =>
    ZMod.castHom (dvd_mul_right p b) (ZMod p) (s' i) = 1) = p - 1

private theorem inverse_egz_isUnit_sub_of_two_fibers {n : ℕ} (hn : 2 ≤ n)
    {α : Type u} {S U V : Finset α} {s' : α → ZMod n} {a' b' : ZMod n}
    (hU_sub : U ⊆ S) (hV_sub : V ⊆ S) (hU_card : #U = n - 1) (hV_card : #V = n - 1)
    (hUV_disj : _root_.Disjoint U V) (ha' : ∀ x ∈ U, s' x = a') (hb' : ∀ x ∈ V, s' x = b')
    (ha'b'_ne : a' ≠ b') (hs'_no : ∀ I ⊆ S, #I = n → ∑ i ∈ I, s' i ≠ 0) :
    IsUnit (b' - a') := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val (b' - a'), ZMod.isUnit_iff_coprime, Nat.Coprime]
  by_contra hne1
  let d := (b' - a').val.gcd n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right _ _
  have hd_dvd_v : d ∣ (b' - a').val := Nat.gcd_dvd_left _ _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd_n) fun hdeq =>
    ha'b'_ne (sub_eq_zero.mp (by
      rw [← ZMod.natCast_zmod_val (b' - a'), ZMod.natCast_eq_zero_iff]
      exact (dvd_of_eq hdeq.symm).trans hd_dvd_v)).symm
  let k := n / d
  have hk_pos : 1 ≤ k := Nat.div_pos hd_lt.le hd_pos
  have hk_lt : k < n := Nat.div_lt_self (by omega) (by omega)
  obtain ⟨J₁, hJ₁sub, hJ₁card⟩ := exists_subset_card_eq (s := V) (n := k) (by omega)
  obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := exists_subset_card_eq (s := U) (n := n - k) (by omega)
  have hJdisj : _root_.Disjoint J₀ J₁ := hUV_disj.mono hJ₀sub hJ₁sub
  apply hs'_no (J₀ ∪ J₁) (union_subset (hJ₀sub.trans hU_sub) (hJ₁sub.trans hV_sub)) (by finset_card)
  rw [sum_union hJdisj, sum_congr rfl fun i hi => ha' i (hJ₀sub hi), sum_const, hJ₀card,
    sum_congr rfl fun i hi => hb' i (hJ₁sub hi), sum_const, hJ₁card, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hk_lt.le, CharP.cast_eq_zero, zero_sub,
    show -(k : ZMod n) * a' + (k : ZMod n) * b' = (k : ZMod n) * (b' - a') by ring,
    ← ZMod.natCast_zmod_val (b' - a'), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨q, hq⟩ := hd_dvd_v
  exact ⟨q, by rw [hq, ← mul_assoc, Nat.div_mul_cancel hd_dvd_n]⟩

private abbrev MulEGZCtx.π {p b : ℕ} {α : Type u} [DecidableEq α] (_ : MulEGZCtx p b α) :
    ZMod (p * b) →+* ZMod p := ZMod.castHom (dvd_mul_right p b) (ZMod p)

section MulEGZCtx

variable {p b : ℕ} {α : Type u} [DecidableEq α] (C : MulEGZCtx p b α)
include C

private abbrev MulEGZCtx.R : Finset α := C.S \ C.𝒜.biUnion id

private abbrev MulEGZCtx.𝒜t (t : ZMod p) : Finset (Finset α) :=
  C.𝒜.filter fun I => ∀ i ∈ I, C.π (C.s' i) = t

private abbrev MulEGZCtx.St (t : ZMod p) : Finset α := C.S.filter fun i => C.π (C.s' i) = t

private theorem MulEGZCtx.disj_R {I : Finset α} (hI : I ∈ C.𝒜) : _root_.Disjoint I C.R :=
  disjoint_sdiff.mono_left (subset_biUnion_of_mem id hI)

private theorem MulEGZCtx.hR_card : #C.R = 2 * p - 2 := by
  have hp2 := C.hp.two_le
  have hb := C.hb
  have hsub : C.𝒜.biUnion id ⊆ C.S := biUnion_subset.mpr fun I hI => (C.h𝒜 I hI).1
  have hmul : (2 * b - 2) * p = 2 * (p * b) - 2 * p := by
    rw [Nat.sub_mul]
    ring_nf
  have hpb : 2 * p ≤ p * b := mul_comm p b ▸ Nat.mul_le_mul_right p hb
  rw [card_sdiff_of_subset hsub,
    card_biUnion_const C.h𝒜disj (fun I hI => (C.h𝒜 I hI).2.1), C.h𝒜card, C.hS]
  omega

private theorem MulEGZCtx.rem_two_fibers {I : Finset α} (hI : I ∈ C.𝒜)
    {J : Finset α} (hJsub : J ⊆ I ∪ C.R) (hJcard : #J = p)
    (hJsum : ∑ i ∈ J, C.π (C.s' i) = 0) :
    ∃ a₁ b₁ : ZMod p,
      #(((I ∪ C.R) \ J).filter fun i => C.π (C.s' i) = a₁) = p - 1 ∧
      #(((I ∪ C.R) \ J).filter fun i => C.π (C.s' i) = b₁) = p - 1 ∧
      ∀ x ∈ (I ∪ C.R) \ J, C.π (C.s' x) = a₁ ∨ C.π (C.s' x) = b₁ := by
  have hp2 := C.hp.two_le
  have hb := C.hb
  have hIR_disj := C.disj_R hI
  have hIcard := (C.h𝒜 I hI).2.1
  have hRc := C.hR_card
  have hrem_card : #((I ∪ C.R) \ J) = 2 * p - 2 := by finset_card
  suffices hnoK : ∀ K ⊆ (I ∪ C.R) \ J, #K = p → ∑ i ∈ K, C.π (C.s' i) ≠ 0 by
    obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ :=
      inverse_egz_finset_prime C.hp ((I ∪ C.R) \ J) hrem_card (C.π ∘ C.s') hnoK
    exact ⟨a₁, b₁, ha₁, hb₁, cover_of_two_fibers hp2 hrem_card hab₁ ha₁ hb₁⟩
  intro K hKsub hKcard hKsum
  have hsub_disj : ∀ {X : Finset α}, X ⊆ I ∪ C.R → ∀ I' ∈ C.𝒜.erase I, _root_.Disjoint X I' :=
    fun hX I' hI' => (disjoint_union_left.mpr ⟨C.h𝒜disj hI (mem_erase.mp hI').2
      (mem_erase.mp hI').1.symm, (C.disj_R (mem_erase.mp hI').2).symm⟩).mono_left hX
  have hJ_disj := hsub_disj hJsub
  have hK_disj := hsub_disj (hKsub.trans sdiff_subset)
  have hJnot := notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hJ_disj
  have hK_disj_ins : ∀ X ∈ insert J (C.𝒜.erase I), _root_.Disjoint K X := fun X hX =>
    (mem_insert.mp hX).elim (fun h => h ▸ (disjoint_sdiff.mono_right hKsub).symm) (hK_disj X)
  have hKnot := notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hK_disj_ins
  refine contra_of_2b1_blocks C.hp.one_le (by omega) C.hs'_no
    (ℬ := insert K (insert J (C.𝒜.erase I))) (by
      rw [card_insert_of_notMem hKnot, card_insert_of_notMem hJnot, card_erase_of_mem hI, C.h𝒜card]
      omega)
    (pairwise_disjoint_insert (pairwise_disjoint_insert (C.h𝒜disj.mono (erase_subset I C.𝒜))
      hJ_disj) hK_disj_ins) fun X hX => (mem_insert.mp hX).elim
        (fun h => h ▸ ⟨(hKsub.trans sdiff_subset).trans
          (union_subset (C.h𝒜 I hI).1 sdiff_subset), hKcard, hKsum⟩)
        fun hX => (mem_insert.mp hX).elim
          (fun h => h ▸ ⟨hJsub.trans (union_subset (C.h𝒜 I hI).1 sdiff_subset), hJcard, hJsum⟩)
          fun h => C.h𝒜 X (mem_erase.mp h).2

private abbrev MulEGZCtx.Rt (t : ZMod p) : Finset α := C.R.filter fun i => C.π (C.s' i) = t

private theorem MulEGZCtx.block_no_hit {I : Finset α} {t other : ZMod p} {z x₀ : α}
    (hI : I ∈ C.𝒜) (htne : t ≠ other) (hRt_c : #(C.Rt t) = p - 1) (hRoth_c : #(C.Rt other) = p - 1)
    (hz : z ∈ I) (hzt : C.π (C.s' z) ≠ t) (hzo : C.π (C.s' z) ≠ other)
    (hx₀I : x₀ ∈ I) (hx₀ : C.π (C.s' x₀) = t) : False := by
  have hp1 := C.hp.one_le
  have hp2 := C.hp.two_le
  have hIR_disj := C.disj_R hI
  have hdisj_R : _root_.Disjoint (C.Rt t) (C.Rt other) := disjoint_filter_eq C.R (C.π ∘ C.s') htne
  have hU_R : C.Rt t ∪ C.Rt other = C.R :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
      rw [card_union_of_disjoint hdisj_R, hRt_c, hRoth_c, C.hR_card]
      omega)
  let J := insert x₀ (C.Rt t)
  have hx₀Rt : x₀ ∉ C.Rt t := fun hm => Finset.disjoint_left.mp hIR_disj hx₀I (filter_subset _ _ hm)
  have hJcard : #J = p := (card_insert_of_notMem hx₀Rt).trans (hRt_c ▸ Nat.sub_add_cancel hp1)
  obtain ⟨a₁, b₁, ha₁, hb₁, hcover_rem⟩ := C.rem_two_fibers hI
    (insert_subset (mem_union_left C.R hx₀I) ((filter_subset _ _).trans subset_union_right)) hJcard
    (sum_const_zmod_eq_zero hJcard fun i hi =>
      (mem_insert.mp hi).elim (fun h => h ▸ hx₀) fun h => (mem_filter.mp h).2)
  have hrem_eq : (I ∪ C.R) \ J = I.erase x₀ ∪ C.Rt other := by
    have hIR := Finset.disjoint_left.mp hIR_disj
    have hR := Finset.disjoint_left.mp hdisj_R
    ext x
    simp only [J, ← hU_R, mem_sdiff, mem_union, mem_insert, mem_erase]
    grind
  have ho_in : C.Rt other ⊆ ((I ∪ C.R) \ J).filter fun i => C.π (C.s' i) = other := fun x hx =>
    mem_filter.mpr ⟨hrem_eq.symm ▸ mem_union_right _ hx, (mem_filter.mp hx).2⟩
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(C.Rt other))
  have hoab : other = a₁ ∨ other = b₁ :=
    (mem_filter.mp (ho_in hy)).2 ▸ hcover_rem y (mem_filter.mp (ho_in hy)).1
  have ho_exact : ((I ∪ C.R) \ J).filter (fun i => C.π (C.s' i) = other) = C.Rt other :=
    (eq_of_subset_of_card_le ho_in (by
      rw [hRoth_c]
      exact (hoab.elim (fun h => h ▸ ha₁) (fun h => h ▸ hb₁)).le)).symm
  have hneo : ∀ x ∈ I.erase x₀, C.π (C.s' x) ≠ other := fun x hx ho =>
    Finset.disjoint_left.mp hIR_disj (erase_subset x₀ I hx)
      (filter_subset _ _ (ho_exact ▸ mem_filter.mpr ⟨hrem_eq.symm ▸ mem_union_left _ hx, ho⟩))
  have hz_rem : z ∈ (I ∪ C.R) \ J :=
    hrem_eq.symm ▸ mem_union_left _ (mem_erase.mpr ⟨fun h => hzt (h ▸ hx₀), hz⟩)
  have hI_const : ∀ x ∈ I.erase x₀, C.π (C.s' x) = C.π (C.s' z) := fun x hx => by
    have := hcover_rem x (hrem_eq.symm ▸ mem_union_left _ hx)
    have := hcover_rem z hz_rem
    have := hneo x hx
    grind
  have hIsum := (C.h𝒜 I hI).2.2
  rw [← add_sum_erase I (fun i => C.π (C.s' i)) hx₀I, hx₀, sum_congr rfl hI_const, sum_const,
    card_erase_of_mem hx₀I, (C.h𝒜 I hI).2.1, nsmul_eq_mul, Nat.cast_sub hp1, Nat.cast_one,
    CharP.cast_eq_zero, zero_sub, neg_one_mul] at hIsum
  exact hzt (by linear_combination -hIsum)

private theorem MulEGZCtx.block_no_third_val {I : Finset α} {z : α} (hI : I ∈ C.𝒜) (hz : z ∈ I)
    (hz0 : C.π (C.s' z) ≠ 0) (hz1 : C.π (C.s' z) ≠ 1)
    (hex0 : ∀ x ∈ I, C.π (C.s' x) ≠ 0) (hex1 : ∀ x ∈ I, C.π (C.s' x) ≠ 1) : False := by
  have : Fact p.Prime := ⟨C.hp⟩
  have hp2 := C.hp.two_le
  have hIR_disj := C.disj_R hI
  have hR₀c : #(C.Rt 0) = p - 1 := C.hR₀
  have hR₁c : #(C.Rt 1) = p - 1 := C.hR₁
  have hR₀₁_disj : _root_.Disjoint (C.Rt 0) (C.Rt 1) :=
    disjoint_filter_eq C.R (C.π ∘ C.s') zero_ne_one
  let r := (C.π (C.s' z)).val
  have hr_lt : r < p := ZMod.val_lt _
  have hr2 : 2 ≤ r := by
    have h0 : r ≠ 0 := fun h => hz0 <| by
      simpa only [r, h, Nat.cast_zero] using (ZMod.natCast_zmod_val (C.π (C.s' z))).symm
    have h1 : r ≠ 1 := fun h => hz1 <| by
      simpa only [r, h, Nat.cast_one] using (ZMod.natCast_zmod_val (C.π (C.s' z))).symm
    omega
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := exists_subset_card_eq (s := C.Rt 1) (n := p - r) (by omega)
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := exists_subset_card_eq (s := C.Rt 0) (n := r - 1) (by omega)
  let J := insert z (B₁ ∪ B₀)
  have hB₁B₀ : _root_.Disjoint B₁ B₀ := hR₀₁_disj.symm.mono hB₁sub hB₀sub
  have hB_sub : B₁ ∪ B₀ ⊆ C.R :=
    union_subset (hB₁sub.trans (filter_subset _ _)) (hB₀sub.trans (filter_subset _ _))
  have hzNotB : z ∉ B₁ ∪ B₀ := fun hm => Finset.disjoint_left.mp hIR_disj hz (hB_sub hm)
  have hJcard : #(insert z (B₁ ∪ B₀)) = p := by finset_card
  have hJsum : ∑ i ∈ J, C.π (C.s' i) = 0 := by
    rw [sum_insert hzNotB, sum_union hB₁B₀,
      sum_congr rfl fun i hi => (mem_filter.mp (hB₁sub hi)).2, sum_const, hB₁card,
      nsmul_eq_mul, mul_one, sum_eq_zero fun i hi => (mem_filter.mp (hB₀sub hi)).2,
      add_zero, ← ZMod.natCast_zmod_val (C.π (C.s' z)), ← Nat.cast_add,
      show r + (p - r) = p by omega, CharP.cast_eq_zero]
  obtain ⟨a₁, b₁, _, _, hcover_rem⟩ := C.rem_two_fibers hI
    (insert_subset (mem_union_left C.R hz) (hB_sub.trans subset_union_right)) hJcard hJsum
  have hIcard := (C.h𝒜 I hI).2.1
  obtain ⟨y₀, hy₀⟩ : (C.Rt 0 \ B₀).Nonempty := by finset_card
  obtain ⟨y₁, hy₁⟩ : (C.Rt 1 \ B₁).Nonempty := by finset_card
  obtain ⟨z', hz'⟩ : (I.erase z).Nonempty := by finset_card
  have hIR := Finset.disjoint_left.mp hIR_disj
  have h01 := Finset.disjoint_left.mp hR₀₁_disj
  have hmemR : ∀ {x}, x ∈ C.R → x ∉ B₁ → x ∉ B₀ → x ∈ (I ∪ C.R) \ J := fun hxR h1 h0 => by
    simp only [J, mem_sdiff, mem_union, mem_insert]
    grind
  have hc0 := (mem_filter.mp (mem_sdiff.mp hy₀).1).2 ▸ hcover_rem y₀
    (hmemR (filter_subset _ _ (mem_sdiff.mp hy₀).1)
      (fun h => h01 (mem_sdiff.mp hy₀).1 (hB₁sub h)) (mem_sdiff.mp hy₀).2)
  have hc1 := (mem_filter.mp (mem_sdiff.mp hy₁).1).2 ▸ hcover_rem y₁
    (hmemR (filter_subset _ _ (mem_sdiff.mp hy₁).1) (mem_sdiff.mp hy₁).2
      (fun h => h01 (hB₀sub h) (mem_sdiff.mp hy₁).1))
  have hcz' := hcover_rem z' (by
    have hz'_m := mem_erase.mp hz'
    simp only [mem_sdiff, mem_union, mem_insert]
    grind)
  have := hex0 z' (mem_erase.mp hz').2
  have := hex1 z' (mem_erase.mp hz').2
  have : (0 : ZMod p) ≠ 1 := zero_ne_one
  grind

private theorem MulEGZCtx.block_mono {I : Finset α} (hI : I ∈ C.𝒜) :
    (∀ i ∈ I, C.π (C.s' i) = 0) ∨ (∀ i ∈ I, C.π (C.s' i) = 1) := by
  have : Fact p.Prime := ⟨C.hp⟩
  have hp2 := C.hp.two_le
  have hall01 : ∀ z ∈ I, C.π (C.s' z) = 0 ∨ C.π (C.s' z) = 1 := fun z hz => by
    by_contra hnot
    push Not at hnot
    by_cases hex0 : ∃ x₀ ∈ I, C.π (C.s' x₀) = 0
    · obtain ⟨x₀, hx₀I, hx₀⟩ := hex0
      exact C.block_no_hit hI zero_ne_one C.hR₀ C.hR₁ hz hnot.1 hnot.2 hx₀I hx₀
    · by_cases hex1 : ∃ x₁ ∈ I, C.π (C.s' x₁) = 1
      · obtain ⟨x₁, hx₁I, hx₁⟩ := hex1
        exact C.block_no_hit hI one_ne_zero C.hR₁ C.hR₀ hz hnot.2 hnot.1 hx₁I hx₁
      · push Not at hex0 hex1
        exact C.block_no_third_val hI hz hnot.1 hnot.2 hex0 hex1
  let I₁ := I.filter fun i => C.π (C.s' i) = 1
  have hsum1 : ∑ i ∈ I, C.π (C.s' i) = (#I₁ : ZMod p) := by
    rw [sum_congr rfl fun i hi => show C.π (C.s' i) = if C.π (C.s' i) = 1 then 1 else 0 from
      (hall01 i hi).elim (fun h0 => by simp only [h0, zero_ne_one, ↓reduceIte])
        (fun h1 => by simp only [h1, ↓reduceIte]), sum_boole]
  have hI₁dvd : p ∣ #I₁ := (ZMod.natCast_eq_zero_iff #I₁ p).mp (hsum1.symm.trans (C.h𝒜 I hI).2.2)
  have hI₁le : #I₁ ≤ p := (card_le_card (filter_subset _ _)).trans_eq (C.h𝒜 I hI).2.1
  rcases eq_zero_or_eq_of_dvd_of_lt hI₁dvd (by omega) with h0 | hp_eq
  · exact Or.inl fun i hi => (hall01 i hi).resolve_right fun hi1 =>
      (filter_eq_empty_iff.mp (card_eq_zero.mp h0)) hi hi1
  · have heq : I₁ = I := eq_of_subset_of_card_le (filter_subset _ _)
      (by rw [hp_eq, (C.h𝒜 I hI).2.1])
    exact Or.inr fun i hi => (mem_filter.mp (show i ∈ I₁ from heq.symm ▸ hi)).2

private theorem MulEGZCtx.block_swap (ih_b : InverseEGZAt.{u} b)
    {I : Finset α} (hI : I ∈ C.𝒜) {x₁ : α} (hx₁ : x₁ ∈ I)
    {x₂ : α} (hx₂ : x₂ ∈ C.R) (hπeq : C.π (C.s' x₁) = C.π (C.s' x₂)) :
    C.s' x₂ = C.s' x₁ := by
  have hp1 := C.hp.one_le
  have hb1 : 1 ≤ b := le_trans one_le_two C.hb
  have : NeZero (p * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let q : Finset α → ZMod b := fun J => (((∑ i ∈ J, (C.s' i).val) / p : ℕ) : ZMod b)
  have h𝒜_no_b : ∀ ℬ ⊆ C.𝒜, #ℬ = b → ∑ J ∈ ℬ, q J ≠ 0 := fun ℬ hℬsub hℬcard hℬsum =>
    contra_of_b_blocks hp1 hb1 C.hs'_no hℬcard (C.h𝒜disj.mono hℬsub)
      (fun J hJ => C.h𝒜 J (hℬsub hJ)) hℬsum
  let I' := insert x₂ (I.erase x₁)
  have hx₂I : x₂ ∉ I := fun hm => Finset.disjoint_left.mp (C.disj_R hI) hm hx₂
  have hIcard := (C.h𝒜 I hI).2.1
  have hI'card : #I' = p := by
    dsimp only [I']
    finset_card
  have hI'sum : ∑ i ∈ I', C.π (C.s' i) = 0 := by
    rw [sum_insert (fun hm => hx₂I (erase_subset x₁ I hm)), ← hπeq,
      add_sum_erase I (fun i => C.π (C.s' i)) hx₁]
    exact (C.h𝒜 I hI).2.2
  let q' : Finset α → ZMod b := Function.update q I (q I')
  have h𝒜_no_b' : ∀ ℬ ⊆ C.𝒜, #ℬ = b → ∑ J ∈ ℬ, q' J ≠ 0 := fun ℬ hℬsub hℬcard hℬsum => by
    by_cases hIℬ : I ∈ ℬ
    · have hI'disj : ∀ J ∈ ℬ.erase I, _root_.Disjoint I' J := fun J hJ =>
        disjoint_left.mpr fun y hyI' hyJ => (mem_insert.mp hyI').elim
          (fun h => Finset.disjoint_left.mp (C.disj_R (hℬsub (mem_erase.mp hJ).2)) (h ▸ hyJ) hx₂)
          (fun h => Finset.disjoint_left.mp
            (C.h𝒜disj hI (hℬsub (mem_erase.mp hJ).2) (mem_erase.mp hJ).1.symm)
            (erase_subset x₁ I h) hyJ)
      have hI'not := notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hI'disj
      refine contra_of_b_blocks hp1 hb1 C.hs'_no (𝒞 := insert I' (ℬ.erase I)) (by finset_card)
        (pairwise_disjoint_insert (C.h𝒜disj.mono ((erase_subset I ℬ).trans hℬsub)) hI'disj)
        (fun J hJ => (mem_insert.mp hJ).elim
          (fun h => h ▸ ⟨insert_subset (sdiff_subset hx₂)
            ((erase_subset x₁ I).trans (C.h𝒜 I hI).1), hI'card, hI'sum⟩)
          fun h => C.h𝒜 J (hℬsub (erase_subset I ℬ h))) ?_
      rw [sum_insert hI'not]
      rw [← add_sum_erase ℬ q' hIℬ, show q' I = q I' from Function.update_self I (q I') q,
        show ∑ J ∈ ℬ.erase I, q' J = ∑ J ∈ ℬ.erase I, q J from
          sum_congr rfl fun J hJ => Function.update_of_ne (mem_erase.mp hJ).1 (q I') q] at hℬsum
      exact hℬsum
    · exact h𝒜_no_b ℬ hℬsub hℬcard <| by
        rw [← hℬsum]
        exact sum_congr rfl fun J hJ =>
          (Function.update_of_ne (fun h : J = I => hIℬ (h ▸ hJ)) (q I') q).symm
  have hq_eq : q I' = q I := by
    simpa only [q', Function.update_self] using swap_rigidity_zmod C.hb C.𝒜 C.h𝒜card I hI q q'
      (fun _ _ hne => Function.update_of_ne hne (q I') q) (ih_b C.𝒜 C.h𝒜card q h𝒜_no_b)
      (ih_b C.𝒜 C.h𝒜card q' h𝒜_no_b')
  have hdvd1 := dvd_sum_val_of_castHom_eq_zero hp1 hb1 I C.s' (C.h𝒜 I hI).2.2
  have hdvd2 := dvd_sum_val_of_castHom_eq_zero hp1 hb1 I' C.s' hI'sum
  have hsum_eq : ∑ i ∈ I', C.s' i = ∑ i ∈ I, C.s' i := by
    rw [zmod_sum_eq_cast_sum_val, zmod_sum_eq_cast_sum_val, ZMod.natCast_eq_natCast_iff]
    change (∑ i ∈ I', (C.s' i).val) % (p * b) = (∑ i ∈ I, (C.s' i).val) % (p * b)
    rw [← Nat.mul_div_cancel' hdvd2, ← Nat.mul_div_cancel' hdvd1,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact congrArg (p * ·) ((ZMod.natCast_eq_natCast_iff _ _ b).mp hq_eq)
  rw [sum_insert (fun hm => hx₂I (erase_subset x₁ I hm)), ← add_sum_erase I C.s' hx₁] at hsum_eq
  exact add_right_cancel hsum_eq

private theorem MulEGZCtx.fiber_const_and_le (ih_b : InverseEGZAt.{u} b) {t : ZMod p}
    (hmono : ∀ I ∈ C.𝒜, ∀ x ∈ I, C.π (C.s' x) = t → ∀ y ∈ I, C.π (C.s' y) = t)
    (hRtc : #(C.R.filter fun i => C.π (C.s' i) = t) = p - 1) :
    #(C.St t) = #(C.𝒜t t) * p + (p - 1) ∧ #(C.𝒜t t) ≤ b - 1 ∧
      (1 ≤ #(C.𝒜t t) → ∃ v : ZMod (p * b), ∀ x ∈ C.St t, C.s' x = v) := by
  have hp2 := C.hp.two_le
  have hEq : C.St t = (C.𝒜t t).biUnion id ∪ C.R.filter fun i => C.π (C.s' i) = t := by
    have h𝒜S : ∀ I ∈ C.𝒜, ∀ x ∈ I, x ∈ C.S := fun I hI x hx => (C.h𝒜 I hI).1 hx
    ext x
    simp only [mem_filter, mem_union, mem_biUnion, mem_sdiff, id_eq]
    grind
  have hcard : #(C.St t) = #(C.𝒜t t) * p + (p - 1) := by
    rw [hEq, card_union_of_disjoint (disjoint_sdiff.mono
        (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)) (filter_subset _ _)),
      card_biUnion_const (C.h𝒜disj.mono (filter_subset _ _))
        (fun I hI => (C.h𝒜 I (mem_filter.mp hI).1).2.1), hRtc]
  have hconst : 1 ≤ #(C.𝒜t t) → ∃ v : ZMod (p * b), ∀ x ∈ C.St t, C.s' x = v := fun hpos => by
    obtain ⟨I₀, hI₀⟩ := card_pos.mp (by omega : 0 < #(C.𝒜t t))
    obtain ⟨r₀, hr₀⟩ := card_pos.mp (by omega : 0 < #(C.R.filter fun i => C.π (C.s' i) = t))
    have hI₀c := (C.h𝒜 I₀ (mem_filter.mp hI₀).1).2.1
    obtain ⟨x₀, hx₀⟩ : I₀.Nonempty := by finset_card
    refine ⟨C.s' r₀, fun x hx => ?_⟩
    rw [hEq, mem_union, mem_biUnion] at hx
    rcases hx with ⟨I, hI, hxI⟩ | hxRt
    · exact (C.block_swap ih_b (mem_filter.mp hI).1 hxI (filter_subset _ _ hr₀)
        (((mem_filter.mp hI).2 x hxI).trans (mem_filter.mp hr₀).2.symm)).symm
    · exact (C.block_swap ih_b (mem_filter.mp hI₀).1 hx₀ (filter_subset _ _ hxRt)
        (((mem_filter.mp hI₀).2 x₀ hx₀).trans (mem_filter.mp hxRt).2.symm)).trans
        (C.block_swap ih_b (mem_filter.mp hI₀).1 hx₀ (filter_subset _ _ hr₀)
          (((mem_filter.mp hI₀).2 x₀ hx₀).trans (mem_filter.mp hr₀).2.symm)).symm
  refine ⟨hcard, ?_, hconst⟩
  by_contra hgt
  obtain ⟨v, hv⟩ := hconst (by omega)
  have hpb_le : p * b ≤ #(C.St t) := by
    have : b * p ≤ #(C.𝒜t t) * p := Nat.mul_le_mul_right p (by omega)
    rw [hcard, mul_comm p b]
    omega
  obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq hpb_le
  exact C.hs'_no J (hJsub.trans (filter_subset _ _)) hJcard
    (sum_const_zmod_eq_zero hJcard fun i hi => hv i (hJsub hi))

private theorem MulEGZCtx.two_fibers (ih_b : InverseEGZAt.{u} b) : HasTwoUnitFibers C.S C.s' := by
  have : Fact p.Prime := ⟨C.hp⟩
  have hp2 := C.hp.two_le
  have hb := C.hb
  have hpb_ge : 2 * p ≤ p * b := mul_comm p b ▸ Nat.mul_le_mul_right p hb
  have h𝒜_cards : #(C.𝒜t 0) + #(C.𝒜t 1) = 2 * b - 2 := by
    have hdisj : _root_.Disjoint (C.𝒜t 0) (C.𝒜t 1) := disjoint_filter.mpr fun I hI h0 h1 => by
      have hIc := (C.h𝒜 I hI).2.1
      obtain ⟨x, hx⟩ : I.Nonempty := by finset_card
      exact zero_ne_one ((h0 x hx).symm.trans (h1 x hx))
    have hunion : C.𝒜t 0 ∪ C.𝒜t 1 = C.𝒜 := by
      ext I
      simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hI => (C.block_mono hI).imp (And.intro hI) (And.intro hI)⟩
    rw [← card_union_of_disjoint hdisj, hunion, C.h𝒜card]
  obtain ⟨hU_card', h𝒜₀_lt, hU_const⟩ := C.fiber_const_and_le ih_b
    (fun I hI x hxI hx0 =>
      (C.block_mono hI).resolve_right fun h1 => zero_ne_one (hx0.symm.trans (h1 x hxI))) C.hR₀
  obtain ⟨hV_card', h𝒜₁_lt, hV_const⟩ := C.fiber_const_and_le ih_b
    (fun I hI x hxI hx1 =>
      (C.block_mono hI).resolve_left fun h0 => zero_ne_one ((h0 x hxI).symm.trans hx1)) C.hR₁
  obtain ⟨a', ha'⟩ := hU_const (by omega)
  obtain ⟨b', hb'⟩ := hV_const (by omega)
  have hpb_st : ∀ t, #(C.St t) = #(C.𝒜t t) * p + (p - 1) → #(C.𝒜t t) = b - 1 →
      #(C.St t) = p * b - 1 := fun _ hc hAt => by
    rw [hc, hAt, Nat.sub_mul, one_mul, mul_comm b p]
    omega
  have hU_pb : #(C.St 0) = p * b - 1 := hpb_st 0 hU_card' (by omega)
  have hV_pb : #(C.St 1) = p * b - 1 := hpb_st 1 hV_card' (by omega)
  have hUV_disj : _root_.Disjoint (C.St 0) (C.St 1) :=
    disjoint_filter_eq C.S (C.π ∘ C.s') zero_ne_one
  have hUV_union : C.St 0 ∪ C.St 1 = C.S :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) (by
      rw [card_union_of_disjoint hUV_disj, hU_pb, hV_pb, C.hS]
      omega)
  have ha'b'_ne : a' ≠ b' := fun heq => by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(C.St 0))
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(C.St 1))
    exact zero_ne_one ((ha' x hx ▸ (mem_filter.mp hx).2).symm.trans
      ((congrArg C.π heq).trans (hb' y hy ▸ (mem_filter.mp hy).2)))
  have hcov : ∀ x ∈ C.S, x ∈ C.St 0 ∨ x ∈ C.St 1 := fun x hx => mem_union.mp (hUV_union.symm ▸ hx)
  refine ⟨a', b', inverse_egz_isUnit_sub_of_two_fibers (by omega) (filter_subset _ _)
      (filter_subset _ _) hU_pb hV_pb hUV_disj ha' hb' ha'b'_ne C.hs'_no, ?_, ?_⟩
  · rw [show (C.S.filter fun i => C.s' i = a') = C.St 0 by
      ext x
      have := hcov x
      grind]
    exact hU_pb
  · rw [show (C.S.filter fun i => C.s' i = b') = C.St 1 by
      ext x
      have := hcov x
      grind]
    exact hV_pb

end MulEGZCtx

private theorem inverse_egz_of_affine {n : ℕ} {α : Type u} {S : Finset α}
    {s : α → ZMod n} (cu : (ZMod n)ˣ) (u₀ : ZMod n)
    (h : HasTwoUnitFibers S fun i => cu.val * (s i - u₀)) :
    HasTwoUnitFibers S s := by
  obtain ⟨a', b', hu', ha', hb'⟩ := h
  let a := (cu⁻¹ : (ZMod n)ˣ).val * a' + u₀
  let b := (cu⁻¹ : (ZMod n)ˣ).val * b' + u₀
  have hfilt : ∀ w' : ZMod n,
      (S.filter fun i => s i = (cu⁻¹ : (ZMod n)ˣ).val * w' + u₀) =
        S.filter fun i => cu.val * (s i - u₀) = w' := fun w' => by
    ext x
    simp only [mem_filter]
    refine and_congr_right fun _ => ⟨fun hx => by
      rw [hx, add_sub_cancel_right, ← mul_assoc, Units.mul_inv, one_mul], fun hx => by
      have := congrArg (fun y => (cu⁻¹ : (ZMod n)ˣ).val * y) hx
      simp only [← mul_assoc, Units.inv_mul, one_mul] at this
      exact eq_add_of_sub_eq this⟩
  refine ⟨a, b, ?_, by rwa [hfilt a'], by rwa [hfilt b']⟩
  exact (show b - a = (cu⁻¹ : (ZMod n)ˣ).val * (b' - a') by
    simp only [a, b]
    ring) ▸ (Units.isUnit cu⁻¹).mul hu'

private theorem inverse_egz_finset_mul {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b)
    (ih_b : InverseEGZAt.{u} b) {α : Type u} (S : Finset α) (hS : #S = 2 * (p * b) - 2)
    (s : α → ZMod (p * b)) (hno : ∀ I ⊆ S, #I = p * b → ∑ i ∈ I, s i ≠ 0) :
    HasTwoUnitFibers S s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hpb_ge : 2 * p ≤ p * b := mul_comm p b ▸ Nat.mul_le_mul_right p hb
  have : NeZero (p * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let π : ZMod (p * b) →+* ZMod p := ZMod.castHom (dvd_mul_right p b) (ZMod p)
  have hmul_sub : (2 * b - 2) * p = 2 * (p * b) - 2 * p := by
    rw [Nat.sub_mul]
    ring_nf
  obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := extract_disjoint_blocks
    (fun I => #I = p ∧ ∑ i ∈ I, π (s i) = 0) p
    (fun _ hI => card_pos.mp (by omega)) (fun _ hI => le_of_eq hI.1)
    S (2 * b - 2) (2 * p - 1) (fun R _ hR => ZMod.erdos_ginzburg_ziv (π ∘ s) hR) (by omega)
  let R := S \ 𝒜.biUnion id
  have hR_card : #R = 2 * p - 2 := by
    dsimp only [R]
    rw [card_sdiff_of_subset ((biUnion_subset (t := id)).mpr fun I hI => (h𝒜 I hI).1),
      card_biUnion_const h𝒜disj (fun I hI => (h𝒜 I hI).2.1), h𝒜card, hS]
    omega
  have hR_no : ∀ I ⊆ R, #I = p → ∑ i ∈ I, π (s i) ≠ 0 := fun I₀ hI₀sub hI₀card hI₀sum => by
    have hI₀disj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I := fun I hI =>
      sdiff_disjoint.mono hI₀sub (subset_biUnion_of_mem id hI)
    exact contra_of_2b1_blocks hp.one_le (le_trans one_le_two hb) hno (ℬ := insert I₀ 𝒜) (by
        rw [card_insert_of_notMem (notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hI₀disj),
          h𝒜card]
        omega)
      (pairwise_disjoint_insert h𝒜disj hI₀disj) fun I hI =>
        (mem_insert.mp hI).elim (fun h => h ▸ ⟨hI₀sub.trans sdiff_subset, hI₀card, hI₀sum⟩) (h𝒜 I)
  obtain ⟨u, v, huv_unit, hRu, hRv⟩ := inverse_egz_finset_prime hp R hR_card (π ∘ s) hR_no
  have huv_ne : v - u ≠ 0 := huv_unit.ne_zero
  obtain ⟨cu, hcu⟩ := ZMod.unitsMap_surjective (dvd_mul_right p b) huv_unit.unit⁻¹
  have hc_cast : π cu.val = (v - u)⁻¹ := by
    simpa only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val,
      IsUnit.unit_spec] using congrArg Units.val hcu
  let u₀ : ZMod (p * b) := (u.val : ZMod (p * b))
  let s' : α → ZMod (p * b) := fun i => cu.val * (s i - u₀)
  have hπ_s' : ∀ i, π (s' i) = (v - u)⁻¹ * (π (s i) - u) := fun i => by
    rw [show π (s' i) = π cu.val * (π (s i) - π u₀) by simp only [s', map_mul, map_sub], hc_cast,
      show π u₀ = u by rw [show π u₀ = (u.val : ZMod p) from map_natCast π u.val,
        ZMod.natCast_zmod_val]]
  refine inverse_egz_of_affine cu u₀ (MulEGZCtx.two_fibers
    { hp, hb, S, hS, 𝒜, h𝒜card, h𝒜disj, s'
      hs'_no := fun I hIsub hIcard hsum =>
        hno I hIsub hIcard <| cu.isUnit.mul_right_eq_zero.mp <| by
          rwa [← mul_sum, sum_sub_distrib, sum_const_zmod_eq_zero hIcard fun _ _ => rfl, sub_zero]
            at hsum
      h𝒜 := fun I hI => ⟨(h𝒜 I hI).1, (h𝒜 I hI).2.1, by
        rw [sum_congr rfl fun i _ => hπ_s' i, ← mul_sum, sum_sub_distrib, (h𝒜 I hI).2.2,
          sum_const_zmod_eq_zero (h𝒜 I hI).2.1 fun _ _ => rfl, sub_zero, mul_zero]⟩
      hR₀ := (show (R.filter fun i => π (s' i) = 0) = R.filter fun i => π (s i) = u by
        ext i
        simp only [mem_filter, hπ_s', mul_eq_zero, inv_eq_zero, huv_ne, false_or, sub_eq_zero]) ▸
          hRu
      hR₁ := (show (R.filter fun i => π (s' i) = 1) = R.filter fun i => π (s i) = v by
        ext i
        simp only [mem_filter, hπ_s', inv_mul_eq_iff_eq_mul₀ huv_ne, mul_one, sub_eq_iff_eq_add,
          sub_add_cancel]) ▸ hRv } ih_b)

private theorem inverse_egz_finset {n : ℕ} (hn : 2 ≤ n) :
    ∀ {α : Type u} (S : Finset α), #S = 2 * n - 2 → ∀ s : α → ZMod n,
      (∀ I ⊆ S, #I = n → ∑ i ∈ I, s i ≠ 0) → HasTwoUnitFibers S s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpr : n.Prime
    · exact fun S hS s hno => inverse_egz_finset_prime hpr S hS s hno
    · obtain ⟨p, hp, ⟨b, rfl⟩⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hb2 : 2 ≤ b := by
        rcases b with _ | _ | b
        · simp only [mul_zero] at hn
          omega
        · exact absurd hp (by simpa only [Nat.zero_add, mul_one] using hpr)
        · omega
      exact fun S hS s hno =>
        inverse_egz_finset_mul hp hb2 (ih b (lt_mul_of_one_lt_left (by omega) hp.one_lt) hb2)
          S hS s hno

/-! ### Public Erdős–Ginzburg–Ziv and Inverse EGZ / Davenport Theorems -/

public section

/-- **Erdős–Ginzburg–Ziv Theorem (1961):** for every `n ≥ 1`, every sequence of `2 * n - 1`
elements in `ZMod n` contains a length-`n` zero-sum subsequence. -/
theorem erdos_ginzburg_ziv {n : ℕ} (hn : 1 ≤ n) (s : Fin (2 * n - 1) → ZMod n) :
    ∃ I : Finset (Fin (2 * n - 1)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  rcases n with _ | m
  · omega
  · obtain ⟨I, -, hI⟩ := ZMod.erdos_ginzburg_ziv (s := (univ : Finset (Fin (2 * (m + 1) - 1)))) s
      (by simp only [card_univ, Fintype.card_fin, le_refl])
    exact ⟨I, hI⟩

/-- **Complete Inverse Erdős–Ginzburg–Ziv Theorem** (prime AND composite `n ≥ 2`): a sequence of
length `2 * n - 2` in `ZMod n` avoids length-`n` zero-sums if and only if it consists of `n - 1`
copies of `a` and `n - 1` copies of `b` with `IsUnit (b - a)`. -/
theorem erdos_ginzburg_ziv_inverse_iff {n : ℕ} (hn : 2 ≤ n) (s : Fin (2 * n - 2) → ZMod n) :
    (∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, s i ≠ 0) ↔
      ∃ a b : ZMod n, IsUnit (b - a) ∧
        #{i : Fin (2 * n - 2) | s i = a} = n - 1 ∧
        #{i : Fin (2 * n - 2) | s i = b} = n - 1 := by
  constructor
  · exact fun hno => inverse_egz_finset hn univ (by simp only [card_univ, Fintype.card_fin]) s
      (fun I _ hI => hno I hI)
  · rintro ⟨a, b, hu, ha, hb⟩ I hI hsum
    have : NeZero n := ⟨by omega⟩
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    have hab : a ≠ b := fun h => not_isUnit_zero (by rwa [h, sub_self] at hu)
    have hcov := cover_of_two_fibers hn (by simp only [card_univ, Fintype.card_fin]) hu ha hb
    let A := I.filter fun i => s i = a
    let B := I.filter fun i => s i = b
    have hAB_disj : _root_.Disjoint A B := disjoint_filter_eq I s hab
    have hAB_eq : A ∪ B = I := by
      ext i
      have := hcov i (mem_univ i)
      simp only [A, B, mem_union, mem_filter]
      grind
    have hcard_sum : #A + #B = n := by rw [← card_union_of_disjoint hAB_disj, hAB_eq, hI]
    have hA_le : #A ≤ n - 1 := (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq ha
    have hB_le : #B ≤ n - 1 := (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq hb
    have hsum_calc : ∑ i ∈ I, s i = (#B : ZMod n) * (b - a) := by
      rw [← hAB_eq, sum_union hAB_disj,
        sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul,
        sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul,
        eq_neg_of_add_eq_zero_left (by
          rw [← Nat.cast_add, hcard_sum, CharP.cast_eq_zero] : (#A : ZMod n) + (#B : ZMod n) = 0)]
      ring
    rw [hsum_calc] at hsum
    have := Nat.eq_zero_of_dvd_of_lt
      ((ZMod.natCast_eq_zero_iff _ n).mp (hu.mul_left_eq_zero.mp hsum)) (by omega)
    omega

/-- Unit-exact sharpness of `2 * n - 1`: for every `n ≥ 2`, there is a `(2 * n - 2)`-sequence in
`ZMod n` with no length-`n` zero-sum subsequence. -/
theorem exists_no_card_zero_sum_zmod {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (2 * n - 2) → ZMod n,
      ∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, s i ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let s : Fin (2 * n - 2) → ZMod n := fun i => if i.val < n - 1 then 0 else 1
  refine ⟨s, (erdos_ginzburg_ziv_inverse_iff hn s).mpr ⟨0, 1, by
    rw [sub_zero]
    exact isUnit_one, ?_, ?_⟩⟩
  · rw [show (univ.filter fun i : Fin (2 * n - 2) => s i = 0) =
        univ.filter fun i : Fin (2 * n - 2) => i.val < n - 1 by
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      have : (0 : ZMod n) ≠ 1 := zero_ne_one
      grind,
      Fin.card_filter_val_lt_of_le (by omega)]
  · rw [show (univ.filter fun i : Fin (2 * n - 2) => s i = 1) =
        univ.filter fun i : Fin (2 * n - 2) => n - 1 ≤ i.val by
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      have : (0 : ZMod n) ≠ 1 := zero_ne_one
      grind,
      Cslib.ForMathlib.Fin.card_filter_le_val]
    omega

/-- **Complete Inverse Cyclic Davenport Theorem** (`∀ n ≥ 2`): a sequence of length `n - 1` in
`ZMod n` is zero-sum-free if and only if it is constant equal to a unit `u : ZMod n`. -/
theorem inverse_davenport_zmod_iff {n : ℕ} (hn : 2 ≤ n) (s : Fin (n - 1) → ZMod n) :
    (∀ I : Finset (Fin (n - 1)), I.Nonempty → ∑ i ∈ I, s i ≠ 0) ↔
      ∃ u : ZMod n, IsUnit u ∧ ∀ i : Fin (n - 1), s i = u := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  constructor
  · intro hno
    let t : Fin (2 * n - 2) → ZMod n := zeroPad (2 * n - 2) s
    have hpad_card : #(univ.filter fun i : Fin (2 * n - 2) => n - 1 ≤ i.val) = n - 1 := by
      rw [Cslib.ForMathlib.Fin.card_filter_le_val]
      omega
    have ht_no : ∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, t i ≠ 0 := fun I hI hsum => by
      obtain ⟨J, hJne, -, hJsum⟩ :=
        exists_subset_of_zeroPad (m := n - 1) (N := 2 * n - 2) (by omega) s I (by omega)
      exact hno J hJne (hJsum.trans hsum)
    obtain ⟨a, b, hu, ha, hb⟩ := (erdos_ginzburg_ziv_inverse_iff hn t).mp ht_no
    have hcover : ∀ i : Fin (2 * n - 2), t i = a ∨ t i = b := fun i =>
      cover_of_two_fibers hn (by simp only [card_univ, Fintype.card_fin]) hu ha hb i (mem_univ i)
    have hzero_pad : univ.filter (fun i : Fin (2 * n - 2) => n - 1 ≤ i.val) ⊆
        univ.filter (fun i : Fin (2 * n - 2) => t i = 0) := fun i hi => by
      have := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by grind⟩
    have hfinish : ∀ {c d : ZMod n}, IsUnit (d - c) →
        #(univ.filter fun j : Fin (2 * n - 2) => t j = c) = n - 1 →
        (∀ j : Fin (2 * n - 2), t j = c ∨ t j = d) → t ⟨n - 1, by omega⟩ = c →
        ∃ u' : ZMod n, IsUnit u' ∧ ∀ i : Fin (n - 1), s i = u' := by
      intro c d hcd hcc hcov htc
      have hc0 : c = 0 := by grind
      subst hc0
      have h0eq : univ.filter (fun j : Fin (2 * n - 2) => t j = 0) =
          univ.filter (fun j : Fin (2 * n - 2) => n - 1 ≤ j.val) :=
        (eq_of_subset_of_card_le hzero_pad (by rw [hcc, hpad_card])).symm
      refine ⟨d, by rwa [sub_zero] at hcd, fun i => ?_⟩
      have hi_ne0 : t ⟨i.val, by omega⟩ ≠ 0 := fun h0 => by
        have hm := mem_filter.mp (h0eq ▸ mem_filter.mpr
          ⟨mem_univ (⟨i.val, by omega⟩ : Fin (2 * n - 2)), h0⟩)
        exact absurd hm.2 (not_le.mpr i.isLt)
      have := hcov ⟨i.val, by omega⟩
      grind
    rcases hcover ⟨n - 1, by omega⟩ with h | h
    · exact hfinish hu ha hcover h
    · exact hfinish (by simpa only [neg_sub] using hu.neg) hb (fun j => (hcover j).symm) h
  · rintro ⟨u, hu, hconst⟩ I hIne hsum
    rw [sum_congr rfl fun i _ => hconst i, sum_const, nsmul_eq_mul] at hsum
    have hI0 := (ZMod.natCast_eq_zero_iff #I n).mp (hu.mul_left_eq_zero.mp hsum)
    have hIpos : 0 < #I := card_pos.mpr hIne
    have hIle : #I ≤ n - 1 := (card_le_univ I).trans_eq (Fintype.card_fin (n - 1))
    have := Nat.eq_zero_of_dvd_of_lt hI0 (by omega)
    omega

end

end Cslib.Combinatorics.Additive
