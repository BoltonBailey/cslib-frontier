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

private theorem filter_union_eq_of_card_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {f : α → β} {a b : β} (hab : a ≠ b)
    (hcard : #S ≤ #(S.filter fun i => f i = a) + #(S.filter fun i => f i = b)) :
    (S.filter fun i => f i = a) ∪ (S.filter fun i => f i = b) = S :=
  eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rwa [card_union_of_disjoint (disjoint_filter_eq S f hab)])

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
  have hu_eq := filter_union_eq_of_card_sum (S := S) (f := f) hab (by omega)
  intro x hx
  rw [← hu_eq, mem_union, mem_filter, mem_filter] at hx
  exact hx.imp And.right And.right

private theorem sum_card_fibers_le {α β : Type*} [DecidableEq β] (S : Finset α) (s : α → β)
    (V : Finset β) : ∑ v ∈ V, #(S.filter fun i => s i = v) ≤ #S := by
  classical
  rw [← card_biUnion fun _ _ _ _ hne => disjoint_filter_eq S s hne]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

private theorem exists_disjoint_pairs_of_max_mult_le {α β : Type*} [DecidableEq β]
    (s : α → β) :
    ∀ (k : ℕ) (S : Finset α), #S = 2 * k →
      (∀ v : β, #(S.filter fun i => s i = v) ≤ k) →
      ∃ ℱ : Finset (Finset α), #ℱ = k ∧ (ℱ : Set (Finset α)).Pairwise _root_.Disjoint ∧
        (∀ T ∈ ℱ, T ⊆ S ∧ #(T.image s) = 2) ∧ ∀ x ∈ S, ∃ T ∈ ℱ, x ∈ T
  | 0, S, hS, _ => ⟨∅, rfl, by simp only [coe_empty, Set.pairwise_empty],
      fun _ h => absurd h (notMem_empty _), fun x hx => absurd (card_pos.mpr ⟨x, hx⟩) (by omega)⟩
  | k + 1, S, hS, hm => by
    classical
    let F (v : β) := S.filter fun i => s i = v
    let f (i : α) := #(F (s i))
    obtain ⟨a, haS, hamax⟩ := S.exists_max_image f (card_pos.mp (by omega))
    obtain ⟨b, hbo, hbm⟩ := (S.filter fun i => ¬ s i = s a).exists_max_image f <| card_pos.mp (by
      have := hm (s a)
      have := card_filter_add_card_filter_not (s := S) fun i => s i = s a
      omega)
    obtain ⟨hbS, hsba⟩ := mem_filter.mp hbo
    have hba : b ≠ a := fun h => hsba (congrArg s h)
    let S' := (S.erase a).erase b
    have hsub : S' ⊆ S := (erase_subset b _).trans (erase_subset a S)
    have hdrop : ∀ x ∈ S, x ∉ S' → #(S'.filter fun i => s i = s x) ≤ k :=
      fun x hxS hxNot => Nat.le_of_lt_succ <| (card_le_card (t := (F (s x)).erase x) fun y hy =>
        mem_erase.mpr ⟨fun h => hxNot (h ▸ (mem_filter.mp hy).1),
          mem_filter.mpr ⟨hsub (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩⟩).trans_lt <|
        (card_erase_lt_of_mem (s := F (s x)) (mem_filter.mpr ⟨hxS, rfl⟩)).trans_le (hm (s x))
    have hS'mult : ∀ v : β, #(S'.filter fun i => s i = v) ≤ k := fun v => by
      by_cases hva : v = s a
      · exact hva ▸ hdrop a haS fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
      · by_cases hvb : v = s b
        · exact hvb ▸ hdrop b hbS fun h => (mem_erase.mp h).1 rfl
        · by_contra hgt
          have hvle : #(S'.filter fun i => s i = v) ≤ #(F v) :=
            card_le_card (filter_subset_filter (fun i => s i = v) hsub)
          obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < #(F v))
          obtain ⟨hcS, rfl⟩ := mem_filter.mp hc
          have hfa : f c ≤ f a := hamax c hcS
          have hfb : f c ≤ f b := hbm c (mem_filter.mpr ⟨hcS, hva⟩)
          have h3 := sum_card_fibers_le S s {s a, s b, s c}
          rw [sum_insert (by simp [Ne.symm hsba, Ne.symm hva]),
            sum_insert (by simp [Ne.symm hvb]), sum_singleton] at h3
          dsimp only [f, F] at hfa hfb hvle
          omega
    obtain ⟨ℱ, hℱc, hℱd, hℱ, hℱcov⟩ :=
      exists_disjoint_pairs_of_max_mult_le s k S' (by finset_card) hS'mult
    have hdisj : ∀ T ∈ ℱ, _root_.Disjoint {a, b} T := fun T hT =>
      disjoint_left.mpr fun x hxab hxT => (mem_insert.mp hxab).elim
        (fun h => (mem_erase.mp (mem_erase.mp ((hℱ T hT).1 hxT)).2).1 h)
        (fun h => (mem_erase.mp ((hℱ T hT).1 hxT)).1 (mem_singleton.mp h))
    refine ⟨insert {a, b} ℱ,
      by rw [card_insert_of_notMem (notMem_of_disjoint_nonempty (insert_nonempty a _) hdisj), hℱc],
      pairwise_disjoint_insert hℱd hdisj, fun T hT => (mem_insert.mp hT).elim
        (· ▸ ⟨insert_subset haS (singleton_subset_iff.mpr hbS),
          by rw [image_insert, image_singleton, card_pair (Ne.symm hsba)]⟩)
        fun h => ⟨(hℱ T h).1.trans hsub, (hℱ T h).2⟩,
      fun x hx => if h : x = a ∨ x = b then ⟨{a, b}, mem_insert_self .., by simp [h]⟩ else
        let ⟨T, hT, hxT⟩ := hℱcov x (mem_erase.mpr ⟨h ∘ Or.inr, mem_erase.mpr ⟨h ∘ Or.inl, hx⟩⟩)
        ⟨T, mem_insert_of_mem hT, hxT⟩⟩

private theorem exists_choice_sums_of_disjoint_pairs {α : Type*} [DecidableEq α] {p : ℕ}
    (hp : p.Prime) (s : α → ZMod p) (ℱ : Finset (Finset α)) :
    (ℱ : Set (Finset α)).Pairwise _root_.Disjoint → (∀ T ∈ ℱ, #(T.image s) = 2) →
    ∃ A : Finset (ZMod p), A.Nonempty ∧ min p (1 + #ℱ) ≤ #A ∧
      ∀ x ∈ A, ∃ J ⊆ ℱ.biUnion id, #J = #ℱ ∧ ∑ i ∈ J, s i = x :=
  Finset.induction_on ℱ (fun _ _ => ⟨{0}, singleton_nonempty 0, by simp,
    fun x hx => ⟨∅, Subset.rfl, rfl, by simp [mem_singleton.mp hx]⟩⟩) fun T ℱ hT ih hd h2 => by
    obtain ⟨A, h0, h1, h3⟩ := ih (hd.mono (subset_insert ..)) fun U h => h2 U (mem_insert_of_mem h)
    have ⟨hT2, hcard⟩ := And.intro (h2 T (mem_insert_self T ℱ)) (card_insert_of_notMem hT)
    have hTne : (T.image s).Nonempty := card_pos.mp (by omega)
    have := ZMod.cauchy_davenport hp hTne h0
    refine ⟨T.image s + A, hTne.add h0, by omega, fun x hx => ?_⟩
    obtain ⟨_, hv, y, hy, hvy⟩ := mem_add.mp hx
    obtain ⟨⟨a, ha, rfl⟩, ⟨J, hJs, hJc, hJsum⟩⟩ := And.intro (mem_image.mp hv) (h3 y hy)
    have haNot : a ∉ J := fun haJ => let ⟨U, hU, haU⟩ := mem_biUnion.mp (hJs haJ)
      disjoint_left.mp (hd (mem_insert_self ..) (mem_insert_of_mem hU) (hT <| · ▸ hU)) ha haU
    exact ⟨insert a J, insert_subset (mem_biUnion.mpr ⟨T, mem_insert_self T ℱ, ha⟩)
      (hJs.trans (biUnion_subset_biUnion_of_subset_left id (subset_insert T ℱ))),
      by rw [card_insert_of_notMem haNot, hcard, hJc], by rw [sum_insert haNot, hJsum, hvy]⟩

private theorem inverse_egz_finset_prime {p : ℕ} (hp : p.Prime) {α : Type*}
    (S : Finset α) (hS : #S = 2 * p - 2) (s : α → ZMod p)
    (hno : ∀ I ⊆ S, #I = p → ∑ i ∈ I, s i ≠ 0) : HasTwoUnitFibers S s := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hm : ∀ v : ZMod p, #(S.filter fun i => s i = v) ≤ p - 1 := fun v => by
    by_contra hgt
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq (by omega : p ≤ #(S.filter fun i => s i = v))
    exact hno I (hIsub.trans (filter_subset _ _)) hIcard
      (sum_const_zmod_eq_zero hIcard fun i hi => (mem_filter.mp (hIsub hi)).2)
  by_cases himg : #(S.image s) ≤ 2
  · have hsum := (card_eq_sum_card_fiberwise (s := S) (f := s) fun _ => mem_image_of_mem s).symm
    obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp (by
      have := hsum ▸ (sum_le_sum fun v _ => hm v).trans_eq (by rw [sum_const, smul_eq_mul])
      by_contra hne
      have := Nat.mul_le_mul_right (p - 1) (by omega : #(S.image s) ≤ 1)
      omega : #(S.image s) = 2)
    rw [hpair, sum_pair hab, hS] at hsum
    have ⟨_, _⟩ := And.intro (hm a) (hm b)
    exact ⟨a, b, Ne.isUnit (sub_ne_zero.mpr hab.symm), by omega, by omega⟩
  · exfalso
    have hp3 : 3 ≤ p := lt_of_lt_of_le (by omega) ((S.image s).card_le_univ.trans_eq (ZMod.card p))
    obtain ⟨ℱ, hℱc, hℱd, hℱ, hc⟩ := exists_disjoint_pairs_of_max_mult_le s (p - 1) S (by omega) hm
    obtain ⟨P₁, hP₁⟩ := card_pos.mp (by omega : 0 < #ℱ)
    obtain ⟨Q, hQ, hQne⟩ : ∃ Q ∈ ℱ, Q.image s ≠ P₁.image s := by
      by_contra hall
      push Not at hall
      have := (card_le_card (s := S.image s) (t := P₁.image s) fun v hv =>
        let ⟨x, hxS, hxv⟩ := mem_image.mp hv
        let ⟨T, hT, hxT⟩ := hc x hxS
        hall T hT ▸ hxv ▸ mem_image_of_mem s hxT).trans_eq (hℱ P₁ hP₁).2
      omega
    let 𝒢 := (ℱ.erase P₁).erase Q
    have h𝒢s : 𝒢 ⊆ ℱ := (erase_subset Q _).trans (erase_subset P₁ ℱ)
    have h𝒢c : #𝒢 = p - 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hQne ∘ congrArg _, hQ⟩), card_erase_of_mem hP₁, hℱc]
      omega
    obtain ⟨A, hAne, hAc, hAex⟩ := exists_choice_sums_of_disjoint_pairs hp s 𝒢 (hℱd.mono h𝒢s)
      fun T hT => (hℱ T (h𝒢s hT)).2
    have hP₁Q3 : 2 < #((P₁ ∪ Q).image s) := (hℱ P₁ hP₁).2 ▸
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨image_subset_image subset_union_left, fun h =>
        hQne (eq_of_subset_of_card_le ((image_subset_image subset_union_right).trans_eq h.symm)
          (by rw [(hℱ P₁ hP₁).2, (hℱ Q hQ).2]))⟩)
    obtain ⟨_, hv, y, hy, hvy⟩ := mem_add.mp (eq_univ_of_card ((P₁ ∪ Q).image s + A) (by
      have := ZMod.cauchy_davenport hp (card_pos.mp (by omega : 0 < #((P₁ ∪ Q).image s))) hAne
      have := (card_le_univ ((P₁ ∪ Q).image s + A)).trans_eq (ZMod.card p)
      exact (ZMod.card p).symm ▸ by omega) ▸ mem_univ (∑ i ∈ S, s i))
    obtain ⟨⟨a, haPQ, rfl⟩, ⟨J, hJbi, hJc, hJsum⟩⟩ := And.intro (mem_image.mp hv) (hAex y hy)
    have haNot : a ∉ J := fun haJ => let ⟨T, hT, haT⟩ := mem_biUnion.mp (hJbi haJ)
      (mem_union.mp haPQ).elim
        (disjoint_left.mp (hℱd hP₁ (h𝒢s hT) (mem_erase.mp (mem_erase.mp hT).2).1.symm) · haT)
        (disjoint_left.mp (hℱd hQ (h𝒢s hT) (mem_erase.mp hT).1.symm) · haT)
    have hsub : insert a J ⊆ S := insert_subset (union_subset (hℱ P₁ hP₁).1 (hℱ Q hQ).1 haPQ)
      (hJbi.trans (biUnion_subset.mpr fun T hT => (hℱ T (h𝒢s hT)).1))
    exact hno (S \ insert a J) sdiff_subset (by finset_card)
      (by rw [sum_sdiff_eq_sub hsub, sum_insert haNot, hJsum, hvy, sub_self])

/-! ### Composite Inverse EGZ via bundled normalized block context (`MulEGZCtx`) -/

private theorem swap_rigidity_zmod {b : ℕ} (hb : 2 ≤ b) {ι : Type*}
    (𝒜 : Finset ι) (h𝒜card : #𝒜 = 2 * b - 2) (I₀ : ι) (hI₀ : I₀ ∈ 𝒜) (q₁ q₂ : ι → ZMod b)
    (hagree : ∀ I ∈ 𝒜, I ≠ I₀ → q₂ I = q₁ I)
    (h1 : HasTwoUnitFibers 𝒜 q₁) (h2 : HasTwoUnitFibers 𝒜 q₂) :
    q₂ I₀ = q₁ I₀ := by
  classical
  have : NeZero b := ⟨by omega⟩
  have : Nontrivial (ZMod b) := ZMod.nontrivial_iff.mpr (by omega)
  by_cases hb2 : b = 2
  · subst hb2
    obtain ⟨I₁, hI₁⟩ : (𝒜.erase I₀).Nonempty := by finset_card
    obtain ⟨hI₁ne, hI₁m⟩ := mem_erase.mp hI₁
    have hne : ∀ {q : ι → ZMod 2}, HasTwoUnitFibers 𝒜 q → q I₀ ≠ q I₁ :=
      fun {q} ⟨u, v, hu, hu1, hv1⟩ heq => by
        have hsub : {I₀, I₁} ⊆ 𝒜.filter fun I => q I = q I₀ :=
          insert_subset (mem_filter.mpr ⟨hI₀, rfl⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hI₁m, heq.symm⟩))
        have := (card_pair hI₁ne.symm).symm.trans_le (card_le_card hsub)
        rcases cover_of_two_fibers (by omega) h𝒜card hu hu1 hv1 I₀ hI₀ with h | h <;>
          rw [h] at this <;> omega
    exact (by decide : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y) _ _ _
      (hagree I₁ hI₁m hI₁ne ▸ hne h2) (hne h1)
  · obtain ⟨⟨α, β, hu1, hα1, hβ1⟩, ⟨α', β', hu2, hα2, hβ2⟩⟩ := And.intro h1 h2
    let F₁ := 𝒜.filter fun I => q₁ I = q₁ I₀
    let F₂ := 𝒜.filter fun I => q₂ I = q₁ I₀
    have hq1_val : #F₁ = b - 1 := by
      rcases cover_of_two_fibers hb h𝒜card hu1 hα1 hβ1 I₀ hI₀ with h | h <;>
        simp only [F₁, h, hα1, hβ1]
    have hmem : I₀ ∈ F₁ := mem_filter.mpr ⟨hI₀, rfl⟩
    have herase : #(F₁.erase I₀) = b - 2 := by finset_card
    have hsub1 : F₁.erase I₀ ⊆ F₂ := fun I hI =>
      let ⟨hIne, hIm⟩ := mem_erase.mp hI
      let ⟨hIA, hIq⟩ := mem_filter.mp hIm
      mem_filter.mpr ⟨hIA, (hagree I hIA hIne).trans hIq⟩
    obtain ⟨I₁, hI₁⟩ := card_pos.mp (by omega : 0 < #(F₁.erase I₀))
    have hEq_b1 : #F₂ = b - 1 := by
      have ⟨hI₁A, hI₁q⟩ := mem_filter.mp (hsub1 hI₁)
      rcases cover_of_two_fibers hb h𝒜card hu2 hα2 hβ2 I₁ hI₁A with h | h <;>
        simp only [F₂, ← hI₁q, h, hα2, hβ2]
    by_contra hne
    have hle : #F₂ ≤ #(F₁.erase I₀) := card_le_card fun I hI =>
      let ⟨hIA, hIq⟩ := mem_filter.mp hI
      mem_erase.mpr ⟨fun h => hne (h ▸ hIq),
        mem_filter.mpr ⟨hIA, (hagree I hIA fun h => hne (h ▸ hIq)).symm.trans hIq⟩⟩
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
  have hd_pos := Nat.gcd_pos_of_pos_right (b' - a').val (by omega : 0 < n)
  have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right ..)) fun h =>
    ha'b'_ne (sub_eq_zero.mp <| by
      rw [← ZMod.natCast_zmod_val (b' - a'), ZMod.natCast_eq_zero_iff]
      exact (dvd_of_eq h.symm).trans (Nat.gcd_dvd_left ..)).symm
  have ⟨hk_pos, hk_lt⟩ : 1 ≤ n / d ∧ n / d < n :=
    ⟨Nat.div_pos hd_lt.le hd_pos,
      Nat.div_lt_self (by omega) (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hd_pos.ne', hne1⟩)⟩
  obtain ⟨J₁, hJ₁sub, hJ₁card⟩ := exists_subset_card_eq (s := V) (n := n / d) (by omega)
  obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := exists_subset_card_eq (s := U) (n := n - n / d) (by omega)
  have hJdisj := hUV_disj.mono hJ₀sub hJ₁sub
  apply hs'_no (J₀ ∪ J₁) (union_subset (hJ₀sub.trans hU_sub) (hJ₁sub.trans hV_sub)) (by finset_card)
  rw [sum_union hJdisj, sum_congr rfl fun i hi => ha' i (hJ₀sub hi), sum_const, hJ₀card,
    sum_congr rfl fun i hi => hb' i (hJ₁sub hi), sum_const, hJ₁card, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hk_lt.le, CharP.cast_eq_zero, zero_sub,
    show -((n / d : ℕ) : ZMod n) * a' + ((n / d : ℕ) : ZMod n) * b' =
      ((n / d : ℕ) : ZMod n) * (b' - a') by ring,
    ← ZMod.natCast_zmod_val (b' - a'), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_left (b' - a').val n
  exact ⟨q, by rw [hq, ← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]⟩

private abbrev MulEGZCtx.π {p b : ℕ} {α : Type u} [DecidableEq α] (_ : MulEGZCtx p b α) :
    ZMod (p * b) →+* ZMod p := ZMod.castHom (dvd_mul_right p b) (ZMod p)

section MulEGZCtx

variable {p b : ℕ} {α : Type u} [DecidableEq α] (C : MulEGZCtx p b α)
include C

private abbrev MulEGZCtx.R : Finset α := C.S \ C.𝒜.biUnion id

private abbrev MulEGZCtx.𝒜t (t : ZMod p) : Finset (Finset α) :=
  C.𝒜.filter fun I => ∀ i ∈ I, C.π (C.s' i) = t

private abbrev MulEGZCtx.St (t : ZMod p) : Finset α := C.S.filter fun i => C.π (C.s' i) = t

private abbrev MulEGZCtx.Rt (t : ZMod p) : Finset α := C.R.filter fun i => C.π (C.s' i) = t

private theorem MulEGZCtx.disj_R {I : Finset α} (hI : I ∈ C.𝒜) : _root_.Disjoint I C.R :=
  disjoint_sdiff.mono_left (subset_biUnion_of_mem id hI)

private theorem MulEGZCtx.hR_card : #C.R = 2 * p - 2 := by
  have hp2 := C.hp.two_le
  have hmul : (2 * b - 2) * p = 2 * (p * b) - 2 * p := by rw [Nat.sub_mul, mul_assoc, mul_comm b p]
  have hpb : 2 * p ≤ p * b := mul_comm p b ▸ Nat.mul_le_mul_right p C.hb
  dsimp only [MulEGZCtx.R]
  rw [card_sdiff_of_subset ((biUnion_subset (t := id)).mpr fun I hI => (C.h𝒜 I hI).1),
    card_biUnion_const C.h𝒜disj (fun I hI => (C.h𝒜 I hI).2.1), C.h𝒜card, C.hS]
  omega

/-- Replacing `I ∈ C.𝒜` with two disjoint mod-`p` zero-sum `p`-blocks in `I ∪ C.R` is impossible. -/
private theorem MulEGZCtx.no_two_blocks_in_union {I J K : Finset α} (hI : I ∈ C.𝒜)
    (hJsub : J ⊆ I ∪ C.R) (hKsub : K ⊆ I ∪ C.R) (hJK : _root_.Disjoint J K)
    (hJcard : #J = p) (hKcard : #K = p)
    (hJsum : ∑ i ∈ J, C.π (C.s' i) = 0) (hKsum : ∑ i ∈ K, C.π (C.s' i) = 0) : False := by
  have hp2 := C.hp.two_le
  have hb := C.hb
  have hsub_disj : ∀ {X : Finset α}, X ⊆ I ∪ C.R → ∀ I' ∈ C.𝒜.erase I, _root_.Disjoint X I' :=
    fun hX I' hI' => (disjoint_union_left.mpr ⟨C.h𝒜disj hI (mem_erase.mp hI').2
      (mem_erase.mp hI').1.symm, (C.disj_R (mem_erase.mp hI').2).symm⟩).mono_left hX
  have hJ_disj := hsub_disj hJsub
  have hK_disj : ∀ X ∈ insert J (C.𝒜.erase I), _root_.Disjoint K X := fun X hX =>
    (mem_insert.mp hX).elim (· ▸ hJK.symm) (hsub_disj hKsub X)
  have hIR_sub : I ∪ C.R ⊆ C.S := union_subset (C.h𝒜 I hI).1 sdiff_subset
  refine contra_of_2b1_blocks C.hp.one_le (by omega) C.hs'_no
    (ℬ := insert K (insert J (C.𝒜.erase I))) (by
      rw [card_insert_of_notMem (notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hK_disj),
        card_insert_of_notMem (notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hJ_disj),
        card_erase_of_mem hI, C.h𝒜card]
      omega)
    (pairwise_disjoint_insert (pairwise_disjoint_insert (C.h𝒜disj.mono (erase_subset I C.𝒜))
      hJ_disj) hK_disj) fun X hX => (mem_insert.mp hX).elim
        (· ▸ ⟨hKsub.trans hIR_sub, hKcard, hKsum⟩) fun hX => (mem_insert.mp hX).elim
          (· ▸ ⟨hJsub.trans hIR_sub, hJcard, hJsum⟩) fun h => C.h𝒜 X (mem_erase.mp h).2

private theorem MulEGZCtx.block_no_01 {I : Finset α} (hI : I ∈ C.𝒜)
    {x₀ x₁ : α} (hx₀I : x₀ ∈ I) (hx₀ : C.π (C.s' x₀) = 0)
    (hx₁I : x₁ ∈ I) (hx₁ : C.π (C.s' x₁) = 1) : False := by
  have : Fact p.Prime := ⟨C.hp⟩
  have hmk : ∀ {t : ZMod p} {x : α}, x ∈ I → C.π (C.s' x) = t → #(C.Rt t) = p - 1 →
      insert x (C.Rt t) ⊆ I ∪ C.R ∧ #(insert x (C.Rt t)) = p ∧
        ∑ i ∈ insert x (C.Rt t), C.π (C.s' i) = 0 := fun {t x} hxI hxt hRtc => by
    have hc : #(insert x (C.Rt t)) = p := (card_insert_of_notMem fun hm =>
      Finset.disjoint_left.mp (C.disj_R hI) hxI (filter_subset _ _ hm)).trans
        (hRtc ▸ Nat.sub_add_cancel C.hp.one_le)
    exact ⟨insert_subset (mem_union_left _ hxI) ((filter_subset _ _).trans subset_union_right), hc,
      sum_const_zmod_eq_zero hc fun i hi =>
        (mem_insert.mp hi).elim (· ▸ hxt) fun h => (mem_filter.mp h).2⟩
  obtain ⟨hJ0s, hJ0c, hJ0sum⟩ := hmk hx₀I hx₀ C.hR₀
  obtain ⟨hJ1s, hJ1c, hJ1sum⟩ := hmk hx₁I hx₁ C.hR₁
  exact C.no_two_blocks_in_union hI hJ0s hJ1s (disjoint_left.mpr fun y hy0 hy1 => zero_ne_one
    (((mem_insert.mp hy0).elim (· ▸ hx₀) fun h => (mem_filter.mp h).2).symm.trans
      ((mem_insert.mp hy1).elim (· ▸ hx₁) fun h => (mem_filter.mp h).2))) hJ0c hJ1c hJ0sum hJ1sum

private theorem MulEGZCtx.block_no_third_val {I : Finset α} (hI : I ∈ C.𝒜)
    {z : α} (hz : z ∈ I) : C.π (C.s' z) = 0 ∨ C.π (C.s' z) = 1 := by
  have : Fact p.Prime := ⟨C.hp⟩
  have hp2 := C.hp.two_le
  have ⟨hR₀c, hR₁c⟩ : #(C.Rt 0) = p - 1 ∧ #(C.Rt 1) = p - 1 := ⟨C.hR₀, C.hR₁⟩
  have hR₀₁ := disjoint_filter_eq C.R (C.π ∘ C.s') zero_ne_one
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr, hr_lt⟩ : ∃ r, r = (C.π (C.s' z)).val ∧ r < p := ⟨_, rfl, ZMod.val_lt _⟩
  have hrz : C.π (C.s' z) = (r : ZMod p) := hr.symm ▸ (ZMod.natCast_zmod_val _).symm
  have hr2 : 2 ≤ r := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | h <;>
      first | exact h | simp [hrz] at hnot
  obtain ⟨B₁, hB₁s, hB₁c⟩ := exists_subset_card_eq (s := C.Rt 1) (n := p - r) (by omega)
  obtain ⟨B₀, hB₀s, hB₀c⟩ := exists_subset_card_eq (s := C.Rt 0) (n := r - 1) (by omega)
  have hB₁B₀ : _root_.Disjoint B₁ B₀ := hR₀₁.symm.mono hB₁s hB₀s
  have hBs := union_subset (hB₁s.trans (filter_subset _ _)) (hB₀s.trans (filter_subset _ _))
  have hzNotB : z ∉ B₁ ∪ B₀ := fun hm => disjoint_left.mp (C.disj_R hI) hz (hBs hm)
  let J := insert z (B₁ ∪ B₀)
  have hJs : J ⊆ I ∪ C.R := insert_subset (mem_union_left C.R hz) (hBs.trans subset_union_right)
  have hJc : #J = p := show #(insert z (B₁ ∪ B₀)) = p by finset_card
  have hJsum : ∑ i ∈ J, C.π (C.s' i) = 0 := by
    rw [sum_insert hzNotB, sum_union hB₁B₀, sum_congr rfl fun i hi => (mem_filter.mp (hB₁s hi)).2,
      sum_const, hB₁c, nsmul_eq_mul, mul_one, sum_eq_zero fun i hi => (mem_filter.mp (hB₀s hi)).2,
      add_zero, hrz, ← Nat.cast_add, Nat.add_sub_of_le hr_lt.le, CharP.cast_eq_zero]
  let M := (I ∪ C.R) \ J
  have hMc : #M = 2 * p - 2 := show #((I ∪ C.R) \ J) = 2 * p - 2 by
    have ⟨_, _, _⟩ := And.intro (C.h𝒜 I hI).2.1 (And.intro C.hR_card (C.disj_R hI))
    finset_card
  obtain ⟨a₁, b₁, hu₁, ha₁, hb₁⟩ := inverse_egz_finset_prime C.hp M hMc (C.π ∘ C.s')
    fun K hKs hKc hKz => C.no_two_blocks_in_union hI hJs (hKs.trans sdiff_subset)
      (disjoint_sdiff.mono_right hKs) hJc hKc hJsum hKz
  have hex : ∀ {t : ZMod p} {Bt Bt' : Finset α}, J = insert z (Bt ∪ Bt') →
      _root_.Disjoint (C.Rt t) Bt' → 1 ≤ #(C.Rt t \ Bt) → #(C.Rt t \ Bt) < p - 1 →
      ∃ x ∈ I, C.π (C.s' x) = t := fun {t Bt Bt'} hJeq hdo h1 h2 => by
    let F (v : ZMod p) := M.filter fun i => C.π (C.s' i) = v
    have hMs : C.Rt t \ Bt ⊆ F t := fun y hy =>
      let ⟨hyR, hyB⟩ := mem_sdiff.mp hy
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ (filter_subset _ _ hyR), fun hyJ =>
        (mem_insert.mp (show y ∈ insert z (Bt ∪ Bt') from hJeq ▸ hyJ)).elim
          (fun h => disjoint_left.mp (C.disj_R hI) hz (h ▸ filter_subset _ _ hyR))
          fun h => (mem_union.mp h).elim hyB (disjoint_left.mp hdo hyR)⟩, (mem_filter.mp hyR).2⟩
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(C.Rt t \ Bt))
    have ⟨hyM, hyt⟩ := mem_filter.mp (hMs hy)
    have hMt : #(F t) = p - 1 := (cover_of_two_fibers hp2 hMc hu₁ ha₁ hb₁ y hyM).elim
      (fun h => (hyt.symm.trans h).symm ▸ (ha₁ : #(F a₁) = p - 1))
      (fun h => (hyt.symm.trans h).symm ▸ (hb₁ : #(F b₁) = p - 1))
    obtain ⟨x, hx⟩ : (F t \ (C.Rt t \ Bt)).Nonempty := by finset_card
    obtain ⟨hxM, hxt⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    exact ⟨x, (mem_union.mp (mem_sdiff.mp hxM).1).resolve_right fun hxR => (mem_sdiff.mp hx).2
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxR, hxt⟩, fun hxB =>
        (mem_sdiff.mp hxM).2 (hJeq.symm ▸ mem_insert_of_mem (mem_union_left _ hxB))⟩), hxt⟩
  obtain ⟨x₀, hx₀I, hx₀⟩ :=
    hex (by rw [union_comm]) (hR₀₁.mono_right hB₁s) (by finset_card) (by finset_card)
  obtain ⟨x₁, hx₁I, hx₁⟩ := hex rfl (hR₀₁.symm.mono_right hB₀s) (by finset_card) (by finset_card)
  exact C.block_no_01 hI hx₀I hx₀ hx₁I hx₁

private theorem MulEGZCtx.block_mono {I : Finset α} (hI : I ∈ C.𝒜) :
    (∀ i ∈ I, C.π (C.s' i) = 0) ∨ (∀ i ∈ I, C.π (C.s' i) = 1) := by
  by_cases h0 : ∃ x₀ ∈ I, C.π (C.s' x₀) = 0
  · obtain ⟨x₀, hx₀I, hx₀⟩ := h0
    exact Or.inl fun i hi => (C.block_no_third_val hI hi).resolve_right fun hi1 =>
      C.block_no_01 hI hx₀I hx₀ hi hi1
  · push Not at h0
    exact Or.inr fun i hi => (C.block_no_third_val hI hi).resolve_left (h0 i hi)

private theorem MulEGZCtx.block_swap (ih_b : InverseEGZAt.{u} b)
    {I : Finset α} (hI : I ∈ C.𝒜) {x₁ : α} (hx₁ : x₁ ∈ I)
    {x₂ : α} (hx₂ : x₂ ∈ C.R) (hπeq : C.π (C.s' x₁) = C.π (C.s' x₂)) :
    C.s' x₂ = C.s' x₁ := by
  have ⟨hp1, hb1⟩ : 1 ≤ p ∧ 1 ≤ b := ⟨C.hp.one_le, le_trans one_le_two C.hb⟩
  have : NeZero (p * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let q (J : Finset α) : ZMod b := (((∑ i ∈ J, (C.s' i).val) / p : ℕ) : ZMod b)
  have h𝒜_no_b : ∀ ℬ ⊆ C.𝒜, #ℬ = b → ∑ J ∈ ℬ, q J ≠ 0 := fun ℬ hℬs hℬc hℬz =>
    contra_of_b_blocks hp1 hb1 C.hs'_no hℬc (C.h𝒜disj.mono hℬs) (fun J h => C.h𝒜 J (hℬs h)) hℬz
  have hx₂I : x₂ ∉ I := fun h => disjoint_left.mp (C.disj_R hI) h hx₂
  have hIcard := (C.h𝒜 I hI).2.1
  let I' := insert x₂ (I.erase x₁)
  have hI'c : #I' = p := show #(insert x₂ (I.erase x₁)) = p by finset_card
  have hI'sum : ∑ i ∈ I', C.π (C.s' i) = 0 := by
    rw [sum_insert (fun h => hx₂I (erase_subset x₁ I h)), ← hπeq,
      add_sum_erase I (fun i => C.π (C.s' i)) hx₁, (C.h𝒜 I hI).2.2]
  let q' := Function.update q I (q I')
  have h𝒜_no_b' : ∀ ℬ ⊆ C.𝒜, #ℬ = b → ∑ J ∈ ℬ, q' J ≠ 0 := fun ℬ hℬs hℬc hℬz => by
    by_cases hIℬ : I ∈ ℬ
    · have hI'd : ∀ J ∈ ℬ.erase I, _root_.Disjoint I' J := fun J hJ =>
        disjoint_left.mpr fun y hyI' hyJ => (mem_insert.mp hyI').elim
          (fun h => disjoint_left.mp (C.disj_R (hℬs (mem_erase.mp hJ).2)) (h ▸ hyJ) hx₂)
          fun h => disjoint_left.mp (C.h𝒜disj hI (hℬs (mem_erase.mp hJ).2) (mem_erase.mp hJ).1.symm)
            (erase_subset x₁ I h) hyJ
      refine contra_of_b_blocks hp1 hb1 C.hs'_no (𝒞 := insert I' (ℬ.erase I))
        (by
          rw [card_insert_of_notMem (notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hI'd)]
          finset_card)
        (pairwise_disjoint_insert (C.h𝒜disj.mono ((erase_subset I ℬ).trans hℬs)) hI'd)
        (fun J hJ => (mem_insert.mp hJ).elim
          (· ▸ ⟨insert_subset (sdiff_subset hx₂) ((erase_subset x₁ I).trans (C.h𝒜 I hI).1),
            hI'c, hI'sum⟩)
          fun h => C.h𝒜 J (hℬs (erase_subset I ℬ h))) ?_
      rw [← add_sum_erase ℬ q' hIℬ] at hℬz
      dsimp only [q'] at hℬz
      rw [sum_insert (notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hI'd)]
      rwa [Function.update_self,
        sum_congr rfl fun J h => Function.update_of_ne (mem_erase.mp h).1 _ q] at hℬz
    · exact h𝒜_no_b ℬ hℬs hℬc <| (sum_congr rfl fun J hJ =>
        (Function.update_of_ne (fun h : J = I => hIℬ (h ▸ hJ)) _ q).symm).trans hℬz
  have hq_eq : q I' = q I := by
    simpa only [q', Function.update_self] using swap_rigidity_zmod C.hb C.𝒜 C.h𝒜card I hI q q'
      (fun _ _ hne => Function.update_of_ne hne _ q) (ih_b C.𝒜 C.h𝒜card q h𝒜_no_b)
      (ih_b C.𝒜 C.h𝒜card q' h𝒜_no_b')
  have hsum_eq : ∑ i ∈ I', C.s' i = ∑ i ∈ I, C.s' i := by
    rw [zmod_sum_eq_cast_sum_val, zmod_sum_eq_cast_sum_val, ZMod.natCast_eq_natCast_iff]
    change (∑ i ∈ I', (C.s' i).val) % (p * b) = (∑ i ∈ I, (C.s' i).val) % (p * b)
    rw [← Nat.mul_div_cancel' (dvd_sum_val_of_castHom_eq_zero hp1 hb1 _ C.s' hI'sum),
      ← Nat.mul_div_cancel' (dvd_sum_val_of_castHom_eq_zero hp1 hb1 I C.s' (C.h𝒜 I hI).2.2),
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact congrArg (p * ·) ((ZMod.natCast_eq_natCast_iff _ _ b).mp hq_eq)
  rw [sum_insert (fun h => hx₂I (erase_subset x₁ I h)), ← add_sum_erase I C.s' hx₁] at hsum_eq
  exact add_right_cancel hsum_eq

private theorem MulEGZCtx.fiber_const_and_le (ih_b : InverseEGZAt.{u} b) {t : ZMod p}
    (hmono : ∀ I ∈ C.𝒜, ∀ x ∈ I, C.π (C.s' x) = t → ∀ y ∈ I, C.π (C.s' y) = t)
    (hRtc : #(C.Rt t) = p - 1) :
    #(C.St t) = #(C.𝒜t t) * p + (p - 1) ∧ #(C.𝒜t t) ≤ b - 1 ∧
      (1 ≤ #(C.𝒜t t) → ∃ v : ZMod (p * b), ∀ x ∈ C.St t, C.s' x = v) := by
  have hp2 := C.hp.two_le
  have hEq : C.St t = (C.𝒜t t).biUnion id ∪ C.Rt t := by
    have h𝒜S : ∀ I ∈ C.𝒜, ∀ x ∈ I, x ∈ C.S := fun I hI x hx => (C.h𝒜 I hI).1 hx
    ext x
    simp only [mem_filter, mem_union, mem_biUnion, mem_sdiff, id_eq]
    grind
  have hcard : #(C.St t) = #(C.𝒜t t) * p + (p - 1) := by
    rw [hEq, card_union_of_disjoint (disjoint_sdiff.mono
        (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)) (filter_subset _ _)),
      card_biUnion_const (C.h𝒜disj.mono (filter_subset _ _))
        (fun I h => (C.h𝒜 I (mem_filter.mp h).1).2.1), hRtc]
  have hsw : ∀ I ∈ C.𝒜t t, ∀ x ∈ I, ∀ r ∈ C.Rt t, C.s' r = C.s' x := fun I hI x hx r hr =>
    C.block_swap ih_b (mem_filter.mp hI).1 hx (filter_subset _ _ hr)
      (((mem_filter.mp hI).2 x hx).trans (mem_filter.mp hr).2.symm)
  have hconst : 1 ≤ #(C.𝒜t t) → ∃ v : ZMod (p * b), ∀ x ∈ C.St t, C.s' x = v := fun hpos => by
    obtain ⟨I₀, hI₀⟩ := card_pos.mp (by omega : 0 < #(C.𝒜t t))
    obtain ⟨r₀, hr₀⟩ := card_pos.mp (by omega : 0 < #(C.Rt t))
    obtain ⟨x₀, hx₀⟩ := card_pos.mp ((C.h𝒜 I₀ (mem_filter.mp hI₀).1).2.1 ▸ C.hp.pos)
    exact ⟨C.s' r₀, fun x hx => (mem_union.mp (hEq ▸ hx)).elim
      (fun hm => let ⟨I, hI, hxI⟩ := mem_biUnion.mp hm; (hsw I hI x hxI r₀ hr₀).symm)
      fun hxRt => (hsw I₀ hI₀ x₀ hx₀ x hxRt).trans (hsw I₀ hI₀ x₀ hx₀ r₀ hr₀).symm⟩
  refine ⟨hcard, ?_, hconst⟩
  by_contra hgt
  obtain ⟨v, hv⟩ := hconst (by omega)
  obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq (s := C.St t) (n := p * b) (by
    have : b * p ≤ #(C.𝒜t t) * p := Nat.mul_le_mul_right p (by omega)
    rw [hcard, mul_comm p b]
    omega)
  exact C.hs'_no J (hJsub.trans (filter_subset _ _)) hJcard
    (sum_const_zmod_eq_zero hJcard fun i hi => hv i (hJsub hi))

private theorem MulEGZCtx.two_fibers (ih_b : InverseEGZAt.{u} b) : HasTwoUnitFibers C.S C.s' := by
  have : Fact p.Prime := ⟨C.hp⟩
  have ⟨hp2, hb⟩ := And.intro C.hp.two_le C.hb
  have hpb_ge : 2 * p ≤ p * b := mul_comm p b ▸ Nat.mul_le_mul_right p hb
  have h𝒜_cards : #(C.𝒜t 0) + #(C.𝒜t 1) = 2 * b - 2 := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun I hI h0 h1 =>
        let ⟨x, hx⟩ := card_pos.mp ((C.h𝒜 I hI).2.1 ▸ C.hp.pos)
        zero_ne_one ((h0 x hx).symm.trans (h1 x hx))),
      show C.𝒜t 0 ∪ C.𝒜t 1 = C.𝒜 by
        ext I
        simp only [mem_union, mem_filter]
        exact ⟨(·.elim And.left And.left), fun h => (C.block_mono h).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩,
      C.h𝒜card]
  obtain ⟨hU_card', h𝒜₀_lt, hU_const⟩ := C.fiber_const_and_le ih_b
    (fun I h x hx h0 => (C.block_mono h).resolve_right fun h1 =>
      zero_ne_one (h0.symm.trans (h1 x hx))) C.hR₀
  obtain ⟨hV_card', h𝒜₁_lt, hV_const⟩ := C.fiber_const_and_le ih_b
    (fun I h x hx h1 => (C.block_mono h).resolve_left fun h0 =>
      zero_ne_one ((h0 x hx).symm.trans h1)) C.hR₁
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := And.intro (hU_const (by omega)) (hV_const (by omega))
  have hSt : ∀ t, #(C.St t) = #(C.𝒜t t) * p + (p - 1) → #(C.𝒜t t) = b - 1 → #(C.St t) = p * b - 1 :=
    fun t h1 h2 => by
      rw [h1, h2, Nat.sub_mul, one_mul, mul_comm b p]
      omega
  have ⟨hU_pb, hV_pb⟩ := And.intro (hSt 0 hU_card' (by omega)) (hSt 1 hV_card' (by omega))
  have hUV_union : C.St 0 ∪ C.St 1 = C.S := filter_union_eq_of_card_sum zero_ne_one (by
    rw [hU_pb, hV_pb, C.hS]
    omega)
  have ha'b'_ne : a' ≠ b' := fun heq => by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(C.St 0))
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(C.St 1))
    exact zero_ne_one ((ha' x hx ▸ (mem_filter.mp hx).2).symm.trans
      ((congrArg C.π heq).trans (hb' y hy ▸ (mem_filter.mp hy).2)))
  have hfib : ∀ {t : ZMod p} {w : ZMod (p * b)}, (∀ x ∈ C.St t, C.s' x = w) →
      (∀ x ∈ C.S, x ∉ C.St t → C.s' x ≠ w) → #(C.S.filter fun i => C.s' i = w) = #(C.St t) :=
    fun hw hne => congrArg Finset.card <| filter_congr fun x hx =>
      ⟨fun h => by_contra fun hnt => hne x hx (fun hm => hnt (mem_filter.mp hm).2) h,
        fun h => hw x (mem_filter.mpr ⟨hx, h⟩)⟩
  exact ⟨a', b', inverse_egz_isUnit_sub_of_two_fibers (by omega) (filter_subset _ _)
      (filter_subset _ _) hU_pb hV_pb (disjoint_filter_eq C.S (C.π ∘ C.s') zero_ne_one)
      ha' hb' ha'b'_ne C.hs'_no,
    (hfib ha' fun x hx hnt =>
      hb' x ((mem_union.mp (hUV_union.symm ▸ hx)).resolve_left hnt) ▸ ha'b'_ne.symm).trans hU_pb,
    (hfib hb' fun x hx hnt =>
      ha' x ((mem_union.mp (hUV_union.symm ▸ hx)).resolve_right hnt) ▸ ha'b'_ne).trans hV_pb⟩

end MulEGZCtx

private theorem inverse_egz_of_affine {n : ℕ} {α : Type u} {S : Finset α}
    {s : α → ZMod n} (cu : (ZMod n)ˣ) (u₀ : ZMod n)
    (h : HasTwoUnitFibers S fun i => cu.val * (s i - u₀)) :
    HasTwoUnitFibers S s := by
  obtain ⟨a', b', hu', ha', hb'⟩ := h
  let c := (cu⁻¹ : (ZMod n)ˣ).val
  have hfilt (w' : ZMod n) :
      (S.filter fun i => s i = c * w' + u₀) = S.filter fun i => cu.val * (s i - u₀) = w' :=
    filter_congr fun _ _ =>
      ⟨fun hx => by rw [hx, add_sub_cancel_right, ← mul_assoc, Units.mul_inv, one_mul],
       fun hx => eq_add_of_sub_eq (by
         simpa only [c, ← mul_assoc, Units.inv_mul, one_mul] using congrArg (c * ·) hx)⟩
  exact ⟨c * a' + u₀, c * b' + u₀,
    (show (c * b' + u₀) - (c * a' + u₀) = c * (b' - a') by ring) ▸ (Units.isUnit cu⁻¹).mul hu',
    by rwa [hfilt a'], by rwa [hfilt b']⟩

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
  have hmul : (2 * b - 2) * p = 2 * (p * b) - 2 * p := by rw [Nat.sub_mul, mul_assoc, mul_comm b p]
  obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := extract_disjoint_blocks (fun I => #I = p ∧ ∑ i ∈ I, π (s i) = 0) p
    (fun _ h => card_pos.mp (by omega)) (fun _ h => h.1.le)
    S (2 * b - 2) (2 * p - 1) (fun R _ hR => ZMod.erdos_ginzburg_ziv (π ∘ s) hR) (by omega)
  let R := S \ 𝒜.biUnion id
  have hR_card : #R = 2 * p - 2 := by
    rw [card_sdiff_of_subset ((biUnion_subset (t := id)).mpr fun I hI => (h𝒜 I hI).1),
      card_biUnion_const h𝒜d (fun I hI => (h𝒜 I hI).2.1), h𝒜c, hS]
    omega
  obtain ⟨u, v, huv_unit, hRu, hRv⟩ := inverse_egz_finset_prime hp R hR_card (π ∘ s)
    fun I₀ hI₀s hI₀c hI₀z => by
      have hI₀d : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I := fun I h =>
        sdiff_disjoint.mono hI₀s (subset_biUnion_of_mem id h)
      exact contra_of_2b1_blocks hp.one_le (le_trans one_le_two hb) hno (ℬ := insert I₀ 𝒜) (by
        rw [card_insert_of_notMem (notMem_of_disjoint_nonempty (card_pos.mp (by omega)) hI₀d), h𝒜c]
        omega)
        (pairwise_disjoint_insert h𝒜d hI₀d) fun I hI =>
          (mem_insert.mp hI).elim (· ▸ ⟨hI₀s.trans sdiff_subset, hI₀c, hI₀z⟩) (h𝒜 I)
  have huv_ne : v - u ≠ 0 := huv_unit.ne_zero
  obtain ⟨cu, hcu⟩ := ZMod.unitsMap_surjective (dvd_mul_right p b) huv_unit.unit⁻¹
  let s' (i : α) : ZMod (p * b) := cu.val * (s i - (u.val : ZMod (p * b)))
  have hπ_s' : ∀ i, π (s' i) = (v - u)⁻¹ * (π (s i) - u) := fun i => by
    rw [show π (s' i) = π cu.val * (π (s i) - π (u.val : ZMod (p * b))) by
        simp only [s', map_mul, map_sub],
      show π cu.val = (v - u)⁻¹ by
        simpa only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
          Units.val_inv_eq_inv_val, IsUnit.unit_spec] using congrArg Units.val hcu,
      show π (u.val : ZMod (p * b)) = u by rw [map_natCast, ZMod.natCast_zmod_val]]
  refine inverse_egz_of_affine cu (u.val : ZMod (p * b)) (MulEGZCtx.two_fibers
    { hp, hb, S, hS, 𝒜, h𝒜card := h𝒜c, h𝒜disj := h𝒜d, s'
      hs'_no := fun I hIs hIc hsum => hno I hIs hIc <| cu.isUnit.mul_right_eq_zero.mp <| by
        rwa [← mul_sum, sum_sub_distrib, sum_const_zmod_eq_zero hIc fun _ _ => rfl, sub_zero]
          at hsum
      h𝒜 := fun I hI => ⟨(h𝒜 I hI).1, (h𝒜 I hI).2.1, by
        rw [sum_congr rfl fun i _ => hπ_s' i, ← mul_sum, sum_sub_distrib, (h𝒜 I hI).2.2,
          sum_const_zmod_eq_zero (h𝒜 I hI).2.1 fun _ _ => rfl, sub_zero, mul_zero]⟩
      hR₀ := (congrArg Finset.card <| filter_congr (s := R) (q := fun i => (π ∘ s) i = u)
        fun i _ => by simp only [Function.comp_apply, π, hπ_s', mul_eq_zero, inv_eq_zero, huv_ne,
          false_or, sub_eq_zero]).trans hRu
      hR₁ := (congrArg Finset.card <| filter_congr (s := R) (q := fun i => (π ∘ s) i = v)
        fun i _ => by simp only [Function.comp_apply, π, hπ_s', inv_mul_eq_iff_eq_mul₀ huv_ne,
          mul_one, sub_eq_iff_eq_add, sub_add_cancel]).trans hRv } ih_b)

private theorem inverse_egz_finset {n : ℕ} (hn : 2 ≤ n) :
    ∀ {α : Type u} (S : Finset α), #S = 2 * n - 2 → ∀ s : α → ZMod n,
      (∀ I ⊆ S, #I = n → ∑ i ∈ I, s i ≠ 0) → HasTwoUnitFibers S s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpr : n.Prime
    · exact fun S hS s hno => inverse_egz_finset_prime hpr S hS s hno
    · obtain ⟨p, hp, ⟨b, rfl⟩⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hb2 : 2 ≤ b := by rcases b with _ | _ | b <;> simp_all
      exact fun S hS s hno => inverse_egz_finset_mul hp hb2
        (ih b (lt_mul_of_one_lt_left (by omega) hp.one_lt) hb2) S hS s hno

/-! ### Public Erdős–Ginzburg–Ziv and Inverse EGZ / Davenport Theorems -/

public section

/-- **Erdős–Ginzburg–Ziv Theorem (1961):** for every `n ≥ 1`, every sequence of `2 * n - 1`
elements in `ZMod n` contains a length-`n` zero-sum subsequence. -/
theorem erdos_ginzburg_ziv {n : ℕ} (hn : 1 ≤ n) (s : Fin (2 * n - 1) → ZMod n) :
    ∃ I : Finset (Fin (2 * n - 1)), #I = n ∧ ∑ i ∈ I, s i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨I, -, hI⟩ :=
    ZMod.erdos_ginzburg_ziv (s := (univ : Finset (Fin (2 * (m + 1) - 1)))) s (by simp)
  exact ⟨I, hI⟩

/-- **Complete Inverse Erdős–Ginzburg–Ziv Theorem** (prime AND composite `n ≥ 2`): a sequence of
length `2 * n - 2` in `ZMod n` avoids length-`n` zero-sums if and only if it consists of `n - 1`
copies of `a` and `n - 1` copies of `b` with `IsUnit (b - a)`. -/
theorem erdos_ginzburg_ziv_inverse_iff {n : ℕ} (hn : 2 ≤ n) (s : Fin (2 * n - 2) → ZMod n) :
    (∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, s i ≠ 0) ↔
      ∃ a b : ZMod n, IsUnit (b - a) ∧
        #{i : Fin (2 * n - 2) | s i = a} = n - 1 ∧
        #{i : Fin (2 * n - 2) | s i = b} = n - 1 := by
  refine ⟨fun hno => inverse_egz_finset hn univ (by simp only [card_univ, Fintype.card_fin]) s
    (fun I _ hI => hno I hI), ?_⟩
  rintro ⟨a, b, hu, ha, hb⟩ I hI hsum
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hab : a ≠ b := fun h => not_isUnit_zero (by rwa [h, sub_self] at hu)
  have hcov := cover_of_two_fibers hn (by simp only [card_univ, Fintype.card_fin]) hu ha hb
  let A := I.filter fun i => s i = a
  let B := I.filter fun i => s i = b
  have hAB_disj := disjoint_filter_eq I s hab
  have hAB_eq : A ∪ B = I := by
    ext i
    have := hcov i (mem_univ i)
    simp only [A, B, mem_union, mem_filter]
    grind
  have hcard_sum : #A + #B = n := by rw [← card_union_of_disjoint hAB_disj, hAB_eq, hI]
  have ⟨_, _⟩ : #A ≤ n - 1 ∧ #B ≤ n - 1 :=
    ⟨(card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq ha,
      (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq hb⟩
  have hsum_calc : ∑ i ∈ I, s i = (#B : ZMod n) * (b - a) := by
    conv_lhs => rw [← hAB_eq]
    rw [sum_union hAB_disj, sum_congr rfl fun _ hi => (mem_filter.mp hi).2,
      sum_congr rfl fun _ hi => (mem_filter.mp hi).2, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, eq_neg_of_add_eq_zero_left
        (by rw [← Nat.cast_add, hcard_sum, CharP.cast_eq_zero] : (#A : ZMod n) + (#B : ZMod n) = 0)]
    ring
  have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ n).mp
    (hu.mul_left_eq_zero.mp (hsum_calc.symm.trans hsum))) (by omega)
  omega

/-- Unit-exact sharpness of `2 * n - 1`: for every `n ≥ 2`, there is a `(2 * n - 2)`-sequence in
`ZMod n` with no length-`n` zero-sum subsequence. -/
theorem exists_no_card_zero_sum_zmod {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Fin (2 * n - 2) → ZMod n,
      ∀ I : Finset (Fin (2 * n - 2)), #I = n → ∑ i ∈ I, s i ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have h01 : (0 : ZMod n) ≠ 1 := zero_ne_one
  refine ⟨fun i => if i.val < n - 1 then 0 else 1, (erdos_ginzburg_ziv_inverse_iff hn _).mpr
    ⟨0, 1, by simp only [sub_zero, isUnit_one],
      (congrArg Finset.card <| filter_congr fun i _ => by split_ifs <;> simp [h01.symm, *]).trans
        (Fin.card_filter_val_lt_of_le (by omega)), ?_⟩⟩
  rw [filter_congr (q := fun i : Fin (2 * n - 2) => n - 1 ≤ i.val) fun i _ => by
      split_ifs <;> simp [not_lt.mp, not_le.mpr, *], Cslib.ForMathlib.Fin.card_filter_le_val]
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
    obtain ⟨a, b, hu, ha, hb⟩ := (erdos_ginzburg_ziv_inverse_iff hn t).mp fun I hI hsum =>
      let ⟨J, hJne, _, hJsum⟩ :=
        exists_subset_of_zeroPad (m := n - 1) (N := 2 * n - 2) (by omega) s I (by omega)
      hno J hJne (hJsum.trans hsum)
    have hcover : ∀ i : Fin (2 * n - 2), t i = a ∨ t i = b := fun i =>
      cover_of_two_fibers hn (by simp only [card_univ, Fintype.card_fin]) hu ha hb i (mem_univ i)
    wlog ha0 : a = 0 generalizing a b
    · have ht0 : t ⟨n - 1, by omega⟩ = 0 := zeroPad_of_not_lt s (by simp)
      exact this b a (by simpa only [neg_sub] using hu.neg) hb ha (fun j => (hcover j).symm)
        (((hcover ⟨n - 1, by omega⟩).resolve_left fun h => ha0 (h.symm.trans ht0)).symm.trans ht0)
    subst ha0
    have h0eq : univ.filter (fun j : Fin (2 * n - 2) => t j = 0) =
        univ.filter (fun j : Fin (2 * n - 2) => n - 1 ≤ j.val) :=
      (eq_of_subset_of_card_le (fun i hi => mem_filter.mpr ⟨mem_univ _,
        zeroPad_of_not_lt s (not_lt.mpr (mem_filter.mp hi).2)⟩) (by
          rw [ha, Cslib.ForMathlib.Fin.card_filter_le_val]
          omega)).symm
    refine ⟨b, by rwa [sub_zero] at hu, fun i => ?_⟩
    have hi_ne0 : t ⟨i.val, by omega⟩ ≠ 0 := fun h0 => by
      have hm : (⟨i.val, by omega⟩ : Fin (2 * n - 2)) ∈
          univ.filter (fun j : Fin (2 * n - 2) => n - 1 ≤ j.val) :=
        h0eq ▸ mem_filter.mpr ⟨mem_univ _, h0⟩
      exact absurd (mem_filter.mp hm).2 (not_le.mpr i.isLt)
    have := hcover ⟨i.val, by omega⟩
    grind
  · rintro ⟨u, hu, hconst⟩ I hIne hsum
    rw [sum_congr rfl fun i _ => hconst i, sum_const, nsmul_eq_mul] at hsum
    have hpos : 0 < #I := card_pos.mpr hIne
    have hle : #I ≤ n - 1 := (card_le_univ I).trans_eq (Fintype.card_fin (n - 1))
    have := Nat.eq_zero_of_dvd_of_lt
      ((ZMod.natCast_eq_zero_iff #I n).mp (hu.mul_left_eq_zero.mp hsum)) (by omega)
    omega

end

end Cslib.Combinatorics.Additive
