/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Fin.ZeroPad
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Shared Zero-Sum, Disjoint-Block, and `ZMod`-Lifting Scaffolding

Internal Layer-A helpers shared across `InverseEGZ`, `ReiherKemnitz`, and `OlsonDavenport`:
disjoint block extraction (`extract_disjoint_blocks`, `card_biUnion_const`), multiplicative `ZMod`
and `ZMod × ZMod` block lifting (`zmod_mul_sum_biUnion_eq_zero`, `zmod_prod_sum_biUnion_eq_zero`),
`Fin N` subsequence transfer (`lift_fin_subsequence`), and subset restriction over
`Cslib.ForMathlib.Fin.zeroPad` (`exists_subset_of_zeroPad`).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.Additive.ZeroSumCore

open Finset Cslib.ForMathlib.Fin
open scoped BigOperators

/-- A nonempty finset disjoint from every member of `𝒜` does not belong to `𝒜`. -/
theorem notMem_of_disjoint_nonempty {α : Type*} {I₀ : Finset α}
    {𝒜 : Finset (Finset α)} (hne : I₀.Nonempty) (hdisj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I) :
    I₀ ∉ 𝒜 := fun hmem =>
  let ⟨_, hx⟩ := hne
  Finset.disjoint_left.mp (hdisj I₀ hmem) hx hx

/-- Inserting a finset disjoint from every member of a pairwise disjoint family preserves pairwise
disjointness. -/
theorem pairwise_disjoint_insert {α : Type*} [DecidableEq α] {I₀ : Finset α}
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint)
    (hdisj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I) :
    ((insert I₀ 𝒜 : Finset (Finset α)) : Set (Finset α)).Pairwise _root_.Disjoint := by
  rw [coe_insert, Set.pairwise_insert_of_symm]
  exact ⟨h𝒜, fun I hI _ => hdisj I hI⟩

/-- Generic greedy extraction of `k` pairwise disjoint nonempty blocks of size at most `stepSize`
from `S`, given a step extractor at threshold `thresh` and budget
`k * stepSize + thresh ≤ #S + stepSize`. -/
theorem extract_disjoint_blocks {α : Type*}
    (P : Finset α → Prop) (stepSize : ℕ)
    (hnonempty : ∀ I, P I → I.Nonempty) (hcard_le : ∀ I, P I → #I ≤ stepSize)
    (S : Finset α) (k thresh : ℕ)
    (hstep : ∀ R ⊆ S, thresh ≤ #R → ∃ I ⊆ R, P I)
    (hS : k * stepSize + thresh ≤ #S + stepSize) :
    ∃ 𝒜 : Finset (Finset α), #𝒜 = k ∧
      (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint ∧ ∀ I ∈ 𝒜, I ⊆ S ∧ P I := by
  classical
  induction k with
  | zero => exact ⟨∅, card_empty, by simp only [coe_empty, Set.pairwise_empty],
      fun I hI => absurd hI (notMem_empty I)⟩
  | succ k ih =>
    have hsucc : (k + 1) * stepSize = k * stepSize + stepSize := Nat.succ_mul k stepSize
    obtain ⟨𝒜, h𝒜card, h𝒜disj, h𝒜⟩ := ih (by omega)
    have hbi_le : #(𝒜.biUnion id) ≤ k * stepSize :=
      card_biUnion_le.trans <| (sum_le_sum fun I hI => hcard_le I (h𝒜 I hI).right).trans_eq <| by
        rw [sum_const, smul_eq_mul, h𝒜card]
    have hrem : thresh ≤ #(S \ 𝒜.biUnion id) := by
      have := le_card_sdiff (𝒜.biUnion id) S
      omega
    obtain ⟨I₀, hI₀sub, hI₀P⟩ := hstep (S \ 𝒜.biUnion id) sdiff_subset hrem
    have hI₀disj : ∀ I ∈ 𝒜, _root_.Disjoint I₀ I := fun I hI =>
      sdiff_disjoint.mono hI₀sub (subset_biUnion_of_mem id hI)
    have hI₀notmem : I₀ ∉ 𝒜 := notMem_of_disjoint_nonempty (hnonempty I₀ hI₀P) hI₀disj
    refine ⟨insert I₀ 𝒜, by rw [card_insert_of_notMem hI₀notmem, h𝒜card],
      pairwise_disjoint_insert h𝒜disj hI₀disj, fun I hI =>
        (mem_insert.mp hI).elim (fun h => h ▸ ⟨hI₀sub.trans sdiff_subset, hI₀P⟩) (h𝒜 I)⟩

/-- Cardinality of a pairwise disjoint union of constant-size finsets. -/
theorem card_biUnion_const {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {k : ℕ}
    (hdisj : (𝒜 : Set (Finset α)).Pairwise _root_.Disjoint)
    (hcard : ∀ I ∈ 𝒜, #I = k) :
    #(𝒜.biUnion id) = #𝒜 * k := by
  rw [card_biUnion (t := id) hdisj]
  simpa only [id_eq] using sum_const_nat hcard

/-- Express a `Finset` sum in `ZMod n` as the cast of the natural sum of `.val` representatives. -/
theorem zmod_sum_eq_cast_sum_val {n : ℕ} [NeZero n] {ι : Type*} (I : Finset ι)
    (f : ι → ZMod n) :
    ∑ i ∈ I, f i = ((∑ i ∈ I, (f i).val : ℕ) : ZMod n) := by
  rw [Nat.cast_sum]
  exact sum_congr rfl fun i _ => (ZMod.natCast_zmod_val (f i)).symm

/-- Exact divisibility of the natural-value sum by `a` from vanishing of `ZMod.castHom`. -/
theorem dvd_sum_val_of_castHom_eq_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι) (f : ι → ZMod (a * b))
    (h0 : ∑ i ∈ I, ZMod.castHom (dvd_mul_right a b) (ZMod a) (f i) = 0) :
    a ∣ ∑ i ∈ I, (f i).val := by
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum, ← h0]
  exact sum_congr rfl fun i _ => by
    conv_rhs => rw [← ZMod.natCast_zmod_val (f i)]
    rw [map_natCast]

/-- Lift block-level mod-`a` zero sums and a quotient-level mod-`b` zero sum to a zero sum over
the disjoint union in `ZMod (a * b)`. -/
theorem zmod_mul_sum_biUnion_eq_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α))
    (hdisj : (ℬ : Set (Finset α)).Pairwise _root_.Disjoint)
    (f : α → ZMod (a * b))
    (hblocks : ∀ I ∈ ℬ, ∑ i ∈ I, ZMod.castHom (dvd_mul_right a b) (ZMod a) (f i) = 0)
    (hquot : ∑ I ∈ ℬ, (((∑ i ∈ I, (f i).val) / a : ℕ) : ZMod b) = 0) :
    ∑ i ∈ ℬ.biUnion id, f i = 0 := by
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [zmod_sum_eq_cast_sum_val, ZMod.natCast_eq_zero_iff, sum_biUnion (t := id) hdisj]
  simp only [id_eq]
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at hquot
  obtain ⟨q, hq⟩ := hquot
  refine ⟨q, ?_⟩
  rw [show ∑ I ∈ ℬ, ∑ i ∈ I, (f i).val = a * ∑ I ∈ ℬ, (∑ i ∈ I, (f i).val) / a by
    rw [mul_sum]
    exact sum_congr rfl fun I hI =>
      (Nat.mul_div_cancel' (dvd_sum_val_of_castHom_eq_zero ha hb I f (hblocks I hI))).symm,
    hq, mul_assoc]

/-- Lift block-level mod-`p` zero sums and a quotient-level zero sum to
`ZMod (p * m') × ZMod (p * n')`. -/
theorem zmod_prod_sum_biUnion_eq_zero {p m' n' : ℕ} (hp1 : 1 ≤ p) (hm'1 : 1 ≤ m')
    (hn'1 : 1 ≤ n') {α : Type*} [DecidableEq α] (ℬ : Finset (Finset α))
    (hdisj : (ℬ : Set (Finset α)).Pairwise _root_.Disjoint)
    (s : α → ZMod (p * m') × ZMod (p * n'))
    (hblocks : ∀ I ∈ ℬ,
      ∑ i ∈ I, (ZMod.castHom (dvd_mul_right p m') (ZMod p) (s i).fst,
        ZMod.castHom (dvd_mul_right p n') (ZMod p) (s i).snd) = 0)
    (hquot : ∑ I ∈ ℬ,
      ((((∑ i ∈ I, (s i).fst.val) / p : ℕ) : ZMod m'),
       (((∑ i ∈ I, (s i).snd.val) / p : ℕ) : ZMod n')) = 0) :
    ∑ i ∈ ℬ.biUnion id, s i = 0 := by
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hquot ⊢
  exact ⟨zmod_mul_sum_biUnion_eq_zero hp1 hm'1 ℬ hdisj (fun i => (s i).fst)
      (fun I hI => by
        simpa only [Prod.fst_sum, Prod.fst_zero] using congrArg Prod.fst (hblocks I hI))
      hquot.left,
    zmod_mul_sum_biUnion_eq_zero hp1 hn'1 ℬ hdisj (fun i => (s i).snd)
      (fun I hI => by
        simpa only [Prod.snd_sum, Prod.snd_zero] using congrArg Prod.snd (hblocks I hI))
      hquot.right⟩

/-- A multiple of `m` strictly below `2 * m` is either `0` or `m`. -/
theorem eq_zero_or_eq_of_dvd_of_lt {m x : ℕ} (hdvd : m ∣ x) (hlt : x < 2 * m) :
    x = 0 ∨ x = m := by
  obtain ⟨q, rfl⟩ := hdvd
  rcases q with _ | _ | q
  · exact Or.inl (mul_zero m)
  · exact Or.inr (mul_one m)
  · have : 2 * m ≤ m * (q + 1 + 1) := mul_comm 2 m ▸ Nat.mul_le_mul_left m (by omega)
    omega

/-- Transfer a `Fin N`-indexed subsequence property `P #J (∑ j ∈ J, t j)` back to any `Finset` of
cardinality at least `N`. -/
theorem lift_fin_subsequence {α G : Type*} [AddCommMonoid G] {N : ℕ}
    {S : Finset α} (hS : N ≤ #S) (s : α → G) {P : ℕ → G → Prop}
    (hfin : ∀ t : Fin N → G, ∃ J : Finset (Fin N), P #J (∑ j ∈ J, t j)) :
    ∃ I ⊆ S, P #I (∑ i ∈ I, s i) := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hS
  let e : T ≃ Fin N := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
  have hinj : Function.Injective fun j : Fin N => (e.symm j).val :=
    fun _ _ h => e.symm.injective (Subtype.ext h)
  obtain ⟨J, hJ⟩ := hfin fun j => s (e.symm j).val
  refine ⟨J.image fun j => (e.symm j).val,
    image_subset_iff.mpr fun j _ => hTsub (e.symm j).property, ?_⟩
  rwa [card_image_of_injective _ hinj, sum_image fun _ _ _ _ h => hinj h]

/-- Restricting any `J ⊆ Fin N` of size `> N - m` to `{i < m}` gives a nonempty subset of `Fin m`
with the same sequence sum under `zeroPad`. -/
theorem exists_subset_of_zeroPad {G : Type*} [AddCommMonoid G] {m N : ℕ} (hmN : m ≤ N)
    (s : Fin m → G) (J : Finset (Fin N)) (hJ : N - m < #J) :
    ∃ I : Finset (Fin m), I.Nonempty ∧ #I ≤ #J ∧ ∑ i ∈ I, s i = ∑ j ∈ J, zeroPad N s j := by
  let emb : Fin m ↪ Fin N := Fin.castLEEmb hmN
  let I : Finset (Fin m) := J.preimage emb emb.injective.injOn
  have hmap : I.map emb = J.filter fun j => j.val < m := by
    ext j
    simp only [I, emb, mem_map, mem_preimage, mem_filter, Fin.castLEEmb_apply]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ ⟨hi, i.isLt⟩, fun ⟨hj, hlt⟩ => ⟨⟨j.val, hlt⟩, hj, rfl⟩⟩
  have hsub : I.map emb ⊆ J := hmap ▸ filter_subset _ _
  have hJ₂_le : #(J \ I.map emb) ≤ N - m := by
    have hs : J \ I.map emb ⊆ univ.filter fun j : Fin N => m ≤ j.val := fun j hj => by
      rw [mem_sdiff, hmap, mem_filter] at hj
      exact mem_filter.mpr ⟨mem_univ _, not_lt.mp fun hlt => hj.2 ⟨hj.1, hlt⟩⟩
    exact (card_le_card hs).trans_eq (Cslib.ForMathlib.Fin.card_filter_le_val m)
  have hcard_I : #I = #(I.map emb) := (card_map emb).symm
  refine ⟨I, card_pos.mp (by finset_card), by finset_card, ?_⟩
  rw [← sum_filter_add_sum_filter_not J (fun j => j.val < m),
    sum_eq_zero (s := J.filter fun j => ¬ j.val < m) fun j hj => by simp [(mem_filter.mp hj).2],
    add_zero, ← hmap, sum_map]
  exact sum_congr rfl fun i _ => by simp [emb]

end Cslib.Combinatorics.Additive.ZeroSumCore
