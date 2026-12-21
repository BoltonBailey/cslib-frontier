/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointness
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointnessUpper.CoverBridge
import CslibFrontier.Foundations.Data.Finset.DisjointCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight `(3 / 2) ^ n` covering-rank (OR-rank) upper bound for unique disjointness

This module formalizes Theorem 2 of Igor S. Sergeev [Sergeev2026UniqueDisjointness, §3, pp. 4–6]:
combining the permutation-invariant Lovász–Stein bridge (`UniqueDisjointnessUpper.CoverBridge`)
with variable separation and Hamming `3`-code partitions across the three weight regimes
`2 (p + q) ≤ n`, `n < 2 (p + q)` with `2 p ≤ n`, and `n < 2 p` proves that
`coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤ 8 (|α| + 1) ^ 7 (3 / 2) ^ |α|`,
matching the Kaibel–Weltge `(3 / 2) ^ n` lower bound up to a polynomial factor.

## Main results

* `Cslib.Communication.Nondeterministic.exists_coverNumber_uniqueDisjointnessRel_le`,
  `Cslib.Communication.Nondeterministic.two_pow_mul_coverNumber_uniqueDisjointnessRel_le`:
  explicit `8 (|α| + 1) ^ 7 (3 / 2) ^ |α|` upper bound on `coverNumber` (Theorem 2).
* `Cslib.Communication.Nondeterministic.exists_poly_coverNumber_uniqueDisjointnessRel`:
  two-sided tightness `(3 / 2) ^ n ≤ r ≤ C * n ^ k * (3 / 2) ^ n` combining Kaibel–Weltge and
  Sergeev's Theorem 2.

## References

* [V. Kaibel, S. Weltge, *A short proof that the extension complexity of the correlation polytope
  grows exponentially*][KaibelWeltge2015], §2 (proof of Theorem 1, p. 3) and §3 (p. 3)
* [I. S. Sergeev, *Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix*]
  [Sergeev2026UniqueDisjointness], §3 (Theorem 2)
-/

public section

namespace Cslib.Communication

namespace Nondeterministic

open Finset
open Cslib.ForMathlib.Finset (exists_disjoint_card_eq)

section Theorem2

private theorem union_inter_eq_left_of_disjoint {α : Type*} [DecidableEq α] {s t u : Finset α}
    (hs : s ⊆ u) (ht : Disjoint t u) : (s ∪ t) ∩ u = s := by
  rw [union_inter_distrib_right, inter_eq_left.2 hs, disjoint_iff_inter_eq_empty.1 ht, union_empty]

private theorem sdiff_sdiff_union_of_disjoint {α : Type*} [DecidableEq α] {u s t : Finset α}
    (hs : s ⊆ u) (ht : Disjoint u t) : u \ ((u \ s) ∪ t) = s := by
  rw [sdiff_union_distrib, sdiff_sdiff_right_self, inter_eq_right.2 hs,
    sdiff_eq_self_of_disjoint ht, inter_eq_left.2 hs]

private theorem coverNumber_weightSlice_symm {α : Type*} [DecidableEq α] (p q : ℕ) :
    coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) =
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α q) (weightSlice α p) := by
  have hle (u v : ℕ) :
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α u) (weightSlice α v) ≤
        coverNumber true (uniqueDisjointnessRel α) (weightSlice α v) (weightSlice α u) :=
    le_coverNumber_iff.2 fun _ C hC =>
      coverNumber_le_iff.2 ⟨fun i => ((C i).2, (C i).1),
        uniqueDisjointnessRel_mono_swap hC.1,
        fun a ha b hb hnd => (hC.2 b hb a ha ((uniqueDisjointnessRel_comm ..).not.1 hnd)).imp
          fun _ h => h.symm⟩
  exact le_antisymm (hle p q) (hle q p)

/-! #### Case III of [Sergeev2026UniqueDisjointness]: `2 * (p + q) ≤ n` -/

private theorem exists_coverNumber_weightSlice_case3 {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} (hs_pos : 1 ≤ p + q) (h2s : 2 * (p + q) ≤ Fintype.card α) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  set s := p + q
  set m₁ : ℕ := (n * p) / s
  set m₂ : ℕ := n - m₁
  have hpm₁ : p ≤ m₁ := (Nat.le_div_iff_mul_le hs_pos).2 (by nlinarith)
  have hm₁n : m₁ ≤ n := Nat.div_le_of_le_mul (by
    rw [mul_comm s n]
    exact Nat.mul_le_mul_left n (Nat.le_add_right p q))
  have hsm₁ : m₁ * s ≤ n * p := Nat.div_mul_le_self (n * p) s
  have hsm₁_gt : n * p < (m₁ + 1) * s := by
    rw [mul_comm (m₁ + 1) s]
    exact Nat.lt_mul_div_succ (n * p) hs_pos
  have h2pm₁ : 2 * p ≤ m₁ := (Nat.le_div_iff_mul_le hs_pos).2 (by nlinarith)
  have hm : m₁ + m₂ = n := Nat.add_sub_cancel' hm₁n
  have hqm₂ : q ≤ m₂ := by
    have hsq : s * q ≤ s * m₂ := by
      have hspq : s = p + q := rfl
      nlinarith
    exact Nat.le_of_mul_le_mul_left hsq hs_pos
  -- Rectangles `X.powersetCard p × (univ \ X).powersetCard q` over the `m₁`-subsets `X`.
  let D := (univ : Finset α).powersetCard m₁
  let C := m₁.choose p * m₂.choose q
  have hC : 0 < C := Nat.mul_pos (Nat.choose_pos hpm₁) (Nat.choose_pos hqm₂)
  have hmono : ∀ s : D × Unit, ∀ a ∈ s.1.val.powersetCard p,
      ∀ b ∈ (univ \ s.1.val).powersetCard q, (a ∩ b).card ≠ 1 := by
    intro s a ha b hb
    have hd : Disjoint a b :=
      disjoint_sdiff_self_right.mono (mem_powersetCard.1 ha).1 (mem_powersetCard.1 hb).1
    rw [disjoint_iff_inter_eq_empty.1 hd, card_empty]
    decide
  have hhit : ∀ (X : D) (y : Unit) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ X.val.powersetCard p ∧ b ∈ (univ \ X.val).powersetCard q ↔
        (a ⊆ X.val ∧ Disjoint b X.val) ∧ y = ()) := by
    intro X y a b hab
    obtain ⟨ha, hb, -⟩ := mem_disjointWeightPairs.1 hab
    simp [mem_powersetCard, subset_sdiff, ha, hb]
  have hper : ∀ X ∈ D,
      C ≤ ((disjointWeightPairs α p q).filter fun w => w.1 ⊆ X ∧ Disjoint w.2 X).card := by
    intro X hX
    have hXc : X.card = m₁ := (mem_powersetCard.1 hX).2
    calc C = (X.powersetCard p ×ˢ (univ \ X).powersetCard q).card := by
          rw [card_product, card_powersetCard, card_powersetCard, card_univ_sdiff, hXc]
      _ ≤ _ := card_le_card fun ⟨a, b⟩ hab => by
          simp only [mem_product, mem_powersetCard, subset_sdiff, subset_univ, true_and] at hab
          exact mem_filter.2 ⟨mem_disjointWeightPairs.2 ⟨hab.1.2, hab.2.2,
            (hab.2.1.mono_right hab.1.1).symm⟩, hab.1.1, hab.2.1⟩
  obtain ⟨r, hcov, hr_le⟩ := exists_coverNumber_weightSlice_le_of_powersetCard hm₁n
    (fun X a b => a ⊆ X ∧ Disjoint b X)
    (fun _ _ _ _ => by simp only [map_subset_map, disjoint_map]) _ _ hmono (fun _ _ _ => ())
    hhit hC hper
  refine ⟨r, hcov, hr_le.trans (two_mul_div_le_eight_mul_pow_five hC ?_)⟩
  have hhyp : n.choose s ≤ (s + 1) * C := by
    change n.choose s ≤ (s + 1) * (m₁.choose p * m₂.choose q)
    have hks : s - p = q := by omega
    have hspq : s = p + q := rfl
    rw [← hks]
    refine hypergeom_choose_le hm (by omega) hpm₁ (by rw [hks]; exact hqm₂) ?_ ?_
    · rw [hks]
      zify [hpm₁, hqm₂] at hsm₁ hm hspq ⊢
      nlinarith
    · rw [hks]
      zify [hpm₁, hqm₂] at hsm₁_gt h2pm₁ hm hspq ⊢
      nlinarith
  have hsp : s.choose p ≤ 2 ^ (n / 2) :=
    (Nat.choose_le_two_pow s p).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs1 : s + 1 ≤ 2 * (n + 1) ^ 2 := by nlinarith
  rw [Fintype.card_unit, mul_one, card_disjointWeightPairs_eq_choose_add]
  calc n.choose s * s.choose p ≤ (2 * (n + 1) ^ 2 * C) * 2 ^ (n / 2) :=
        Nat.mul_le_mul (hhyp.trans (Nat.mul_le_mul_right _ hs1)) hsp
    _ = 2 * (n + 1) ^ 2 * 2 ^ (n / 2) * C := by ring

/-! #### Case II of [Sergeev2026UniqueDisjointness]: `n < 2 * (p + q)` and `2 * p ≤ n` -/

private theorem exists_coverNumber_weightSlice_case2 {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} (hqp : q ≤ p) (hgt : Fintype.card α < 2 * (p + q))
    (h2p : 2 * p ≤ Fintype.card α) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  set x₀ : ℕ := p + q - n / 2
  set m₁ : ℕ := p - x₀
  set m₂ : ℕ := q - x₀
  set k : ℕ := Nat.clog 2 (2 * x₀ + 1)
  let T : Finset (Finset α × Finset α × Finset α) :=
    ((univ : Finset α).powersetCard (2 * x₀) ×ˢ
      ((univ : Finset α).powersetCard (2 * m₁) ×ˢ (univ : Finset α).powersetCard (2 * m₂))).filter
      fun ⟨X₀, X₁, X₂⟩ => Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ Disjoint X₁ X₂
  have hTne : T.Nonempty := by
    obtain ⟨X₀, -, hX₀⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := 2 * x₀)
      ((card_univ (α := α)).symm ▸ by omega)
    obtain ⟨X₁, hX₁, X₂, hX₂, hd12, hX₁c, hX₂c⟩ := exists_disjoint_card_eq
      (s := univ \ X₀) (i := 2 * m₁) (j := 2 * m₂) ((card_univ_sdiff X₀).symm ▸ by omega)
    exact ⟨(X₀, X₁, X₂), by
      simp [T, hX₀, hX₁c, hX₂c, (subset_sdiff.1 hX₁).2.symm, (subset_sdiff.1 hX₂).2.symm, hd12]⟩
  -- Rectangle `((X₀, X₁, X₂), y)`: rows inside `X₀ ∪ X₁` whose trace on `X₀` is in the syndrome
  -- class `y`, columns inside `X₀ ∪ X₂` whose complement in `X₀` is in that class.
  let codeFib (X₀ : Finset α) (y : BitString k) : Finset (Finset α) :=
    (X₀.powersetCard x₀).filter fun a₀ => synPad k X₀ a₀ = y
  let row (s : T × BitString k) : Finset (Finset α) :=
    univ.filter fun a => a ⊆ s.1.val.1 ∪ s.1.val.2.1 ∧ a ∩ s.1.val.1 ∈ codeFib s.1.val.1 s.2
  let col (s : T × BitString k) : Finset (Finset α) :=
    univ.filter fun b => b ⊆ s.1.val.1 ∪ s.1.val.2.2 ∧ s.1.val.1 \ b ∈ codeFib s.1.val.1 s.2
  have hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1 := by
    rintro ⟨⟨⟨X₀, X₁, X₂⟩, ht⟩, y⟩ a ha b hb
    simp only [T, row, col, codeFib, mem_filter, mem_univ, true_and, mem_product,
      mem_powersetCard, subset_univ] at ht ha hb
    have hab : a ∩ b = (a ∩ X₀) ∩ (X₀ \ (X₀ \ b)) := by
      rw [sdiff_sdiff_right_self, ← inter_assoc, inter_assoc a, inter_self, inter_right_comm]
      exact (inter_eq_left.2 <| (inter_subset_inter ha.1 hb.1).trans_eq <| by
        rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.1 ht.2.2.2, union_empty]).symm
    rw [hab]
    exact card_inter_sdiff_ne_one_of_synPad_eq (by rw [ht.1.1]) ha.2.1.1 hb.2.1.1
      (ha.2.1.2.trans hb.2.1.2.symm) (ha.2.2.trans hb.2.2.symm)
  let good (t : Finset α × Finset α × Finset α) (a b : Finset α) : Prop :=
    a ⊆ t.1 ∪ t.2.1 ∧ b ⊆ t.1 ∪ t.2.2 ∧ (a ∩ t.1).card = x₀ ∧ t.1 \ b = a ∩ t.1
  have hhit : ∀ (t : T) (y : BitString k) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ row (t, y) ∧ b ∈ col (t, y) ↔ good t a b ∧ y = synPad k t.val.1 (a ∩ t.val.1)) := by
    rintro ⟨⟨X₀, X₁, X₂⟩, -⟩ y a b hab
    simp only [row, col, codeFib, good, mem_filter, mem_univ, true_and, mem_powersetCard,
      inter_subset_right, sdiff_subset]
    exact ⟨fun ⟨⟨ha, hc, hy⟩, hb, hc', _⟩ => ⟨⟨ha, hb, hc, (eq_of_subset_of_card_le
        (subset_sdiff.2 ⟨inter_subset_right,
          (mem_disjointWeightPairs.1 hab).2.2.mono_left inter_subset_left⟩)
        (hc'.trans hc.symm).le).symm⟩, hy.symm⟩,
      fun ⟨⟨ha, hb, hc, h⟩, hy⟩ => ⟨⟨ha, hc, hy.symm⟩, hb, h ▸ hc, h ▸ hy.symm⟩⟩
  let C : ℕ := (2 * x₀).choose x₀ * (2 * m₁).choose m₁ * (2 * m₂).choose m₂
  have hper : ∀ t ∈ T, C ≤ ((disjointWeightPairs α p q).filter fun w => good t w.1 w.2).card := by
    rintro ⟨X₀, X₁, X₂⟩ ht
    simp only [T, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at ht
    obtain ⟨⟨hX₀c, hX₁c, hX₂c⟩, hd01, hd02, hd12⟩ := ht
    rw [← show (X₀.powersetCard x₀ ×ˢ X₁.powersetCard m₁ ×ˢ X₂.powersetCard m₂).card = C by
      simp [C, card_product, hX₀c, hX₁c, hX₂c, mul_assoc]]
    -- `(a₀, a₁, b₂) ↦ (a₀ ∪ a₁, (X₀ \ a₀) ∪ b₂)`, inverted by intersecting with the blocks
    refine card_le_card_of_injOn (fun u => (u.1 ∪ u.2.1, (X₀ \ u.1) ∪ u.2.2))
      (fun ⟨a₀, a₁, b₂⟩ hu => ?_) (Set.LeftInvOn.injOn
        (f₁' := fun w => (w.1 ∩ X₀, w.1 ∩ X₁, w.2 ∩ X₂)) fun ⟨a₀, a₁, b₂⟩ hu => ?_) <;>
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hu <;>
      obtain ⟨⟨ha₀, ha₀c⟩, ⟨ha₁, ha₁c⟩, hb₂, hb₂c⟩ := hu
    · simp only [mem_coe, mem_filter, mem_disjointWeightPairs, good,
        union_inter_eq_left_of_disjoint ha₀ (hd01.mono_right ha₁).symm,
        sdiff_sdiff_union_of_disjoint ha₀ (hd02.mono_right hb₂),
        card_union_of_disjoint (hd01.mono ha₀ ha₁),
        card_union_of_disjoint (hd02.mono sdiff_subset hb₂),
        card_sdiff_of_subset ha₀, hX₀c, ha₀c, ha₁c, hb₂c,
        union_subset_union ha₀ ha₁, union_subset_union sdiff_subset hb₂, and_true]
      exact ⟨by omega, by omega, disjoint_union_left.2
        ⟨disjoint_union_right.2 ⟨disjoint_sdiff_self_right, hd02.mono ha₀ hb₂⟩,
         disjoint_union_right.2 ⟨(hd01.mono sdiff_subset ha₁).symm, hd12.mono ha₁ hb₂⟩⟩⟩
    · dsimp only
      rw [union_inter_eq_left_of_disjoint ha₀ (hd01.mono_right ha₁).symm, union_comm,
        union_inter_eq_left_of_disjoint ha₁ (hd01.mono_left ha₀), union_comm,
        union_inter_eq_left_of_disjoint hb₂ (hd02.mono_left sdiff_subset)]
  have hC : 0 < C := Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega))
    (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
  obtain ⟨r, hcov, hr_le⟩ := exists_coverNumber_weightSlice_le_of_perm_invariant T hTne
    (fun σ ⟨X₀, X₁, X₂⟩ => (X₀.map σ.toEmbedding, X₁.map σ.toEmbedding, X₂.map σ.toEmbedding))
    (fun _ _ ht => by simpa only [T, mem_filter, mem_product, mem_powersetCard, subset_univ,
      true_and, card_map, disjoint_map] using ht)
    (fun _ _ => by simp [map_map]) good
    (fun _ _ _ _ => by
      simp only [good, ← map_inter, ← map_union, ← map_sdiff, card_map, map_subset_map, map_inj])
    row col hmono (fun t a _ => synPad k t.1 (a ∩ t.1)) hhit hC hper
  refine ⟨r, hcov, hr_le.trans ?_⟩
  -- `2 ^ n ≤ 2 * 4 ^ (x₀ + m₁ + m₂)`, and each `4 ^ m ≤ (n + 1) C(2 m, m)`.
  have h4 (m : ℕ) (hm : 2 * m ≤ n) : 4 ^ m ≤ (n + 1) * (2 * m).choose m :=
    (Nat.four_pow_le_two_mul_add_one_mul_centralBinom m).trans
      (Nat.centralBinom_eq_two_mul_choose m ▸ Nat.mul_le_mul_right _ (by omega))
  have htwo_pow : 2 ^ n ≤ 2 * (n + 1) ^ 3 * C :=
    calc 2 ^ n ≤ 2 ^ (1 + 2 * (x₀ + m₁ + m₂)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * (4 ^ x₀ * 4 ^ m₁ * 4 ^ m₂) := by
          rw [pow_add, pow_mul]
          ring
      _ ≤ 2 * (((n + 1) * (2 * x₀).choose x₀) * ((n + 1) * (2 * m₁).choose m₁) *
            ((n + 1) * (2 * m₂).choose m₂)) := by gcongr <;> exact h4 _ (by omega)
      _ = 2 * (n + 1) ^ 3 * C := by ring
  rw [BitString.card, div_le_iff₀ (by exact_mod_cast hC), div_pow, mul_div_assoc',
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (card_disjointWeightPairs_le_three_pow p q))
      ((Code.two_pow_clog_succ_le_two_mul (by omega : 1 ≤ 2 * x₀)).trans
        (by omega : 2 * (2 * x₀) ≤ 2 * (n + 1))))
    htwo_pow).trans_eq (by ring)

/-! #### Case IV of [Sergeev2026UniqueDisjointness]: `n < 2 * p` and `p < n` -/

private theorem exists_coverNumber_weightSlice_case4 {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} (hpq : p + q ≤ Fintype.card α) (h2p : Fintype.card α < 2 * p)
    (hpn : p < Fintype.card α) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  set z₀ : ℕ := (p * q) / (n - p)
  have hnp_pos : 1 ≤ n - p := by omega
  have hqz₀ : q ≤ z₀ :=
    (Nat.le_div_iff_mul_le hnp_pos).2 (by
      rw [mul_comm]
      exact Nat.mul_le_mul_right q (by omega))
  have hz₀p : z₀ ≤ p := Nat.div_le_of_le_mul (by
    rw [mul_comm (n - p) p]
    exact Nat.mul_le_mul_left p (by omega))
  set m₁ : ℕ := q + z₀
  have hm₁_eq : m₁ = (n * q) / (n - p) := by
    have hadd := Nat.add_mul_div_right (p * q) q hnp_pos
    have hnum : p * q + q * (n - p) = n * q := by
      zify [show p ≤ n by omega]
      ring
    rw [hnum] at hadd
    omega
  have hm₁n : m₁ ≤ n := by
    rw [hm₁_eq]
    exact Nat.div_le_of_le_mul (by
      rw [mul_comm (n - p) n]
      exact Nat.mul_le_mul_left n (by omega))
  set m₂ : ℕ := n - m₁
  have hpm₂ : p - z₀ ≤ m₂ := by omega
  set k : ℕ := Nat.clog 2 (m₁ + 1)
  -- Rectangle `(X, y)`: columns are the `q`-subsets of `X` in the syndrome class `y`, rows the
  -- sets whose complement in `X` is such a column.
  let D := (univ : Finset α).powersetCard m₁
  let col (s : D × BitString k) : Finset (Finset α) :=
    (s.1.val.powersetCard q).filter fun b => synPad k s.1.val b = s.2
  let row (s : D × BitString k) : Finset (Finset α) := univ.filter fun a => s.1.val \ a ∈ col s
  have hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1 := by
    rintro ⟨X, y⟩ a ha b hb
    have hXc : X.val.card = m₁ := (mem_powersetCard.1 X.property).2
    simp only [row, col, mem_filter, mem_univ, true_and, mem_powersetCard] at ha hb
    have h := card_inter_sdiff_ne_one_of_synPad_eq (by rw [hXc]) hb.1.1 ha.1.1
      (hb.1.2.trans ha.1.2.symm) (hb.2.trans ha.2.symm)
    rwa [sdiff_sdiff_right_self, ← inter_assoc, inter_eq_left.2 hb.1.1, inter_comm] at h
  have hhit : ∀ (X : D) (y : BitString k) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ row (X, y) ∧ b ∈ col (X, y) ↔ X.val \ a = b ∧ y = synPad k X.val b) := by
    intro X y a b hab
    obtain ⟨-, hb, hdab⟩ := mem_disjointWeightPairs.1 hab
    simp only [row, col, mem_filter, mem_univ, true_and, mem_powersetCard, sdiff_subset]
    constructor
    · rintro ⟨⟨hc, -⟩, ⟨hbX, -⟩, hy⟩
      exact ⟨(eq_of_subset_of_card_le (subset_sdiff.2 ⟨hbX, hdab.symm⟩) (hc.trans hb.symm).le).symm,
        hy.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hb, rfl⟩, ⟨sdiff_subset, hb⟩, rfl⟩
  let C : ℕ := m₁.choose z₀ * m₂.choose (p - z₀)
  have hC : 0 < C := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos hpm₂)
  have hper : ∀ X ∈ D, C ≤ ((disjointWeightPairs α p q).filter fun w => X \ w.1 = w.2).card := by
    intro X hX
    have hXc : X.card = m₁ := (mem_powersetCard.1 hX).2
    have hsrc : (X.powersetCard q ×ˢ (univ \ X).powersetCard (p - z₀)).card = C := by
      rw [card_product, card_powersetCard, card_powersetCard, card_univ_sdiff, hXc,
        Nat.choose_symm_of_eq_add (rfl : m₁ = q + z₀)]
    rw [← hsrc]
    -- `(b, a₁) ↦ ((X \ b) ∪ a₁, b)`, inverted by `(a, b) ↦ (b, a \ X)`
    refine card_le_card_of_injOn (fun u => ((X \ u.1) ∪ u.2, u.1)) (fun ⟨b, a₁⟩ hu => ?_)
      (Set.LeftInvOn.injOn (f₁' := fun w => (w.2, w.1 \ X)) fun ⟨b, a₁⟩ hu => ?_) <;>
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, subset_sdiff, subset_univ,
        true_and] at hu <;>
      obtain ⟨⟨hbX, hbc⟩, ha₁X, ha₁c⟩ := hu
    · refine mem_filter.2 ⟨mem_disjointWeightPairs.2 ⟨?_, hbc, ?_⟩,
        sdiff_sdiff_union_of_disjoint hbX ha₁X.symm⟩
      · rw [card_union_of_disjoint (ha₁X.symm.mono_left sdiff_subset), card_sdiff_of_subset hbX,
          hXc, hbc, ha₁c]
        omega
      · exact disjoint_union_left.2 ⟨disjoint_sdiff_self_left, ha₁X.mono_right hbX⟩
    · simp [union_sdiff_distrib, sdiff_eq_self_of_disjoint ha₁X]
  obtain ⟨r, hcov, hr_le⟩ := exists_coverNumber_weightSlice_le_of_powersetCard hm₁n
    (fun X a b => X \ a = b) (fun _ _ _ _ => by simp only [← map_sdiff, map_inj])
    row col hmono (fun X _ b => synPad k X b) hhit hC hper
  refine ⟨r, hcov, hr_le.trans (two_mul_div_le_eight_mul_pow_five hC ?_)⟩
  have hz₀_le : z₀ * (n - p) ≤ p * q := Nat.div_mul_le_self (p * q) (n - p)
  have hz₀_gt : p * q < (z₀ + 1) * (n - p) := by
    rw [mul_comm (z₀ + 1)]
    exact Nat.lt_mul_div_succ (p * q) hnp_pos
  have hhyp : n.choose p ≤ (p + 1) * C := by
    have hm : m₁ + m₂ = n := Nat.add_sub_cancel' hm₁n
    have hm₁z : m₁ - z₀ = q := by omega
    have hm₂pz : m₂ - (p - z₀) = n - p - q := by omega
    refine hypergeom_choose_le hm hz₀p (by omega) hpm₂ ?_ ?_
    · rw [hm₁z, hm₂pz]
      zify [hz₀p, show q ≤ n - p by omega, show p ≤ n by omega] at hz₀_gt hqz₀ ⊢
      nlinarith
    · rw [hm₁z, hm₂pz]
      zify [hz₀p, show q ≤ n - p by omega, show p ≤ n by omega] at hz₀_le ⊢
      nlinarith
  have hk_le : 2 ^ k ≤ 2 * (n + 1) := by
    have hk0 : 2 ^ k ≤ max 1 (2 * m₁) := Code.two_pow_clog_succ_le_max m₁
    omega
  have hnp_choose : (n - p).choose q ≤ 2 ^ (n / 2) :=
    (Nat.choose_le_two_pow (n - p) q).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [card_disjointWeightPairs p q, BitString.card]
  calc n.choose p * (n - p).choose q * 2 ^ k ≤ ((n + 1) * C) * 2 ^ (n / 2) * (2 * (n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (hhyp.trans (Nat.mul_le_mul_right _ (by omega)))
          hnp_choose) hk_le
    _ = 2 * (n + 1) ^ 2 * 2 ^ (n / 2) * C := by ring

/-! #### Assembling all weight slices `(p, q)` -/

private theorem exists_coverNumber_weightSlice_le {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  have hwlog : ∀ u v, v ≤ u →
      ∃ r : ℕ,
        coverNumber true (uniqueDisjointnessRel α) (weightSlice α u) (weightSlice α v) ≤ r ∧
          (r : ℝ) ≤ 8 * (n + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ n := by
    intro u v hvu
    rcases lt_or_ge n (u + v) with hgt | huv
    · refine ⟨0, coverNumber_le_iff (r := 0).2 ⟨Fin.elim0, fun i => i.elim0,
        fun a ha b hb hnd => ?_⟩, ?_⟩
      · simp only [Bool.not_true, uniqueDisjointnessRel, Bool.false_eq_true, ↓reduceIte,
          not_not] at hnd
        have hunion : (a ∪ b).card ≤ n := card_le_univ (a ∪ b)
        rw [card_union_of_disjoint hnd, ha, hb] at hunion
        omega
      · rw [Nat.cast_zero]
        positivity
    · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
      · refine ⟨1, coverNumber_le_iff (r := 1).2 ⟨fun _ => (Set.univ, {∅}),
          fun _ a _ _ b _ hb => by simp [Set.mem_singleton_iff.1 hb, uniqueDisjointnessRel],
          fun a _ b hb _ => ⟨0, trivial, card_eq_zero.1 hb⟩⟩, ?_⟩
        have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 5 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        rw [Nat.cast_one]
        nlinarith
      · rcases le_or_gt (2 * u) n with h2u | h2u
        · rcases le_or_gt (2 * (u + v)) n with h2uv | h2uv
          · exact exists_coverNumber_weightSlice_case3 (by omega) h2uv
          · exact exists_coverNumber_weightSlice_case2 hvu h2uv h2u
        · exact exists_coverNumber_weightSlice_case4 huv h2u (by omega)
  rcases le_total q p with hqp | hpq
  · exact hwlog p q hqp
  · obtain ⟨r, hr, hbound⟩ := hwlog q p hpq
    rw [coverNumber_weightSlice_symm]
    exact ⟨r, hr, hbound⟩

/-- **Covering-rank (OR-rank) upper bound for unique disjointness**
([Sergeev2026UniqueDisjointness, §3, Theorem 2, pp. 4–6]): on any finite ground type `α`,
`coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ` is a finite natural number
`r ≤ 8 * (|α| + 1) ^ 7 * (3 / 2) ^ |α|`. -/
theorem exists_coverNumber_uniqueDisjointnessRel_le {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ = r ∧
        (r : ℝ) ≤ 8 * (Fintype.card α + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ Fintype.card α := by
  set n := Fintype.card α
  choose r_pq hr_pq using fun (p q : Fin (n + 1)) =>
    exists_coverNumber_weightSlice_le (α := α) p.val q.val
  have hsum_cov : coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      ((∑ p : Fin (n + 1), ∑ q : Fin (n + 1), r_pq p q : ℕ) : ℕ∞) := by
    refine (le_sum_weightSlice _ (fun f => coverNumber_le_sum_fibers f f)
      (fun p q => (r_pq p q : ℕ∞)) fun p q => (hr_pq p q).1).trans_eq ?_
    push_cast
    rfl
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsum_cov)
  have hr_nat : r ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), r_pq p q := by
    exact_mod_cast hr ▸ hsum_cov
  refine ⟨r, hr.symm, ?_⟩
  calc (r : ℝ)
      ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), (r_pq p q : ℝ) := by
          exact_mod_cast hr_nat
    _ ≤ ∑ _p : Fin (n + 1), ∑ _q : Fin (n + 1),
          8 * (n + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ n :=
          sum_le_sum fun p _ => sum_le_sum fun q _ => (hr_pq p q).2
    _ = 8 * (n + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

/-- **Exact `ℕ∞` form of Sergeev's Theorem 2** (matching the `ℕ∞` shape of Kaibel–Weltge's
`three_pow_le_two_pow_mul_coverNumber_uniqueDisjointnessRel`):
`2 ^ |α| * coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
  8 * (|α| + 1) ^ 7 * 3 ^ |α|`. -/
theorem two_pow_mul_coverNumber_uniqueDisjointnessRel_le {α : Type*} [Fintype α] [DecidableEq α] :
    (2 ^ Fintype.card α : ℕ∞) *
      coverNumber true (uniqueDisjointnessRel α) Set.univ Set.univ ≤
      ((8 * (Fintype.card α + 1) ^ 7 * 3 ^ Fintype.card α : ℕ) : ℕ∞) := by
  set n := Fintype.card α
  obtain ⟨r, hr_eq, hr_le⟩ := exists_coverNumber_uniqueDisjointnessRel_le (α := α)
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)] at hr_le
  have hnat : 2 ^ n * r ≤ 8 * (n + 1) ^ 7 * 3 ^ n := Nat.cast_le (α := ℝ).mp (by cast_linarith)
  rw [hr_eq]
  calc (2 ^ n : ℕ∞) * (r : ℕ∞)
      = ((2 ^ n * r : ℕ) : ℕ∞) := by
        push_cast
        rfl
    _ ≤ ((8 * (n + 1) ^ 7 * 3 ^ n : ℕ) : ℕ∞) := by exact_mod_cast hnat

/-- **Polynomial-factor tightness of `(3 / 2) ^ n` for the covering rank of unique disjointness**
([KaibelWeltge2015, §3, p. 3, via the proof of Theorem 1 in §2, p. 3];
[Sergeev2026UniqueDisjointness, §3, Theorem 2, p. 4]): there exist
explicit constants `C, k : ℕ` (`C = 1024, k = 7`) such that for every `n ≥ 1`,
`coverNumber true (uniqueDisjointnessRel (Fin n)) Set.univ Set.univ` is a finite natural number `r`
satisfying `(3 / 2) ^ n ≤ r ≤ C * n ^ k * (3 / 2) ^ n`. -/
theorem exists_poly_coverNumber_uniqueDisjointnessRel :
    ∃ C k : ℕ, ∀ n ≥ 1, ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel (Fin n)) Set.univ Set.univ = r ∧
        (3 / 2 : ℝ) ^ n ≤ r ∧ (r : ℝ) ≤ C * (n : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by
  refine ⟨1024, 7, fun n hn => ?_⟩
  obtain ⟨r, hr_eq, hr_le⟩ := exists_coverNumber_uniqueDisjointnessRel_le (α := Fin n)
  simp only [Fintype.card_fin] at hr_le
  have hlow : (3 / 2 : ℝ) ^ n ≤ r := by
    simpa only [Fintype.card_fin] using
      three_div_two_pow_le_of_coverNumber_uniqueDisjointnessRel_le (K := ℝ) hr_eq.le
  have hn1 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by cast_linarith
  have hpow7 : (n + 1 : ℝ) ^ 7 ≤ 128 * (n : ℝ) ^ 7 := by
    calc (n + 1 : ℝ) ^ 7 ≤ (2 * (n : ℝ)) ^ 7 := pow_le_pow_left₀ (by positivity) hn1 7
      _ = 128 * (n : ℝ) ^ 7 := by ring
  refine ⟨r, hr_eq, hlow, hr_le.trans ?_⟩
  push_cast
  calc 8 * (n + 1 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n
      ≤ 8 * (128 * (n : ℝ) ^ 7) * (3 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow7 (by norm_num)) (by positivity)
    _ = 1024 * (n : ℝ) ^ 7 * (3 / 2 : ℝ) ^ n := by ring

end Theorem2

end Nondeterministic

end Cslib.Communication
