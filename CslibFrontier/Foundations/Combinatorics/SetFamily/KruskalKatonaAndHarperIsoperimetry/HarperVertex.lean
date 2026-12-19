/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.KruskalKatona
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Colex
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.CubeEdge
import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry.Internal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum

/-!
# Harper's Discrete Hypercube Vertex Isoperimetry

Strictly zero-`Real`, zero-`Complex`, zero-`ℚ`, and completely computable development of
Harper's (1966) discrete hypercube vertex-isoperimetric theorem:

* `HarperLT`, `harperVertexSeg`: Harper's simplicial strict total order on `Fin n → Bool`
  (ordered by Hamming weight, then colexicographic order on `false`-support) and its initial
  segments.
* `harperVertexSeg_card_and_ball1_formula`: exact cardinality, initial-segment preservation under
  `cubeClosedBall 1`, and Kruskal–Katona cascade formula for
  `cubeClosedBall 1 (harperVertexSeg n m)`.
* `harper_cube_vertex_isoperimetry`: radius-`1` vertex isoperimetry via `(U, V)`-compression.
* `harper_cubeClosedBall_and_hammingBall`: radius-`d` vertex isoperimetry and exact Hamming-ball
  attainment.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.KruskalKatonaAndHarper

open scoped BigOperators FinsetFamily symmDiff

/-- Hamming weight `#{i | x i = true}` of a cube vertex `x : Fin n → Bool`. -/
@[expose] def cubeWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming distance `#{i | x i ≠ y i}` between two cube vertices `x y : Fin n → Bool`. -/
@[expose] def cubeHammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Closed Hamming-`d` neighborhood `B_d(S) = {y | ∃ x ∈ S, cubeHammingDist x y ≤ d}`. -/
@[expose] def cubeClosedBall {n : ℕ} (d : ℕ) (S : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun y => ∃ x ∈ S, cubeHammingDist x y ≤ d

/-- Hamming ball `{x : Fin n → Bool | cubeWeight x ≤ r}` centered at `false`. -/
@[expose] def hammingBall (n r : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => cubeWeight x ≤ r

/-- Harper's simplicial strict total order on `Fin n → Bool`: ordered first by Hamming weight,
and within each weight layer by Mathlib's colexicographic order on the `false`-support. -/
@[expose] def HarperLT {n : ℕ} (x y : Fin n → Bool) : Prop :=
  cubeWeight x < cubeWeight y ∨
    (cubeWeight x = cubeWeight y ∧
      toColex (Finset.univ.filter fun i => x i = false) <
        toColex (Finset.univ.filter fun i => y i = false))

/-- Computable decidability of `HarperLT`. -/
instance instDecidableRelHarperLT (n : ℕ) : DecidableRel (@HarperLT n) :=
  fun _ _ => by unfold HarperLT; infer_instance

/-- Initial segment of the first `m` vertices of `Fin n → Bool` under `HarperLT`. -/
@[expose] def harperVertexSeg (n m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => (Finset.univ.filter fun y => HarperLT y x).card < m

private def cubeSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => x i = true

private def cubeZeroSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => x i = false

private def cubeEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := cubeSupp
  invFun A i := decide (i ∈ A)
  left_inv x := funext fun i => by
    simp only [cubeSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> rfl
  right_inv A := by
    ext i
    simp [cubeSupp]

private def cubeZeroEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := cubeZeroSupp
  invFun Z i := decide (i ∉ Z)
  left_inv x := funext fun i => by
    simp only [cubeZeroSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> rfl
  right_inv Z := by
    ext i
    simp [cubeZeroSupp]

@[local simp]
private theorem cubeSupp_equiv_symm (n : ℕ) (A : Finset (Fin n)) :
    cubeSupp ((cubeEquivFinset n).symm A) = A :=
  (cubeEquivFinset n).apply_symm_apply A

private theorem cubeZeroSupp_zeroEquiv_symm (n : ℕ) (Z : Finset (Fin n)) :
    cubeZeroSupp ((cubeZeroEquiv n).symm Z) = Z :=
  (cubeZeroEquiv n).apply_symm_apply Z

private theorem card_univ_cube (n : ℕ) : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem cubeWeight_le {n : ℕ} (x : Fin n → Bool) : cubeWeight x ≤ n := by
  unfold cubeWeight
  finset_card

private theorem cubeZeroSupp_eq_compl {n : ℕ} (x : Fin n → Bool) :
    cubeZeroSupp x = (cubeSupp x)ᶜ := by
  ext i
  simp only [cubeZeroSupp, cubeSupp, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and]
  cases x i <;> simp

private theorem card_cubeZeroSupp {n : ℕ} (x : Fin n → Bool) :
    (cubeZeroSupp x).card = n - cubeWeight x := by
  rw [cubeZeroSupp_eq_compl, Finset.card_compl, Fintype.card_fin]
  rfl

private theorem cubeWeight_zeroEquiv_symm {n : ℕ} (Z : Finset (Fin n)) :
    cubeWeight ((cubeZeroEquiv n).symm Z) = n - Z.card := by
  have h1 := card_cubeZeroSupp ((cubeZeroEquiv n).symm Z)
  have h2 := cubeWeight_le ((cubeZeroEquiv n).symm Z)
  rw [cubeZeroSupp_zeroEquiv_symm] at h1
  omega

private theorem toColex_lt_of_symmDiff_eq {n : ℕ} {X Y X' Y' : Finset (Fin n)}
    (hXY : toColex X < toColex Y) (hsd : X' ∆ Y' = X ∆ Y)
    (hmem : ∀ z ∈ X ∆ Y, z ∈ Y → z ∈ Y') : toColex X' < toColex Y' := by
  rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem] at hXY ⊢
  obtain ⟨hne, hmaxY⟩ := hXY
  have hne' : X' ≠ Y' := fun h => hne <|
    Finset.symmDiff_eq_empty.mp (hsd.symm.trans (by rw [h, symmDiff_self, Finset.bot_eq_empty]))
  refine ⟨hne', ?_⟩
  have hmax_eq : (X' ∆ Y').max' (Finset.symmDiff_nonempty.mpr hne') =
      (X ∆ Y).max' (Finset.symmDiff_nonempty.mpr hne) := by congr 1
  rw [hmax_eq]
  exact hmem _ (Finset.max'_mem _ _) hmaxY

private theorem toColex_compl_lt_toColex_compl_iff {n : ℕ} (A B : Finset (Fin n)) :
    toColex Aᶜ < toColex Bᶜ ↔ toColex B < toColex A := by
  have hsd : Aᶜ ∆ Bᶜ = B ∆ A := by
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_compl]
    tauto
  refine ⟨fun h => toColex_lt_of_symmDiff_eq h hsd.symm fun z hz hB => ?_,
    fun h => toColex_lt_of_symmDiff_eq h hsd fun z hz hA => ?_⟩
  · simp only [Finset.mem_symmDiff, Finset.mem_compl] at hz hB
    tauto
  · simp only [Finset.mem_symmDiff, Finset.mem_compl] at hz ⊢
    tauto

private theorem harperLT_irrefl {n : ℕ} (x : Fin n → Bool) : ¬ HarperLT x x := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem harperLT_trans {n : ℕ} (x y z : Fin n → Bool)
    (hxy : HarperLT x y) (hyz : HarperLT y z) : HarperLT x z := by
  rcases hxy with h1 | ⟨he1, hc1⟩ <;> rcases hyz with h2 | ⟨he2, hc2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans hc1 hc2⟩

private theorem harperLT_total {n : ℕ} (x y : Fin n → Bool) (hne : x ≠ y) :
    HarperLT x y ∨ HarperLT y x := by
  rcases lt_trichotomy (cubeWeight x) (cubeWeight y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hz_ne : cubeZeroSupp x ≠ cubeZeroSupp y := fun h => hne ((cubeZeroEquiv n).injective h)
    rcases lt_or_gt_of_ne (fun h => hz_ne (toColex_inj.mp h)) with hc | hc
    · exact Or.inl (Or.inr ⟨heq, hc⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hc⟩)
  · exact Or.inr (Or.inl hgt)

private theorem card_harperVertexSeg (n m : ℕ) :
    (harperVertexSeg n m).card = min m (2 ^ n) := by
  simpa only [harperVertexSeg, card_univ_cube] using
    Internal.card_filter_rank_lt (Finset.univ : Finset (Fin n → Bool)) (@HarperLT n)
      harperLT_irrefl harperLT_trans harperLT_total m

private theorem cubeHammingDist_eq_card_symmDiff {n : ℕ} (x y : Fin n → Bool) :
    cubeHammingDist x y = (cubeSupp x ∆ cubeSupp y).card := by
  unfold cubeHammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, cubeSupp]
  cases x i <;> cases y i <;> simp

private theorem symmDiff_card_le_one_iff {n : ℕ} (A B : Finset (Fin n)) :
    (A ∆ B).card ≤ 1 ↔ B = A ∨ (∃ i ∉ A, B = insert i A) ∨ (∃ i ∈ A, B = A.erase i) := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos (A ∆ B).card with h0 | hpos
    · exact Or.inl (Finset.symmDiff_eq_empty.mp (Finset.card_eq_zero.mp h0)).symm
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : (A ∆ B).card = 1)
      have hmem : ∀ j, j ∈ A ∆ B ↔ j = i := fun j => by rw [hi, Finset.mem_singleton]
      rcases Finset.mem_symmDiff.mp ((hmem i).mpr rfl) with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩
      · refine Or.inr (Or.inr ⟨i, hiA, ?_⟩)
        ext j
        have hj := hmem j
        simp only [Finset.mem_symmDiff, Finset.mem_erase] at hj ⊢
        grind
      · refine Or.inr (Or.inl ⟨i, hiA, ?_⟩)
        ext j
        have hj := hmem j
        simp only [Finset.mem_symmDiff, Finset.mem_insert] at hj ⊢
        grind
  · rintro (rfl | ⟨i, hiA, rfl⟩ | ⟨i, hiA, rfl⟩)
    · simp
    · rw [Finset.symmDiff_def]
      finset_card
    · rw [Finset.symmDiff_def]
      finset_card

private theorem cubeHammingDist_le_one_iff {n : ℕ} (x y : Fin n → Bool) :
    cubeHammingDist x y ≤ 1 ↔
      cubeZeroSupp y = cubeZeroSupp x ∨
      (∃ i ∈ cubeZeroSupp x, cubeZeroSupp y = (cubeZeroSupp x).erase i) ∨
      (∃ i ∉ cubeZeroSupp x, cubeZeroSupp y = insert i (cubeZeroSupp x)) := by
  rw [cubeHammingDist_eq_card_symmDiff]
  have hsd : cubeSupp x ∆ cubeSupp y = cubeZeroSupp x ∆ cubeZeroSupp y := by
    rw [cubeZeroSupp_eq_compl, cubeZeroSupp_eq_compl]
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_compl]
    tauto
  rw [hsd, symmDiff_card_le_one_iff, eq_comm]
  exact or_congr_right or_comm

private theorem cubeHammingDist_flipCubeBit {n : ℕ} (y : Fin n → Bool) (i : Fin n) :
    cubeHammingDist (flipCubeBit y i) y = 1 := by
  have hsub : (Finset.univ.filter fun j : Fin n => flipCubeBit y i j ≠ y j) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    by_cases hji : j = i
    · simp [hji, flipCubeBit]
    · simp [flipCubeBit, hji]
  rw [cubeHammingDist, hsub, Finset.card_singleton]

private theorem cubeWeight_le_add_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    cubeWeight y ≤ cubeWeight x + cubeHammingDist x y :=
  (Finset.card_le_card fun i hi => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    cases x i <;> simp [hi]).trans (Finset.card_union_le _ _)

private theorem card_filter_cubeWeight_lt (n r : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => cubeWeight x < r).card =
      ∑ j ∈ Finset.range r, n.choose j := by
  have hlayer : ∀ j : ℕ,
      (Finset.univ.filter fun x : Fin n → Bool => cubeWeight x = j).card = n.choose j := fun j => by
    have hbij : (Finset.univ.filter fun x : Fin n → Bool => cubeWeight x = j).card =
        ((Finset.univ : Finset (Fin n)).powersetCard j).card :=
      Finset.card_bij (fun x _ => cubeSupp x)
        (fun _ hx => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).right⟩)
        (fun _ _ _ _ h => (cubeEquivFinset n).injective h)
        (fun A hA => ⟨(cubeEquivFinset n).symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change ((cubeEquivFinset n) ((cubeEquivFinset n).symm A)).card = j
          rw [(cubeEquivFinset n).apply_symm_apply]
          exact (Finset.mem_powersetCard.mp hA).right⟩, (cubeEquivFinset n).apply_symm_apply A⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, ← hlayer r, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      have := (Finset.mem_filter.mp h1).right
      have := (Finset.mem_filter.mp h2).right
      omega

private theorem harperRank_eq (n : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter fun y : Fin n → Bool => HarperLT y x).card =
      (∑ j ∈ Finset.range (cubeWeight x), n.choose j) +
      (((Finset.univ : Finset (Fin n)).powersetCard (n - cubeWeight x)).filter
        fun B => toColex B < toColex (cubeZeroSupp x)).card := by
  have hsplit : (Finset.univ.filter fun y : Fin n → Bool => HarperLT y x) =
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y < cubeWeight x) ∪
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y = cubeWeight x ∧
        toColex (cubeZeroSupp y) < toColex (cubeZeroSupp x)) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hdisj : Disjoint
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y < cubeWeight x)
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y = cubeWeight x ∧
        toColex (cubeZeroSupp y) < toColex (cubeZeroSupp x)) :=
    Finset.disjoint_left.mpr fun y h1 h2 => by
      have := (Finset.mem_filter.mp h1).right
      have := (Finset.mem_filter.mp h2).right.left
      omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_cubeWeight_lt]
  congr 1
  refine Finset.card_bij (fun y _ => cubeZeroSupp y)
    (fun y hy => by
      obtain ⟨hwy, hc⟩ := (Finset.mem_filter.mp hy).right
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [card_cubeZeroSupp, hwy]⟩, hc⟩)
    (fun _ _ _ _ h => (cubeZeroEquiv n).injective h)
    (fun B hB => by
      obtain ⟨hBp, hBc⟩ := Finset.mem_filter.mp hB
      have hBcard := (Finset.mem_powersetCard.mp hBp).right
      have hwx_le := cubeWeight_le x
      let y := (cubeZeroEquiv n).symm B
      have hyz : cubeZeroSupp y = B := (cubeZeroEquiv n).apply_symm_apply B
      have hyw : cubeWeight y = cubeWeight x := by
        rw [cubeWeight_zeroEquiv_symm, hBcard]
        omega
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw, hyz.symm ▸ hBc⟩, hyz⟩)

private theorem mem_harperVertexSeg_layer_iff {n r t : ℕ} (ht : t ≤ n.choose r)
    (x : Fin n → Bool) :
    x ∈ harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t) ↔
      cubeWeight x < r ∨
        (cubeWeight x = r ∧ cubeZeroSupp x ∈ colexInitSeg n (n - r) t) := by
  simp only [harperVertexSeg, Finset.mem_filter, Finset.mem_univ, true_and, harperRank_eq]
  constructor
  · intro hlt
    rcases lt_trichotomy (cubeWeight x) r with h1 | h2 | h3
    · exact Or.inl h1
    · refine Or.inr ⟨h2, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [card_cubeZeroSupp, h2]⟩, ?_⟩⟩
      rw [h2] at hlt
      omega
    · have hge : (∑ j ∈ Finset.range r, n.choose j) + n.choose r ≤
          ∑ j ∈ Finset.range (cubeWeight x), n.choose j := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h3)
          fun _ _ _ => Nat.zero_le _
      omega
  · rintro (h1 | ⟨h2, h3⟩)
    · have hle_sum : (∑ j ∈ Finset.range (cubeWeight x), n.choose j) +
          n.choose (cubeWeight x) ≤ ∑ j ∈ Finset.range r, n.choose j := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h1)
          fun _ _ _ => Nat.zero_le _
      have hrank_lt : (((Finset.univ : Finset (Fin n)).powersetCard (n - cubeWeight x)).filter
          fun B => toColex B < toColex (cubeZeroSupp x)).card < n.choose (cubeWeight x) := by
        have hlt1 := Internal.rank_lt_card
          ((Finset.univ : Finset (Fin n)).powersetCard (n - cubeWeight x))
          (fun A B => toColex A < toColex B) (fun _ => lt_irrefl _)
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_cubeZeroSupp x⟩)
        rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          Nat.choose_symm (cubeWeight_le x)] at hlt1
      omega
    · rw [h2]
      have hlt_t := (Finset.mem_filter.mp h3).right
      omega

private theorem cascadeShadow_sub_le_choose_succ {n r t : ℕ} (hr : r < n) (ht2 : t ≤ n.choose r) :
    cascadeShadow (n - r) t ≤ n.choose (r + 1) := by
  have ht2' : t ≤ n.choose (n - r) := by rwa [Nat.choose_symm hr.le]
  rw [← (shadow_colexInitSeg_eq (n := n) (k := n - r) (m := t) (by omega) ht2').right.left]
  calc (∂ (colexInitSeg n (n - r) t)).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard (n - r - 1)).card := by
        refine Finset.card_le_card fun B hB => ?_
        obtain ⟨A, hA, i, hi, rfl⟩ := Finset.mem_shadow_iff.mp hB
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem hi,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).left).right]
    _ = n.choose (n - r - 1) := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = n.choose (r + 1) := by
        rw [← show n - (r + 1) = n - r - 1 by omega, Nat.choose_symm (by omega : r + 1 ≤ n)]

private theorem cubeClosedBall1_harperVertexSeg_layer {n r t : ℕ} (hr : r < n)
    (ht1 : 1 ≤ t) (ht2 : t ≤ n.choose r) :
    cubeClosedBall 1 (harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t)) =
      harperVertexSeg n ((∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t) := by
  have hsh := (shadow_colexInitSeg_eq (n := n) (k := n - r) (m := t) (by omega)
    (by rwa [Nat.choose_symm hr.le])).left
  ext y
  rw [mem_harperVertexSeg_layer_iff (cascadeShadow_sub_le_choose_succ hr ht2)]
  simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hdist⟩
    have hx_layer := (mem_harperVertexSeg_layer_iff ht2 x).mp hx
    have hwx_le : cubeWeight x ≤ r := by rcases hx_layer with h | ⟨h, _⟩ <;> omega
    have hwy_le : cubeWeight y ≤ cubeWeight x + 1 :=
      (cubeWeight_le_add_hammingDist x y).trans (Nat.add_le_add_left hdist _)
    rcases (by omega : cubeWeight y ≤ r + 1).eq_or_lt with hwy_eq | hwy_lt
    · refine Or.inr ⟨hwy_eq, ?_⟩
      have hwx_eq : cubeWeight x = r := by omega
      have hzy_card : (cubeZeroSupp y).card = n - r - 1 := by
        rw [card_cubeZeroSupp, hwy_eq]
        omega
      have hzx_card : (cubeZeroSupp x).card = n - r := by rw [card_cubeZeroSupp, hwx_eq]
      have hmem_sh : cubeZeroSupp y ∈ ∂ (colexInitSeg n (n - r) t) := by
        rcases (cubeHammingDist_le_one_iff x y).mp hdist with h | ⟨i, hix, h⟩ | ⟨i, hix, h⟩
        · rw [h] at hzy_card
          omega
        · exact Finset.mem_shadow_iff.mpr
            ⟨cubeZeroSupp x, (hx_layer.resolve_left (by omega)).right, i, hix, h.symm⟩
        · rw [h, Finset.card_insert_of_notMem hix] at hzy_card
          omega
      rw [hsh] at hmem_sh
      rwa [show n - (r + 1) = n - r - 1 by omega]
    · exact Or.inl hwy_lt
  · rintro (hwy_lt | ⟨hwy_eq, hyz⟩)
    · rcases (by omega : cubeWeight y ≤ r).eq_or_lt with hwy_eq | hwy_lt'
      · cases r with
        | zero =>
          have ht_eq : t = 1 := by
            simp at ht2
            omega
          subst ht_eq
          refine ⟨y, (mem_harperVertexSeg_layer_iff ht2 y).mpr (Or.inr ⟨hwy_eq, ?_⟩),
            by simp [cubeHammingDist]⟩
          rw [Nat.sub_zero, colexInitSeg, Internal.filter_rank_lt_eq_self
            ((Finset.univ : Finset (Fin n)).powersetCard n)
            (fun A B => toColex A < toColex B) (fun _ => lt_irrefl _) (by simp)]
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [card_cubeZeroSupp, hwy_eq, Nat.sub_zero]⟩
        | succ r' =>
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by change 0 < cubeWeight y; omega)
          have hsup : cubeSupp (flipCubeBit y i) = (cubeSupp y).erase i := by
            ext j
            simp only [cubeSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hji : j = i
            · simp [hji, flipCubeBit, (Finset.mem_filter.mp hi).right]
            · simp [flipCubeBit, hji]
          have hwx : cubeWeight (flipCubeBit y i) < r' + 1 := by
            change (cubeSupp (flipCubeBit y i)).card < r' + 1
            rw [hsup, Finset.card_erase_of_mem (show i ∈ cubeSupp y from hi)]
            change cubeWeight y - 1 < r' + 1
            omega
          exact ⟨flipCubeBit y i, (mem_harperVertexSeg_layer_iff ht2 _).mpr (Or.inl hwx),
            (cubeHammingDist_flipCubeBit y i).le⟩
      · exact ⟨y, (mem_harperVertexSeg_layer_iff ht2 y).mpr (Or.inl hwy_lt'),
          by simp [cubeHammingDist]⟩
    · rw [show n - (r + 1) = n - r - 1 by omega, ← hsh, Finset.mem_shadow_iff] at hyz
      obtain ⟨Z, hZ, i, hiZ, hZy⟩ := hyz
      let x := (cubeZeroEquiv n).symm Z
      have hxz : cubeZeroSupp x = Z := (cubeZeroEquiv n).apply_symm_apply Z
      have hwx : cubeWeight x = r := by
        have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).left).right
        rw [cubeWeight_zeroEquiv_symm]
        omega
      refine ⟨x, (mem_harperVertexSeg_layer_iff ht2 x).mpr (Or.inr ⟨hwx, hxz.symm ▸ hZ⟩), ?_⟩
      exact (cubeHammingDist_le_one_iff x y).mpr
        (Or.inr (Or.inl ⟨i, hxz.symm ▸ hiZ, by rw [hxz, hZy]⟩))

/-- Cardinality of `harperVertexSeg n m`, preservation of initial segments under `cubeClosedBall 1`,
and exact cascade formula for `cubeClosedBall 1 (harperVertexSeg n m)`. -/
theorem harperVertexSeg_card_and_ball1_formula (n : ℕ) :
    (∀ m : ℕ, (harperVertexSeg n m).card = min m (2 ^ n)) ∧
      (∀ m : ℕ,
        cubeClosedBall 1 (harperVertexSeg n m) =
          harperVertexSeg n (cubeClosedBall 1 (harperVertexSeg n m)).card) ∧
      ∀ r t : ℕ, r < n → 1 ≤ t → t ≤ n.choose r →
        (cubeClosedBall 1 (harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t))).card =
          (∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t := by
  have hformula : ∀ r t : ℕ, r < n → 1 ≤ t → t ≤ n.choose r →
      (cubeClosedBall 1 (harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t))).card =
        (∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t :=
    fun r t hr ht1 ht2 => by
    rw [cubeClosedBall1_harperVertexSeg_layer hr ht1 ht2, card_harperVertexSeg, min_eq_left]
    calc (∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t
        ≤ ∑ j ∈ Finset.range (r + 2), n.choose j := by
          rw [Finset.sum_range_succ (n := r + 1)]
          exact Nat.add_le_add_left (cascadeShadow_sub_le_choose_succ hr ht2) _
      _ ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ =>
            Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  refine ⟨card_harperVertexSeg n, fun m => ?_, hformula⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have he : harperVertexSeg n 0 = ∅ := by simp [harperVertexSeg]
    rw [he, show cubeClosedBall 1 (∅ : Finset (Fin n → Bool)) = ∅ by simp [cubeClosedBall],
      Finset.card_empty, he]
  · rcases le_or_gt (2 ^ n) m with hbig | hlt
    · have hu : ∀ k : ℕ, 2 ^ n ≤ k → harperVertexSeg n k = Finset.univ := fun k hk =>
        Internal.filter_rank_lt_eq_self (Finset.univ : Finset (Fin n → Bool)) (@HarperLT n)
          harperLT_irrefl (by simpa using hk)
      have hbu : cubeClosedBall 1 (Finset.univ : Finset (Fin n → Bool)) = Finset.univ := by
        ext y
        simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨y, by simp [cubeHammingDist]⟩
      rw [hu m hbig, hbu, card_univ_cube, hu (2 ^ n) le_rfl]
    · have hfind : ∀ k ≤ n, m ≤ ∑ j ∈ Finset.range k, n.choose j →
          ∃ r < k, (∑ j ∈ Finset.range r, n.choose j) < m ∧
            m ≤ ∑ j ∈ Finset.range (r + 1), n.choose j := fun k => by
        induction k with
        | zero =>
          intro _ h0
          simp at h0
          omega
        | succ k ih =>
          intro hkn hmk
          rcases le_or_gt m (∑ j ∈ Finset.range k, n.choose j) with hle | hgt
          · obtain ⟨r, hrk, h1, h2⟩ := ih (by omega) hle
            exact ⟨r, by omega, h1, h2⟩
          · exact ⟨k, Nat.lt_succ_self k, hgt, hmk⟩
      have hsum_n : m ≤ ∑ j ∈ Finset.range n, n.choose j := by
        have h1 := Nat.sum_range_choose n
        rw [Finset.sum_range_succ, Nat.choose_self] at h1
        omega
      obtain ⟨r, hr, hlo, hhi⟩ := hfind n le_rfl hsum_n
      let t := m - ∑ j ∈ Finset.range r, n.choose j
      have ht2 : t ≤ n.choose r := by
        rw [Finset.sum_range_succ] at hhi
        omega
      rw [show m = (∑ j ∈ Finset.range r, n.choose j) + t by omega,
        hformula r t hr (by omega) ht2]
      exact cubeClosedBall1_harperVertexSeg_layer hr (by omega) ht2

/-! #### Zero-Exception `(U, V)`-Compression Proof of Harper Vertex Isoperimetry -/

private def HSetLT {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  A.card < B.card ∨ (A.card = B.card ∧ toColex B < toColex A)

private instance instDecidableRelHSetLT (n : ℕ) : DecidableRel (@HSetLT n) :=
  fun _ _ => by unfold HSetLT; infer_instance

private theorem harperLT_iff_hSetLT {n : ℕ} (x y : Fin n → Bool) :
    HarperLT x y ↔ HSetLT (cubeSupp x) (cubeSupp y) := by
  have h1 : (Finset.univ.filter fun i : Fin n => x i = false) = (cubeSupp x)ᶜ :=
    cubeZeroSupp_eq_compl x
  have h2 : (Finset.univ.filter fun i : Fin n => y i = false) = (cubeSupp y)ᶜ :=
    cubeZeroSupp_eq_compl y
  unfold HarperLT HSetLT
  rw [h1, h2, toColex_compl_lt_toColex_compl_iff]
  rfl

private theorem hSetLT_irrefl {n : ℕ} (A : Finset (Fin n)) : ¬ HSetLT A A := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem hSetLT_trans {n : ℕ} (A B C : Finset (Fin n))
    (hAB : HSetLT A B) (hBC : HSetLT B C) : HSetLT A C := by
  rcases hAB with h1 | ⟨he1, hc1⟩ <;> rcases hBC with h2 | ⟨he2, hc2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans hc2 hc1⟩

private def hSetRank {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun B : Finset (Fin n) => HSetLT B A).card

private theorem hSetRank_lt_of_hSetLT {n : ℕ} {A B : Finset (Fin n)} (h : HSetLT A B) :
    hSetRank A < hSetRank B :=
  Internal.rank_lt_rank (Finset.univ : Finset (Finset (Fin n))) (@HSetLT n)
    hSetLT_irrefl hSetLT_trans (Finset.mem_univ A) h

private def setBall1 {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun B => ∃ A ∈ ℱ, (A ∆ B).card ≤ 1

private theorem mem_setBall1_of_dist {n : ℕ} {ℱ : Finset (Finset (Fin n))} {A B : Finset (Fin n)}
    (hA : A ∈ ℱ) (h : (A ∆ B).card ≤ 1) : B ∈ setBall1 ℱ :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, h⟩

private theorem mem_setBall1_self {n : ℕ} {ℱ : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hA : A ∈ ℱ) : A ∈ setBall1 ℱ :=
  mem_setBall1_of_dist hA (by simp)

private theorem mem_setBall1_insert {n : ℕ} {ℱ : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hA : A ∈ ℱ) (i : Fin n) : insert i A ∈ setBall1 ℱ :=
  if hi : i ∈ A then (Finset.insert_eq_of_mem hi).symm ▸ mem_setBall1_self hA
  else mem_setBall1_of_dist hA
    ((symmDiff_card_le_one_iff A (insert i A)).mpr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))

private theorem mem_setBall1_erase {n : ℕ} {ℱ : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hA : A ∈ ℱ) (i : Fin n) : A.erase i ∈ setBall1 ℱ :=
  if hi : i ∈ A then mem_setBall1_of_dist hA
    ((symmDiff_card_le_one_iff A (A.erase i)).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  else (Finset.erase_eq_of_notMem hi).symm ▸ mem_setBall1_self hA

private theorem card_setBall1_image {n : ℕ} (S : Finset (Fin n → Bool)) :
    (setBall1 (S.image cubeSupp)).card = (cubeClosedBall 1 S).card := by
  refine Finset.card_bij (fun B _ => (cubeEquivFinset n).symm B)
    (fun B hB => by
      obtain ⟨A, hA, hdist⟩ := (Finset.mem_filter.mp hB).right
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxS, ?_⟩
      rw [cubeHammingDist_eq_card_symmDiff]
      change (cubeSupp x ∆ (cubeEquivFinset n) ((cubeEquivFinset n).symm B)).card ≤ 1
      rwa [(cubeEquivFinset n).apply_symm_apply])
    (fun _ _ _ _ h => (cubeEquivFinset n).symm.injective h)
    (fun y hy => by
      obtain ⟨x, hxS, hdist⟩ := (Finset.mem_filter.mp hy).right
      exact ⟨cubeSupp y, mem_setBall1_of_dist (Finset.mem_image_of_mem _ hxS)
        (by rwa [← cubeHammingDist_eq_card_symmDiff]), (cubeEquivFinset n).symm_apply_apply y⟩)

private def cUVStep {n : ℕ} (U V : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) : Finset (Fin n) :=
  if V ⊆ A ∧ Disjoint U A ∧ (A \ V) ∪ U ∉ ℱ then (A \ V) ∪ U else A

private def cUV {n : ℕ} (U V : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  ℱ.image (cUVStep U V ℱ)

private theorem cUV_swap_inv {n : ℕ} {U V A : Finset (Fin n)}
    (hdisj : Disjoint U V) (hVA : V ⊆ A) (hUA : Disjoint U A) :
    (((A \ V) ∪ U) \ U) ∪ V = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  have h1 : x ∈ U → x ∉ A := fun hx => Finset.disjoint_left.mp hUA hx
  have h2 : x ∈ V → x ∈ A := fun hx => hVA hx
  have h3 : x ∈ U → x ∉ V := fun hx => Finset.disjoint_left.mp hdisj hx
  tauto

private theorem hSetLT_of_swap {n : ℕ} {U V A : Finset (Fin n)}
    (hdisj : Disjoint U V) (hUV : HSetLT U V) (hVA : V ⊆ A) (hUA : Disjoint U A) :
    HSetLT ((A \ V) ∪ U) A := by
  have hcard : ((A \ V) ∪ U).card = A.card - V.card + U.card := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left Finset.sdiff_subset hUA.symm),
      Finset.card_sdiff_of_subset hVA]
  have hVle := Finset.card_le_card hVA
  rcases hUV with hlt | ⟨heq, hcol⟩
  · exact Or.inl (by omega)
  · refine Or.inr ⟨by omega, toColex_lt_of_symmDiff_eq hcol ?_ fun _ _ hz =>
      Finset.mem_union_right _ hz⟩
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    have h1 : x ∈ U → x ∉ A := fun hx => Finset.disjoint_left.mp hUA hx
    have h2 : x ∈ V → x ∈ A := fun hx => hVA hx
    have h3 : x ∈ U → x ∉ V := fun hx => Finset.disjoint_left.mp hdisj hx
    tauto

private theorem cUVStep_injOn {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (ℱ : Finset (Finset (Fin n))) : Set.InjOn (cUVStep U V ℱ) ℱ := by
  intro A₁ hA₁ A₂ hA₂ hEq
  unfold cUVStep at hEq
  split_ifs at hEq with h1 h2 h2
  · have h := congrArg (fun S => (S \ U) ∪ V) hEq
    rwa [cUV_swap_inv hdisj h1.left h1.right.left,
      cUV_swap_inv hdisj h2.left h2.right.left] at h
  · exact absurd (hEq ▸ hA₂) h1.right.right
  · exact absurd (hEq.symm ▸ hA₁) h2.right.right
  · exact hEq

private theorem card_cUV {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (ℱ : Finset (Finset (Fin n))) : (cUV U V ℱ).card = ℱ.card :=
  Finset.card_image_of_injOn (cUVStep_injOn hdisj ℱ)

private theorem mem_cUV_iff {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (𝒢 : Finset (Finset (Fin n))) (B : Finset (Fin n)) :
    B ∈ cUV U V 𝒢 ↔
      (B ∈ 𝒢 ∧ ¬ (V ⊆ B ∧ Disjoint U B ∧ (B \ V) ∪ U ∉ 𝒢)) ∨
      (U ⊆ B ∧ Disjoint V B ∧ (B \ U) ∪ V ∈ 𝒢 ∧ B ∉ 𝒢) := by
  simp only [cUV, Finset.mem_image, cUVStep]
  constructor
  · rintro ⟨A, hA, hEq⟩
    split_ifs at hEq with h
    · subst hEq
      exact Or.inr ⟨Finset.subset_union_right,
        Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdisj.symm⟩,
        (cUV_swap_inv hdisj h.left h.right.left).symm ▸ hA, h.right.right⟩
    · exact Or.inl ⟨hEq ▸ hA, hEq ▸ h⟩
  · rintro (⟨hB, hnot⟩ | ⟨hUB, hVB, hmem, hBnot⟩)
    · exact ⟨B, hB, ite_eq_right hnot⟩
    · have h3 := cUV_swap_inv hdisj.symm hUB hVB
      exact ⟨(B \ U) ∪ V, hmem, by
        rw [ite_eq_left ⟨Finset.subset_union_right,
          Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdisj⟩, h3.symm ▸ hBnot⟩, h3]⟩

private theorem cUV_rank_sum_lt {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (hUV : HSetLT U V) (ℱ : Finset (Finset (Fin n))) (hne : cUV U V ℱ ≠ ℱ) :
    ∑ A ∈ cUV U V ℱ, hSetRank A < ∑ A ∈ ℱ, hSetRank A := by
  rw [cUV, Finset.sum_image (cUVStep_injOn hdisj ℱ)]
  refine Finset.sum_lt_sum (fun A _ => ?_) ?_
  · unfold cUVStep
    split_ifs with h
    · exact (hSetRank_lt_of_hSetLT (hSetLT_of_swap hdisj hUV h.left h.right.left)).le
    · exact le_rfl
  · have hex : ∃ A ∈ ℱ, cUVStep U V ℱ A ≠ A := by
      by_contra hall
      push Not at hall
      exact hne (by rw [cUV, Finset.image_congr hall, Finset.image_id'])
    obtain ⟨A, hA, hAne⟩ := hex
    refine ⟨A, hA, ?_⟩
    unfold cUVStep at hAne ⊢
    by_cases h : V ⊆ A ∧ Disjoint U A ∧ (A \ V) ∪ U ∉ ℱ
    · rw [ite_eq_left h]
      exact hSetRank_lt_of_hSetLT (hSetLT_of_swap hdisj hUV h.left h.right.left)
    · rw [ite_eq_right h] at hAne
      exact absurd rfl hAne

private theorem hSetLT_subpair_selector {n : ℕ} {U V : Finset (Fin n)}
    (hdisj : Disjoint U V) (hUV : HSetLT U V) {i : Fin n} (hi : i ∈ V) :
    (U = ∅ ∧ V = {i}) ∨
    (U = ∅ ∧ HSetLT ∅ (V.erase i)) ∨
    (∃ u ∈ U, (U = {u} ∧ V = {i}) ∨ HSetLT (U.erase u) (V.erase i)) := by
  by_cases hU0 : U = ∅
  · subst hU0
    by_cases hV1 : V = {i}
    · exact Or.inl ⟨rfl, hV1⟩
    · refine Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)
      have : V.card ≠ 1 := fun h1 => by
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        exact hV1 (congrArg _ (Finset.mem_singleton.mp hi).symm)
      finset_card
  · refine Or.inr (Or.inr ?_)
    rcases hUV with hlt | ⟨heq, hcol⟩
    · obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hU0
      exact ⟨u, hu, Or.inr (Or.inl (by finset_card))⟩
    · by_cases hU1 : U.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hU1
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : V.card = 1)
        exact ⟨u, hu ▸ Finset.mem_singleton_self u,
          Or.inl ⟨hu, (Finset.mem_singleton.mp (hv ▸ hi)).symm ▸ hv⟩⟩
      · obtain ⟨hneVU, hmU⟩ := Finset.Colex.toColex_lt_toColex_iff_max'_mem.mp hcol
        let m := (V ∆ U).max' (Finset.symmDiff_nonempty.mpr hneVU)
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by finset_card : 0 < (U.erase m).card)
        obtain ⟨hum, huU⟩ := Finset.mem_erase.mp hu
        refine ⟨u, huU, Or.inr (Or.inr ⟨by finset_card, ?_⟩)⟩
        rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem]
        have hmV : m ∉ V := Finset.disjoint_left.mp hdisj hmU
        have hm_sd : m ∈ V.erase i ∆ U.erase u := Finset.mem_symmDiff.mpr (Or.inr
          ⟨Finset.mem_erase.mpr ⟨hum.symm, hmU⟩, fun h => hmV (Finset.mem_of_mem_erase h)⟩)
        have hne' : V.erase i ≠ U.erase u := fun h =>
          Finset.notMem_empty m (by rwa [h, symmDiff_self, Finset.bot_eq_empty] at hm_sd)
        refine ⟨hne', ?_⟩
        have hsub : V.erase i ∆ U.erase u ⊆ V ∆ U := fun x hx => by
          rcases Finset.mem_symmDiff.mp hx with ⟨hxV, _⟩ | ⟨hxU, _⟩
          · exact Finset.mem_symmDiff.mpr
              (Or.inl ⟨Finset.mem_of_mem_erase hxV,
                Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase hxV)⟩)
          · exact Finset.mem_symmDiff.mpr
              (Or.inr ⟨Finset.mem_of_mem_erase hxU,
                Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hxU)⟩)
        have hmax_eq : (V.erase i ∆ U.erase u).max' (Finset.symmDiff_nonempty.mpr hne') = m :=
          le_antisymm (Finset.le_max' (V ∆ U) _ (hsub (Finset.max'_mem _ _)))
            (Finset.le_max' _ m hm_sd)
        exact hmax_eq.symm ▸ Finset.mem_erase.mpr ⟨hum.symm, hmU⟩

private theorem swap_erase_v_mem_setBall1 {n : ℕ} {U V S : Finset (Fin n)}
    {ℱ : Finset (Finset (Fin n))} (hdisj : Disjoint U V) (hUV : HSetLT U V)
    (hcomp : ∀ U' V' : Finset (Fin n), Disjoint U' V' → HSetLT U' V' →
      U'.card + V'.card < U.card + V.card →
      ∀ A ∈ ℱ, V' ⊆ A → Disjoint U' A → (A \ V') ∪ U' ∈ ℱ)
    {i : Fin n} (hiV : i ∈ V) (hS : S ∈ ℱ) (hVS : V.erase i ⊆ S) (hUS : Disjoint U S) :
    (S \ V.erase i) ∪ U ∈ setBall1 ℱ := by
  rcases hSetLT_subpair_selector hdisj hUV hiV with
    ⟨rfl, rfl⟩ | ⟨rfl, hlt'⟩ | ⟨u, huU, ⟨rfl, rfl⟩ | hlt'⟩
  · simpa using mem_setBall1_self hS
  · exact mem_setBall1_self (hcomp ∅ (V.erase i) (Finset.disjoint_empty_left _) hlt'
      (by finset_card) S hS hVS (Finset.disjoint_empty_left _))
  · convert mem_setBall1_insert hS u using 1
    ext z
    simp [Finset.mem_insert]
  · convert mem_setBall1_insert (hcomp (U.erase u) (V.erase i)
      (Disjoint.mono (Finset.erase_subset u U) (Finset.erase_subset i V) hdisj) hlt'
      (by finset_card) S hS hVS (Disjoint.mono_left (Finset.erase_subset u U) hUS)) u using 1
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    grind

private theorem card_symmDiff_swap_le_one {n : ℕ} {U V A B : Finset (Fin n)}
    (hVA : V ⊆ A) (hUA : Disjoint U A) (hVB : V ⊆ B) (hUB : Disjoint U B)
    (h : (A ∆ B).card ≤ 1) : (((A \ V) ∪ U) ∆ ((B \ V) ∪ U)).card ≤ 1 := by
  have hsd : ((A \ V) ∪ U) ∆ ((B \ V) ∪ U) = A ∆ B := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    have : x ∈ U → x ∉ A := fun hx => Finset.disjoint_left.mp hUA hx
    have : x ∈ U → x ∉ B := fun hx => Finset.disjoint_left.mp hUB hx
    have : x ∈ V → x ∈ A := fun hx => hVA hx
    have : x ∈ V → x ∈ B := fun hx => hVB hx
    tauto
  rwa [hsd]

private theorem setBall1_cUV_subset {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (hUV : HSetLT U V) (ℱ : Finset (Finset (Fin n)))
    (hcomp : ∀ U' V' : Finset (Fin n), Disjoint U' V' → HSetLT U' V' →
      U'.card + V'.card < U.card + V.card →
      ∀ A ∈ ℱ, V' ⊆ A → Disjoint U' A → (A \ V') ∪ U' ∈ ℱ) :
    setBall1 (cUV U V ℱ) ⊆ cUV U V (setBall1 ℱ) := by
  have hcomp_u : ∀ {i} (_ : i ∈ U) {A} (_ : A ∈ ℱ) (_ : V ⊆ A) (_ : Disjoint (U.erase i) A),
      (A \ V) ∪ U.erase i ∈ ℱ := fun {i} hiU {A} hA hVA hUA =>
    hcomp (U.erase i) V (Disjoint.mono_left (Finset.erase_subset i U) hdisj)
      (Or.inl (by rcases hUV with h | ⟨h, _⟩ <;> finset_card)) (by finset_card) A hA hVA hUA
  intro y hy
  obtain ⟨x', hx', hdist⟩ := (Finset.mem_filter.mp hy).right
  rw [mem_cUV_iff hdisj]
  by_cases hyCond : V ⊆ y ∧ Disjoint U y
  · obtain ⟨hVy, hUy⟩ := hyCond
    have hy_both : y ∈ setBall1 ℱ ∧ (y \ V) ∪ U ∈ setBall1 ℱ := by
      rcases (mem_cUV_iff hdisj ℱ x').mp hx' with ⟨hx'ℱ, hx'not⟩ | ⟨hUx', hVx', hxℱ, _⟩
      · refine ⟨mem_setBall1_of_dist hx'ℱ hdist, ?_⟩
        rcases (symmDiff_card_le_one_iff y x').mp (by rwa [symmDiff_comm]) with
          rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
        · exact mem_setBall1_self (by_contra fun hnot => hx'not ⟨hVy, hUy, hnot⟩)
        · have hVi := hVy.trans (Finset.subset_insert i y)
          by_cases hiU : i ∈ U
          · convert mem_setBall1_self (hcomp_u hiU hx'ℱ hVi (Finset.disjoint_insert_right.mpr
              ⟨Finset.notMem_erase i U, Disjoint.mono_left (Finset.erase_subset i U) hUy⟩)) using 1
            ext z
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            have := Finset.disjoint_left.mp hdisj hiU
            grind
          · have hUi := Finset.disjoint_insert_right.mpr ⟨hiU, hUy⟩
            exact mem_setBall1_of_dist (by_contra fun hnot => hx'not ⟨hVi, hUi, hnot⟩)
              (card_symmDiff_swap_le_one hVi hUi hVy hUy hdist)
        · by_cases hiV : i ∈ V
          · convert swap_erase_v_mem_setBall1 hdisj hUV hcomp hiV hx'ℱ
              (Finset.erase_subset_erase i hVy)
              (Disjoint.mono_right (Finset.erase_subset i y) hUy) using 1
            ext z
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
            grind
          · have hVi := Finset.subset_erase.mpr ⟨hVy, hiV⟩
            have hUi := Disjoint.mono_right (Finset.erase_subset i y) hUy
            exact mem_setBall1_of_dist (by_contra fun hnot => hx'not ⟨hVi, hUi, hnot⟩)
              (card_symmDiff_swap_le_one hVi hUi hVy hUy hdist)
      · have hsub_sd : U ∪ V ⊆ x' ∆ y := fun z hz => by
          simp only [Finset.mem_union, Finset.mem_symmDiff] at hz ⊢
          exact hz.elim (fun h => Or.inl ⟨hUx' h, Finset.disjoint_left.mp hUy h⟩)
            (fun h => Or.inr ⟨hVy h, Finset.disjoint_left.mp hVx' h⟩)
        have hcard_UV : U.card + V.card ≤ 1 := by finset_card [hdisj, hsub_sd, hdist]
        have hVpos : 1 ≤ V.card := hUV.elim (fun h => by omega) fun ⟨heq, hcol⟩ =>
          Nat.pos_of_ne_zero fun h0 => lt_irrefl (toColex (∅ : Finset (Fin n)))
            (by rwa [Finset.card_eq_zero.mp (heq.trans h0), Finset.card_eq_zero.mp h0] at hcol)
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : V.card = 1)
        obtain rfl : U = ∅ := Finset.card_eq_zero.mp (by omega)
        have hsd : x' ∆ y = {v} :=
          (Finset.eq_of_subset_of_card_le (by simpa using hsub_sd) (by simpa using hdist)).symm
        have hy_eq : (x' \ ∅) ∪ {v} = y := by
          ext z
          have hmem := Finset.ext_iff.mp hsd z
          have hvy := hVy (Finset.mem_singleton_self v)
          simp only [Finset.mem_symmDiff, Finset.sdiff_empty, Finset.mem_union,
            Finset.mem_singleton] at hmem ⊢
          grind
        rw [hy_eq] at hxℱ
        exact ⟨mem_setBall1_self hxℱ,
          (hy_eq ▸ cUV_swap_inv hdisj.symm hUx' hVx').symm ▸
            mem_setBall1_of_dist hxℱ (by rwa [symmDiff_comm])⟩
    exact Or.inl ⟨hy_both.left, fun h => h.right.right hy_both.right⟩
  · by_cases hyB : y ∈ setBall1 ℱ
    · exact Or.inl ⟨hyB, fun h => hyCond ⟨h.left, h.right.left⟩⟩
    · rcases (mem_cUV_iff hdisj ℱ x').mp hx' with ⟨hx'ℱ, _⟩ | ⟨hUx', hVx', hxℱ, _⟩
      · exact absurd (mem_setBall1_of_dist hx'ℱ hdist) hyB
      · have hUx : Disjoint U ((x' \ U) ∪ V) :=
          Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdisj⟩
        have hUx'_m : ∀ z, z ∈ U → z ∈ x' := fun _ h => hUx' h
        have hVx'_m : ∀ z, z ∈ V → z ∉ x' := fun _ h => Finset.disjoint_left.mp hVx' h
        rcases (symmDiff_card_le_one_iff x' y).mp hdist with rfl | ⟨i, hix', rfl⟩ | ⟨i, hix', rfl⟩
        · exact Or.inr ⟨hUx', hVx', mem_setBall1_self hxℱ, hyB⟩
        · by_cases hiV : i ∈ V
          · refine absurd ?_ hyB
            convert swap_erase_v_mem_setBall1 hdisj hUV hcomp hiV hxℱ
              ((Finset.erase_subset i V).trans Finset.subset_union_right) hUx using 1
            ext z
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            grind
          · have hiU : i ∉ U := fun h => hix' (hUx' h)
            refine Or.inr ⟨hUx'.trans (Finset.subset_insert i x'),
              Finset.disjoint_insert_right.mpr ⟨hiV, hVx'⟩, ?_, hyB⟩
            rw [Finset.insert_sdiff_of_notMem _ hiU, Finset.insert_union]
            exact mem_setBall1_insert hxℱ i
        · by_cases hiU : i ∈ U
          · refine absurd ?_ hyB
            convert mem_setBall1_self (hcomp_u hiU hxℱ Finset.subset_union_right
              (Disjoint.mono_left (Finset.erase_subset i U) hUx)) using 1
            ext z
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
            grind
          · refine Or.inr ⟨Finset.subset_erase.mpr ⟨hUx', hiU⟩,
              Disjoint.mono_right (Finset.erase_subset i x') hVx', ?_, hyB⟩
            convert mem_setBall1_erase hxℱ i using 1
            ext z
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
            grind

private theorem eq_harperVertexSeg_of_downward {n : ℕ} {S : Finset (Fin n → Bool)}
    (hdown : ∀ x ∈ S, ∀ y : Fin n → Bool, HarperLT y x → y ∈ S) :
    S = harperVertexSeg n S.card :=
  Internal.eq_filter_rank_lt_of_downward (Finset.univ : Finset (Fin n → Bool)) (@HarperLT n)
    harperLT_irrefl harperLT_trans harperLT_total
    (Finset.subset_univ S) fun x hx y _ hyx => hdown x hx y hyx

private theorem harper_setBall1_le : ∀ w n : ℕ, ∀ ℱ : Finset (Finset (Fin n)),
    (∑ A ∈ ℱ, hSetRank A) = w →
    (setBall1 ((harperVertexSeg n ℱ.card).image cubeSupp)).card ≤ (setBall1 ℱ).card := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro n ℱ hw
    let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun p => Disjoint p.fst p.snd ∧ HSetLT p.fst p.snd ∧ cUV p.fst p.snd ℱ ≠ ℱ
    by_cases hP : P.Nonempty
    · obtain ⟨⟨U, V⟩, hUVP, hUVmin⟩ :=
        Finset.exists_min_image P (fun p => p.fst.card + p.snd.card) hP
      obtain ⟨hdisj, hUV, hne⟩ := (Finset.mem_filter.mp hUVP).right
      have hcomp : ∀ U' V' : Finset (Fin n), Disjoint U' V' → HSetLT U' V' →
          U'.card + V'.card < U.card + V.card →
          ∀ A ∈ ℱ, V' ⊆ A → Disjoint U' A → (A \ V') ∪ U' ∈ ℱ :=
        fun U' V' hdisj' hlt' hsum' A hA hV'A hU'A => by_contra fun hnot => by
          have hne' : cUV U' V' ℱ ≠ ℱ := fun heq => hnot <| heq ▸ Finset.mem_image.mpr
            ⟨A, hA, ite_eq_left ⟨hV'A, hU'A, hnot⟩⟩
          have hle := hUVmin (U', V')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj', hlt', hne'⟩)
          dsimp only at hle
          omega
      have hball_le : (setBall1 (cUV U V ℱ)).card ≤ (setBall1 ℱ).card :=
        (Finset.card_le_card (setBall1_cUV_subset hdisj hUV ℱ hcomp)).trans_eq
          (card_cUV hdisj (setBall1 ℱ))
      have hih := ih _ (hw ▸ cUV_rank_sum_lt hdisj hUV ℱ hne) n (cUV U V ℱ) rfl
      rw [card_cUV hdisj ℱ] at hih
      exact hih.trans hball_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      have hdown : ∀ A ∈ ℱ, ∀ B : Finset (Fin n), HSetLT B A → B ∈ ℱ := fun A hA B hBA =>
        by_contra fun hBnot => by
          let U := B \ A
          let V := A \ B
          have hUV : HSetLT U V := by
            rcases hBA with hlt | ⟨heq, hcol⟩
            · exact Or.inl (show (B \ A).card < (A \ B).card by finset_card)
            · refine Or.inr ⟨show (B \ A).card = (A \ B).card by finset_card,
                toColex_lt_of_symmDiff_eq hcol ?_ fun z hz hB => ?_⟩
              · ext x
                simp only [U, V, Finset.mem_symmDiff, Finset.mem_sdiff]
                tauto
              · simp only [U, Finset.mem_symmDiff, Finset.mem_sdiff] at hz ⊢
                tauto
          have hB_eq : (A \ V) ∪ U = B := by
            ext x
            simp only [U, V, Finset.mem_union, Finset.mem_sdiff]
            tauto
          have hne : cUV U V ℱ ≠ ℱ := fun heq => hBnot <| heq ▸ hB_eq ▸ Finset.mem_image.mpr
            ⟨A, hA, ite_eq_left ⟨Finset.sdiff_subset, Finset.sdiff_disjoint, hB_eq.symm ▸ hBnot⟩⟩
          have hmemP : (U, V) ∈ P :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, disjoint_sdiff_sdiff, hUV, hne⟩
          exact Finset.notMem_empty _ (hP ▸ hmemP)
      let S := ℱ.image (cubeEquivFinset n).symm
      have hS_img : S.image cubeSupp = ℱ := by
        rw [Finset.image_image]
        simp [Function.comp_def]
      have hS_eq : S = harperVertexSeg n S.card :=
        eq_harperVertexSeg_of_downward fun x hx y hyx => by
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
          have hBA : HSetLT (cubeSupp y) A := by
            rwa [harperLT_iff_hSetLT, cubeSupp_equiv_symm] at hyx
          exact Finset.mem_image.mpr
            ⟨cubeSupp y, hdown A hA _ hBA, (cubeEquivFinset n).symm_apply_apply y⟩
      rw [← Finset.card_image_of_injective ℱ (cubeEquivFinset n).symm.injective, ← hS_eq, hS_img]

/-- **Harper's discrete hypercube vertex isoperimetric theorem (radius `1`).** -/
theorem harper_cube_vertex_isoperimetry {n : ℕ} (S : Finset (Fin n → Bool)) :
    (cubeClosedBall 1 (harperVertexSeg n S.card)).card ≤ (cubeClosedBall 1 S).card := by
  have h1 := harper_setBall1_le (∑ A ∈ S.image cubeSupp, hSetRank A) n (S.image cubeSupp) rfl
  have hcard : (S.image cubeSupp).card = S.card :=
    Finset.card_image_of_injective S (cubeEquivFinset n).injective
  rwa [hcard, card_setBall1_image, card_setBall1_image] at h1

private theorem cubeClosedBall_zero {n : ℕ} (S : Finset (Fin n → Bool)) :
    cubeClosedBall 0 S = S := by
  ext y
  simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero]
  refine ⟨fun ⟨x, hxS, h0⟩ => ?_, fun hyS => ⟨y, hyS, by simp [cubeHammingDist]⟩⟩
  have hxy : x = y := funext fun i => by_contra fun hne => by
    have : 0 < cubeHammingDist x y :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    omega
  exact hxy ▸ hxS

private theorem cubeHammingDist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    cubeHammingDist x z ≤ cubeHammingDist x y + cubeHammingDist y z :=
  (Finset.card_le_card fun i hi => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    grind).trans (Finset.card_union_le _ _)

private theorem cubeClosedBall_succ {n : ℕ} (d : ℕ) (S : Finset (Fin n → Bool)) :
    cubeClosedBall (d + 1) S = cubeClosedBall 1 (cubeClosedBall d S) := by
  ext y
  simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hxS, hle⟩ => ?_,
    fun ⟨z, ⟨x, hxS, hxz⟩, hzy⟩ => ⟨x, hxS, (cubeHammingDist_triangle x z y).trans (by omega)⟩⟩
  rcases Nat.eq_zero_or_pos (cubeHammingDist x y) with h0 | hpos
  · exact ⟨y, ⟨x, hxS, by omega⟩, by simp [cubeHammingDist]⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hne : x i ≠ y i := (Finset.mem_filter.mp hi).right
    have hsub : (Finset.univ.filter fun j : Fin n => x j ≠ flipCubeBit y i j) =
        (Finset.univ.filter fun j : Fin n => x j ≠ y j).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji
        cases hx : x j <;> cases hy : y j <;> simp_all [flipCubeBit]
      · simp [flipCubeBit, hji]
    refine ⟨flipCubeBit y i, ⟨x, hxS, ?_⟩, (cubeHammingDist_flipCubeBit y i).le⟩
    unfold cubeHammingDist at hle ⊢
    rw [hsub, Finset.card_erase_of_mem hi]
    omega

private theorem cubeClosedBall_mono {n d : ℕ} {S T : Finset (Fin n → Bool)} (h : S ⊆ T) :
    cubeClosedBall d S ⊆ cubeClosedBall d T := fun _ hy => by
  obtain ⟨x, hxS, hd⟩ := (Finset.mem_filter.mp hy).right
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, h hxS, hd⟩

private theorem harperVertexSeg_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    harperVertexSeg n m₁ ⊆ harperVertexSeg n m₂ :=
  Internal.filter_rank_lt_mono (Finset.univ : Finset (Fin n → Bool)) (@HarperLT n) h

private theorem card_hammingBall (n r : ℕ) :
    (hammingBall n r).card = ∑ j ∈ Finset.range (min n r + 1), n.choose j := by
  have heq : hammingBall n r = Finset.univ.filter fun x : Fin n → Bool =>
      cubeWeight x < min n r + 1 := by
    ext x
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have := cubeWeight_le x
    omega
  rw [heq, card_filter_cubeWeight_lt]

private theorem cubeClosedBall_hammingBall (n d r : ℕ) :
    cubeClosedBall d (hammingBall n r) = hammingBall n (r + d) := by
  ext y
  simp only [cubeClosedBall, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hwx, hdist⟩ => ?_, fun hwy => ?_⟩
  · have := cubeWeight_le_add_hammingDist x y
    omega
  · rcases le_or_gt (cubeWeight y) r with hle | hgt
    · exact ⟨y, hle, by simp [cubeHammingDist]⟩
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (s := cubeSupp y) (n := r)
        (by exact Nat.le_of_lt hgt)
      let x := (cubeEquivFinset n).symm A
      have hxA : cubeSupp x = A := (cubeEquivFinset n).apply_symm_apply A
      refine ⟨x, ?_, ?_⟩
      · change (cubeSupp x).card ≤ r
        rw [hxA, hAcard]
      · rw [cubeHammingDist_eq_card_symmDiff, hxA, Finset.symmDiff_def]
        have : (cubeSupp y).card ≤ r + d := hwy
        finset_card

/-- **Radius-`d` Harper vertex isoperimetry and exact Hamming-ball attainment.** -/
theorem harper_cubeClosedBall_and_hammingBall (n d r : ℕ) :
    (∀ S : Finset (Fin n → Bool),
      (cubeClosedBall d (harperVertexSeg n S.card)).card ≤ (cubeClosedBall d S).card) ∧
      hammingBall n r = harperVertexSeg n (hammingBall n r).card ∧
      (cubeClosedBall 1 (hammingBall n r)).card =
        ∑ j ∈ Finset.range (min n (r + 1) + 1), n.choose j ∧
      (cubeClosedBall d (hammingBall n r)).card =
        ∑ j ∈ Finset.range (min n (r + d) + 1), n.choose j ∧
      ∀ S : Finset (Fin n → Bool),
        (∑ j ∈ Finset.range (min n r + 1), n.choose j) ≤ S.card →
          (∑ j ∈ Finset.range (min n (r + d) + 1), n.choose j) ≤ (cubeClosedBall d S).card := by
  have hrad : ∀ k : ℕ, ∀ S : Finset (Fin n → Bool),
      (cubeClosedBall k (harperVertexSeg n S.card)).card ≤ (cubeClosedBall k S).card ∧
      cubeClosedBall k (harperVertexSeg n S.card) =
        harperVertexSeg n (cubeClosedBall k (harperVertexSeg n S.card)).card := fun k => by
    induction k with
    | zero =>
      intro S
      rw [cubeClosedBall_zero, cubeClosedBall_zero, card_harperVertexSeg,
        min_eq_left (card_univ_cube n ▸ Finset.card_le_univ S)]
      exact ⟨le_rfl, rfl⟩
    | succ k ih =>
      intro S
      obtain ⟨ih_le, ih_seg⟩ := ih S
      rw [cubeClosedBall_succ k (harperVertexSeg n S.card), cubeClosedBall_succ k S]
      have hseg_next := (harperVertexSeg_card_and_ball1_formula n).right.left
        (cubeClosedBall k (harperVertexSeg n S.card)).card
      refine ⟨?_, by conv_lhs => rw [ih_seg]; rw [hseg_next, ← ih_seg]⟩
      calc (cubeClosedBall 1 (cubeClosedBall k (harperVertexSeg n S.card))).card
          = (cubeClosedBall 1 (harperVertexSeg n
              (cubeClosedBall k (harperVertexSeg n S.card)).card)).card := by rw [← ih_seg]
        _ ≤ (cubeClosedBall 1 (harperVertexSeg n (cubeClosedBall k S).card)).card :=
            Finset.card_le_card (cubeClosedBall_mono (harperVertexSeg_mono ih_le))
        _ ≤ (cubeClosedBall 1 (cubeClosedBall k S)).card := harper_cube_vertex_isoperimetry _
  have hham_seg : hammingBall n r = harperVertexSeg n (hammingBall n r).card :=
    eq_harperVertexSeg_of_downward fun x hx y hyx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,
        (by rcases hyx with h | ⟨h, _⟩ <;> omega : cubeWeight y ≤ cubeWeight x).trans
          (Finset.mem_filter.mp hx).right⟩
  refine ⟨fun S => (hrad d S).left, hham_seg, by rw [cubeClosedBall_hammingBall, card_hammingBall],
    by rw [cubeClosedBall_hammingBall, card_hammingBall], fun S hS => ?_⟩
  have hsub : hammingBall n r ⊆ harperVertexSeg n S.card :=
    hham_seg.symm ▸ harperVertexSeg_mono (card_hammingBall n r ▸ hS)
  calc ∑ j ∈ Finset.range (min n (r + d) + 1), n.choose j
      = (cubeClosedBall d (hammingBall n r)).card := by
        rw [cubeClosedBall_hammingBall, card_hammingBall]
    _ ≤ (cubeClosedBall d (harperVertexSeg n S.card)).card :=
        Finset.card_le_card (cubeClosedBall_mono hsub)
    _ ≤ (cubeClosedBall d S).card := (hrad d S).left

end Cslib.Combinatorics.KruskalKatonaAndHarper
