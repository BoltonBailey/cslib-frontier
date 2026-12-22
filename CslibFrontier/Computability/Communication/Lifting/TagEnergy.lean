/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.TagRecords
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Data.Finset.Piecewise
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing blocks of large smoothed influence

Given a partition of a Boolean cube's bits into blocks, weight each Fourier
coefficient's square by a geometric discount in its degree. Fixing the bits of
one block uniformly increases the expected discounted weight by an amount
controlled by the block's influence. A single maximization gives a small set
of blocks that regularizes a finite family simultaneously.

We use this argument at two discounts, `(99/100)^2` for arbitrary blocks and
`3/4` for paired groups of four bits.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

/-- The Fourier mass meeting a given block, discounted geometrically by degree. -/
@[expose] noncomputable def blockInf {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (π : α → ι) (θ : ℝ) (f : (α → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ S : Finset α with i ∈ S.image π, θ ^ S.card * fourierCoeff f S ^ 2

section General

variable {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (π : α → ι) {θ : ℝ}

/-- Subtracting the average over a block keeps precisely the frequencies that meet it.
Their discounted energy is the smoothed influence of this block. -/
theorem blockInf_eq_centered_energy (θ : ℝ) (f : (α → Bool) → ℝ) (i : ι) :
    blockInf π θ f i =
      ∑ S : Finset α, θ ^ S.card *
        fourierCoeff (fun x => f x - 𝔼 z, f (({p | π p ≠ i} : Finset α).piecewise x z)) S ^ 2 := by
  rw [blockInf, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  have hs : S ⊆ ({p | π p ≠ i} : Finset α) ↔ i ∉ S.image π := by
    simp only [Finset.subset_iff, mem_filter, mem_univ, true_and, mem_image,
      not_exists, not_and, ne_eq]
  rw [fourierCoeff_sub, fourierCoeff_expect_piecewise]
  by_cases hi : i ∈ S.image π <;> simp [hs, hi]

/-- The smoothed influence of a block is nonnegative. -/
theorem blockInf_nonneg (hθ : 0 ≤ θ) (f : (α → Bool) → ℝ) (i : ι) :
    0 ≤ blockInf π θ f i :=
  sum_nonneg fun _ _ => by positivity

/-- A function which ignores a block has zero smoothed influence on it. -/
theorem blockInf_of_indep (f : (α → Bool) → ℝ) (i : ι)
    (h : ∀ x y, (∀ p : α, π p ≠ i → x p = y p) → f x = f y) : blockInf π θ f i = 0 := by
  let J : Finset α := univ.filter fun p => π p ≠ i
  have heq : (fun x => 𝔼 a, f (J.piecewise x a)) = f := by
    funext x
    have hx (a : α → Bool) : f (J.piecewise x a) = f x := by
      apply h
      intro p hp
      simp [piecewise, J, hp]
    simp only [hx, expect_const univ_nonempty]
  refine sum_eq_zero fun S hS => ?_
  obtain ⟨p, hp, hpi⟩ := mem_image.mp (mem_filter.mp hS).2
  have hn : ¬ S ⊆ J := fun hsub => (mem_filter.mp (hsub hp)).2 hpi
  have hz := fourierCoeff_expect_piecewise f J S
  rw [heq, ite_eq_right hn] at hz
  simp [hz]

private theorem mass_le_one (f : (α → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (∑ S, fourierCoeff f S ^ 2) ≤ 1 := by
  rw [← expect_sq_eq_sum_fourierCoeff_sq]
  refine expect_le univ_nonempty fun x _ => ?_
  exact pow_le_one₀ (hf x).1 (hf x).2

/-- The smoothed influence of a block is at most one on unit-interval-valued functions. -/
theorem blockInf_le_one (hθ : θ ∈ Set.Icc 0 1) (f : (α → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (i : ι) :
    blockInf π θ f i ≤ 1 := by
  refine le_trans ?_ (mass_le_one f hf)
  unfold blockInf
  rw [sum_filter]
  refine sum_le_sum fun S _ => ?_
  split
  · exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hθ.1 hθ.2)
  · exact sq_nonneg _

private theorem one_le_of_discount (hθ : θ ∈ Set.Icc 0 1) {C : ℝ}
    (h : C * θ ≤ C - 1) : 1 ≤ C := by
  have hC : 0 ≤ C := by
    by_contra! hneg
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hθ.2)
    rw [mul_sub, mul_one] at hnonpos
    linarith
  linarith [mul_nonneg hC hθ.1]

private theorem degree_discount_le (hθ : θ ∈ Set.Icc 0 1) {C : ℝ}
    (hC : 1 ≤ C) (hCθ : C * θ ≤ C - 1) (n : ℕ) : (n : ℝ) * θ ^ n ≤ C := by
  induction n with
  | zero => simpa using (zero_le_one.trans hC)
  | succ n h =>
    have hpow : θ ^ (n + 1) ≤ 1 := pow_le_one₀ hθ.1 hθ.2
    rw [pow_succ] at hpow
    rw [Nat.cast_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_right h hθ.1]

/-- Summing over the blocks costs only a constant, independently of the row length. -/
theorem sum_blockInf_le [Fintype ι] (hθ : θ ∈ Set.Icc 0 1) {C : ℝ}
    (hCθ : C * θ ≤ C - 1) (f : (α → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (∑ i, blockInf π θ f i) ≤ C := by
  have hC := one_le_of_discount hθ hCθ
  calc
    (∑ i, blockInf π θ f i) ≤ C * ∑ S, fourierCoeff f S ^ 2 := by
      simp only [blockInf, sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun S _ => ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right
        (le_trans ?_ (degree_discount_le hθ hC hCθ S.card)) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (pow_nonneg hθ.1 _)
    _ ≤ C := mul_le_of_le_one_right (zero_le_one.trans hC) (mass_le_one f hf)

/-- Averaging a finite family cannot increase the mean smoothed influence. -/
theorem blockInf_expect_le (hθ : 0 ≤ θ) {β : Type*} [Fintype β]
    (f : β → (α → Bool) → ℝ) (i : ι) :
    blockInf π θ (fun x => 𝔼 a, f a x) i ≤ 𝔼 a, blockInf π θ (f a) i := by
  unfold blockInf
  rw [expect_sum_comm]
  refine sum_le_sum fun S _ => ?_
  have h : fourierCoeff (fun x => 𝔼 a, f a x) S = 𝔼 a, fourierCoeff (f a) S := by
    simp only [fourierCoeff, expect_mul]
    exact expect_comm _ _ _
  rw [h, ← mul_expect]
  exact mul_le_mul_of_nonneg_left (sq_expect_le_expect_sq _ _) (by positivity)

/-! ### Choosing blocks by maximizing a penalized energy -/

/-- Averaging the square of each restricted coefficient collects exactly the mass
of the original sets whose part in the free coordinates is that coefficient's index. -/
private theorem expect_blockInf_piecewise (f : (α → Bool) → ℝ)
    (J : Finset α) (i : ι) :
    (𝔼 a, blockInf π θ (fun x => f (J.piecewise x a)) i) =
      ∑ S, if i ∈ (S ∩ J).image π then
        θ ^ (S ∩ J).card * fourierCoeff f S ^ 2 else 0 := by
  unfold blockInf
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_fourierCoeff_piecewise_sq, mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_eq]
  simp

private def freeBits (I : Finset ι) : Finset α :=
  univ.filter fun p => π p ∉ I

private noncomputable def blockEnergy (θ : ℝ) (f : (α → Bool) → ℝ) (I : Finset ι) : ℝ :=
  ∑ S, θ ^ (S ∩ freeBits π I).card * fourierCoeff f S ^ 2

private theorem blockEnergy_nonneg (hθ : 0 ≤ θ) (f : (α → Bool) → ℝ) (I : Finset ι) :
    0 ≤ blockEnergy π θ f I :=
  sum_nonneg fun _ _ => by positivity

private theorem blockEnergy_le_one (hθ : θ ∈ Set.Icc 0 1) (f : (α → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (I : Finset ι) : blockEnergy π θ f I ≤ 1 := by
  refine le_trans ?_ (mass_le_one f hf)
  exact sum_le_sum fun S _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hθ.1 hθ.2)

/-- Each set meeting block `i` loses at least one free bit upon revealing that block.
The discount bound converts this drop in degree into an increase in energy. -/
private theorem blockEnergy_gain (hθ : θ ∈ Set.Icc 0 1) {C : ℝ}
    (hC : 1 ≤ C) (hCθ : C * θ ≤ C - 1) (f : (α → Bool) → ℝ) (I : Finset ι) (i : ι) :
    (𝔼 a, blockInf π θ (fun x => f ((freeBits π I).piecewise x a)) i) ≤
      (C - 1) * (blockEnergy π θ f (insert i I) - blockEnergy π θ f I) := by
  rw [expect_blockInf_piecewise, blockEnergy, blockEnergy, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hsub : S ∩ freeBits π (insert i I) ⊆ S ∩ freeBits π I := by
    intro p hp
    simp only [mem_inter, freeBits, mem_filter, mem_insert, not_or] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
  split
  next h =>
    obtain ⟨p, hp, hpi⟩ := mem_image.mp h
    have hlt : S ∩ freeBits π (insert i I) ⊂ S ∩ freeBits π I := by
      exact (ssubset_iff_of_subset hsub).mpr ⟨p, hp, by simp [freeBits, hpi]⟩
    have hpow := pow_le_pow_of_le_one hθ.1 hθ.2
      (Nat.succ_le_of_lt (card_lt_card hlt))
    rw [pow_succ] at hpow
    have hnew := pow_nonneg hθ.1 (S ∩ freeBits π (insert i I)).card
    have hweight : C * θ ^ (S ∩ freeBits π I).card ≤
        (C - 1) * θ ^ (S ∩ freeBits π (insert i I)).card := by
      linarith [mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hC),
        mul_le_mul_of_nonneg_right hCθ hnew]
    linarith [mul_le_mul_of_nonneg_right hweight (sq_nonneg (fourierCoeff f S))]
  next =>
    refine mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr ?_)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hθ.1 hθ.2 (card_le_card hsub)) (sq_nonneg _)

/-- A single small set of blocks suffices for a whole family. After assigning those
blocks uniformly, every remaining block has expected smoothed influence at most `ξ`
on each member of the family. -/
theorem exists_small_blockInf {T : Type*} [Finite ι] (hθ : θ ∈ Set.Icc 0 1) {C : ℝ}
    (hCθ : C * θ ≤ C - 1) (F : Finset T)
    (test : T → (α → Bool) → ℝ)
    (hf : ∀ f ∈ F, ∀ x, test f x ∈ Set.Icc 0 1) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∃ I : Finset ι, (I.card : ℝ) * ξ ≤ C * (F.card : ℝ) ∧
      ∀ f ∈ F, ∀ i,
        (𝔼 a : α → Bool,
          blockInf π θ (fun x => test f (fun p => if π p ∈ I then a p else x p)) i) ≤ ξ := by
  have hC := one_le_of_discount hθ hCθ
  let := Fintype.ofFinite ι
  let E (I : Finset ι) := ∑ f ∈ F, blockEnergy π θ (test f) I
  obtain ⟨I, _, hmax⟩ := exists_max_image univ
    (fun I : Finset ι => C * E I - I.card * ξ) univ_nonempty
  refine ⟨I, ?_, ?_⟩
  · -- The empty set is an admissible competitor.
    have h₀ : 0 ≤ E ∅ := sum_nonneg fun f _ => blockEnergy_nonneg π hθ.1 (test f) _
    have h₁ : E I ≤ (F.card : ℝ) := by
      simpa using sum_le_card_nsmul F (fun f => blockEnergy π θ (test f) I) (1 : ℝ)
        (fun f h => blockEnergy_le_one π hθ (test f) (hf f h) I)
    have h := hmax ∅ (mem_univ _)
    simp only [card_empty, Nat.cast_zero, zero_mul, sub_zero] at h
    have hC₀ := zero_le_one.trans hC
    linarith [mul_nonneg hC₀ h₀, mul_le_mul_of_nonneg_left h₁ hC₀]
  · intro t hF i
    let f := test t
    by_cases hi : i ∈ I
    · have hz (a : α → Bool) : blockInf π θ
          (fun x => f (fun p => if π p ∈ I then a p else x p)) i = 0 := by
        refine blockInf_of_indep _ _ _ fun x y h => congrArg f ?_
        funext p
        by_cases hp : π p = i
        · simp [hp, hi]
        · simp [h p hp]
      exact expect_le univ_nonempty fun a _ => (hz a).le.trans hξ
    -- Revealing another block must have total energy gain at most its penalty.
    have h := hmax (insert i I) (mem_univ _)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at h
    have hgain : (C - 1) * (E (insert i I) - E I) ≤ ξ := by
      rcases le_total (E (insert i I)) (E I) with he | he
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hC)
          (sub_nonpos.mpr he)).trans hξ
      · linarith
    have hbound : (𝔼 a, blockInf π θ (fun x => f ((freeBits π I).piecewise x a)) i) ≤ ξ := by
      refine le_trans ?_ hgain
      unfold E
      rw [← sum_sub_distrib, mul_sum]
      refine le_trans (blockEnergy_gain π hθ hC hCθ f I i) (single_le_sum
        (f := fun g => (C - 1) * (blockEnergy π θ (test g) (insert i I) -
          blockEnergy π θ (test g) I))
        (fun g _ => ?_) hF)
      exact le_trans (expect_nonneg fun _ _ => blockInf_nonneg π hθ.1 _ _)
        (blockEnergy_gain π hθ hC hCθ (test g) I i)
    have heq (x a : α → Bool) :
        (freeBits π I).piecewise x a = (fun p => if π p ∈ I then a p else x p) := by
      funext p
      simp [piecewise, freeBits]
    simpa only [heq] using hbound

/-- A stopping set whose mean density exceeds the threshold `u` retains a small
sum of squared influences after averaging over its unused seed bits. -/
theorem blockInf_hit_budget {β : Type*} [Fintype β] [Fintype ι]
    (hθ : 0 ≤ θ) (F : β → (α → Bool) → ℝ) {u δ K : ℝ} (hu : 0 ≤ u)
    (hs : (∑ i, (𝔼 a, blockInf π θ (F a) i) ^ 2) < δ)
    (hd : u ≤ 𝔼 a, 𝔼 x, F a x) (hK : (2 : ℝ) ^ 256 * δ ≤ u ^ 4 * K ^ 4) :
    (2 : ℝ) ^ 256 * ∑ i, blockInf π θ (fun x => 𝔼 a, F a x) i ^ 2 <
      (𝔼 x, 𝔼 a, F a x) ^ 4 * K ^ 4 := by
  have h := (sum_le_sum (s := univ) fun i _ =>
    pow_le_pow_left₀ (blockInf_nonneg π hθ (fun x => 𝔼 a, F a x) i)
      (blockInf_expect_le π hθ F i) 2).trans_lt hs
  rw [expect_comm] at hd
  exact (mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < 2 ^ 256)).trans_le
    (hK.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hd 4) (by positivity)))

end General

/-! ### Paired groups of four bits -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree-discounted Fourier weight on terms meeting the given block. -/
@[expose] noncomputable def tagInf (f : (RowBit ι → Bool) → ℝ) (i : ι) : ℝ :=
  blockInf RowBit.coord (3 / 4) f i

end Cslib.Communication.Lifting
