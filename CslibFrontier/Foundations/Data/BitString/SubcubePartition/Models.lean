/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.Nat.BinaryRuns
public import Mathlib.Algebra.Order.Field.Rat
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized model counts for forbidden subcubes

A family of partial assignments describes a CNF by its forbidden subcubes.
We count every declared coordinate, including unused coordinates. At a split we
discard just one satisfied clause in each surviving branch. Keeping the remaining
clauses distinct, even when their restrictions agree, makes both the model count
and its normalization additive.

If no split is possible, each new forbidden cell removes at most a quarter of
the current models. This follows by flipping two of its fixed bits. At this
point inclusion-exclusion controls the signed weight of the model count, while
the growth of the normalization leaves very few small values to examine.

## Main definitions

* `models` is the set of words avoiding all forbidden cells.
* `normalizedCount` is the model density multiplied by two per cell.
* `slice`, `sliceWidth`, `ratio`, and `NoSplit` localize the model count to a subcube
  restriction and record when no free coordinate allows a splitting branch.

## Main results

* `NoSplit.filter_le`, `ratio_insert_lower`, `NoSplit.lower`, `model_induction`, and
  `signedWeight_slice_union_le` expose the slice-level induction and inclusion-exclusion
  machinery.
* `signedWeight_le_normalizedCount_sq` and `binaryRuns_le_normalizedCount_sq`
  bound signed weight and the number of runs in the binary model count.
* `one_le_normalizedCount` bounds positive normalized counts from below.
* `normalizedCount_lt` classifies positive normalized counts below `9/4`.
* `normalizedCount_ne_51_div_16` excludes a value above `9/4` relevant to the
  number of singleton cells.
-/

public section

namespace Cslib.BitString.SubcubePartition

private def Small (r : ℚ) : Prop :=
  r = 1 ∨ r = 2 ∨ ∃ a : ℕ, 2 ≤ a ∧ r = 2 - 2 / 2 ^ a

private def Spectrum (r : ℚ) : Prop :=
  r = 0 ∨ Small r ∨ 9 / 4 ≤ r ∧ r ≠ 51 / 16

private theorem Small.bounds {r : ℚ} (h : Small r) :
    r = 1 ∨ r = 3 / 2 ∨ 7 / 4 ≤ r ∧ r ≤ 2 := by
  rcases h with rfl | rfl | ⟨a, ha, rfl⟩
  · exact .inl rfl
  · norm_num
  rcases ha.eq_or_lt with rfl | ha
  · norm_num
  have hl : (8 : ℚ) ≤ 2 ^ a := by
    exact pow_le_pow_right₀ (a := (2 : ℚ)) (by norm_num) (show 3 ≤ a from ha)
  right
  right
  constructor
  · have : (2 : ℚ) / 2 ^ a ≤ 1 / 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  · exact sub_le_self _ (by positivity)

private theorem Spectrum.add {r s : ℚ} (hr : Spectrum r) (hs : Spectrum s) :
    Spectrum (r + s) := by
  rcases hr with rfl | hr
  · simpa using hs
  rcases hs with rfl | hs
  · rw [add_zero]
    exact .inr hr
  have classes : ∀ x : ℚ, (Small x ∨ 9 / 4 ≤ x ∧ x ≠ 51 / 16) →
      x = 1 ∨ x = 3 / 2 ∨ 7 / 4 ≤ x ∧ x ≤ 2 ∨ 9 / 4 ≤ x := by
    rintro x (hx | ⟨hx, -⟩)
    · exact hx.bounds.imp_right fun h => h.imp_right Or.inl
    · exact .inr (.inr (.inr hx))
  rcases classes r hr with h₁ | h₁ | ⟨h₁, h₂⟩ | h₁ <;>
    rcases classes s hs with h₃ | h₃ | ⟨h₃, h₄⟩ | h₃
  · exact .inr (.inl (.inr (.inl (by linarith))))
  all_goals exact .inr (.inr ⟨by linarith, by linarith⟩)

-- The fraction of an ambient cube occupied by a subcube.
private def CubeFraction (r : ℚ) : Prop := r = 0 ∨ ∃ a : ℕ, r = 1 / 2 ^ a

private theorem CubeFraction.gap {r : ℚ} (h : CubeFraction r) (a : ℕ) :
    r ≤ 1 / 2 ^ (a + 1) ∨ 1 / 2 ^ a ≤ r := by
  rcases h with rfl | ⟨b, rfl⟩
  · exact .inl (by positivity)
  rcases le_or_gt b a with hb | hb
  · exact .inr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hb))
  · exact .inl (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hb))

private theorem spectrum_single {r x : ℚ} (hl : 3 / 2 ≤ r) (he : r = 2 * (1 - x))
    (hx : CubeFraction x) : Spectrum r := by
  right
  left
  rcases hx with rfl | ⟨a, rfl⟩
  · exact .inr (.inl (by linarith))
  refine .inr (.inr ⟨a, ?_, by rw [he]; ring⟩)
  by_contra! h
  have : (1 : ℚ) / 2 ≤ 1 / 2 ^ a := by
    apply one_div_le_one_div_of_le (by positivity)
    simpa using pow_le_pow_right₀ (a := (2 : ℚ)) (by norm_num) (show a ≤ 1 by omega)
  linarith

private theorem spectrum_pair {r x y z : ℚ} (hl : 9 / 4 ≤ r) (he : r = 4 * (1 - x - y + z))
    (hx : CubeFraction x) (hy : CubeFraction y) (hz : CubeFraction z)
    (hzx : z ≤ x) (hzy : z ≤ y) : Spectrum r := by
  refine .inr (.inr ⟨hl, ?_⟩)
  intro h
  have hz₀ : 0 ≤ z := by
    rcases hz with rfl | ⟨a, rfl⟩ <;> positivity
  have bound : ∀ u v : ℚ, CubeFraction u → z ≤ v → u + v = x + y → u = 1 / 8 ∨ u ≤ 1 / 16 := by
    intro u v hu huv hsum
    have gap₂ := hu.gap 2
    have gap₃ := hu.gap 3
    rcases gap₂ with h₂ | h₂ <;> rcases gap₃ with h₃ | h₃ <;> first
      | left; linarith
      | right; linarith
  rcases bound x y hx hzy rfl with h₁ | h₁ <;>
    rcases bound y x hy hzx (add_comm ..) with h₂ | h₂ <;>
      rcases hz.gap 4 with h₃ | h₃ <;> linarith
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Finset Function PartialAssignment

/-- Assignments avoiding every forbidden pattern. A pattern specifies the unique
values of the literals that falsify the corresponding clause. -/
@[expose] def models (P : Finset (PartialAssignment ι)) : Finset (ι → Bool) :=
  univ.filter fun x => ∀ ρ ∈ P, ¬ρ.Agrees x

/-- Membership in the complement of a union of forbidden subcubes. -/
@[simp] theorem mem_models {P : Finset (PartialAssignment ι)} {x : ι → Bool} :
    x ∈ models P ↔ ∀ ρ ∈ P, ¬ρ.Agrees x := by
  simp [models]

/-- The fraction of assignments that are models, multiplied by two per pattern. -/
@[expose] def normalizedCount (P : Finset (PartialAssignment ι)) : ℚ :=
  (models P).card * (2 : ℚ) ^ P.card / 2 ^ Fintype.card ι

private def cell (d : PartialAssignment ι) : Finset (ι → Bool) :=
  univ.filter d.Agrees

private def IsCell (s : Finset (ι → Bool)) : Prop :=
  s = ∅ ∨ ∃ d, s = cell d

private theorem IsCell.filter {s : Finset (ι → Bool)} (h : IsCell s) (c : PartialAssignment ι) :
    IsCell (s.filter c.Agrees) := by
  rcases h with rfl | ⟨d, rfl⟩
  · exact .inl (by simp)
  by_cases he : (cell d |>.filter c.Agrees) = ∅
  · exact .inl he
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp he
  simp only [cell, mem_filter, mem_univ, true_and] at hx
  refine .inr ⟨outside (d.free ∩ c.free) x, ?_⟩
  ext y
  simp only [cell, mem_filter, mem_univ, true_and]
  constructor
  · intro hy i b hi
    by_cases hd : d i = none
    · by_cases hc : c i = none
      · simp [outside, hd, hc] at hi
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hc
      exact (hy.2 i a ha).trans ((hx.2 i a ha).symm.trans (by simpa [outside, ha] using hi))
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hd
    exact (hy.1 i a ha).trans ((hx.1 i a ha).symm.trans (by simpa [outside, ha] using hi))
  · intro hy
    constructor
    · exact fun i b hi => hy i b (by simp [outside, hi, hx.1 i b hi])
    · exact fun i b hi => hy i b (by simp [outside, hi, hx.2 i b hi])

private theorem IsCell.fraction {s : Finset (ι → Bool)} (h : IsCell s) (d : PartialAssignment ι)
    (hs : s ⊆ cell d) : CubeFraction (s.card / (2 : ℚ) ^ d.free.card) := by
  rcases h with rfl | ⟨c, rfl⟩
  · exact .inl (by simp)
  have hle := card_le_card hs
  simp only [cell, card_filter_agrees] at hle ⊢
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle)
  refine .inr ⟨a, ?_⟩
  rw [ha, pow_add]
  push_cast
  field_simp

/-- The number of free coordinates of the slice fixed by a clause. -/
@[expose] def sliceWidth (d c : PartialAssignment ι) : ℕ :=
  (d.free \ c.free).card

/-- Models in the subcube specified by `d`. -/
@[expose] def slice (d : PartialAssignment ι) (P : Finset (PartialAssignment ι)) :
    Finset (ι → Bool) := (models P).filter d.Agrees

/-- A word in a slice avoids the forbidden cells and agrees with the restriction. -/
theorem mem_slice {x : ι → Bool} {d : PartialAssignment ι}
    {P : Finset (PartialAssignment ι)} : x ∈ slice d P ↔ x ∈ models P ∧ d.Agrees x :=
  mem_filter

/-- Adding a forbidden cell filters out the words in that cell. -/
theorem slice_insert (d c : PartialAssignment ι) (P : Finset (PartialAssignment ι)) :
    slice d (insert c P) = (slice d P).filter fun x => ¬c.Agrees x := by
  ext
  simp [mem_slice, and_comm, and_left_comm]

/-- Normalize the fraction of surviving words relative to the free coordinates. -/
@[expose] def ratio (d : PartialAssignment ι) (P : Finset (PartialAssignment ι)) : ℚ :=
  (slice d P).card * (2 : ℚ) ^ P.card / 2 ^ d.free.card

private theorem slice_empty (d : PartialAssignment ι) :
    slice d ∅ = cell d := by
  ext
  simp [mem_slice, cell]

private theorem ratio_empty (d : PartialAssignment ι) : ratio d ∅ = 1 := by
  simp [ratio, slice_empty, cell, card_filter_agrees]

/-- For every free coordinate there is a model realizing all forbidden bits on it. -/
@[expose] def NoSplit (d : PartialAssignment ι) (P : Finset (PartialAssignment ι)) : Prop :=
  ∀ i ∈ d.free, ∃ x ∈ slice d P, ∀ c ∈ P, ∀ b, c i = some b → x i = b

variable {P Q : Finset (PartialAssignment ι)} {d c : PartialAssignment ι}

/-- The no-split condition persists on deleting clauses. -/
theorem NoSplit.mono (h : NoSplit d P) (hQ : Q ⊆ P) : NoSplit d Q := by
  intro i hi
  obtain ⟨x, hx, hc⟩ := h i hi
  obtain ⟨hP, hd⟩ := mem_slice.mp hx
  exact ⟨x, mem_slice.mpr ⟨mem_models.mpr fun c hc => mem_models.mp hP c (hQ hc), hd⟩,
    fun c hc' => hc c (hQ hc')⟩

/-- Flipping a bit away from the forbidden value preserves the other constraints. -/
private theorem NoSplit.update_mem (h : NoSplit d (insert c P)) {i : ι} {b : Bool}
    (hi : i ∈ d.free) (hb : c i = some b) {x : ι → Bool} (hx : x ∈ slice d P) (he : x i = b) :
    update x i (!b) ∈ slice d P := by
  obtain ⟨y, -, hy⟩ := h i hi
  obtain ⟨hp, hd⟩ := mem_slice.mp hx
  refine mem_slice.mpr ⟨mem_models.mpr ?_, ?_⟩
  · intro r hr ha
    apply mem_models.mp hp r hr
    intro j u hu
    by_cases hj : j = i
    · subst j
      exact he.trans ((hy c (mem_insert_self ..) b hb).symm.trans
        (hy r (mem_insert_of_mem hr) u hu))
    · simpa [hj] using ha j u hu
  · intro j u hu
    have hj : j ≠ i := by
      rintro rfl
      simp [mem_free.mp hi] at hu
    simpa [hj] using hd j u hu

omit [Fintype ι] in
private theorem double_card_filter_le (s : Finset (ι → Bool)) (i : ι) (b : Bool)
    (h : ∀ x ∈ s, x i = b → update x i (!b) ∈ s) :
    2 * (s.filter fun x => x i = b).card ≤ s.card := by
  have hle : (s.filter fun x => x i = b).card ≤ (s.filter fun x => ¬x i = b).card := by
    refine card_le_card_of_injOn (fun x => update x i (!b)) ?_ ?_
    · intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h x hx he, by simp⟩
    · intro x hx y hy he
      funext j
      by_cases hj : j = i
      · subst j
        exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      simpa [hj] using congrFun he j
  rw [two_mul, ← card_filter_add_card_filter_not (s := s) (fun x => x i = b)]
  exact Nat.add_le_add le_rfl hle

/-- Each bit fixed by the new clause on a free coordinate of the slice
halves the upper bound on the number of models that it removes. -/
theorem NoSplit.filter_le (h : NoSplit d (insert c P)) :
    2 ^ sliceWidth d c * ((slice d P).filter c.Agrees).card ≤ (slice d P).card := by
  let part (s : Finset ι) := (slice d P).filter fun x => ∀ i ∈ s, ∀ b, c i = some b → x i = b
  suffices hpart : ∀ s ⊆ d.free \ c.free, 2 ^ s.card * (part s).card ≤ (slice d P).card by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hpart _ (Subset.refl _))
    intro x hx
    obtain ⟨hx, hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, fun i _ => hc i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simp [part]
  | @insert i s hi ih =>
    intro hs
    obtain ⟨hd, hn⟩ := mem_sdiff.mp (hs (mem_insert_self ..))
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt mem_free.mpr hn)
    have half : 2 * ((part s).filter fun x => x i = b).card ≤ (part s).card := by
      apply double_card_filter_le
      intro x hx he
      obtain ⟨hx, ha⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨h.update_mem hd hb hx he, fun j hj => ?_⟩
      rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact ha j hj
    have he : part (insert i s) = (part s).filter fun x => x i = b := by
      ext x
      simp [part, hb, and_comm, and_left_comm, -Bool.forall_bool]
    rw [he, card_insert_of_notMem hi, pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ half).trans (ih (Subset.trans (subset_insert ..) hs))

-- If no coordinate allows branching, each nonempty forbidden cell has at least
-- two fixed free coordinates. Flipping either away from its pattern preserves
-- avoidance of the other cells, costing at most a quarter of the current models.
private theorem NoSplit.quarter (h : NoSplit d (insert c P))
    (hne : (slice d (insert c P)).Nonempty) :
    4 * ((slice d P).filter c.Agrees).card ≤ (slice d P).card := by
  by_cases ha : ((slice d P).filter c.Agrees) = ∅
  · simp [ha]
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp ha
  obtain ⟨hx, hc⟩ := mem_filter.mp hx
  have disagree : ∀ y ∈ slice d (insert c P), ∃ i ∈ d.free, ∃ b, c i = some b ∧ y i ≠ b := by
    intro y hy
    obtain ⟨hp, hd⟩ := mem_slice.mp hy
    have hn := mem_models.mp hp c (mem_insert_self ..)
    unfold Agrees at hn
    push Not at hn
    obtain ⟨i, b, hb, hi⟩ := hn
    refine ⟨i, ?_, b, hb, hi⟩
    by_contra h
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mt mem_free.mpr h)
    exact hi ((hd i a ha).trans (((mem_slice.mp hx).2 i a ha).symm.trans (hc i b hb)))
  obtain ⟨y, hy⟩ := hne
  obtain ⟨i, hi, b, hb, -⟩ := disagree y hy
  obtain ⟨z, hz, hz'⟩ := h i hi
  obtain ⟨j, hj, a, ha, hja⟩ := disagree z hz
  have hij : i ≠ j := by
    rintro rfl
    exact hja (hz' c (mem_insert_self ..) a ha)
  have hw : 2 ≤ sliceWidth d c := by
    refine one_lt_card.mpr ⟨i, mem_sdiff.mpr ⟨hi, ?_⟩, j, mem_sdiff.mpr ⟨hj, ?_⟩, hij⟩
    · simp [mem_free, hb]
    · simp [mem_free, ha]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)).trans h.filter_le

/-- A bound on the number of models removed gives a multiplicative lower
bound on the change in the normalized count. -/
theorem ratio_insert_lower (hc : c ∉ P) {w : ℕ}
    (hw : 2 ^ (w + 1) * ((slice d P).filter c.Agrees).card ≤ (slice d P).card) :
    (2 * (2 : ℚ) ^ w - 1) * ratio d P ≤ 2 ^ w * ratio d (insert c P) := by
  have hbad : 2 * (2 : ℚ) ^ w * ((slice d P).filter c.Agrees).card ≤ (slice d P).card := by
    rw [mul_comm 2, ← pow_succ]
    exact_mod_cast hw
  have ht : (((slice d P).filter c.Agrees).card : ℚ) + (slice d (insert c P)).card =
      (slice d P).card := by
    rw [slice_insert]
    exact_mod_cast card_filter_add_card_filter_not (s := slice d P) c.Agrees
  unfold ratio
  rw [card_insert_of_notMem hc, pow_succ]
  field_simp
  rw [← ht] at hbad ⊢
  linarith only [hbad]

/-- Each remaining clause contributes a factor of at least `3/2` to the ratio. -/
theorem NoSplit.lower (h : NoSplit d P) (hne : (slice d P).Nonempty) :
    (3 / 2 : ℚ) ^ P.card ≤ ratio d P := by
  induction P using Finset.induction_on with
  | empty => simp [ratio_empty]
  | @insert c P hc ih =>
    have h₁ := h.quarter hne
    rw [slice_insert] at hne
    have hm := ih (h.mono (subset_insert ..)) (hne.mono (filter_subset ..))
    rw [card_insert_of_notMem hc, pow_succ]
    linarith only [hm, ratio_insert_lower hc (w := 1) h₁]

private theorem cell_frac (d c : PartialAssignment ι) :
    CubeFraction ((cell d |>.filter c.Agrees).card / (2 : ℚ) ^ d.free.card) :=
  (IsCell.filter (.inr ⟨d, rfl⟩) c).fraction d (filter_subset ..)

private theorem single_ratio (d c : PartialAssignment ι) :
    ratio d {c} = 2 * (1 - (cell d |>.filter c.Agrees).card / (2 : ℚ) ^ d.free.card) := by
  have he := card_filter_add_card_filter_not (s := cell d) c.Agrees
  have hp : (cell d).card = 2 ^ d.free.card := card_filter_agrees d
  rw [hp] at he
  have hq := congrArg (Nat.cast : ℕ → ℚ) he
  push_cast at hq
  unfold ratio
  rw [show ({c} : Finset (PartialAssignment ι)) = insert c ∅ from rfl, slice_insert, slice_empty]
  simp only [notMem_empty, not_false_eq_true, card_insert_of_notMem, card_empty, zero_add, pow_one]
  field_simp
  linarith only [hq]

private theorem pair_ratio (d c e : PartialAssignment ι) (hce : c ≠ e) :
    ratio d {c, e} = 4 * (1 - (cell d |>.filter c.Agrees).card / (2 : ℚ) ^ d.free.card -
      (cell d |>.filter e.Agrees).card / (2 : ℚ) ^ d.free.card +
      ((cell d).filter c.Agrees |>.filter e.Agrees).card / (2 : ℚ) ^ d.free.card) := by
  have h₁ := card_filter_add_card_filter_not (s := cell d) e.Agrees
  have h₂ := card_filter_add_card_filter_not (s := (cell d).filter c.Agrees) e.Agrees
  have h₃ := card_filter_add_card_filter_not (s := (cell d).filter fun x => ¬e.Agrees x) c.Agrees
  rw [filter_comm c.Agrees (fun x => ¬e.Agrees x)] at h₂
  rw [show (cell d).card = 2 ^ d.free.card from card_filter_agrees d] at h₁
  have q₁ := congrArg (Nat.cast : ℕ → ℚ) h₁
  have q₂ := congrArg (Nat.cast : ℕ → ℚ) h₂
  have q₃ := congrArg (Nat.cast : ℕ → ℚ) h₃
  push_cast at q₁ q₂ q₃
  unfold ratio
  rw [card_pair hce, slice_insert,
    show ({e} : Finset (PartialAssignment ι)) = insert e ∅ from rfl, slice_insert, slice_empty]
  field_simp
  linarith only [q₁, q₂, q₃]

private theorem NoSplit.spectrum (h : NoSplit d P) (hne : (slice d P).Nonempty) :
    Spectrum (ratio d P) := by
  have hl := h.lower hne
  by_cases ht : 3 ≤ P.card
  · have hm := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3 / 2) ht
    exact .inr (.inr ⟨by linarith, by linarith⟩)
  have : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 := by omega
  rcases this with h₀ | h₁ | h₂
  · rw [card_eq_zero.mp h₀, ratio_empty]
    exact .inr (.inl (.inl rfl))
  · rw [h₁, pow_one] at hl
    obtain ⟨c, rfl⟩ := card_eq_one.mp h₁
    exact spectrum_single hl (single_ratio d c) (cell_frac d c)
  · rw [h₂] at hl
    obtain ⟨c, e, hce, rfl⟩ := card_eq_two.mp h₂
    have hz := ((IsCell.filter (.inr ⟨d, rfl⟩) c).filter e).fraction d
      (Subset.trans (filter_subset ..) (filter_subset ..))
    refine spectrum_pair (by linarith) (pair_ratio d c e hce)
      (cell_frac d c) (cell_frac d e) hz ?_ ?_
    · exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)
    · rw [filter_comm]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)

-- Discard exactly one clause in a nonempty branch. Other newly satisfied
-- clauses may stay, so that the normalizing factor is unchanged.
private theorem slice_erase {i : ι} {a b : Bool} (hi : i ∈ d.free) (hc : c ∈ P)
    (ha : c i = some a) (hb : b ≠ a) :
    slice (update d i (some b)) (P.erase c) =
      (slice d P).filter fun x => x i = b := by
  ext x
  simp only [mem_slice, mem_filter, agrees_update_iff_of_eq_none (mem_free.mp hi)]
  constructor
  · rintro ⟨hx, hd, he⟩
    refine ⟨⟨mem_models.mpr ?_, hd⟩, he⟩
    intro r hr
    rcases eq_or_ne r c with rfl | hn
    · exact fun h => hb (he.symm.trans (h i a ha))
    · exact mem_models.mp hx r (mem_erase.mpr ⟨hn, hr⟩)
  · rintro ⟨⟨hx, hd⟩, he⟩
    exact ⟨mem_models.mpr fun r hr => mem_models.mp hx r (mem_of_mem_erase hr), hd, he⟩

/-- Prove a property of counts and ratios by addition and the cases with no splitting bit. -/
theorem model_induction {M : ℕ → ℚ → Prop} (zero : M 0 0)
    (add : ∀ {m n : ℕ} {r s : ℚ}, 0 ≤ r → 0 ≤ s → M m r → M n s → M (m + n) (r + s))
    (leaf : ∀ {d P}, NoSplit (ι := ι) d P → (slice d P).Nonempty →
      M (slice d P).card (ratio d P))
    (P : Finset (PartialAssignment ι)) : M (models P).card (normalizedCount P) := by
  suffices h : ∀ d, M (slice d P).card (ratio d P) by
    simpa [ratio, slice, normalizedCount] using h empty
  refine P.strongInductionOn ?_
  intro Q ih d
  by_cases he : slice d Q = ∅
  · simpa [ratio, he] using zero
  by_cases h : NoSplit d Q
  · exact leaf h (ne_empty_iff_nonempty.mp he)
  unfold NoSplit at h
  push Not at h
  obtain ⟨i, hi, h⟩ := h
  let z (b : Bool) := ((slice d Q).filter fun x => x i = b).card
  let scale : ℚ := 2 ^ Q.card / 2 ^ d.free.card
  have branch (b : Bool) : M (z b) (z b * scale) := by
    by_cases hz : z b = 0
    · simpa [hz] using zero
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hx, hb⟩ := mem_filter.mp hx
    obtain ⟨c, hc, a, ha, hna⟩ := h x hx
    have hs := slice_erase hi hc ha (show b ≠ a by rwa [← hb])
    have hb' := ih _ (erase_ssubset hc) (update d i (some b))
    unfold ratio at hb'
    rw [hs, free_update] at hb'
    have hscale :
        scale = (2 : ℚ) ^ (Q.erase c).card / 2 ^ (d.free.erase i).card := by
      unfold scale
      rw [← card_erase_add_one hc, ← card_erase_add_one hi, pow_succ, pow_succ]
      field_simp
    rw [hscale, ← mul_div_assoc]
    exact hb'
  have hadd : (slice d Q).card = z true + z false := by
    simpa [z] using (card_filter_add_card_filter_not (s := slice d Q)
      (fun x => x i = true)).symm
  have hs : 0 ≤ scale := by
    unfold scale
    positivity
  rw [ratio, hadd, Nat.cast_add, mul_div_assoc, add_mul]
  exact add (mul_nonneg (Nat.cast_nonneg _) hs) (mul_nonneg (Nat.cast_nonneg _) hs)
    (branch true) (branch false)

private theorem spectrum (P : Finset (PartialAssignment ι)) : Spectrum (normalizedCount P) :=
  model_induction (M := fun _ r => Spectrum r) (.inl rfl)
    (fun _ _ hr hs => hr.add hs) (fun h => h.spectrum) P

/-- Every nonempty complement has normalized count at least one. -/
theorem one_le_normalizedCount (h : (models P).Nonempty) : 1 ≤ normalizedCount P := by
  rcases spectrum P with h₀ | h₁ | ⟨h₂, -⟩
  · have hp : 0 < normalizedCount P := by
      have hc := card_pos.mpr h
      unfold normalizedCount
      positivity
    linarith
  · rcases h₁.bounds with h | h | ⟨h, -⟩ <;> linarith
  · linarith

/-- All positive normalized counts below the two-clause threshold. -/
theorem normalizedCount_lt (h : (models P).Nonempty) (h' : normalizedCount P < 9 / 4) :
    normalizedCount P = 1 ∨ normalizedCount P = 2 ∨
      ∃ a : ℕ, 2 ≤ a ∧ normalizedCount P = 2 - 2 / 2 ^ a := by
  rcases spectrum P with h₀ | h₁ | ⟨h₂, -⟩
  · linarith [one_le_normalizedCount h]
  · exact h₁
  · exact (h'.not_ge h₂).elim

/-- The normalized count of a family of forbidden subcubes cannot equal `51/16`. -/
theorem normalizedCount_ne_51_div_16 (P : Finset (PartialAssignment ι)) :
    normalizedCount P ≠ 51 / 16 := by
  rcases spectrum P with h | h | ⟨-, h⟩
  · linarith
  · rcases h.bounds with h | h | ⟨-, h⟩ <;> linarith
  · exact h

/-- When a bound on the signed weight holds on every further restriction, each
additional clause can at most double it by inclusion-exclusion. -/
theorem signedWeight_slice_union_le (d : PartialAssignment ι) (P A : Finset (PartialAssignment ι))
    {K : ℕ} (hA : ∀ e : PartialAssignment ι, e.free ⊆ d.free →
      Nat.signedWeight (slice e A).card ≤ K) :
    Nat.signedWeight (slice d (P ∪ A)).card ≤ 2 ^ P.card * K := by
  induction P using Finset.induction_on generalizing d with
  | empty => simpa using hA d Subset.rfl
  | @insert c P hc ih =>
    have hinner : Nat.signedWeight ((slice d (P ∪ A)).filter c.Agrees).card ≤ 2 ^ P.card * K := by
      have he : (slice d (P ∪ A)).filter c.Agrees =
          ((cell d).filter c.Agrees) ∩ models (P ∪ A) := by
        ext
        simp [cell, mem_slice, and_assoc, and_comm]
      rw [he]
      rcases IsCell.filter (.inr ⟨d, rfl⟩) c with h | ⟨e, h⟩
      · simp [h]
      have hfree : e.free ⊆ d.free := by
        intro i hi
        by_contra hdi
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt mem_free.mpr hdi)
        have hy : e.fill (fun _ => !b) ∈ cell e := mem_filter.mpr ⟨mem_univ _, e.agrees_fill _⟩
        rw [← h] at hy
        have heq := (mem_filter.mp (mem_filter.mp hy).1).2 i b hb
        simp [fill, mem_free.mp hi] at heq
      rw [h, show cell e ∩ models (P ∪ A) = slice e (P ∪ A) by
        ext
        simp [cell, mem_slice, and_comm]]
      exact ih e fun f hf => hA f (hf.trans hfree)
    have hsub : (slice d (insert c (P ∪ A))).card =
        (slice d (P ∪ A)).card - ((slice d (P ∪ A)).filter c.Agrees).card := by
      rw [slice_insert]
      have := card_filter_add_card_filter_not (s := slice d (P ∪ A)) c.Agrees
      omega
    rw [insert_union, hsub, card_insert_of_notMem hc, pow_succ, mul_two, add_mul]
    exact (Nat.signedWeight_sub_le ..).trans (Nat.add_le_add (ih d hA) hinner)

private theorem signedWeight_slice_le (d : PartialAssignment ι) (P : Finset (PartialAssignment ι)) :
    Nat.signedWeight (slice d P).card ≤ 2 ^ P.card := by
  simpa using signedWeight_slice_union_le d P ∅ (K := 1)
    (fun e _ => by
      rw [slice_empty, cell, card_filter_agrees]
      exact Nat.signedWeight_pow_le _)

/-- The minimum number of signed powers of two needed to represent the model
count is at most the square of its normalized count. -/
theorem signedWeight_le_normalizedCount_sq (P : Finset (PartialAssignment ι)) :
    (Nat.signedWeight (models P).card : ℚ) ≤ normalizedCount P ^ 2 := by
  refine model_induction (M := fun m r => (Nat.signedWeight m : ℚ) ≤ r ^ 2) (by simp) ?_ ?_ P
  · intro m n r s hr hs hm hn
    have h : (Nat.signedWeight (m + n) : ℚ) ≤ Nat.signedWeight m + (Nat.signedWeight n : ℚ) := by
      exact_mod_cast Nat.signedWeight_add_le m n
    linarith [mul_nonneg hr hs]
  · intro d Q hd hne
    calc
      _ ≤ (2 : ℚ) ^ Q.card := by exact_mod_cast signedWeight_slice_le d Q
      _ ≤ ((3 / 2 : ℚ) ^ 2) ^ Q.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((3 / 2 : ℚ) ^ Q.card) ^ 2 := pow_right_comm _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hd.lower hne) _

/-- The number of runs of ones in the binary model count is bounded by the
square of the normalized count, even for overlapping forbidden cells. -/
theorem binaryRuns_le_normalizedCount_sq (P : Finset (PartialAssignment ι)) :
    (Nat.binaryRuns (models P).card : ℚ) ≤ normalizedCount P ^ 2 :=
  (Nat.cast_le.mpr (Nat.binaryRuns_le_signedWeight _)).trans
    (signedWeight_le_normalizedCount_sq P)

end Cslib.BitString.SubcubePartition
