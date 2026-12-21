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

private theorem spectrum_cases {r : ℚ} (h : Small r ∨ 9 / 4 ≤ r ∧ r ≠ 51 / 16) :
    r = 1 ∨ r = 3 / 2 ∨ (7 / 4 ≤ r ∧ r ≤ 2) ∨ (9 / 4 ≤ r ∧ r ≠ 51 / 16) := by
  rcases h with (rfl | rfl | ⟨_ | _ | _ | a, ha, rfl⟩) | h <;>
    try solve | norm_num | omega | exact .inr (.inr (.inr h))
  have : (2 : ℚ) / 2 ^ (a + 3) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).2
    (by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 3 ≤ a + 3)])
  exact .inr (.inr (.inl ⟨by linarith, sub_le_self _ (by positivity)⟩))

private theorem Spectrum.add {r s : ℚ} (hr : Spectrum r) (hs : Spectrum s) :
    Spectrum (r + s) :=
  match hr, hs with
  | .inl h, hs => h ▸ (zero_add s).symm ▸ hs
  | hr, .inl h => h ▸ (add_zero r).symm ▸ hr
  | .inr hr, .inr hs => by
    rcases spectrum_cases hr with _ | _ | ⟨_, _⟩ | ⟨_, -⟩ <;>
      rcases spectrum_cases hs with _ | _ | ⟨_, _⟩ | ⟨_, -⟩ <;>
      first | exact .inr (.inl (.inr (.inl (by linarith))))
            | exact .inr (.inr ⟨by linarith, by linarith⟩)

-- The fraction of an ambient cube occupied by a subcube.
private def CubeFraction (r : ℚ) : Prop := r = 0 ∨ ∃ a : ℕ, r = 1 / 2 ^ a

private theorem CubeFraction.gap {r : ℚ} (h : CubeFraction r) (a : ℕ) :
    r ≤ 1 / 2 ^ (a + 1) ∨ 1 / 2 ^ a ≤ r :=
  h.elim (fun h => .inl (h ▸ by positivity)) fun ⟨b, hb⟩ => hb ▸
    (le_or_gt b a).symm.imp
      (fun h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h))
      (fun h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h))

private theorem spectrum_single {r x : ℚ} (hl : 3 / 2 ≤ r) (he : r = 2 * (1 - x))
    (hx : CubeFraction x) : Spectrum r := by
  rcases hx with rfl | ⟨_ | _ | a, rfl⟩ <;>
    first | linarith | exact .inr (.inl (.inr (.inl (by linarith))))
          | exact .inr (.inl (.inr (.inr ⟨a + 1 + 1, by omega, he.trans (by ring)⟩)))

private theorem spectrum_pair {r x y z : ℚ} (hl : 9 / 4 ≤ r) (he : r = 4 * (1 - x - y + z))
    (hx : CubeFraction x) (hy : CubeFraction y) (hz : CubeFraction z)
    (hzx : z ≤ x) (hzy : z ≤ y) : Spectrum r := by
  refine .inr (.inr ⟨hl, fun h => ?_⟩)
  have hz₀ : 0 ≤ z := by rcases hz with rfl | ⟨_, rfl⟩ <;> positivity
  cases hx.gap 2 <;> try linarith
  cases hy.gap 2 <;> try linarith
  cases hx.gap 3 <;> cases hy.gap 3 <;> cases hz.gap 4 <;> linarith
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

@[local simp]
private theorem mem_cell {d : PartialAssignment ι} {x : ι → Bool} : x ∈ cell d ↔ d.Agrees x := by
  simp [cell]

@[local simp]
private theorem card_cell (d : PartialAssignment ι) : (cell d).card = 2 ^ d.free.card :=
  card_filter_agrees d

private def IsCell (d : PartialAssignment ι) (s : Finset (ι → Bool)) : Prop :=
  s = ∅ ∨ ∃ e, e.free ⊆ d.free ∧ s = cell e

private theorem IsCell.filter {d : PartialAssignment ι} {s : Finset (ι → Bool)} (h : IsCell d s)
    (c : PartialAssignment ι) : IsCell d (s.filter c.Agrees) :=
  h.elim (fun h => .inl (h.symm ▸ filter_empty _)) fun ⟨e, he, h⟩ => h ▸
    (eq_empty_or_nonempty ((cell e).filter c.Agrees)).elim .inl fun ⟨x, hx⟩ => .inr
      ⟨outside (e.free ∩ c.free) x, by simp [inter_subset_left.trans he], Finset.ext fun y => by
        simp only [mem_filter, mem_cell, Agrees, outside, mem_inter, mem_free] at hx ⊢
        exact ⟨fun ⟨h₁, h₂⟩ i b hi => by cases he' : e i <;> cases hc' : c i <;> grind,
          fun hy => ⟨fun i b hi => hy i b (by grind), fun i b hi => hy i b (by grind)⟩⟩⟩

private theorem IsCell.fraction {d : PartialAssignment ι} {s : Finset (ι → Bool)}
    (h : IsCell d s) : CubeFraction (s.card / (2 : ℚ) ^ d.free.card) :=
  h.elim (fun h => .inl (by simp [h])) fun ⟨e, he, h⟩ =>
    let ⟨a, ha⟩ := Nat.exists_eq_add_of_le (card_le_card he)
    .inr ⟨a, by simp [h, ha, pow_add, ← div_div]⟩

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

attribute [local simp] mem_slice

/-- Adding a forbidden cell filters out the words in that cell. -/
theorem slice_insert (d c : PartialAssignment ι) (P : Finset (PartialAssignment ι)) :
    slice d (insert c P) = (slice d P).filter fun x => ¬c.Agrees x :=
  Finset.ext fun _ => by simp [and_comm, and_left_comm]

/-- Normalize the fraction of surviving words relative to the free coordinates. -/
@[expose] def ratio (d : PartialAssignment ι) (P : Finset (PartialAssignment ι)) : ℚ :=
  (slice d P).card * (2 : ℚ) ^ P.card / 2 ^ d.free.card

@[local simp]
private theorem slice_empty (d : PartialAssignment ι) : slice d ∅ = cell d :=
  Finset.ext fun _ => by simp

@[local simp]
private theorem ratio_empty (d : PartialAssignment ι) : ratio d ∅ = 1 := by
  simp [ratio]

/-- For every free coordinate there is a model realizing all forbidden bits on it. -/
@[expose] def NoSplit (d : PartialAssignment ι) (P : Finset (PartialAssignment ι)) : Prop :=
  ∀ i ∈ d.free, ∃ x ∈ slice d P, ∀ c ∈ P, ∀ b, c i = some b → x i = b

variable {P Q : Finset (PartialAssignment ι)} {d c : PartialAssignment ι}

/-- The no-split condition persists on deleting clauses. -/
theorem NoSplit.mono (h : NoSplit d P) (hQ : Q ⊆ P) : NoSplit d Q := fun i hi =>
  let ⟨x, hx, hc⟩ := h i hi
  ⟨x, mem_slice.mpr ⟨mem_models.mpr fun c hc' => mem_models.mp (mem_slice.mp hx).1 c (hQ hc'),
    (mem_slice.mp hx).2⟩, fun c hc' => hc c (hQ hc')⟩

/-- Flipping a bit away from the forbidden value preserves the other constraints. -/
private theorem NoSplit.update_mem (h : NoSplit d (insert c P)) {i : ι} {b : Bool}
    (hi : i ∈ d.free) (hb : c i = some b) {x : ι → Bool} (hx : x ∈ slice d P) (he : x i = b) :
    update x i (!b) ∈ slice d P := by
  obtain ⟨y, -, hy⟩ := h i hi
  clear h
  simp only [mem_slice, mem_models, Agrees] at hx ⊢
  exact ⟨fun r hr ha => hx.1 r hr fun j u hu => by
      by_cases j = i <;> grind [hy c (by simp) b hb, hy r (by simp [hr]) u, ha j u hu],
    fun j u hu => by grind [hx.2 j u hu]⟩

omit [Fintype ι] in
private theorem double_card_filter_le (s : Finset (ι → Bool)) (i : ι) (b : Bool)
    (h : ∀ x ∈ s, x i = b → update x i (!b) ∈ s) :
    2 * (s.filter fun x => x i = b).card ≤ s.card := by
  linarith [card_filter_add_card_filter_not (s := s) (fun x => x i = b),
    card_le_card_of_injOn (s := s.filter fun x => x i = b) (t := s.filter fun x => ¬x i = b)
      (fun x => update x i (!b))
      (fun x hx => mem_filter.mpr ⟨h x (mem_filter.mp hx).1 (mem_filter.mp hx).2, by simp⟩)
      fun x hx y hy he => funext fun j => by by_cases hj : j = i <;> grind [congrFun he j]]

/-- Each bit fixed by the new clause on a free coordinate of the slice
halves the upper bound on the number of models that it removes. -/
theorem NoSplit.filter_le (h : NoSplit d (insert c P)) :
    2 ^ sliceWidth d c * ((slice d P).filter c.Agrees).card ≤ (slice d P).card := by
  let part (s : Finset ι) := (slice d P).filter fun x => ∀ i ∈ s, ∀ b, c i = some b → x i = b
  suffices h' : ∀ s ⊆ d.free \ c.free, 2 ^ s.card * (part s).card ≤ (slice d P).card from
    (Nat.mul_le_mul_left _ (card_le_card (s := (slice d P).filter c.Agrees) fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1, fun i _ => (mem_filter.mp hx).2 i⟩)).trans
      (h' _ le_rfl)
  refine fun s => Finset.induction_on s (by simp [part]) fun i s hi ih hs => ?_
  obtain ⟨hd, hn⟩ := mem_sdiff.mp (hs (mem_insert_self ..))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mt mem_free.mpr hn)
  have he : part (insert i s) = (part s).filter fun x => x i = b := Finset.ext fun x => by
    simp [part, hb, -mem_slice, and_comm, and_left_comm, -Bool.forall_bool]
  rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
  exact (Nat.mul_le_mul_left _ (he ▸ double_card_filter_le _ i b fun x hx hxi =>
    mem_filter.mpr ⟨h.update_mem hd hb (mem_filter.mp hx).1 hxi, fun j hj => by
      rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact (mem_filter.mp hx).2 j hj⟩)).trans
    (ih ((subset_insert ..).trans hs))

-- If no coordinate allows branching, each nonempty forbidden cell has at least
-- two fixed free coordinates. Flipping either away from its pattern preserves
-- avoidance of the other cells, costing at most a quarter of the current models.
private theorem NoSplit.quarter (h : NoSplit d (insert c P))
    (hne : (slice d (insert c P)).Nonempty) :
    4 * ((slice d P).filter c.Agrees).card ≤ (slice d P).card := by
  rcases eq_empty_or_nonempty ((slice d P).filter c.Agrees) with ha | ⟨x, hx⟩
  · simp [ha]
  simp only [mem_filter, mem_slice] at hx
  have g {y} (hy : y ∈ slice d (insert c P)) : ∃ i ∈ d.free \ c.free, ∃ b, c i = some b ∧ y i ≠ b :=
    let ⟨i, b, hb, hi⟩ : ∃ i b, c i = some b ∧ y i ≠ b := by
      simpa [Agrees, -Bool.forall_bool, -Bool.exists_bool] using
        (mem_models.mp (mem_slice.mp hy).1) c (mem_insert_self ..)
    ⟨i, by simp [hb, show d i = none from Option.eq_none_iff_forall_ne_some.mpr fun a ha =>
      hi (((mem_slice.mp hy).2 i a ha).trans ((hx.1.2 i a ha).symm.trans (hx.2 i b hb)))],
      b, hb, hi⟩
  obtain ⟨i, hi, -, -, -⟩ := g hne.choose_spec
  obtain ⟨z, hz, hz'⟩ := h i (mem_sdiff.mp hi).1
  obtain ⟨j, hj, a, ha, hja⟩ := g hz
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (one_lt_card.mpr ⟨i, hi, j, hj, fun e => hja (e ▸ hz' c (by simp) a (e ▸ ha))⟩))).trans ?_
  exact h.filter_le

private theorem card_filter_rat {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℚ) + (s.filter fun x => ¬p x).card = s.card := by
  exact_mod_cast card_filter_add_card_filter_not (s := s) p

/-- A bound on the number of models removed gives a multiplicative lower
bound on the change in the normalized count. -/
theorem ratio_insert_lower (hc : c ∉ P) {w : ℕ}
    (hw : 2 ^ (w + 1) * ((slice d P).filter c.Agrees).card ≤ (slice d P).card) :
    (2 * (2 : ℚ) ^ w - 1) * ratio d P ≤ 2 ^ w * ratio d (insert c P) := by
  have hbad : 2 * (2 : ℚ) ^ w * ((slice d P).filter c.Agrees).card ≤ (slice d P).card := by
    exact_mod_cast pow_succ' 2 w ▸ hw
  simp only [ratio, card_insert_of_notMem hc, pow_succ, slice_insert]
  field_simp
  rw [← card_filter_rat (slice d P) c.Agrees] at hbad ⊢
  linarith

/-- Each remaining clause contributes a factor of at least `3/2` to the ratio. -/
theorem NoSplit.lower (h : NoSplit d P) (hne : (slice d P).Nonempty) :
    (3 / 2 : ℚ) ^ P.card ≤ ratio d P :=
  Finset.induction_on P (fun _ _ => by simp) (fun c P hc ih h hne => by
    rw [card_insert_of_notMem hc, pow_succ]
    linarith only [ih (h.mono (subset_insert ..))
      ((slice_insert d c P ▸ hne).mono (filter_subset ..)),
      ratio_insert_lower hc (w := 1) (h.quarter hne)]) h hne

private theorem cell_frac (d c : PartialAssignment ι) :
    CubeFraction ((cell d |>.filter c.Agrees).card / (2 : ℚ) ^ d.free.card) :=
  (IsCell.filter (d := d) (.inr ⟨d, Subset.rfl, rfl⟩) c).fraction

private theorem cell_filter_rat (d c : PartialAssignment ι) :
    ((cell d |>.filter c.Agrees).card : ℚ) + ((cell d).filter fun x => ¬c.Agrees x).card =
      2 ^ d.free.card := by
  simpa using card_filter_rat (cell d) c.Agrees

private theorem single_ratio (d c : PartialAssignment ι) :
    ratio d {c} = 2 * (1 - (cell d |>.filter c.Agrees).card / (2 : ℚ) ^ d.free.card) := by
  rw [ratio, card_singleton, pow_one, ← insert_empty_eq, slice_insert, slice_empty]
  field_simp
  linarith [cell_filter_rat d c]

private theorem pair_ratio (d c e : PartialAssignment ι) (hce : c ≠ e) :
    ratio d {c, e} = 4 * (1 - (cell d |>.filter c.Agrees).card / (2 : ℚ) ^ d.free.card -
      (cell d |>.filter e.Agrees).card / (2 : ℚ) ^ d.free.card +
      ((cell d).filter c.Agrees |>.filter e.Agrees).card / (2 : ℚ) ^ d.free.card) := by
  rw [ratio, card_pair hce, ← insert_empty_eq, slice_insert, slice_insert, slice_empty]
  field_simp
  linarith [cell_filter_rat d e,
    filter_comm c.Agrees (fun x => ¬e.Agrees x) (cell d) ▸
      card_filter_rat ((cell d).filter c.Agrees) e.Agrees,
    card_filter_rat ((cell d).filter fun x => ¬e.Agrees x) c.Agrees]

private theorem NoSplit.spectrum (h : NoSplit d P) (hne : (slice d P).Nonempty) :
    Spectrum (ratio d P) :=
  have hl := h.lower hne
  match hP : P.card with
  | 0 => card_eq_zero.mp hP ▸ ratio_empty d ▸ .inr (.inl (.inl rfl))
  | 1 => let ⟨c, hc⟩ := card_eq_one.mp hP
    hc ▸ spectrum_single (by simpa [hP, hc] using hl) (single_ratio d c) (cell_frac d c)
  | 2 => let ⟨c, e, hce, hce'⟩ := card_eq_two.mp hP
    hce' ▸ spectrum_pair (by linarith [show (3 / 2 : ℚ) ^ 2 ≤ ratio d {c, e} from hce' ▸ hP ▸ hl])
      (pair_ratio d c e hce) (cell_frac d c) (cell_frac d e)
      (((IsCell.filter (d := d) (.inr ⟨d, Subset.rfl, rfl⟩) c).filter e).fraction)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity))
      ((filter_comm c.Agrees e.Agrees (cell d)).symm ▸
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity))
  | _ + 3 => have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3 / 2) (show 3 ≤ P.card by omega)
    .inr (.inr ⟨by linarith, by linarith⟩)

-- Discard exactly one clause in a nonempty branch. Other newly satisfied
-- clauses may stay, so that the normalizing factor is unchanged.
private theorem slice_erase {i : ι} {a b : Bool} (hi : i ∈ d.free) (hc : c ∈ P)
    (ha : c i = some a) (hb : b ≠ a) :
    slice (update d i (some b)) (P.erase c) =
      (slice d P).filter fun x => x i = b := Finset.ext fun x => by
  simp only [mem_slice, mem_filter, mem_models, mem_erase,
    agrees_update_iff_of_eq_none (mem_free.mp hi)]
  grind [Agrees]

/-- Prove a property of counts and ratios by addition and the cases with no splitting bit. -/
theorem model_induction {M : ℕ → ℚ → Prop} (zero : M 0 0)
    (add : ∀ {m n : ℕ} {r s : ℚ}, 0 ≤ r → 0 ≤ s → M m r → M n s → M (m + n) (r + s))
    (leaf : ∀ {d P}, NoSplit (ι := ι) d P → (slice d P).Nonempty →
      M (slice d P).card (ratio d P))
    (P : Finset (PartialAssignment ι)) : M (models P).card (normalizedCount P) := by
  suffices h : ∀ d, M (slice d P).card (ratio d P) by
    simpa [ratio, slice, normalizedCount] using h empty
  refine P.strongInductionOn fun Q ih d => ?_
  if he : slice d Q = ∅ then simpa [ratio, he] using zero
  else if h : NoSplit d Q then exact leaf h (ne_empty_iff_nonempty.mp he)
  else
  unfold NoSplit at h
  push Not at h
  obtain ⟨i, hi, h⟩ := h
  let z (b : Bool) := ((slice d Q).filter fun x => x i = b).card
  have branch (b : Bool) : M (z b) (z b * ((2 : ℚ) ^ Q.card / 2 ^ d.free.card)) := by
    if hz : z b = 0 then simpa [hz] using zero else
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨c, hc, a, ha, hna⟩ := h x (mem_filter.mp hx).1
    simpa only [ratio, slice_erase hi hc ha ((mem_filter.mp hx).2 ▸ hna), free_update,
      mul_div_assoc, ← card_erase_add_one hc, ← card_erase_add_one hi, pow_succ,
      mul_div_mul_right _ _ (two_ne_zero : (2 : ℚ) ≠ 0)] using
      ih _ (erase_ssubset hc) (update d i (some b))
  rw [ratio, (by simpa [z] using (card_filter_add_card_filter_not (s := slice d Q)
    (fun x => x i = true)).symm : (slice d Q).card = z true + z false),
    Nat.cast_add, mul_div_assoc, add_mul]
  exact add (by positivity) (by positivity) (branch true) (branch false)

private theorem spectrum (P : Finset (PartialAssignment ι)) : Spectrum (normalizedCount P) :=
  model_induction (M := fun _ r => Spectrum r) (.inl rfl)
    (fun _ _ hr hs => hr.add hs) (fun h => h.spectrum) P

/-- Every nonempty complement has normalized count at least one. -/
theorem one_le_normalizedCount (h : (models P).Nonempty) : 1 ≤ normalizedCount P := by
  rcases spectrum P with h₀ | h₁
  · exact absurd h₀ (div_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr h)) (by positivity))
      (by positivity)).ne'
  · rcases spectrum_cases h₁ with _ | _ | ⟨_, -⟩ | ⟨_, -⟩ <;> linarith

/-- All positive normalized counts below the two-clause threshold. -/
theorem normalizedCount_lt (h : (models P).Nonempty) (h' : normalizedCount P < 9 / 4) :
    normalizedCount P = 1 ∨ normalizedCount P = 2 ∨
      ∃ a : ℕ, 2 ≤ a ∧ normalizedCount P = 2 - 2 / 2 ^ a :=
  ((spectrum P).resolve_left (by linarith [one_le_normalizedCount h])).resolve_right
    fun h => h'.not_ge h.1

/-- The normalized count of a family of forbidden subcubes cannot equal `51/16`. -/
theorem normalizedCount_ne_51_div_16 (P : Finset (PartialAssignment ι)) :
    normalizedCount P ≠ 51 / 16 := by
  rcases spectrum P with h | h <;> try linarith
  rcases spectrum_cases h with _ | _ | ⟨-, _⟩ | ⟨-, h⟩ <;> first | exact h | linarith

/-- When a bound on the signed weight holds on every further restriction, each
additional clause can at most double it by inclusion-exclusion. -/
theorem signedWeight_slice_union_le (d : PartialAssignment ι) (P A : Finset (PartialAssignment ι))
    {K : ℕ} (hA : ∀ e : PartialAssignment ι, e.free ⊆ d.free →
      Nat.signedWeight (slice e A).card ≤ K) :
    Nat.signedWeight (slice d (P ∪ A)).card ≤ 2 ^ P.card * K :=
  Finset.induction_on P (fun d hA => by simpa using hA d Subset.rfl) (fun c P hc ih d hA => by
    have hinner : Nat.signedWeight ((slice d (P ∪ A)).filter c.Agrees).card ≤ 2 ^ P.card * K := by
      rw [show (slice d (P ∪ A)).filter c.Agrees = ((cell d).filter c.Agrees) ∩ models (P ∪ A) from
        Finset.ext fun _ => by simp [and_assoc, and_comm]]
      exact (IsCell.filter (d := d) (.inr ⟨d, Subset.rfl, rfl⟩) c).elim (fun h => by simp [h])
        fun ⟨e, hf, h⟩ => (show ((cell d).filter c.Agrees) ∩ models (P ∪ A) = slice e (P ∪ A) from
          h ▸ Finset.ext fun _ => by simp [and_comm]) ▸ ih e fun f h' => hA f (h'.trans hf)
    rw [insert_union, (Nat.eq_sub_of_add_eq' (slice_insert d c (P ∪ A) ▸
      card_filter_add_card_filter_not (s := slice d (P ∪ A)) c.Agrees) :
      (slice d (insert c (P ∪ A))).card = _), card_insert_of_notMem hc, pow_succ, mul_two, add_mul]
    exact (Nat.signedWeight_sub_le ..).trans (Nat.add_le_add (ih d hA) hinner)) d hA

private theorem signedWeight_slice_le (d : PartialAssignment ι) (P : Finset (PartialAssignment ι)) :
    Nat.signedWeight (slice d P).card ≤ 2 ^ P.card := by
  simpa using signedWeight_slice_union_le d P ∅ (K := 1) fun e _ => by
    simpa using Nat.signedWeight_pow_le e.free.card

/-- The minimum number of signed powers of two needed to represent the model
count is at most the square of its normalized count. -/
theorem signedWeight_le_normalizedCount_sq (P : Finset (PartialAssignment ι)) :
    (Nat.signedWeight (models P).card : ℚ) ≤ normalizedCount P ^ 2 :=
  model_induction (M := fun m r => (Nat.signedWeight m : ℚ) ≤ r ^ 2) (by simp)
    (fun {m n _ _} hr hs hm hn => by linarith [mul_nonneg hr hs,
      (by exact_mod_cast Nat.signedWeight_add_le m n :
        (Nat.signedWeight (m + n) : ℚ) ≤ Nat.signedWeight m + Nat.signedWeight n)])
    (fun {d Q} hd hne =>
      ((by exact_mod_cast signedWeight_slice_le d Q : _ ≤ (2 : ℚ) ^ Q.card).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℚ) ≤ (3 / 2) ^ 2) _)).trans
        (pow_right_comm (3 / 2 : ℚ) Q.card 2 ▸ pow_le_pow_left₀ (by positivity) (hd.lower hne) 2)) P

/-- The number of runs of ones in the binary model count is bounded by the
square of the normalized count, even for overlapping forbidden cells. -/
theorem binaryRuns_le_normalizedCount_sq (P : Finset (PartialAssignment ι)) :
    (Nat.binaryRuns (models P).card : ℚ) ≤ normalizedCount P ^ 2 :=
  (Nat.cast_le.mpr (Nat.binaryRuns_le_signedWeight _)).trans
    (signedWeight_le_normalizedCount_sq P)

end Cslib.BitString.SubcubePartition
