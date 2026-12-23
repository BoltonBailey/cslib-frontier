/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Sensitivity
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.Hamming

/-!
# Hamming adjacency and group privacy

Datasets are maps `x : ι → X` assigning a row to each index. Two datasets are Hamming-adjacent
(`HammingAdjacent`) when they differ in at most one row, the neighbor relation of
[GhoshRoughgardenSundararajan2012, §2.1]. For finite `ι` this is `hammingDist x y ≤ 1`
(`hammingAdjacent_iff_hammingDist_le_one`).

Group privacy: a mechanism that is `(ε, δ)`-private for Hamming adjacency is
`(k ε, ∑ i < k, exp (i ε) · δ)`-private for datasets at Hamming distance at most `k`
(`DifferentiallyPrivate.hammingDist_le`). For `δ = 0` this is `(k ε, 0)`
(`DifferentiallyPrivate.hammingDist_le_of_pure`), the Hamming-distance form of
[DworkRoth2014, Theorem 2.2], which is stated for `ℓ₁` distance between histograms; for `0 ≤ ε`
the additive term is at most `k exp ((k - 1) ε) δ` (`DifferentiallyPrivate.hammingDist_le'`), the
bound in the footnote to that theorem. The proof walks along a chain of adjacent datasets.

`DifferentiallyPrivate.pi`: if every respondent applies an `(ε, 0)`-private local randomizer to
their own row independently, the joint mechanism is `(ε, 0)`-private for Hamming adjacency.

`sensitivity_sInf_hammingDist` and `sensitivity_average_unit` (together with the bounded-range
variant `sensitivity_average_of_abs_sub_le`) give the Hamming-adjacency sensitivity examples of
[Vadhan2016, §1.5, p. 8]: distance to a nonempty set `H` has sensitivity at most `1`, and the
empirical average of a `[0, 1]`-valued row predicate over a nonempty dataset of size `n` has
sensitivity at most `1 / n`.

## Main definitions

* `Cslib.Privacy.HammingAdjacent`: datasets differing in at most one row.
* `Cslib.Privacy.padDataset`: embed a dataset `κ → X` into `ι → X` along `κ ↪ ι` with filler `w₀`.

## Main results

* `Cslib.Privacy.hammingAdjacent_padDataset`, `Cslib.Privacy.hammingDist_padDataset_le`:
  dataset padding preserves `HammingAdjacent` and stays within Hamming distance `|κ|` of the filler.
* `Cslib.Privacy.DifferentiallyPrivate.hammingDist_le`,
  `Cslib.Privacy.DifferentiallyPrivate.hammingDist_le_of_pure`,
  `Cslib.Privacy.DifferentiallyPrivate.hammingDist_le'`: group privacy.
* `Cslib.Privacy.DifferentiallyPrivate.pi`: products of local randomizers.
* `Cslib.Privacy.sensitivity_sInf_hammingDist`: distance to a nonempty set has sensitivity `≤ 1`.
* `Cslib.Privacy.sensitivity_average_of_abs_sub_le`, `Cslib.Privacy.sensitivity_average_unit`:
  empirical averages have sensitivity `≤ B / n` (and `≤ 1 / n` for `[0, 1]`-valued functions).

## References

* [DworkRoth2014]
* [GhoshRoughgardenSundararajan2012]
* [Vadhan2016]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

universe u v

section Hamming

variable {ι : Type*} {X : Type*}

/-- Two datasets are Hamming-adjacent when they differ in at most one row. -/
@[expose] def HammingAdjacent (x y : ι → X) : Prop := {i | x i ≠ y i}.Subsingleton

/-- For finitely many rows, Hamming adjacency is Hamming distance at most one. -/
theorem hammingAdjacent_iff_hammingDist_le_one [Fintype ι] [DecidableEq X] {x y : ι → X} :
    HammingAdjacent x y ↔ hammingDist x y ≤ 1 := by
  classical
  rw [hammingDist, Finset.card_le_one, HammingAdjacent, Set.Subsingleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

/-- Every dataset is Hamming-adjacent to itself. -/
@[refl] theorem HammingAdjacent.refl (x : ι → X) : HammingAdjacent x x := by
  intro i hi; exact absurd rfl hi

/-- Hamming adjacency is symmetric. -/
theorem HammingAdjacent.symm {x y : ι → X} (h : HammingAdjacent x y) : HammingAdjacent y x :=
  fun _ hi _ hj => h (Ne.symm hi) (Ne.symm hj)

/-- Changing one row gives a Hamming-adjacent dataset. -/
theorem hammingAdjacent_update [DecidableEq ι] (x : ι → X) (i : ι) (a : X) :
    HammingAdjacent x (Function.update x i a) := by
  intro j hj k hk
  by_contra hne
  rcases eq_or_ne j i with rfl | hji
  · exact hk (Function.update_of_ne (Ne.symm hne) _ _).symm
  · exact hj (Function.update_of_ne hji _ _).symm

/-- Two Hamming-adjacent datasets agree on every coordinate other than one where they differ. -/
theorem HammingAdjacent.eq_of_ne {x y : ι → X} (h : HammingAdjacent x y) {i j : ι}
    (hi : x i ≠ y i) (hji : j ≠ i) : x j = y j :=
  by_contra fun hj => hji (h hj hi)

/-- A Hamming-adjacent dataset is obtained by changing any row in which it differs. -/
theorem HammingAdjacent.eq_update [DecidableEq ι] {x y : ι → X} (h : HammingAdjacent x y)
    {i : ι} (hi : x i ≠ y i) : y = Function.update x i (y i) := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · rw [Function.update_of_ne hji, (h.eq_of_ne hi hji).symm]

/-- A pair at Hamming distance at most `k + 1` passes through a dataset at distance at most `k`
from the first and adjacent to the second. -/
theorem exists_hammingDist_le_and_hammingAdjacent [Fintype ι] [DecidableEq X] {k : ℕ}
    {x y : ι → X} (h : hammingDist x y ≤ k + 1) :
    ∃ z, hammingDist x z ≤ k ∧ HammingAdjacent z y := by
  classical
  by_cases hxy : x = y
  · exact ⟨x, by simp [hxy], hxy ▸ HammingAdjacent.refl x⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨Function.update y i (x i), ?_, (hammingAdjacent_update y i (x i)).symm⟩
  have hsub : (Finset.univ.filter fun j => x j ≠ Function.update y i (x i) j) ⊆
      (Finset.univ.filter fun j => x j ≠ y j).erase i := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
    rcases eq_or_ne j i with rfl | hji
    · simp at hj
    · rw [Function.update_of_ne hji] at hj
      exact ⟨hji, hj⟩
  have := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (by simpa using hi))
  unfold hammingDist at h ⊢
  omega

end Hamming

section Sensitivity

variable {ι : Type*} {X : Type*}

/-- **Distance to a nonempty set** ([Vadhan2016, §1.5, p. 8]): for a nonempty set
`H : Set (ι → X)`, `x ↦ inf_{z ∈ H} hammingDist x z` has sensitivity at most `1` under
`HammingAdjacent`. -/
theorem sensitivity_sInf_hammingDist [Fintype ι] [DecidableEq X] {H : Set (ι → X)}
    (hH : H.Nonempty) :
    Sensitivity HammingAdjacent
      (fun x => ((sInf ((fun z => hammingDist x z) '' H) : ℕ) : ℝ)) 1 := by
  have hstep : ∀ ⦃x y : ι → X⦄, HammingAdjacent x y →
      ((sInf ((fun z => hammingDist x z) '' H) : ℕ) : ℝ) -
        ((sInf ((fun z => hammingDist y z) '' H) : ℕ) : ℝ) ≤ 1 := by
    intro x y hxy
    obtain ⟨z, hzH, hz⟩ := Nat.sInf_mem (hH.image (fun z => hammingDist y z))
    dsimp only at hz
    have hnat : sInf ((fun w => hammingDist x w) '' H) ≤
        1 + sInf ((fun w => hammingDist y w) '' H) := by
      calc sInf ((fun w => hammingDist x w) '' H)
          ≤ hammingDist x z := Nat.sInf_le ⟨z, hzH, rfl⟩
        _ ≤ hammingDist x y + hammingDist y z := hammingDist_triangle x y z
        _ ≤ 1 + sInf ((fun w => hammingDist y w) '' H) := by
          rw [← hz]
          exact Nat.add_le_add_right (hammingAdjacent_iff_hammingDist_le_one.mp hxy) _
    have hR : ((sInf ((fun w => hammingDist x w) '' H) : ℕ) : ℝ) ≤
        1 + ((sInf ((fun w => hammingDist y w) '' H) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  intro x y hxy
  exact abs_sub_le_iff.mpr ⟨hstep hxy, hstep hxy.symm⟩

/-- **Statistical / linear query sensitivity** ([Vadhan2016, §1.5, p. 8]): if `f : X → ℝ` has
pointwise oscillation at most `B` (`|f a - f b| ≤ B`), then the empirical average over a nonempty
finite dataset of size `n` has sensitivity at most `B / n` under `HammingAdjacent`. -/
theorem sensitivity_average_of_abs_sub_le [Fintype ι] [Nonempty ι] {f : X → ℝ} {B : ℝ}
    (hf : ∀ a b, |f a - f b| ≤ B) :
    Sensitivity HammingAdjacent (fun x : ι → X => (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i))
      (B / Fintype.card ι) := by
  intro x y hxy
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hxeqy : x = y
  · subst hxeqy
    simp only [sub_self, abs_zero]
    have hB : 0 ≤ B := (abs_nonneg (f (x (Classical.arbitrary ι)) -
      f (x (Classical.arbitrary ι)))).trans (hf _ _)
    exact div_nonneg hB hcard_pos.le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxeqy
  have hsum : ∑ j, f (x j) - ∑ j, f (y j) = f (x i) - f (y i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj
      rw [hxy.eq_of_ne hi hj, sub_self]
    · simp
  rw [← mul_sub, hsum, abs_mul, abs_inv, abs_of_pos hcard_pos, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hf (x i) (y i)) hcard_pos.le

/-- **Unit-range statistical query** ([Vadhan2016, §1.5, p. 8]): for `f : X → ℝ` taking values in
`[0, 1]`, the empirical average over a nonempty finite dataset of size `n` has sensitivity at most
`1 / n` under `HammingAdjacent`. -/
theorem sensitivity_average_unit [Fintype ι] [Nonempty ι] {f : X → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    Sensitivity HammingAdjacent (fun x : ι → X => (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x i))
      (1 / Fintype.card ι) :=
  sensitivity_average_of_abs_sub_le fun a b => by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hf0 a, hf1 a, hf0 b, hf1 b]

end Sensitivity

namespace DifferentiallyPrivate

variable {R : Type v} {ι X : Type*} [Fintype ι] [DecidableEq X] {M : (ι → X) → PMF R} {ε : ℝ}
  {δ : ℝ≥0∞}

/-- Group privacy: an `(ε, δ)`-private mechanism for Hamming adjacency is
`(k ε, ∑ i < k, exp (i ε) · δ)`-private for datasets at Hamming distance at most `k`. -/
theorem hammingDist_le (h : DifferentiallyPrivate HammingAdjacent M ε δ) (k : ℕ) :
    DifferentiallyPrivate (fun x y => hammingDist x y ≤ k) M (k * ε)
      (∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε)) * δ) :=
  h.dist_le (fun _ _ hxy => hammingDist_eq_zero.mp hxy)
    (fun _ _ _ hxy => exists_hammingDist_le_and_hammingAdjacent hxy) k

/-- Group privacy for pure privacy: an `(ε, 0)`-private mechanism for Hamming adjacency is
`(k ε, 0)`-private for datasets at Hamming distance at most `k` (the Hamming-distance form of
[DworkRoth2014, Theorem 2.2]). -/
theorem hammingDist_le_of_pure (h : DifferentiallyPrivate HammingAdjacent M ε 0) (k : ℕ) :
    DifferentiallyPrivate (fun x y => hammingDist x y ≤ k) M (k * ε) 0 :=
  h.dist_le_of_pure (fun _ _ hxy => hammingDist_eq_zero.mp hxy)
    (fun _ _ _ hxy => exists_hammingDist_le_and_hammingAdjacent hxy) k

/-- Group privacy with the additive term `k exp ((k - 1) ε) δ` of the footnote to
[DworkRoth2014, Theorem 2.2], for `0 ≤ ε`. -/
theorem hammingDist_le' (h : DifferentiallyPrivate HammingAdjacent M ε δ) (hε : 0 ≤ ε) (k : ℕ) :
    DifferentiallyPrivate (fun x y => hammingDist x y ≤ k) M (k * ε)
      (k * ENNReal.ofReal (Real.exp ((k - 1 : ℕ) * ε)) * δ) :=
  h.dist_le' (fun _ _ hxy => hammingDist_eq_zero.mp hxy)
    (fun _ _ _ hxy => exists_hammingDist_le_and_hammingAdjacent hxy) hε k

end DifferentiallyPrivate

/-- Products of local randomizers: if each respondent's randomizer `M i` is `(ε, 0)`-private
against arbitrary changes of its own input, the mechanism applying all of them independently is
`(ε, 0)`-private for Hamming adjacency. -/
theorem DifferentiallyPrivate.pi {ι X Y : Type*} [Fintype ι] [Finite Y]
    {M : ι → X → PMF Y} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, DifferentiallyPrivate (fun _ _ => True) (M i) ε 0) :
    DifferentiallyPrivate HammingAdjacent (fun x => Probability.PMF.pi fun i => M i (x i)) ε 0 := by
  classical
  refine DifferentiallyPrivate.of_apply_le fun x y hxy r => ?_
  simp only [Probability.PMF.pi_apply]
  by_cases hxy' : x = y
  · subst hxy'
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy'
  have hrest : ∀ j ∈ Finset.univ.erase i, M j (x j) (r j) = M j (y j) (r j) := fun j hj => by
    rw [hxy.eq_of_ne hi (Finset.ne_of_mem_erase hj)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_congr rfl hrest, ← mul_assoc]
  gcongr
  exact DifferentiallyPrivate.iff_apply_le.mp (h i) trivial (r i)

section PadDataset

variable {κ ι X : Type*}

/-- Embed a dataset `y : κ → X` into `ι → X` along an injection `pos : κ ↪ ι`, filling all
remaining coordinates with `w₀`. -/
@[expose] noncomputable def padDataset (pos : κ ↪ ι) (w₀ : X) (y : κ → X) : ι → X :=
  Function.extend pos y (fun _ => w₀)

@[simp]
theorem padDataset_apply (pos : κ ↪ ι) (w₀ : X) (y : κ → X) (k : κ) :
    padDataset pos w₀ y (pos k) = y k :=
  pos.injective.extend_apply y (fun _ => w₀) k

theorem padDataset_apply_of_notMem_range (pos : κ ↪ ι) (w₀ : X) (y : κ → X)
    {i : ι} (hi : i ∉ Set.range pos) : padDataset pos w₀ y i = w₀ :=
  Function.extend_apply' y (fun _ => w₀) i hi

/-- Padding along an embedding `pos : κ ↪ ι` preserves `HammingAdjacent`. -/
theorem hammingAdjacent_padDataset (pos : κ ↪ ι) (w₀ : X) {y y' : κ → X}
    (hyy' : HammingAdjacent y y') :
    HammingAdjacent (padDataset pos w₀ y) (padDataset pos w₀ y') := by
  intro i₁ hi₁ i₂ hi₂
  have hmem (i : ι) (hi : padDataset pos w₀ y i ≠ padDataset pos w₀ y' i) :
      ∃ k, pos k = i ∧ y k ≠ y' k := by
    by_cases h : i ∈ Set.range pos
    · obtain ⟨k, rfl⟩ := h
      exact ⟨k, rfl, by simpa only [padDataset_apply] using hi⟩
    · exact absurd (by simp [padDataset_apply_of_notMem_range, h]) hi
  obtain ⟨k₁, rfl, hk₁⟩ := hmem i₁ hi₁
  obtain ⟨k₂, rfl, hk₂⟩ := hmem i₂ hi₂
  exact congrArg pos (hyy' hk₁ hk₂)

/-- A dataset padded along `pos : κ ↪ ι` with filler `w₀` lies within Hamming distance `|κ|` of
the constant `w₀` dataset. -/
theorem hammingDist_padDataset_le [Fintype κ] [Fintype ι] [DecidableEq X]
    (pos : κ ↪ ι) (w₀ : X) (y : κ → X) :
    hammingDist (padDataset pos w₀ y) (fun _ => w₀) ≤ Fintype.card κ := by
  classical
  unfold hammingDist
  calc (Finset.univ.filter fun i => padDataset pos w₀ y i ≠ w₀).card
      ≤ (Finset.univ.map pos).card := Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map] at hi ⊢
        by_contra hnot
        exact hi (padDataset_apply_of_notMem_range pos w₀ y (by simpa [Set.mem_range] using hnot))
    _ = Fintype.card κ := by simp

end PadDataset

end Cslib.Privacy
