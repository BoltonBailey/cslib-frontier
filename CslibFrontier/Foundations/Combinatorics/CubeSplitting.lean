/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Threshold crossings of separable unate forms on unit cubes of a grid

Let `F : ι → ℕ → ℝ` be a family of functions, each monotone or antitone, and consider the
separable form `s ↦ ∑ i, F i (s i)` on the grid `{0, …, m} ^ ι`. The **unit cubes** of the grid are
indexed by `q : ι → Fin m`, with vertices `q + z` for `z : ι → Bool`. The threshold `θ` **splits**
`q` if the form is `< θ` at one vertex and `≥ θ` at another (`CubeSplits`).

At most `m ^ |ι| - (m - 1) ^ |ι|` of the `m ^ |ι|` unit cubes are split
(`card_cubeSplits_le`). After reflecting the antitone coordinates, every form is monotone; then the
cube `q` is split only if the form is `< θ` at `q` and `≥ θ` at `q + 1`, so at most one cube on each
diagonal line `q, q + 1, q + 2, …` is split. Each line contains exactly one cube with a zero
coordinate, and there are `m ^ |ι| - (m - 1) ^ |ι|` of those. That a unate function changes value
at most once along a chain compatible with its orientation is classical
([Impagliazzo, Paturi and Saks, Lemma 2.1][ImpagliazzoPaturiSaks1997]); the count of split cubes is
Lemma 15 of Reitwiessner, *Depth-Two Threshold Circuits for Andreev's Function* (2026).

For arbitrary forms, orient each step in the increasing direction. At an interior grid point
with matching adjacent orientations in each coordinate, choose the incident cube for which the
point is a minimum if it reaches the threshold, or a maximum otherwise. The cube is unsplit.
Its common threshold bit and the orientations recover the point. This injection gives the
sign-run product bound below, original to this library.

## Main definitions

* `Cslib.Combinatorics.CubeSplits`: the threshold `θ` splits the unit cube `q`.

## Main results

* `Cslib.Combinatorics.card_cubeSplits_le_of_monotone`: the bound for monotone forms.
* `Cslib.Combinatorics.card_cubeSplits_le_of_signRuns`: the product bound for arbitrary weak signs.
* `Cslib.Combinatorics.card_cubeSplits_le`: the bound when each form is monotone or antitone.
-/

public section

namespace Cslib.Combinatorics

open Finset

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The threshold `θ` **splits** the unit cube `q : ι → Fin m` of the separable form
`s ↦ ∑ i, F i (s i)` if the form is below `θ` at some vertex `q + z` and at least `θ` at another
vertex `q + z'`, `z z' : ι → Bool`. -/
def CubeSplits (F : ι → ℕ → ℝ) (θ : ℝ) (q : ι → Fin m) : Prop :=
  ∃ z z' : ι → Bool, ∑ i, F i (q i + (z i).toNat) < θ ∧ θ ≤ ∑ i, F i (q i + (z' i).toNat)

noncomputable instance (F : ι → ℕ → ℝ) (θ : ℝ) (q : ι → Fin m) : Decidable (CubeSplits F θ q) :=
  Classical.propDecidable _

theorem cubeSplits_iff {F : ι → ℕ → ℝ} {θ : ℝ} {q : ι → Fin m} :
    CubeSplits F θ q ↔ ∃ z z' : ι → Bool,
      ∑ i, F i (q i + (z i).toNat) < θ ∧ θ ≤ ∑ i, F i (q i + (z' i).toNat) :=
  Iff.rfl

/-- For monotone forms, a split cube has its lowest vertex below `θ` and its highest vertex at
least `θ`. -/
theorem CubeSplits.lt_and_le_of_monotone {F : ι → ℕ → ℝ} (hF : ∀ i, Monotone (F i)) {θ : ℝ}
    {q : ι → Fin m} (h : CubeSplits F θ q) :
    ∑ i, F i (q i) < θ ∧ θ ≤ ∑ i, F i (q i + 1) := by
  obtain ⟨z, z', hz, hz'⟩ := h
  exact ⟨(sum_le_sum fun i _ => hF i (Nat.le_add_right _ _)).trans_lt hz,
    hz'.trans (sum_le_sum fun i _ => hF i (by cases z' i <;> simp))⟩

/-- For monotone forms, two split cubes on a common diagonal line coincide. -/
theorem CubeSplits.eq_zero_of_monotone {F : ι → ℕ → ℝ} (hF : ∀ i, Monotone (F i)) {θ : ℝ}
    {q q' : ι → Fin m} (h : CubeSplits F θ q) (h' : CubeSplits F θ q') {d : ℕ}
    (hd : ∀ i, (q' i : ℕ) = q i + d) : d = 0 := by
  by_contra hd0
  linarith [(h.lt_and_le_of_monotone hF).2, (h'.lt_and_le_of_monotone hF).1,
    sum_le_sum (s := univ) fun i _ => hF i (show (q i : ℕ) + 1 ≤ q' i by grind)]

/-- The number of `p : ι → Fin m` with a zero coordinate is `m ^ |ι| - (m - 1) ^ |ι|`. -/
theorem card_exists_val_eq_zero [DecidableEq ι] :
    #{p : ι → Fin m | ∃ i, (p i : ℕ) = 0} = m ^ Fintype.card ι - (m - 1) ^ Fintype.card ι := by
  classical
  have hne : #{t : Fin m | (t : ℕ) ≠ 0} = m - 1 := by
    rcases m with _ | m <;> simp [card_filter_not, Fin.val_eq_zero_iff, filter_eq']
  have hpi : (univ.filter fun p : ι → Fin m => ¬∃ i, (p i : ℕ) = 0) =
      Fintype.piFinset fun _ => univ.filter fun t : Fin m => (t : ℕ) ≠ 0 :=
    Finset.ext fun _ => by simp [Fintype.mem_piFinset]
  rw [card_filter_eq_sub, hpi, Fintype.card_piFinset, prod_const, card_univ, hne, card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- **Sign-run bound for split cubes.** Choose the weak sign of each increment, with either sign
permitted on a zero increment. If coordinate `i` has `r i` runs of equal signs among its `m + 1`
increments, it has `m + 1 - r i` pairs of equal adjacent signs. Their product lower-bounds the
number of unsplit cubes. This is an original extension of the unate bound. -/
theorem card_cubeSplits_le_of_signRuns [DecidableEq ι] (F : ι → ℕ → ℝ)
    (s : ι → Fin (m + 1) → Bool)
    (hs : ∀ i t, if s i t then F i t ≤ F i (t + 1) else F i (t + 1) ≤ F i t) (θ : ℝ) :
    #{q : ι → Fin (m + 1) | CubeSplits F θ q} ≤
      (m + 1) ^ Fintype.card ι - ∏ i, #{t : Fin m | s i t.castSucc = s i t.succ} := by
  classical
  let P := Fintype.piFinset fun i => univ.filter fun t : Fin m => s i t.castSucc = s i t.succ
  let pivot (p : ι → Fin m) := ∑ i, F i (p i + 1)
  let cell (p : ι → Fin m) (i : ι) : Fin (m + 1) :=
    if s i (p i).castSucc = decide (θ ≤ pivot p) then (p i).succ else (p i).castSucc
  have hval (p : ι → Fin m) (hp : p ∈ P) (z : ι → Bool) :
      θ ≤ ∑ i, F i (cell p i + (z i).toNat) ↔ θ ≤ pivot p := by
    have hstep (i : ι) : if θ ≤ pivot p then F i (p i + 1) ≤ F i (cell p i + (z i).toNat)
        else F i (cell p i + (z i).toNat) ≤ F i (p i + 1) := by
      have := hs i (p i).castSucc
      have := (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2 ▸ hs i (p i).succ
      by_cases h : θ ≤ pivot p <;> cases ha : s i (p i).castSucc <;> cases z i <;> simp_all [cell]
    by_cases h : θ ≤ pivot p
    · exact iff_of_true (h.trans (sum_le_sum fun i _ => by simpa [h] using hstep i)) h
    · exact iff_of_false
        (fun h' => h (h'.trans (sum_le_sum fun i _ => by simpa [h] using hstep i))) h
  have hmaps : ∀ p ∈ P, cell p ∈ univ.filter fun q => ¬CubeSplits F θ q :=
    fun p hp => mem_filter.mpr ⟨mem_univ _, fun ⟨z, z', hz, hz'⟩ =>
      (not_le.mpr hz) ((hval p hp z).2 ((hval p hp z').1 hz'))⟩
  have hinj : Set.InjOn cell ↑P := fun p hp p' hp' he => funext fun i => Fin.ext <| by
    have hbit : decide (θ ≤ pivot p) = decide (θ ≤ pivot p') := by
      rw [decide_eq_decide, ← hval p hp (fun _ => false), ← hval p' hp' (fun _ => false), he]
    have hcoord (q : ι → Fin m) (hq : q ∈ P) :
        (cell q i : ℕ) = q i + if s i (cell q i) = decide (θ ≤ pivot q) then 1 else 0 := by
      have := (mem_filter.mp (Fintype.mem_piFinset.mp hq i)).2
      by_cases h : s i (q i).castSucc = decide (θ ≤ pivot q) <;> simp [cell, ← this, h]
    have h1 := hcoord p hp
    rw [he, hbit] at h1
    exact Nat.add_right_cancel (h1.symm.trans (hcoord p' hp'))
  rw [card_filter_eq_sub, card_univ, Fintype.card_fun, Fintype.card_fin]
  refine Nat.sub_le_sub_left ?_ _
  simpa only [P, Fintype.card_piFinset] using card_le_card_of_injOn cell hmaps hinj

/-- **Split cubes of a unate separable form** (Lemma 15 of Reitwiessner's preprint): if every
`F i` is monotone or antitone, the threshold `θ` splits at most `m ^ |ι| - (m - 1) ^ |ι|` of the
`m ^ |ι|` unit cubes. -/
theorem card_cubeSplits_le [DecidableEq ι] (F : ι → ℕ → ℝ)
    (hF : ∀ i, Monotone (F i) ∨ Antitone (F i)) (θ : ℝ) :
    #{q : ι → Fin m | CubeSplits F θ q} ≤ m ^ Fintype.card ι - (m - 1) ^ Fintype.card ι := by
  classical
  rcases m with _ | m
  · rw [filter_eq_empty_iff.mpr fun q _ ⟨z, z', hz, hz'⟩ =>
      (isEmpty_or_nonempty ι).elim
        (fun _ => by simp only [univ_eq_empty, sum_empty] at hz hz'; linarith)
        fun ⟨i⟩ => (q i).elim0]
    simp
  · refine (card_cubeSplits_le_of_signRuns F (fun i _ => decide (Monotone (F i)))
        (fun i t => ?_) θ).trans_eq ?_
    · by_cases hi : Monotone (F i)
      · simpa [hi] using hi (Nat.le_succ _)
      · simpa [hi] using (hF i).resolve_left hi (Nat.le_succ _)
    · simp

/-- **Split cubes of a monotone separable form**: if every `F i` is monotone, the threshold `θ`
splits at most `m ^ |ι| - (m - 1) ^ |ι|` of the `m ^ |ι|` unit cubes. -/
theorem card_cubeSplits_le_of_monotone [DecidableEq ι] (F : ι → ℕ → ℝ) (hF : ∀ i, Monotone (F i))
    (θ : ℝ) :
    #{q : ι → Fin m | CubeSplits F θ q} ≤ m ^ Fintype.card ι - (m - 1) ^ Fintype.card ι :=
  card_cubeSplits_le F (fun i => Or.inl (hF i)) θ

end Cslib.Combinatorics
