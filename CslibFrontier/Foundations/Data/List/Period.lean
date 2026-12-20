/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/PeriodicityLemma.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.List.PeriodicityLemma

/-!
# Finite-Word Periodicity and Minimal Periods

Lightweight extensions of Mathlib's `List.HasPeriod` (`Mathlib.Data.List.PeriodicityLemma`),
providing computable decidability, `getElem` and letter-map characterizations, divisibility
closure, and the computable minimal positive period `Cslib.ForMathlib.List.minPeriod` shared across
Fine–Wilf sharpness (`FineWilfThueMorseMorseHedlundAndShirshov.FineWilf`), Knuth–Morris–Pratt
borders (`CslibFrontier.Algorithms.Lean.KMP.Basic`), critical factorizations
(`CslibFrontier.Foundations.Combinatorics.Words.CriticalFactorization`), and Two-Way string
matching (`CslibFrontier.Algorithms.Lean.TwoWayMatching`).

## Main definitions

* `Cslib.ForMathlib.List.instDecidableHasPeriod`: computable `Decidable (w.HasPeriod p)` instance
  via `w <+: w.take p ++ w`.
* `Cslib.ForMathlib.List.minPeriod`: minimal positive period of a nonempty list `w` (`0` when
  `w = []`).

## Main results

* `Cslib.ForMathlib.List.hasPeriod_iff_getElem`: `w.HasPeriod p` iff `w[i] = w[i + p]` for all
  `i + p < w.length`.
* `Cslib.ForMathlib.List.HasPeriod.of_dvd`: every multiple of a period of `w` is a period of `w`.
* `Cslib.ForMathlib.List.hasPeriod_map_iff`: invariance of `List.HasPeriod` under maps injective on
  letters of `w`.
* `Cslib.ForMathlib.List.minPeriod_pos`, `Cslib.ForMathlib.List.minPeriod_le_length`,
  `Cslib.ForMathlib.List.hasPeriod_minPeriod`, `Cslib.ForMathlib.List.minPeriod_le_of_hasPeriod`,
  `Cslib.ForMathlib.List.minPeriod_eq_iff`, `Cslib.ForMathlib.List.minPeriod_map`: core interface
  for `Cslib.ForMathlib.List.minPeriod`.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

universe u v

variable {α : Type u} {β : Type v}

/-- Computable decidability of `List.HasPeriod` via its self-overlap definition
`w <+: w.take p ++ w`. -/
instance instDecidableHasPeriod [DecidableEq α] (w : List α) (p : ℕ) :
    Decidable (w.HasPeriod p) :=
  inferInstanceAs (Decidable (w <+: w.take p ++ w))

/-- Index characterization of `List.HasPeriod`: `w.HasPeriod p` iff `w[i] = w[i + p]` whenever
`i + p < w.length`. -/
theorem hasPeriod_iff_getElem {w : List α} {p : ℕ} :
    w.HasPeriod p ↔ ∀ (i : ℕ) (hi : i + p < w.length), w[i]'(by omega) = w[i + p]'hi := by
  rw [hasPeriod_iff_getElem?]
  constructor
  · intro h i hi
    have heq := h i (by omega)
    rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem hi] at heq
    exact Option.some.inj heq
  · intro h i hi
    rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem (by omega)]
    exact congrArg some (h i (by omega))

/-- Every natural-number multiple of a period of `w` is also a period of `w`. -/
theorem HasPeriod.of_dvd {w : List α} {d p : ℕ} (hd : w.HasPeriod d) (hdvd : d ∣ p) :
    w.HasPeriod p := by
  obtain ⟨m, rfl⟩ := hdvd
  rw [hasPeriod_iff_getElem?]
  intro i hi
  rw [← hd.getElem?_mod d i w (by omega), ← hd.getElem?_mod d (i + d * m) w (by omega),
    Nat.add_mul_mod_self_left]

/-- `List.HasPeriod` is invariant under letter maps injective on the letters occurring in `w`. -/
theorem hasPeriod_map_iff {f : α → β} {w : List α}
    (hf : ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b) {p : ℕ} :
    (w.map f).HasPeriod p ↔ w.HasPeriod p := by
  rw [hasPeriod_iff_getElem, hasPeriod_iff_getElem]
  constructor
  · intro h i hi
    have heq := h i (by simpa only [length_map] using hi)
    simp only [getElem_map] at heq
    exact hf _ (getElem_mem (by omega)) _ (getElem_mem hi) heq
  · intro h i hi
    simp only [length_map] at hi
    simp only [getElem_map]
    exact congrArg f (h i hi)

/-- Minimal positive period of a nonempty word `w` (`0` when `w = []`). -/
def minPeriod [DecidableEq α] (w : List α) : ℕ :=
  match (List.range w.length).find? (fun k => decide (w.HasPeriod (k + 1))) with
  | some k => k + 1
  | none => 0

/-- The minimal period of the empty word is `0`. -/
@[simp]
theorem minPeriod_nil [DecidableEq α] : minPeriod ([] : List α) = 0 := by
  simp [minPeriod]

private theorem minPeriod_spec [DecidableEq α] {w : List α} (hw : w ≠ []) :
    0 < minPeriod w ∧ minPeriod w ≤ w.length ∧ w.HasPeriod (minPeriod w) ∧
      ∀ p, 0 < p → w.HasPeriod p → minPeriod w ≤ p := by
  have hlen : 0 < w.length := length_pos_iff.mpr hw
  cases hfind : (List.range w.length).find? (fun k => decide (w.HasPeriod (k + 1))) with
  | none =>
    have hnone := find?_range_eq_none.mp hfind (w.length - 1) (by omega)
    have hper : w.HasPeriod (w.length - 1 + 1) := hasPeriod_of_length_le w _ (by omega)
    simp [hper] at hnone
  | some k =>
    obtain ⟨hper, hmem, hmin⟩ := find?_range_eq_some.mp hfind
    have hklt : k < w.length := mem_range.mp hmem
    have hval : minPeriod w = k + 1 := by simp [minPeriod, hfind]
    rw [hval]
    refine ⟨by omega, by omega, of_decide_eq_true hper, fun p hp hwp => ?_⟩
    by_contra hlt
    have hnot := hmin (p - 1) (by omega)
    have hwp' : w.HasPeriod (p - 1 + 1) := by rwa [Nat.sub_add_cancel hp]
    simp [hwp'] at hnot

/-- The minimal global period of a nonempty word is positive. -/
theorem minPeriod_pos [DecidableEq α] {w : List α} (hw : w ≠ []) :
    0 < minPeriod w :=
  (minPeriod_spec hw).1

/-- The minimal global period never exceeds the word's length. -/
theorem minPeriod_le_length [DecidableEq α] (w : List α) :
    minPeriod w ≤ w.length := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · exact (minPeriod_spec hw).2.1

/-- Every word has its minimal global period as a period. -/
theorem hasPeriod_minPeriod [DecidableEq α] (w : List α) :
    w.HasPeriod (minPeriod w) := by
  rcases eq_or_ne w [] with rfl | hw
  · exact hasPeriod_empty _
  · exact (minPeriod_spec hw).2.2.1

/-- `minPeriod w` is at most every positive period of `w`. -/
theorem minPeriod_le_of_hasPeriod [DecidableEq α] {w : List α} {p : ℕ}
    (hp : 0 < p) (hper : w.HasPeriod p) :
    minPeriod w ≤ p := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · exact (minPeriod_spec hw).2.2.2 p hp hper

/-- Characterization of `minPeriod w = p` for nonempty `w`. -/
theorem minPeriod_eq_iff [DecidableEq α] {w : List α} (hw : w ≠ []) {p : ℕ} :
    minPeriod w = p ↔
      0 < p ∧ w.HasPeriod p ∧ ∀ q, 0 < q → w.HasPeriod q → p ≤ q := by
  constructor
  · rintro rfl
    exact ⟨minPeriod_pos hw, hasPeriod_minPeriod w,
      fun q hq hper => minPeriod_le_of_hasPeriod hq hper⟩
  · rintro ⟨hp, hper, hmin⟩
    exact Nat.le_antisymm (minPeriod_le_of_hasPeriod hp hper)
      (hmin _ (minPeriod_pos hw) (hasPeriod_minPeriod w))

/-- `Cslib.ForMathlib.List.minPeriod` is invariant under letter maps injective on the letters of
`w`. -/
theorem minPeriod_map [DecidableEq α] [DecidableEq β] {f : α → β} {w : List α}
    (hf : ∀ a ∈ w, ∀ b ∈ w, f a = f b → a = b) :
    minPeriod (w.map f) = minPeriod w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · have hwf : w.map f ≠ [] := by simpa using hw
    rw [minPeriod_eq_iff hwf]
    refine ⟨minPeriod_pos hw, (hasPeriod_map_iff hf).mpr (hasPeriod_minPeriod w),
      fun q hq hper => minPeriod_le_of_hasPeriod hq ((hasPeriod_map_iff hf).mp hper)⟩

end Cslib.ForMathlib.List
