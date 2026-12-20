/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.Primitive
public import Mathlib.Data.Finset.Card

/-!
# Lyndon's theorems on conjugate words

The word-level results of [Mateescu and Salomaa, Section 2.2][MateescuSalomaa1997Intro], often
called Lyndon's theorems:

* **Theorem 2.1**: if `xy = yz` with `x ≠ ε`, then `x = uv`, `y = (uv)ᵏu`, and `z = vu`.
* **Theorem 2.2** (commuting words) is
  `Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root`.
* **Theorem 2.3**: a word `w` has exactly `|w|` distinct conjugates iff it is primitive.

Conjugacy is Mathlib's rotation relation `List.IsRotated` (`w = xy` and `v = yx`, empty factors
allowed, so `ε` is its own conjugate), and primitivity is `Cslib.Combinatorics.Words.IsPrimitive`.

## Main definitions

* `Cslib.Combinatorics.Words.conjugates`: the finite set of conjugates of `w`.

## Main results

* `Cslib.Combinatorics.Words.exists_of_append_eq_append`: Theorem 2.1.
* `Cslib.Combinatorics.Words.mem_conjugates`: `v` is in `conjugates w` iff `w ~r v`.
* `Cslib.Combinatorics.Words.isPrimitive_iff_card_conjugates`: Theorem 2.3.

## References

* [A. Mateescu and A. Salomaa, *Formal Languages: an Introduction and a Synopsis*, Handbook of
  Formal Languages, Vol. 1, Ch. 1][MateescuSalomaa1997Intro]
-/

public section

namespace Cslib.Combinatorics.Words

variable {α : Type*}

/-- **Theorem 2.1** [MateescuSalomaa1997Intro, p. 13]: if `xy = yz` and `x ≠ ε`, then there are
words `u`, `v` and `k ≥ 0` with `x = uv`, `y = (uv)ᵏu`, and `z = vu`. The Handbook also writes
`y = u(vu)ᵏ`, which is the same word by associativity. -/
theorem exists_of_append_eq_append {x y z : List α} (hx : x ≠ []) (h : x ++ y = y ++ z) :
    ∃ u v : List α, ∃ k : ℕ, x = u ++ v ∧ y = wordPow (u ++ v) k ++ u ∧ z = v ++ u := by
  induction hn : y.length using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases List.append_eq_append_iff.mp h with ⟨a, hy, hy'⟩ | ⟨c, hxc, hz⟩
    · -- `y = x a = a z`, so `x a = a z` with `|a| < |y|`.
      have hlt : a.length < n := by
        rw [← hn, hy, List.length_append]
        have := List.length_pos_iff.mpr hx
        omega
      obtain ⟨u, v, k, rfl, rfl, rfl⟩ := ih _ hlt (hy.symm.trans hy') rfl
      refine ⟨u, v, k + 1, rfl, ?_, rfl⟩
      rw [hy, wordPow_succ']
      simp only [List.append_assoc]
    · exact ⟨y, c, 0, hxc, by simp [wordPow_zero], hz⟩

open Classical in
/-- The conjugates `w.rotate k` of `w`. The range has at least one index, so `[]` is its own
conjugate, as in the Handbook's definition with empty factors (p. 11). -/
noncomputable def conjugates (w : List α) : Finset (List α) :=
  (Finset.range (max w.length 1)).image w.rotate

/-- The conjugates of `w` are exactly the rotations of `w`. -/
theorem mem_conjugates {w v : List α} : v ∈ conjugates w ↔ w ~r v := by
  classical
  rw [conjugates, Finset.mem_image, List.isRotated_iff_mod]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rcases Nat.eq_zero_or_pos w.length with h | h
    · exact ⟨0, by omega, by rw [List.length_eq_zero_iff.mp h]; rfl⟩
    · exact ⟨n, by omega, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    rcases hn.lt_or_eq with hn | rfl
    · exact ⟨n, by omega, rfl⟩
    · exact ⟨0, by omega, by rw [List.rotate_zero, List.rotate_length]⟩

/-- The empty word is its only conjugate. -/
theorem conjugates_nil : conjugates ([] : List α) = {[]} := by
  classical
  simp [conjugates]

/-- A nonempty word has at most `|w|` distinct conjugates. -/
theorem card_conjugates_le {w : List α} (hw : w ≠ []) : (conjugates w).card ≤ w.length := by
  have := List.length_pos_iff.mpr hw
  classical
  calc (conjugates w).card ≤ (Finset.range (max w.length 1)).card := Finset.card_image_le
    _ = w.length := by rw [Finset.card_range]; omega

/-- **Theorem 2.3** [MateescuSalomaa1997Intro, p. 14]: a word `w` has exactly `|w|` different
conjugates iff `w` is primitive. At `w = ε` both sides are false. -/
theorem isPrimitive_iff_card_conjugates {w : List α} :
    IsPrimitive w ↔ (conjugates w).card = w.length := by
  classical
  by_cases hw : w = []
  · subst hw
    simp [IsPrimitive, conjugates_nil]
  have hn := List.length_pos_iff.mpr hw
  rw [conjugates, show max w.length 1 = w.length by omega]
  trans Set.InjOn w.rotate (Finset.range w.length)
  swap
  · rw [← Finset.card_image_iff, Finset.card_range]
  refine ⟨fun hp i hi j hj hij => ?_, fun hinj => ⟨hn, fun k hk0 hkl hk => ?_⟩⟩
  · simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    -- Two equal rotations differ by a rotation fixing `w`.
    have key (i j : ℕ) (hij : i < j) (hj : j < w.length) (h : w.rotate i = w.rotate j) :
        False :=
      hp.2 (j - i) (by omega) (by omega) (List.rotate_eq_rotate.mp (by
        rw [List.rotate_rotate, Nat.sub_add_cancel hij.le]; exact h.symm))
    rcases Nat.lt_trichotomy i j with h | h | h
    exacts [(key i j h hj hij).elim, h, (key j i h hi hij.symm).elim]
  · have := hinj (by simpa using hkl) (by simpa using hn) (hk.trans w.rotate_zero.symm)
    omega

end Cslib.Combinatorics.Words
