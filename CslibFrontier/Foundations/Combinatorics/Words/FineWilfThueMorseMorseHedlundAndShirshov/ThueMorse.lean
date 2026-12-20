/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.Power
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Fin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Thue–Morse–Prouhet Word, Equal Power Sums, and Thue's Ternary Square-Free Word

Strictly zero-`Real`, zero-`Complex`, and completely computable combinatorics on infinite words:
basic infinite-word slice infrastructure together with the classical theorems of E. Prouhet
(1851), A. Thue (1906/1912), and M. Morse (1921). Finite word powers `wordPow` live in
`CslibFrontier.Foundations.Combinatorics.Words.Power`.

## Main definitions

* `Cslib.Combinatorics.Words.wordSlice`: contiguous factor `w[start .. start + len - 1]` of an
  infinite word `w : ℕ → α`.
* `Cslib.Combinatorics.Words.IsInfWordFactor`: predicate asserting that `u : List α` occurs as a
  contiguous factor of `w : ℕ → α`.
* `Cslib.Combinatorics.Words.thueMorse`: computable Prouhet–Thue–Morse infinite binary word
  defined via the parity of the binary popcount.
* `Cslib.Combinatorics.Words.thueTernary`: computable Thue–Hall–Arshon infinite ternary
  square-free word encoding consecutive transitions of `thueMorse`.

## Main results

* `Cslib.Combinatorics.Words.thueMorse_recurrence`: binary recurrence and complement-duplication.
* `Cslib.Combinatorics.Words.prouhet_thueMorse_power_sums`: Prouhet–Tarry–Escott equal power sums
  for all `k < m` and the exact signed difference `(-1)^m * m! * 2^(m * (m - 1) / 2) ≠ 0`
  at `k = m`.
* `Cslib.Combinatorics.Words.thueMorse_overlapFree_and_cubeFree`: overlap-freeness and
  cube-freeness of `thueMorse`.
* `Cslib.Combinatorics.Words.binary_square_threshold_four`: every binary word of length `≥ 4`
  contains a nonempty square, whereas `[false, true, false]` of length `3` is square-free.
* `Cslib.Combinatorics.Words.thueTernary_surjective_and_squareFree`: surjectivity onto `Fin 3`
  and complete square-freeness of `thueTernary`.

## Implementation notes

* Helper lemmas for `wordSlice` (`wordSlice_length`, `wordSlice_getElem`, `wordSlice_getElem?`,
  `wordSlice_take`, `wordSlice_drop`, `wordSlice_succ`, `wordSlice_two`, `wordSlice_ext`,
  `isInfWordFactor_of_infix_wordSlice`) are provided as clean normal forms reused across the
  Morse–Hedlund, Fibonacci, and Shirshov sub-modules.
* In `thueMorse_no_overlap_step`, odd-period overlaps at either starting parity reduce by shifting
  odd starts by `+1` to a single even-start contradiction lemma (`thueMorse_no_odd_overlap_even`).

## References

* E. Prouhet, *Mémoire sur quelques relations entre les puissances des nombres*, *C. R. Acad.
  Sci. Paris* 33 (1851)
* A. Thue, *Über unendliche Zeichenreihen*, *Norske Vid. Selsk. Skr.* (1906), and *Über die
  gegenseitige Lage gleicher Teile gewisser Zeichenreihen*, *Norske Vid. Selsk. Skr.* (1912)
* M. Morse, *Recurrent geodesics on a surface of negative curvature*, *Trans. AMS* 22 (1921)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.Words

open scoped BigOperators

universe u

section WordSlices

variable {α : Type u}

/-- Contiguous factor `w[start .. start + len - 1]` of an infinite word `w : ℕ → α`. -/
@[expose] def wordSlice (w : ℕ → α) (start len : ℕ) : List α :=
  (List.range len).map fun j => w (start + j)

/-- Predicate asserting that `u : List α` occurs as a contiguous factor of `w : ℕ → α`. -/
@[expose] def IsInfWordFactor (w : ℕ → α) (u : List α) : Prop :=
  ∃ start : ℕ, wordSlice w start u.length = u

/-- Length of a contiguous slice of an infinite word. -/
theorem wordSlice_length (w : ℕ → α) (start len : ℕ) :
    (wordSlice w start len).length = len := by
  simp [wordSlice]

/-- Indexing into a contiguous slice of an infinite word. -/
theorem wordSlice_getElem (w : ℕ → α) (start len i : ℕ) (hi : i < len) :
    (wordSlice w start len)[i]'(by rw [wordSlice_length]; exact hi) = w (start + i) := by
  simp [wordSlice]

/-- Optional indexing into a contiguous slice of an infinite word. -/
theorem wordSlice_getElem? (w : ℕ → α) (start len i : ℕ) (hi : i < len) :
    (wordSlice w start len)[i]? = some (w (start + i)) := by
  simp [wordSlice, hi]

/-- Taking a prefix of a contiguous slice yields a shorter slice at the same start. -/
theorem wordSlice_take (w : ℕ → α) (start k n : ℕ) (hkn : k ≤ n) :
    (wordSlice w start n).take k = wordSlice w start k := by
  simp only [wordSlice, ← List.map_take, List.take_range, Nat.min_eq_left hkn]

/-- Dropping `k` elements from a contiguous slice shifts the starting position by `k`. -/
theorem wordSlice_drop (w : ℕ → α) (start k n : ℕ) :
    (wordSlice w start (k + n)).drop k = wordSlice w (start + k) n := by
  refine List.ext_getElem (by simp [wordSlice_length]) fun j hj₁ hj₂ => ?_
  rw [wordSlice_length] at hj₂
  rw [List.getElem_drop, wordSlice_getElem w start (k + n) (k + j) (by omega),
    wordSlice_getElem w (start + k) n j hj₂, Nat.add_assoc]

/-- Extending a contiguous slice by one position appends the next letter. -/
theorem wordSlice_succ (w : ℕ → α) (start len : ℕ) :
    wordSlice w start (len + 1) = wordSlice w start len ++ [w (start + len)] := by
  simp [wordSlice, List.range_succ]

/-- Explicit length-2 slice formula. -/
theorem wordSlice_two (w : ℕ → α) (start : ℕ) :
    wordSlice w start 2 = [w start, w (start + 1)] := by
  simp [wordSlice, List.range_succ]

/-- Extensionality for contiguous slices of an infinite word. -/
theorem wordSlice_ext {w : ℕ → α} {i j n : ℕ}
    (h : ∀ t : ℕ, t < n → w (i + t) = w (j + t)) :
    wordSlice w i n = wordSlice w j n := by
  refine List.ext_getElem (by simp [wordSlice]) fun t ht₁ _ => ?_
  rw [wordSlice_length] at ht₁
  rw [wordSlice_getElem w i n t ht₁, wordSlice_getElem w j n t ht₁]
  exact h t ht₁

/-- Extracting a single letter equation from an equality `wordSlice w start len = u`. -/
theorem wordSlice_eq_getElem_of_eq {w : ℕ → α} {start len : ℕ} {u : List α}
    (h : wordSlice w start len = u) {i : ℕ} (hi : i < len) (hiu : i < u.length) :
    w (start + i) = u[i] := by
  have hg := congrArg (fun l : List α => l[i]?) h
  rw [wordSlice_getElem? w start len i hi, List.getElem?_eq_getElem hiu] at hg
  exact Option.some.inj hg

/-- Any infix of a prefix slice `wordSlice w 0 N` is a factor of `w`. -/
theorem isInfWordFactor_of_infix_wordSlice {w : ℕ → α} {N : ℕ} {v : List α}
    (hinf : v <:+: wordSlice w 0 N) : IsInfWordFactor w v := by
  rcases hinf with ⟨s, t, hst⟩
  refine ⟨s.length, ?_⟩
  refine List.ext_getElem (by simp [wordSlice_length]) fun j hj₁ _ => ?_
  rw [wordSlice_length] at hj₁
  rw [wordSlice_getElem w s.length _ j hj₁]
  have hlt : s.length + j < N := by
    have := congrArg List.length hst
    simp only [List.length_append, wordSlice_length] at this
    omega
  have hget := wordSlice_eq_getElem_of_eq hst.symm hlt (by rw [hst, wordSlice_length]; exact hlt)
  rw [zero_add] at hget
  rw [hget]
  have hge : s.length ≤ s.length + j := Nat.le_add_right _ _
  have hsub : s.length + j - s.length = j := Nat.add_sub_cancel_left _ _
  simp only [List.append_assoc, List.getElem_append_right hge, hsub, List.getElem_append_left hj₁]

end WordSlices

/-- Computable Prouhet–Thue–Morse infinite binary word: parity of the binary popcount of `n`. -/
@[expose] def thueMorse (n : ℕ) : Bool :=
  decide (((Finset.range n).filter fun b => n.testBit b).card % 2 = 1)

/-- Computable Thue–Hall–Arshon infinite ternary square-free word, encoding consecutive transitions
of `thueMorse` (`01 ↦ 0`, `00/11 ↦ 1`, `10 ↦ 2`). -/
@[expose] def thueTernary (n : ℕ) : Fin 3 :=
  match thueMorse n, thueMorse (n + 1) with
  | false, true => 0
  | false, false => 1
  | true, true => 1
  | true, false => 2

private theorem lt_of_testBit_eq_true {n b : ℕ} (h : n.testBit b = true) : b < n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

private theorem thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  unfold thueMorse
  congr 3
  refine Finset.card_bij (fun b _ => b - 1) ?_ ?_ ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨_, hbit⟩
    cases b with
    | zero => simp [Nat.testBit_zero] at hbit
    | succ k =>
      have hk : n.testBit k = true := by
        simpa [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)] using hbit
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_testBit_eq_true hk), hk⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (Finset.mem_filter.mp hb₁).right
    have h2 := (Finset.mem_filter.mp hb₂).right
    cases b₁ with
    | zero => simp [Nat.testBit_zero] at h1
    | succ k₁ =>
      cases b₂ with
      | zero => simp [Nat.testBit_zero] at h2
      | succ k₂ =>
        simp at heq
        omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hbit⟩
    have hbit' : (2 * n).testBit (k + 1) = true := by
      simpa [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)] using hbit
    exact ⟨k + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_testBit_eq_true hbit'), hbit'⟩, rfl⟩

private theorem thueMorse_two_mul_add_one (n : ℕ) :
    thueMorse (2 * n + 1) = !(thueMorse n) := by
  have hcard : ((Finset.range (2 * n + 1)).filter fun b => (2 * n + 1).testBit b).card =
      ((Finset.range n).filter fun b => n.testBit b).card + 1 := by
    have hsplit : ((Finset.range (2 * n + 1)).filter fun b => (2 * n + 1).testBit b) =
        insert 0 (((Finset.range n).filter fun b => n.testBit b).image (· + 1)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases b with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        have hbit_eq : (2 * n + 1).testBit (k + 1) = n.testBit k := by
          rw [Nat.testBit_succ]
          have : (2 * n + 1) / 2 = n := by omega
          rw [this]
        rw [hbit_eq]
        constructor
        · rintro ⟨_, hk⟩
          exact Or.inr ⟨k, ⟨lt_of_testBit_eq_true hk, hk⟩, rfl⟩
        · rintro (h0 | ⟨k', ⟨_, hk'⟩, heq⟩)
          · omega
          · have : k' = k := by omega
            subst this
            exact ⟨lt_of_testBit_eq_true (by rwa [hbit_eq]), hk'⟩
    rw [hsplit, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Nat.succ_injective]
  unfold thueMorse
  rw [hcard]
  rcases Nat.mod_two_eq_zero_or_one
      ((Finset.range n).filter fun b => n.testBit b).card with h0 | h1
  · simp [Nat.add_mod, h0]
  · simp [Nat.add_mod, h1]

private theorem thueMorse_two_pow_add :
    ∀ (m n : ℕ), n < 2 ^ m → thueMorse (2 ^ m + n) = !(thueMorse n)
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    decide
  | m + 1, n, hn => by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : k < 2 ^ m := by omega
      have heq : 2 ^ (m + 1) + 2 * k = 2 * (2 ^ m + k) := by
        rw [hpow]
        ring
      rw [heq, thueMorse_two_mul, thueMorse_two_mul, thueMorse_two_pow_add m k hk]
    · have hk : k < 2 ^ m := by omega
      have heq : 2 ^ (m + 1) + (2 * k + 1) = 2 * (2 ^ m + k) + 1 := by
        rw [hpow]
        ring
      rw [heq, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one,
        thueMorse_two_pow_add m k hk]

/-- Defining binary recurrence and complement-duplication of `thueMorse`. -/
theorem thueMorse_recurrence :
    thueMorse 0 = false ∧
      (∀ n : ℕ, thueMorse (2 * n) = thueMorse n) ∧
      (∀ n : ℕ, thueMorse (2 * n + 1) = !(thueMorse n)) ∧
      ∀ m n : ℕ, n < 2 ^ m → thueMorse (2 ^ m + n) = !(thueMorse n) :=
  ⟨by decide, thueMorse_two_mul, thueMorse_two_mul_add_one, thueMorse_two_pow_add⟩

/-! ### Prouhet–Tarry–Escott Equal Power Sums -/

private def prouhetDiff (m k : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (2 ^ m), (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k

private theorem prouhetDiff_eq_sub (m k : ℕ) :
    prouhetDiff m k =
      (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ k) -
      ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ k := by
  unfold prouhetDiff
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m)) (fun n => thueMorse n = false)]
  have h1 : (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false),
      (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k) =
      ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ k :=
    Finset.sum_congr rfl fun n hn => by
      have hf : thueMorse n = false := (Finset.mem_filter.mp hn).right
      simp [hf]
  have hfilt : (Finset.range (2 ^ m)).filter (fun n => ¬ thueMorse n = false) =
      (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true) := by
    ext n
    simp
  have h2 : (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true),
      (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k) =
      - ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have ht : thueMorse n = true := (Finset.mem_filter.mp hn).right
    simp [ht]
  rw [h1, hfilt, h2, sub_eq_add_neg]

private theorem prouhetDiff_succ (m k : ℕ) :
    prouhetDiff (m + 1) k =
      - ∑ j ∈ Finset.range k, (k.choose j : ℤ) * (2 ^ m : ℤ) ^ (k - j) * prouhetDiff m j := by
  unfold prouhetDiff
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  rw [hpow, Finset.sum_range_add]
  have hshift : (∑ n ∈ Finset.range (2 ^ m),
      (if thueMorse (2 ^ m + n) then (-1 : ℤ) else 1) * ((2 ^ m + n : ℕ) : ℤ) ^ k) =
      ∑ n ∈ Finset.range (2 ^ m),
        -((if thueMorse n then (-1 : ℤ) else 1) * ((n : ℤ) + (2 ^ m : ℤ)) ^ k) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [thueMorse_two_pow_add m n (Finset.mem_range.mp hn)]
    have hcast : ((2 ^ m + n : ℕ) : ℤ) = (n : ℤ) + (2 ^ m : ℤ) := by
      push_cast
      ring
    rw [hcast]
    cases thueMorse n <;> simp
  rw [hshift, ← Finset.sum_add_distrib]
  -- Expand `(n + 2 ^ m) ^ k` by the binomial theorem and cancel the leading `n ^ k` term.
  have hexpand : ∀ n ∈ Finset.range (2 ^ m),
      (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k +
        -((if thueMorse n then (-1 : ℤ) else 1) * ((n : ℤ) + (2 ^ m : ℤ)) ^ k) =
      - ∑ j ∈ Finset.range k,
          (k.choose j : ℤ) * (2 ^ m : ℤ) ^ (k - j) *
            ((if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ j) := fun n _ => by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      mul_one, mul_one, mul_add]
    have hsub : (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k +
        -((if thueMorse n then (-1 : ℤ) else 1) *
          (∑ j ∈ Finset.range k, (n : ℤ) ^ j * (2 ^ m : ℤ) ^ (k - j) * (k.choose j : ℤ)) +
          (if thueMorse n then (-1 : ℤ) else 1) * (n : ℤ) ^ k) =
        - ∑ j ∈ Finset.range k,
            (if thueMorse n then (-1 : ℤ) else 1) *
              ((n : ℤ) ^ j * (2 ^ m : ℤ) ^ (k - j) * (k.choose j : ℤ)) := by
      rw [Finset.mul_sum]
      ring
    rw [hsub]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]

private theorem prouhetDiff_spec :
    ∀ m : ℕ, (∀ k : ℕ, k < m → prouhetDiff m k = 0) ∧
      prouhetDiff m m = (-1 : ℤ) ^ m * (m.factorial : ℤ) * (2 : ℤ) ^ (m * (m - 1) / 2)
  | 0 => ⟨fun _ hk => by omega, by unfold prouhetDiff; decide⟩
  | m + 1 => by
    obtain ⟨ih_lt, ih_eq⟩ := prouhetDiff_spec m
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [prouhetDiff_succ]
      have h0 : ∑ j ∈ Finset.range k, (k.choose j : ℤ) * (2 ^ m : ℤ) ^ (k - j) *
          prouhetDiff m j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [ih_lt j (by have := Finset.mem_range.mp hj; omega), mul_zero]
      rw [h0, neg_zero]
    · rw [prouhetDiff_succ, Finset.sum_range_succ]
      have h0 : ∑ j ∈ Finset.range m, ((m + 1).choose j : ℤ) * (2 ^ m : ℤ) ^ (m + 1 - j) *
          prouhetDiff m j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [ih_lt j (Finset.mem_range.mp hj), mul_zero]
      rw [h0, zero_add, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, ih_eq]
      have hexp : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        cases m with
        | zero => rfl
        | succ t =>
          have h1 : (t + 1 + 1) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
          rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.add_sub_cancel, ← hexp, pow_add]
      push_cast
      ring

/-- **Prouhet–Tarry–Escott equal power sums (Prouhet 1851):** partitioning `Finset.range (2 ^ m)`
by `thueMorse` yields identical `k`-th power sums for every `k < m`, and fails strictly at `k = m`
with exact signed difference `(-1) ^ m * m! * 2 ^ (m * (m - 1) / 2) ≠ 0`. -/
theorem prouhet_thueMorse_power_sums (m : ℕ) :
    (∀ k : ℕ, k < m →
      (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), n ^ k) =
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), n ^ k) ∧
      ((∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ m) -
          ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ m) =
        (-1 : ℤ) ^ m * (m.factorial : ℤ) * (2 : ℤ) ^ (m * (m - 1) / 2) ∧
      (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), n ^ m) ≠
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), n ^ m := by
  obtain ⟨hlt, heq⟩ := prouhetDiff_spec m
  refine ⟨fun k hk => ?_, ?_, fun hbad => ?_⟩
  · have h0 := hlt k hk
    rw [prouhetDiff_eq_sub, sub_eq_zero] at h0
    exact_mod_cast h0
  · rw [← prouhetDiff_eq_sub]
    exact heq
  · have hcast : (∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = false), (n : ℤ) ^ m) =
        ∑ n ∈ (Finset.range (2 ^ m)).filter (fun n => thueMorse n = true), (n : ℤ) ^ m := by
      exact_mod_cast hbad
    have h0 : prouhetDiff m m = 0 := by
      rw [prouhetDiff_eq_sub, hcast, sub_self]
    rw [heq] at h0
    have hne : (-1 : ℤ) ^ m * (m.factorial : ℤ) * (2 : ℤ) ^ (m * (m - 1) / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero m (by decide))
        (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))) (pow_ne_zero _ (by decide))
    exact hne h0

/-! ### Overlap-Freeness, Binary Square Threshold, and Thue's Ternary Square-Free Word -/

private theorem thueMorse_two_mul_ne (k : ℕ) : thueMorse (2 * k) ≠ thueMorse (2 * k + 1) := by
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one]
  cases thueMorse k <;> decide

private theorem thueMorse_no_three_eq (i : ℕ) :
    ¬ (thueMorse i = thueMorse (i + 1) ∧ thueMorse (i + 1) = thueMorse (i + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact thueMorse_two_mul_ne k h1
  · have he1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have he2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [he1, he2] at h2
    exact thueMorse_two_mul_ne (k + 1) h2

/-- Matching a pair of consecutive letters `(2 * m, 2 * m + 1)` across an odd shift `2 * q + 1`
forces `thueMorse (m + q) = thueMorse (m + q + 1)`. -/
private theorem thueMorse_eq_of_odd_shift_pair {m q : ℕ}
    (ha : thueMorse (2 * m) = thueMorse (2 * (m + q) + 1))
    (hb : thueMorse (2 * m + 1) = thueMorse (2 * (m + q + 1))) :
    thueMorse (m + q) = thueMorse (m + q + 1) := by
  rw [thueMorse_two_mul, thueMorse_two_mul_add_one] at ha
  rw [thueMorse_two_mul_add_one, thueMorse_two_mul] at hb
  cases hm : thueMorse m <;> simp [hm] at ha hb <;> exact ha.trans hb.symm

/-- No odd-period overlap (`p = 2 * q + 1 ≥ 3`) can start at an even position `2 * k`. -/
private theorem thueMorse_no_odd_overlap_even {q k : ℕ} (hq : 1 ≤ q)
    (hov : ∀ j : ℕ, j ≤ 2 * q →
      thueMorse (2 * k + j) = thueMorse (2 * k + (2 * q + 1) + j)) : False := by
  by_cases hq1 : q = 1
  · subst hq1
    have h0 : thueMorse (2 * k) = thueMorse (2 * (k + 1) + 1) := by
      simpa [Nat.mul_add] using hov 0 (by omega)
    have h1 : thueMorse (2 * k + 1) = thueMorse (2 * (k + 2)) := by
      have h := hov 1 (by omega)
      have ha : 2 * k + (2 * 1 + 1) + 1 = 2 * (k + 2) := by omega
      rwa [ha] at h
    have h2 : thueMorse (2 * (k + 1)) = thueMorse (2 * (k + 2) + 1) := by
      have h := hov 2 (by omega)
      have ha : 2 * k + 2 = 2 * (k + 1) := by omega
      have hb : 2 * k + (2 * 1 + 1) + 2 = 2 * (k + 2) + 1 := by omega
      rwa [ha, hb] at h
    rw [thueMorse_two_mul, thueMorse_two_mul_add_one] at h0 h2
    rw [thueMorse_two_mul_add_one, thueMorse_two_mul] at h1
    cases ht : thueMorse k <;> cases h1' : thueMorse (k + 1) <;>
      cases h2' : thueMorse (k + 2) <;>
      simp [ht, h1', h2'] at h0 h1 h2
  · have hq2 : 2 ≤ q := by omega
    have h0 : thueMorse (2 * k) = thueMorse (2 * (k + q) + 1) := by
      have h := hov 0 (by omega)
      have ha : 2 * k + (2 * q + 1) + 0 = 2 * (k + q) + 1 := by omega
      rwa [Nat.add_zero, ha] at h
    have h1 : thueMorse (2 * k + 1) = thueMorse (2 * (k + q + 1)) := by
      have h := hov 1 (by omega)
      have ha : 2 * k + (2 * q + 1) + 1 = 2 * (k + q + 1) := by omega
      rwa [ha] at h
    have h2 : thueMorse (2 * (k + 1)) = thueMorse (2 * (k + 1 + q) + 1) := by
      have h := hov 2 (by omega)
      have ha : 2 * k + 2 = 2 * (k + 1) := by omega
      have hb : 2 * k + (2 * q + 1) + 2 = 2 * (k + 1 + q) + 1 := by omega
      rwa [ha, hb] at h
    have h3 : thueMorse (2 * (k + 1) + 1) = thueMorse (2 * (k + 1 + q + 1)) := by
      have h := hov 3 (by omega)
      have ha : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
      have hb : 2 * k + (2 * q + 1) + 3 = 2 * (k + 1 + q + 1) := by omega
      rwa [ha, hb] at h
    have eq1 := thueMorse_eq_of_odd_shift_pair h0 h1
    have eq2 := thueMorse_eq_of_odd_shift_pair h2 h3
    have hcomm : k + 1 + q = k + q + 1 := by omega
    rw [hcomm] at eq2
    exact thueMorse_no_three_eq (k + q) ⟨eq1, eq2⟩

private theorem thueMorse_no_overlap_step :
    ∀ p : ℕ, 1 ≤ p → ∀ i : ℕ, ¬ ∀ j : ℕ, j ≤ p → thueMorse (i + j) = thueMorse (i + p + j) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp i hov
    rcases Nat.even_or_odd' p with ⟨q, rfl | rfl⟩
    · -- Even period `p = 2 * q`: decimate by 2 and apply the strong induction hypothesis.
      have hq : 1 ≤ q := by omega
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · refine ih q (by omega) hq k fun r hr => ?_
        have h := hov (2 * r) (by omega)
        have h1 : 2 * k + 2 * r = 2 * (k + r) := by ring
        have h2 : 2 * k + 2 * q + 2 * r = 2 * (k + q + r) := by ring
        rw [h1, h2, thueMorse_two_mul, thueMorse_two_mul] at h
        exact h
      · refine ih q (by omega) hq k fun r hr => ?_
        have h := hov (2 * r) (by omega)
        have h1 : 2 * k + 1 + 2 * r = 2 * (k + r) + 1 := by ring
        have h2 : 2 * k + 1 + 2 * q + 2 * r = 2 * (k + q + r) + 1 := by ring
        rw [h1, h2, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at h
        exact Bool.not_inj h
    · -- Odd period `p = 2 * q + 1`: `q = 0` gives three equal bits; `q ≥ 1` reduces to even start.
      by_cases hq0 : q = 0
      · subst hq0
        exact thueMorse_no_three_eq i ⟨hov 0 (by omega), hov 1 (by omega)⟩
      · have hq1 : 1 ≤ q := by omega
        rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
        · exact thueMorse_no_odd_overlap_even hq1 fun j hj => hov j (by omega)
        · refine thueMorse_no_odd_overlap_even (q := q) (k := k + 1) hq1 fun j hj => ?_
          have h := hov (j + 1) (by omega)
          have h1 : 2 * k + 1 + (j + 1) = 2 * (k + 1) + j := by omega
          have h2 : 2 * k + 1 + (2 * q + 1) + (j + 1) = 2 * (k + 1) + (2 * q + 1) + j := by omega
          rwa [h1, h2] at h

/-- **Thue's overlap-freeness and cube-freeness theorem (Thue 1912):** `thueMorse` contains no
contiguous overlap `[c] ++ u ++ [c] ++ u ++ [c]`, and hence no nonempty contiguous cube
`u ++ u ++ u` (`u ≠ []`). -/
theorem thueMorse_overlapFree_and_cubeFree :
    (∀ (c : Bool) (u : List Bool), ¬ IsInfWordFactor thueMorse ([c] ++ u ++ [c] ++ u ++ [c])) ∧
      ∀ u : List Bool, u ≠ [] → ¬ IsInfWordFactor thueMorse (u ++ u ++ u) := by
  have hov : ∀ (c : Bool) (u : List Bool),
      ¬ IsInfWordFactor thueMorse ([c] ++ u ++ [c] ++ u ++ [c]) := by
    rintro c u ⟨start, hslice⟩
    set p := u.length + 1
    refine thueMorse_no_overlap_step p (by omega) start fun j hj => ?_
    set w := [c] ++ u ++ [c] ++ u ++ [c]
    have hw_len : w.length = 2 * p + 1 := by
      simp [w, p]
      omega
    have hj1 : j < w.length := by omega
    have hj2 : p + j < w.length := by omega
    have hget : ∀ (k : ℕ) (hk : k < w.length), thueMorse (start + k) = w[k] := fun k hk =>
      wordSlice_eq_getElem_of_eq hslice hk hk
    have heq_w : w[j] = w[p + j] := by
      have hw_alt : w = (c :: u) ++ ((c :: u) ++ [c]) := by simp [w]
      have hlen_cu : (c :: u).length = p := by simp [p]
      have h1 : w[j]? = w[p + j]? := by
        rw [hw_alt]
        by_cases hjp : j < p
        · rw [List.getElem?_append_left (by omega : j < (c :: u).length),
            List.getElem?_append_right (by omega : (c :: u).length ≤ p + j),
            hlen_cu, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by omega : j < (c :: u).length)]
        · have hj_eq : j = p := by omega
          subst hj_eq
          rw [List.getElem?_append_right (by omega : (c :: u).length ≤ p), hlen_cu, Nat.sub_self,
            List.getElem?_append_left (by omega : 0 < (c :: u).length), List.getElem?_cons_zero,
            List.getElem?_append_right (by omega : (c :: u).length ≤ p + p), hlen_cu,
            Nat.add_sub_cancel_left,
            List.getElem?_append_right (by omega : (c :: u).length ≤ p), hlen_cu, Nat.sub_self,
            List.getElem?_cons_zero]
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at h1
      exact Option.some.inj h1
    rw [hget j hj1, Nat.add_assoc, hget (p + j) hj2]
    exact heq_w
  refine ⟨hov, fun u hu ⟨start, hslice⟩ => ?_⟩
  cases u with
  | nil => exact hu rfl
  | cons c u' =>
    refine hov c u' ⟨start, ?_⟩
    have htake := congrArg (List.take (([c] ++ u' ++ [c] ++ u' ++ [c]).length)) hslice
    have hle : ([c] ++ u' ++ [c] ++ u' ++ [c]).length ≤
        ((c :: u') ++ (c :: u') ++ (c :: u')).length := by simp
    have hlhs : (wordSlice thueMorse start ((c :: u') ++ (c :: u') ++ (c :: u')).length).take
        ([c] ++ u' ++ [c] ++ u' ++ [c]).length =
        wordSlice thueMorse start ([c] ++ u' ++ [c] ++ u' ++ [c]).length :=
      wordSlice_take thueMorse start _ _ hle
    have hrhs : ((c :: u') ++ (c :: u') ++ (c :: u')).take ([c] ++ u' ++ [c] ++ u' ++ [c]).length =
        [c] ++ u' ++ [c] ++ u' ++ [c] := by
      have heq : (c :: u') ++ (c :: u') ++ (c :: u') = ([c] ++ u' ++ [c] ++ u' ++ [c]) ++ u' := by
        simp [List.append_assoc]
      rw [heq, List.take_left]
    rw [hlhs, hrhs] at htake
    exact htake

/-- **Binary unavoidable-square threshold (`4` vs. `3`):** every binary word `w : List Bool` with
`4 ≤ w.length` contains a nonempty contiguous square `u ++ u` (`(u ++ u) <:+: w`), whereas
`[false, true, false]` of length `3` contains no nonempty square factor. -/
theorem binary_square_threshold_four :
    (∀ w : List Bool, 4 ≤ w.length → ∃ u : List Bool, u ≠ [] ∧ (u ++ u) <:+: w) ∧
      ([false, true, false] : List Bool).length = 3 ∧
      ∀ u : List Bool, u ≠ [] → ¬ ((u ++ u) <:+: ([false, true, false] : List Bool)) := by
  refine ⟨fun w hw => ?_, rfl, fun u hu hinf => ?_⟩
  · match w with
    | a :: b :: c :: d :: rest =>
      cases a <;> cases b <;> cases c <;> cases d
      · exact ⟨[false], by decide, [], false :: false :: rest, rfl⟩
      · exact ⟨[false], by decide, [], false :: true :: rest, rfl⟩
      · exact ⟨[false], by decide, [], true :: false :: rest, rfl⟩
      · exact ⟨[false], by decide, [], true :: true :: rest, rfl⟩
      · exact ⟨[false], by decide, [false, true], rest, rfl⟩
      · exact ⟨[false, true], by decide, [], rest, rfl⟩
      · exact ⟨[true], by decide, [false], false :: rest, rfl⟩
      · exact ⟨[true], by decide, [false], true :: rest, rfl⟩
      · exact ⟨[false], by decide, [true], false :: rest, rfl⟩
      · exact ⟨[false], by decide, [true], true :: rest, rfl⟩
      · exact ⟨[true, false], by decide, [], rest, rfl⟩
      · exact ⟨[true], by decide, [true, false], rest, rfl⟩
      · exact ⟨[true], by decide, [], false :: false :: rest, rfl⟩
      · exact ⟨[true], by decide, [], false :: true :: rest, rfl⟩
      · exact ⟨[true], by decide, [], true :: false :: rest, rfl⟩
      · exact ⟨[true], by decide, [], true :: true :: rest, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] => simp at hw
  · rcases hinf with ⟨s, t, hst⟩
    have hlen : (u ++ u).length ≤ 3 := by
      have := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega
    have hu1 : u.length = 1 := by
      have : u.length ≠ 0 := fun h => hu (List.eq_nil_of_length_eq_zero h)
      simp at hlen
      omega
    match u with
    | [x] =>
      cases x <;> cases s with
      | nil => simp at hst
      | cons a s' =>
        cases s' with
        | nil => simp at hst
        | cons b s'' =>
          have := congrArg List.length hst
          simp at this
          omega
    | [] | _ :: _ :: _ => simp at hu1

/-- **Thue's infinite ternary square-free word theorem (Thue 1906/1912):** `thueTernary : ℕ → Fin 3`
is surjective onto `Fin 3` and contains NO nonempty contiguous square `u ++ u` anywhere. -/
theorem thueTernary_surjective_and_squareFree :
    Function.Surjective thueTernary ∧
      ∀ u : List (Fin 3), u ≠ [] → ¬ IsInfWordFactor thueTernary (u ++ u) := by
  refine ⟨fun x => ?_, fun u hu ⟨start, hslice⟩ => ?_⟩
  · fin_cases x
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · -- A square `u ++ u` of period `p` in `thueTernary` telescopes to an overlap in `thueMorse`.
    set p := u.length
    have hp : 1 ≤ p := Nat.pos_of_ne_zero fun h => hu (List.eq_nil_of_length_eq_zero h)
    have hper : ∀ k : ℕ, k < p → thueTernary (start + k) = thueTernary (start + p + k) := by
      intro k hk
      have h1 := wordSlice_eq_getElem_of_eq hslice (i := k) (by simp; omega) (by simp; omega)
      have h2 := wordSlice_eq_getElem_of_eq hslice (i := p + k)
        (by simp [p]; omega) (by simp [p]; omega)
      rw [h1, Nat.add_assoc, h2, List.getElem_append_left hk, List.getElem_append_right (by omega)]
      congr 1
      omega
    let s : ℕ → ℕ := fun n => if thueMorse n then 0 else 1
    have hs_step : ∀ n : ℕ, (thueTernary n).val + s n = 1 + s (n + 1) := fun n => by
      unfold thueTernary
      dsimp only [s]
      cases thueMorse n <;> cases thueMorse (n + 1) <;> decide
    have htele : ∀ k : ℕ, k ≤ p →
        s (start + k) + s (start + p) = s (start + p + k) + s start := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [Nat.add_comm]
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have h1 := hs_step (start + k)
        have h2 := hs_step (start + p + k)
        have h3 := congrArg Fin.val (hper k (by omega))
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        omega
    have hmid := htele p le_rfl
    have hs_le : ∀ n, s n ≤ 1 := fun n => by
      dsimp only [s]
      split_ifs <;> decide
    have hs_eq0 : s start = s (start + p) := by
      have := hs_le start
      have := hs_le (start + p)
      have := hs_le (start + p + p)
      omega
    refine thueMorse_no_overlap_step p hp start fun k hk => ?_
    have hsk : s (start + k) = s (start + p + k) := by
      have := htele k hk
      omega
    dsimp only [s] at hsk
    cases h1 : thueMorse (start + k) <;> cases h2 : thueMorse (start + p + k) <;>
      simp [h1, h2] at hsk ⊢

end Cslib.Combinatorics.Words
