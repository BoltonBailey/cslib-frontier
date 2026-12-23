/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PivotRelations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Choosing a mask by the method of conditional expectations

A candidate for the affine hull of a set `S` of `𝔽₂`-vectors is given by pivots `P` and relations
`K` (`Cslib.BitString.PivotRelations.IsPivotData`). A functional `z` (a *mask*) is constant on the
hull exactly when its reduction vanishes on all free pivots
(`Cslib.BitString.PivotRelations.const_of_redVec_eq_false`). A uniformly random mask is constant on
a candidate with `d` free pivots with probability `2 ^ (-d)`, so if there are fewer than
`2 ^ (D + 1)` candidates, all with more than `D` free pivots, some mask is nonconstant on every
candidate. This file finds one deterministically (Leitmeir, *Functional NP query compression is
equivalent to P = NP*, Lemma 2, proof of the first claim).

The mask is chosen coordinate by coordinate from the last to the first. For a candidate and a
suffix of the mask, the number of completions that are constant on the candidate has a closed form:
a free pivot `p` forces the reduction at `p`, which depends only on the coordinates after `p`; the
other coordinates are free. Hence the number of completions splits over the next bit
(`Cslib.BitString.PivotRelations.cnt_succ`), and choosing the bit with fewer completions halves the
total at most (`Cslib.BitString.PivotRelations.pick_spec`).

## Main definitions

* `Cslib.BitString.PivotRelations.suffix`: the vector with a given list as its coordinates from `t`.
* `Cslib.BitString.PivotRelations.Cons`: a suffix is consistent with the free-pivot constraints.
* `Cslib.BitString.PivotRelations.cnt`: the number of completions of a suffix that meet the
  free-pivot constraints.
* `Cslib.BitString.PivotRelations.pick`: the greedy choice.

## Main results

* `Cslib.BitString.PivotRelations.pick_mask`: if every candidate in a list `L` has more than `D`
  free pivots and `L` has fewer than `2 ^ (D + 1)` candidates, the greedy mask `pick` violates the
  free-pivot constraints of every candidate. By `redVec_eq_false_of_const` it is then nonconstant
  on every candidate.

## References

* [L. Leitmeir, *Functional NP Query Compression Is Equivalent to P = NP*][Leitmeir2026]
-/

@[expose] public section

open Finset

namespace Cslib.BitString.PivotRelations

variable {T : ℕ} {P : ℕ → Bool} {K : ℕ → ℕ → Bool}

/-- The vector whose coordinates from `t` on are the list `σ`, and zero below `t`. -/
def suffix (t : ℕ) (σ : List Bool) (c : ℕ) : Bool := if t ≤ c then σ.getD (c - t) false else false

/-- Prepending a bit sets the coordinate just below the suffix. -/
theorem suffix_cons (t : ℕ) (b : Bool) (σ : List Bool) :
    suffix t (b :: σ) = Function.update (suffix (t + 1) σ) t b := by
  funext c
  by_cases h1 : c = t
  · subst h1; simp [suffix]
  · by_cases h2 : t ≤ c
    · have h3 : t < c := lt_of_le_of_ne h2 (Ne.symm h1)
      have h4 : c - t = (c - (t + 1)) + 1 := by omega
      simp [suffix, h1, h2, h4, Nat.succ_le_of_lt h3]
    · have : ¬ t + 1 ≤ c := by omega
      simp [suffix, h1, h2, this]

/-- `redVec` at `p` only reads the coordinates from `p` on. -/
theorem redVec_congr (hsupp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c) {u u' : ℕ → Bool}
    {p : ℕ} (h : ∀ c, p ≤ c → u c = u' c) : redVec T P K u p = redVec T P K u' p := by
  unfold redVec
  rw [h p le_rfl]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  by_cases hK : K c p = true
  · have := (hsupp c (mem_range.1 hc) p hK).2
    rw [h c this.le]
  · have hK' : K c p = false := by simpa using hK
    simp [hK', Bool.zero_eq_false, Bool.mul_eq_and]

/-- Updating a coordinate where `K t t` vanishes shifts `redVec` there by the new value. -/
theorem redVec_update_self (hsupp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c)
    (u : ℕ → Bool) (t : ℕ) (b : Bool) (hu : u t = false) :
    redVec T P K (Function.update u t b) t = b + redVec T P K u t := by
  unfold redVec
  rw [Function.update_self, hu]
  have : ∀ c ∈ range T, (if P c = false then Function.update u t b c * K c t else 0) =
      (if P c = false then u c * K c t else 0) := by
    intro c hc
    by_cases hct : c = t
    · subst hct
      have : K c c = false := by
        by_contra hK
        have := (hsupp c (mem_range.1 hc) c (by simpa using hK)).2
        omega
      simp [this, Bool.zero_eq_false, Bool.mul_eq_and]
    · simp [Function.update_of_ne hct]
  rw [sum_congr rfl this]
  simp [Bool.zero_eq_false]


/-- The number of free pivots (pivots other than the constant coordinate) below `t`. -/
def freeCount (T : ℕ) (P : ℕ → Bool) (t : ℕ) : ℕ :=
  ((range t).filter fun p => p < T ∧ P p = true ∧ 0 < p).card

/-- Counting one more coordinate. -/
theorem freeCount_succ (T : ℕ) (P : ℕ → Bool) (t : ℕ) :
    freeCount T P (t + 1) = freeCount T P t + if t < T ∧ P t = true ∧ 0 < t then 1 else 0 := by
  unfold freeCount
  rw [range_add_one, filter_insert]
  by_cases h : t < T ∧ P t = true ∧ 0 < t
  · obtain ⟨h1, h2, h3⟩ := h
    have hnot : t ∉ ((range t).filter fun p => p < T ∧ P p = true ∧ 0 < p) := by simp
    simp [h1, h2, h3, card_insert_of_notMem hnot]
  · simp [h]

/-- At most `t` coordinates are counted below `t`. -/
theorem freeCount_le (T : ℕ) (P : ℕ → Bool) (t : ℕ) : freeCount T P t ≤ t :=
  (card_filter_le _ _).trans (by simp)

/-- The suffix `σ` meets the constraints that the pivots from `t` on put on a functional. -/
def Cons (T : ℕ) (P : ℕ → Bool) (K : ℕ → ℕ → Bool) (t : ℕ) (σ : List Bool) : Prop :=
  ∀ p, t ≤ p → p < T → P p = true → 0 < p → redVec T P K (suffix t σ) p = false

open Classical in
/-- The number of completions of the suffix `σ` that satisfy the constraints:
`2 ^ (t - freeCount)` when the suffix is consistent, and `0` otherwise. -/
noncomputable def cnt (T : ℕ) (P : ℕ → Bool) (K : ℕ → ℕ → Bool) (t : ℕ) (σ : List Bool) : ℕ :=
  if Cons T P K t σ then 2 ^ (t - freeCount T P t) else 0

/-- Consistency of a suffix extended at a free pivot: the new bit is forced. -/
theorem cons_cons_iff_of_free (hsupp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c)
    {t : ℕ} (hF : t < T ∧ P t = true ∧ 0 < t) (b : Bool) (σ : List Bool) :
    Cons T P K t (b :: σ) ↔
      Cons T P K (t + 1) σ ∧ b = redVec T P K (suffix (t + 1) σ) t := by
  have hu : suffix (t + 1) σ t = false := by simp [suffix]
  have hsame : ∀ p, t + 1 ≤ p → redVec T P K (suffix t (b :: σ)) p =
      redVec T P K (suffix (t + 1) σ) p := by
    intro p hp
    rw [suffix_cons]
    exact redVec_congr hsupp fun c hc => Function.update_of_ne (by omega) _ _
  have hself : redVec T P K (suffix t (b :: σ)) t = b + redVec T P K (suffix (t + 1) σ) t := by
    rw [suffix_cons]
    exact redVec_update_self hsupp _ t b hu
  constructor
  · intro h
    refine ⟨fun p hp hpT hPp hp0 => ?_, ?_⟩
    · rw [← hsame p hp]; exact h p (by omega) hpT hPp hp0
    · have := h t le_rfl hF.1 hF.2.1 hF.2.2
      rw [hself] at this
      exact ((add_eq_false_iff _ _).1 this)
  · rintro ⟨h1, h2⟩ p hp hpT hPp hp0
    by_cases hpt : p = t
    · subst hpt
      rw [hself, ← h2]
      cases b <;> decide
    · rw [hsame p (by omega)]
      exact h1 p (by omega) hpT hPp hp0

/-- Consistency of a suffix extended at a coordinate that is not a free pivot. -/
theorem cons_cons_iff_of_not_free (hsupp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c)
    {t : ℕ} (hF : ¬ (t < T ∧ P t = true ∧ 0 < t)) (b : Bool) (σ : List Bool) :
    Cons T P K t (b :: σ) ↔ Cons T P K (t + 1) σ := by
  have hsame : ∀ p, t + 1 ≤ p → redVec T P K (suffix t (b :: σ)) p =
      redVec T P K (suffix (t + 1) σ) p := by
    intro p hp
    rw [suffix_cons]
    exact redVec_congr hsupp fun c hc => Function.update_of_ne (by omega) _ _
  constructor
  · intro h p hp hpT hPp hp0
    rw [← hsame p hp]; exact h p (by omega) hpT hPp hp0
  · intro h p hp hpT hPp hp0
    by_cases hpt : p = t
    · subst hpt; exact absurd ⟨hpT, hPp, hp0⟩ hF
    · rw [hsame p (by omega)]
      exact h p (by omega) hpT hPp hp0

/-- **The count of completions splits over the next bit.** -/
theorem cnt_succ (hsupp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c) (t : ℕ)
    (σ : List Bool) :
    cnt T P K (t + 1) σ = cnt T P K t (false :: σ) + cnt T P K t (true :: σ) := by
  classical
  unfold cnt
  by_cases hF : t < T ∧ P t = true ∧ 0 < t
  · have hfc : freeCount T P (t + 1) = freeCount T P t + 1 := by
      rw [freeCount_succ]; simp [hF.1, hF.2.1, hF.2.2]
    have hexp : t + 1 - freeCount T P (t + 1) = t - freeCount T P t := by omega
    rw [hexp]
    simp only [cons_cons_iff_of_free hsupp hF]
    cases hg : redVec T P K (suffix (t + 1) σ) t <;> by_cases hc : Cons T P K (t + 1) σ <;>
      simp [hc]
  · have hfc : freeCount T P (t + 1) = freeCount T P t := by
      rw [freeCount_succ]; simp [hF]
    have hle := freeCount_le T P t
    have hexp : 2 ^ (t + 1 - freeCount T P (t + 1)) = 2 * 2 ^ (t - freeCount T P t) := by
      rw [hfc, show t + 1 - freeCount T P t = (t - freeCount T P t) + 1 by omega, pow_succ]
      ring
    rw [hexp]
    simp only [cons_cons_iff_of_not_free hsupp hF]
    by_cases hc : Cons T P K (t + 1) σ
    · simp [hc]; ring
    · simp [hc]

/-- The greedy choice of the coordinates `t - 1, …, 0` of a suffix: the next bit is the one with the
smaller weight. The weight `Φ t σ` is the total over the candidates. -/
def pick (Φ : ℕ → List Bool → ℕ) : ℕ → List Bool → List Bool
  | 0, σ => σ
  | t + 1, σ => pick Φ t ((if Φ t (false :: σ) ≤ Φ t (true :: σ) then false else true) :: σ)

/-- The greedy choice appends one bit per step. -/
theorem length_pick (Φ : ℕ → List Bool → ℕ) (t : ℕ) (σ : List Bool) :
    (pick Φ t σ).length = σ.length + t := by
  induction t generalizing σ with
  | zero => rfl
  | succ t ih => simp [pick, ih]; omega

/-- **The method of conditional expectations**: if the weight of a suffix is the sum of the weights
of its two extensions, the greedy choice has weight at most the average. -/
theorem pick_spec (Φ : ℕ → List Bool → ℕ)
    (hΦ : ∀ t σ, Φ (t + 1) σ = Φ t (false :: σ) + Φ t (true :: σ)) (t : ℕ) (σ : List Bool) :
    2 ^ t * Φ 0 (pick Φ t σ) ≤ Φ t σ := by
  induction t generalizing σ with
  | zero => simp [pick]
  | succ t ih =>
    simp only [pick]
    set b := (if Φ t (false :: σ) ≤ Φ t (true :: σ) then false else true) with hb
    have h1 := ih (b :: σ)
    have h2 : 2 * Φ t (b :: σ) ≤ Φ (t + 1) σ := by
      rw [hΦ]
      by_cases hle : Φ t (false :: σ) ≤ Φ t (true :: σ)
      · simp only [hb, hle, ↓reduceIte]; omega
      · simp only [hb, hle, ↓reduceIte]; omega
    calc 2 ^ (t + 1) * Φ 0 (pick Φ t (b :: σ)) = 2 * (2 ^ t * Φ 0 (pick Φ t (b :: σ))) := by ring
      _ ≤ 2 * Φ t (b :: σ) := by omega
      _ ≤ Φ (t + 1) σ := h2


open Classical in
/-- The total weight of the candidates `L` on a suffix: the number of completions of the suffix
consistent with the candidate, summed over `L`. -/
noncomputable def weight (T : ℕ) (L : List ((ℕ → Bool) × (ℕ → ℕ → Bool))) (t : ℕ)
    (σ : List Bool) : ℕ := (L.map fun x => cnt T x.1 x.2 t σ).sum

/-- **Choosing a mask by conditional expectations.** If every candidate has more than `D` free
pivots and there are fewer than `2 ^ (D + 1)` candidates, the greedy choice by `weight` is a vector
of length `T` that violates the constraint of every candidate: its reduction is nonzero on a free
pivot. -/
theorem pick_mask (L : List ((ℕ → Bool) × (ℕ → ℕ → Bool))) (D : ℕ)
    (hsupp : ∀ x ∈ L, ∀ c < T, ∀ q, x.2 c q = true → x.1 q = true ∧ q < c)
    (hlarge : ∀ x ∈ L, D < freeCount T x.1 T) (hL : L.length < 2 ^ (D + 1)) :
    (pick (weight T L) T []).length = T ∧ ∀ x ∈ L, ¬ Cons T x.1 x.2 0 (pick (weight T L) T []) := by
  set Φ : ℕ → List Bool → ℕ := weight T L with hΦdef
  have hΦ : ∀ t σ, Φ (t + 1) σ = Φ t (false :: σ) + Φ t (true :: σ) := by
    intro t σ
    simp only [hΦdef, weight]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    exact cnt_succ (hsupp x hx) t σ
  refine ⟨by simp [length_pick], ?_⟩
  have h1 := pick_spec Φ hΦ T []
  have hinit : Φ T [] < 2 ^ T := by
    by_cases hnil : L = []
    · simp [hΦdef, weight, hnil]
    · obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil L hnil
      have hDT : D + 1 ≤ T := (hlarge x₀ hx₀).trans_le (freeCount_le T x₀.1 T)
      have hterm : ∀ x ∈ L, cnt T x.1 x.2 T [] ≤ 2 ^ (T - (D + 1)) := by
        intro x hx
        have hcons : Cons T x.1 x.2 T [] := fun p hp hpT => absurd hpT (not_lt.2 hp)
        classical
        simp only [cnt, hcons, ↓reduceIte]
        exact Nat.pow_le_pow_right (by norm_num) (by have := hlarge x hx; omega)
      calc Φ T [] ≤ (L.map fun _ => 2 ^ (T - (D + 1))).sum :=
            List.sum_le_sum fun x hx => hterm x hx
        _ = L.length * 2 ^ (T - (D + 1)) := by simp
        _ < 2 ^ (D + 1) * 2 ^ (T - (D + 1)) :=
            Nat.mul_lt_mul_of_pos_right hL (pow_pos (by norm_num) _)
        _ = 2 ^ T := by rw [← pow_add]; congr 1; omega
  have h0 : Φ 0 (pick Φ T []) = 0 := by
    by_contra hne
    have : 2 ^ T ≤ 2 ^ T * Φ 0 (pick Φ T []) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  intro x hx hcons
  have hsum : (L.map fun x => cnt T x.1 x.2 0 (pick Φ T [])).sum = 0 := h0
  have := (List.sum_eq_zero_iff.1 hsum) _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  classical
  simp [cnt, hcons] at this

end Cslib.BitString.PivotRelations
