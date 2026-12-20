/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.Period
public import Mathlib.Data.List.Lex

import CslibFrontier.Foundations.Data.List.Lex

/-!
# The Critical Factorization Theorem for Words

This module formalizes the **Critical Factorization Theorem** for finite words
(`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §6.3, Theorem 6.2, p. 382) together with the
constructive maximal-suffix critical factorization of Crochemore and Perrin
(`[CrochemorePerrin1991]`, Theorem 3.1), building directly on Mathlib's `List.HasPeriod`
(`Mathlib.Data.List.PeriodicityLemma`) and the shared minimal-period API
`Cslib.ForMathlib.List.minPeriod`
(`CslibFrontier.Foundations.Data.List.Period`).

For a factorization `w = u ++ v`, a *local repetition* (`IsLocalRepetition u v r`) is a nonempty
word `r` that is suffix-compatible with `u` (`r <:+ u ∨ u <:+ r`) and prefix-compatible with `v`
(`r <+: v ∨ v <+: r`), and a *local period* (`IsLocalPeriod u v d`) is the length of a local
repetition. Both `w.minPeriod` and the minimal local period `localPeriod u v` are completely
computable over any `[DecidableEq α]`.

Over any linearly ordered alphabet `[LinearOrder α]`, comparing the lexicographically maximal
suffix of `w` under `≤` and under the dual alphabet order `OrderDual α` and selecting the longer
prefix (`criticalSplitPos w`) yields a factorization `(u, v)` whose local periods coincide with the
global periods of `w` (`isLocalPeriod_criticalSplitPos_iff`), with `u.length < w.minPeriod`.
For an arbitrary `[DecidableEq α]` without a given linear order, encoding letters by their first
occurrence (`List.idxOf`) transports the maximal-suffix construction to prove
`exists_criticalFactorization`: every word `w` of length at least `2` admits a nontrivial
factorization `w = u ++ v` (`u ≠ []`, `v ≠ []`) with `localPeriod u v = w.minPeriod`, and
whenever `1 < w.minPeriod`, with `u.length < w.minPeriod`.

## Boundary note on unary words (`w.minPeriod = 1`)

When `w.minPeriod = 1` and `2 ≤ w.length`, `w` is unary: every split into two nonempty words
is a nontrivial critical factorization (local and global periods both equal `1`), whereas no
nonempty prefix `u` can satisfy `u.length < 1`. In `[ChoffrutKarhumaki1997]`, Theorem 6.2 states
the strict prefix inequality without explicitly adding `1 < p(w)`, while its proof handles unary
words separately; here `exists_criticalFactorization` states the sharp hypothesis
`1 < w.minPeriod → u.length < w.minPeriod` explicitly.

## Main definitions

* `Cslib.Combinatorics.Words.IsLocalRepetition`: nonempty repetition word compatible with `u` on
  the left and `v` on the right.
* `Cslib.Combinatorics.Words.IsLocalPeriod`: existence of a local repetition of length `d`.
* `Cslib.Combinatorics.Words.localPeriod`: minimal local period of `(u, v)` (`0` when `u = []`
  and `v = []`).
* `Cslib.Combinatorics.Words.maxSuffixPos`: starting index of the lexicographically maximal
  nonempty suffix of `w`.
* `Cslib.Combinatorics.Words.criticalSplitPos`: maximal-suffix critical split position
  `max (maxSuffixPos w) (maxSuffixPos (w.map OrderDual.toDual))`.

## Main results

* `Cslib.Combinatorics.Words.isLocalPeriod_iff`: equivalence between repetition-word local periods
  and index-straddling character agreement across the cut `u.length`.
* `Cslib.Combinatorics.Words.localPeriod_le_minPeriod`: every factorization has local period
  at most the global period of `u ++ v`.
* `Cslib.Combinatorics.Words.isLocalPeriod_criticalSplitPos_iff`,
  `Cslib.Combinatorics.Words.localPeriod_criticalSplitPos`,
  `Cslib.Combinatorics.Words.criticalSplitPos_lt_minPeriod`: Crochemore–Perrin maximal-suffix
  critical factorization (`[CrochemorePerrin1991]`, Theorem 3.1).
* `Cslib.Combinatorics.Words.exists_criticalFactorization`: Critical Factorization Theorem
  (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §6.3, Theorem 6.2, p. 382).

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, in *Handbook of Formal Languages*,
  Vol. 1, Chapter 6, §6.3, Theorem 6.2, p. 382][ChoffrutKarhumaki1997]
* [M. Crochemore and D. Perrin, *Two-Way String-Matching*, JACM 38(3),
  Theorem 3.1][CrochemorePerrin1991]
-/

public section

namespace Cslib.Combinatorics.Words

open Cslib.ForMathlib.List

universe u v

/-! ## Local repetitions and local periods -/

section LocalPeriod

variable {α : Type u} {β : Type v}

/-- A nonempty word `r` is a *local repetition* at the factorization `(u, v)` if `r` is
suffix-compatible with `u` (`r <:+ u` or `u <:+ r`) and prefix-compatible with `v`
(`r <+: v` or `v <+: r`) (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §6.3, p. 381). -/
@[expose] def IsLocalRepetition (u v r : List α) : Prop :=
  r ≠ [] ∧ (r <:+ u ∨ u <:+ r) ∧ (r <+: v ∨ v <+: r)

/-- `d` is a *local period* at the factorization `(u, v)` if there exists a local repetition `r`
of length `d` at `(u, v)` (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §6.3, p. 382). -/
@[expose] def IsLocalPeriod (u v : List α) (d : ℕ) : Prop :=
  ∃ r : List α, r.length = d ∧ IsLocalRepetition u v r

private def isStraddlePeriod (u v : List α) (d : ℕ) : Prop :=
  ∀ (i j : ℕ) (hi : i < u.length) (_hlj : u.length ≤ j) (hj : j < (u ++ v).length),
    j = i + d → (u ++ v)[i]'(hi.trans_le (by simp)) = (u ++ v)[j]'hj

private instance instDecidableIsStraddlePeriod [DecidableEq α] (u v : List α) (d : ℕ) :
    Decidable (isStraddlePeriod u v d) :=
  decidable_of_iff
    (∀ a : Fin u.length, ∀ b : Fin (u ++ v).length,
      u.length ≤ b.val → b.val = a.val + d →
        (u ++ v)[a.val]'(a.isLt.trans_le (by simp)) = (u ++ v)[b.val]'b.isLt)
    ⟨fun h i j hi hlj hj hji => h ⟨i, hi⟩ ⟨j, hj⟩ hlj hji,
     fun h a b hlb hba => h a.val b.val a.isLt hlb b.isLt hba⟩

private theorem getElem_of_isLocalRepetition {u v r : List α} (hr : IsLocalRepetition u v r)
    {i j : ℕ} (hi : i < u.length) (hlj : u.length ≤ j) (hj : j < (u ++ v).length)
    (hji : j = i + r.length) :
    (u ++ v)[i]'(hi.trans_le (by simp)) = (u ++ v)[j]'hj := by
  set t := j - u.length
  have ht_v : t < v.length := by
    simp only [List.length_append] at hj
    omega
  have ht_r : t < r.length := by omega
  have hrv : r[t]'ht_r = v[t]'ht_v :=
    hr.2.2.elim (fun h => h.getElem ht_r) (fun h => (h.getElem ht_v).symm)
  have hru : r[t]'ht_r = u[i]'hi := by
    rcases hr.2.1 with h | h
    · have hlen := h.length_le
      rw [h.getElem ht_r]
      congr 1
      omega
    · have hlen := h.length_le
      rw [h.getElem hi]
      congr 1
      omega
  rw [List.getElem_append_left hi, List.getElem_append_right hlj]
  exact hru.symm.trans hrv

private theorem exists_isLocalRepetition_of_straddle {u v : List α} (hne : u ++ v ≠ [])
    {d : ℕ} (hd : 0 < d) (hstr : isStraddlePeriod u v d) :
    IsLocalPeriod u v d := by
  let a₀ : α := (u ++ v)[0]'(List.length_pos_iff.mpr hne)
  let r : List α := List.ofFn fun t : Fin d =>
    if hv : t.val < v.length then v[t.val]'hv
    else if hu : d ≤ u.length + t.val then u[u.length + t.val - d]'(by omega)
    else a₀
  have hr_len : r.length = d := List.length_ofFn
  have hr_v : ∀ (t : ℕ) (htd : t < d) (htv : t < v.length),
      r[t]'(hr_len ▸ htd) = v[t]'htv := fun t htd htv => by
    simp [r, htv]
  have hr_u : ∀ (t : ℕ) (htd : t < d) (hdu : d ≤ u.length + t),
      r[t]'(hr_len ▸ htd) = u[u.length + t - d]'(by omega) := fun t htd hdu => by
    by_cases htv : t < v.length
    · rw [hr_v t htd htv]
      have h1 := hstr (u.length + t - d) (u.length + t) (by omega) (by omega)
        (List.length_append ▸ Nat.add_lt_add_left htv u.length) (by omega)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at h1
      simpa [Nat.add_sub_cancel_left] using h1.symm
    · simp [r, htv, hdu]
  refine ⟨r, hr_len, List.ne_nil_of_length_pos (by omega), ?_, ?_⟩
  · by_cases hdu : d ≤ u.length
    · refine Or.inl (List.suffix_iff_eq_drop.mpr (List.ext_getElem
        (by simp [hr_len, Nat.sub_sub_self hdu]) fun k hk1 _ => ?_))
      rw [List.getElem_drop, hr_u k (by omega) (by omega)]
      congr 1
      omega
    · refine Or.inr (List.suffix_iff_eq_drop.mpr (List.ext_getElem
        (by simp [hr_len, Nat.sub_sub_self (Nat.le_of_not_ge hdu)]) fun k hk1 _ => ?_))
      rw [List.getElem_drop, hr_u (r.length - u.length + k) (by omega) (by omega)]
      congr 1
      omega
  · by_cases hdv : d ≤ v.length
    · refine Or.inl (List.prefix_iff_eq_take.mpr (List.ext_getElem
        (by simp [hr_len, hdv]) fun k hk1 _ => ?_))
      rw [List.getElem_take, hr_v k (by omega) (by omega)]
    · refine Or.inr (List.prefix_iff_eq_take.mpr (List.ext_getElem
        (by simp [hr_len, Nat.le_of_not_ge hdv]) fun k hk1 _ => ?_))
      rw [List.getElem_take, hr_v k (by omega) hk1]

/-- Index characterization of local periods for nonempty `u ++ v`: `d` is a local period at
`(u, v)` iff `0 < d` and every pair of positions `(i, i + d)` in `u ++ v` straddling the cut
`u.length` carries equal letters. -/
theorem isLocalPeriod_iff {u v : List α} (hne : u ++ v ≠ []) {d : ℕ} :
    IsLocalPeriod u v d ↔
      0 < d ∧ ∀ (i j : ℕ) (hi : i < u.length) (_hlj : u.length ≤ j)
        (hj : j < (u ++ v).length), j = i + d →
          (u ++ v)[i]'(hi.trans_le (by simp)) = (u ++ v)[j]'hj :=
  ⟨fun ⟨_, hlen, hr⟩ =>
      ⟨hlen ▸ List.length_pos_iff.mpr hr.1,
        fun _ _ hi hlj hj hji => getElem_of_isLocalRepetition hr hi hlj hj (hlen ▸ hji)⟩,
    fun ⟨hd, hstr⟩ => exists_isLocalRepetition_of_straddle hne hd hstr⟩

/-- Every positive global period of `u ++ v` is a local period at `(u, v)`. -/
theorem isLocalPeriod_of_hasPeriod {u v : List α} (hne : u ++ v ≠ []) {d : ℕ}
    (hd : 0 < d) (hper : (u ++ v).HasPeriod d) :
    IsLocalPeriod u v d :=
  (isLocalPeriod_iff hne).mpr ⟨hd, fun i j hi _ hj hji => by
    subst hji
    exact hasPeriod_iff_getElem.mp hper i hj⟩

/-- `IsLocalPeriod` is invariant under letter maps injective on the letters of `u ++ v`. -/
theorem isLocalPeriod_map_iff {f : α → β} {u v : List α} (hne : u ++ v ≠ [])
    (hf : ∀ a ∈ u ++ v, ∀ b ∈ u ++ v, f a = f b → a = b) {d : ℕ} :
    IsLocalPeriod (u.map f) (v.map f) d ↔ IsLocalPeriod u v d := by
  have hne' : u.map f ++ v.map f ≠ [] := by
    rw [← List.map_append]
    simpa using hne
  rw [isLocalPeriod_iff hne', isLocalPeriod_iff hne]
  refine and_congr_right fun _ => ⟨fun h i j hi hlj hj hji => ?_, fun h i j hi hlj hj hji => ?_⟩
  · have heq := h i j (by simpa using hi) (by simpa using hlj)
      (by
        rw [← List.map_append]
        simpa using hj) hji
    simp only [← List.map_append, List.getElem_map] at heq
    exact hf _ (List.getElem_mem (hi.trans_le (by simp))) _ (List.getElem_mem hj) heq
  · simp only [List.length_map] at hi hlj
    have hj' : j < (u ++ v).length := by
      rw [← List.map_append, List.length_map] at hj
      exact hj
    simp only [← List.map_append, List.getElem_map]
    exact congrArg f (h i j hi hlj hj' hji)

/-- Minimal local period at the factorization `(u, v)` (`0` when `u = []` and `v = []`). -/
def localPeriod [DecidableEq α] (u v : List α) : ℕ :=
  match (List.range (u ++ v).length).find? (fun k => decide (isStraddlePeriod u v (k + 1))) with
  | some k => k + 1
  | none => 0

/-- The minimal local period of the empty factorization `([], [])` is `0`. -/
@[simp]
theorem localPeriod_nil [DecidableEq α] : localPeriod ([] : List α) [] = 0 := by
  simp [localPeriod]

private theorem localPeriod_spec [DecidableEq α] {u v : List α} (hne : u ++ v ≠ []) :
    0 < localPeriod u v ∧ IsLocalPeriod u v (localPeriod u v) ∧
      ∀ d, IsLocalPeriod u v d → localPeriod u v ≤ d := by
  have hlen : 0 < (u ++ v).length := List.length_pos_iff.mpr hne
  cases hfind : (List.range (u ++ v).length).find?
      (fun k => decide (isStraddlePeriod u v (k + 1))) with
  | none =>
    have hnone := List.find?_range_eq_none.mp hfind ((u ++ v).length - 1) (by omega)
    have hstr : isStraddlePeriod u v ((u ++ v).length - 1 + 1) := fun _ _ _ _ _ _ => by omega
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnone
    exact absurd hstr hnone
  | some k =>
    obtain ⟨hstr, _, hmin⟩ := List.find?_range_eq_some.mp hfind
    have hstr' : isStraddlePeriod u v (k + 1) := of_decide_eq_true hstr
    have hval : localPeriod u v = k + 1 := by
      unfold localPeriod
      rw [hfind]
    rw [hval]
    refine ⟨by omega, (isLocalPeriod_iff hne).mpr ⟨by omega, hstr'⟩, fun d hd => ?_⟩
    obtain ⟨hdpos, hstrd⟩ := (isLocalPeriod_iff hne).mp hd
    by_contra hlt
    have hnot := hmin (d - 1) (by omega)
    have hstrd' : isStraddlePeriod u v (d - 1 + 1) := by rwa [Nat.sub_add_cancel hdpos]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
    exact absurd hstrd' hnot

/-- The minimal local period is positive whenever `u ++ v ≠ []`. -/
theorem localPeriod_pos [DecidableEq α] {u v : List α} (hne : u ++ v ≠ []) :
    0 < localPeriod u v :=
  (localPeriod_spec hne).1

/-- `localPeriod u v` is itself a local period whenever `u ++ v ≠ []`. -/
theorem isLocalPeriod_localPeriod [DecidableEq α] {u v : List α} (hne : u ++ v ≠ []) :
    IsLocalPeriod u v (localPeriod u v) :=
  (localPeriod_spec hne).2.1

/-- `localPeriod u v` is at most every local period of `(u, v)`. -/
theorem localPeriod_le_of_isLocalPeriod [DecidableEq α] {u v : List α}
    {d : ℕ} (hd : IsLocalPeriod u v d) :
    localPeriod u v ≤ d := by
  rcases eq_or_ne (u ++ v) [] with hnil | hne
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
    simp
  · exact (localPeriod_spec hne).2.2 d hd

/-- Every factorization has local period at most the global minimal period of `u ++ v`. -/
theorem localPeriod_le_minPeriod [DecidableEq α] (u v : List α) :
    localPeriod u v ≤ minPeriod (u ++ v) := by
  rcases eq_or_ne (u ++ v) [] with hnil | hne
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
    simp
  · exact localPeriod_le_of_isLocalPeriod
      (isLocalPeriod_of_hasPeriod hne (minPeriod_pos hne) (hasPeriod_minPeriod (u ++ v)))

/-- `localPeriod` is invariant under letter maps injective on the letters of `u ++ v`. -/
theorem localPeriod_map [DecidableEq α] [DecidableEq β] {f : α → β} {u v : List α}
    (hf : ∀ a ∈ u ++ v, ∀ b ∈ u ++ v, f a = f b → a = b) :
    localPeriod (u.map f) (v.map f) = localPeriod u v := by
  rcases eq_or_ne (u ++ v) [] with hnil | hne
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
    simp
  · have hne' : u.map f ++ v.map f ≠ [] := by
      rw [← List.map_append]
      simpa using hne
    exact Nat.le_antisymm
      (localPeriod_le_of_isLocalPeriod
        ((isLocalPeriod_map_iff hne hf).mpr (isLocalPeriod_localPeriod hne)))
      (localPeriod_le_of_isLocalPeriod
        ((isLocalPeriod_map_iff hne hf).mp (isLocalPeriod_localPeriod hne')))

end LocalPeriod

/-! ## Maximal suffixes and Crochemore–Perrin critical factorization -/

section MaximalSuffix

variable {α : Type u} [LinearOrder α]

private theorem lt_of_isPrefix_of_length_lt {a b : List α} (hp : a <+: b)
    (hlen : a.length < b.length) : a < b :=
  lt_of_le_of_ne (List.isPrefix_le hp) fun heq => by simp [heq] at hlen

private theorem map_toDual_lt_of_le_of_not_isPrefix {a b : List α} (hle : a ≤ b)
    (hnp : ¬ (a <+: b)) :
    b.map OrderDual.toDual < a.map OrderDual.toDual := by
  induction a generalizing b with
  | nil => exact absurd (List.nil_prefix) hnp
  | cons x xs ih =>
    cases b with
    | nil => exact absurd hle (not_le_of_gt (show ([] : List α) < x :: xs from List.Lex.nil))
    | cons y ys =>
      rcases List.cons_le_cons_iff'.mp hle with hxy | ⟨rfl, hxs⟩
      · exact List.Lex.rel (OrderDual.toDual_lt_toDual.mpr hxy)
      · exact List.Lex.cons (ih hxs fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))

/-- Starting index of the lexicographically maximal nonempty suffix of `w` (`0` when `w = []`). -/
def maxSuffixPos (w : List α) : ℕ :=
  (List.range w.length).foldl (fun best i => if w.drop best < w.drop i then i else best) 0

private theorem maxSuffixPos_foldl_spec (w : List α) :
    ∀ k ≤ w.length, 0 < k →
      let b := (List.range k).foldl (fun best i => if w.drop best < w.drop i then i else best) 0
      b < k ∧ ∀ i < k, w.drop i ≤ w.drop b := by
  intro k hk hpos
  induction k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [List.range_zero, List.foldl_nil, lt_self_iff_false, ↓reduceIte]
      refine ⟨Nat.one_pos, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact le_rfl
    · obtain ⟨hb_lt, hb_max⟩ := ih (by omega) hmpos
      dsimp only
      split_ifs with hlt
      · refine ⟨Nat.lt_succ_self m, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · exact (hb_max i hilt).trans hlt.le
        · exact le_rfl
      · refine ⟨Nat.lt_succ_of_lt hb_lt, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · exact hb_max i hilt
        · exact not_lt.mp hlt

/-- For every nonempty word `w`, `maxSuffixPos w < w.length`. -/
theorem maxSuffixPos_lt {w : List α} (hw : w ≠ []) : maxSuffixPos w < w.length :=
  (maxSuffixPos_foldl_spec w w.length le_rfl (List.length_pos_iff.mpr hw)).1

/-- Every suffix `w.drop i` is lexicographically at most `w.drop (maxSuffixPos w)`. -/
theorem drop_le_drop_maxSuffixPos (w : List α) (i : ℕ) :
    w.drop i ≤ w.drop (maxSuffixPos w) := by
  rcases eq_or_ne w [] with rfl | hw
  · simp [maxSuffixPos]
  · by_cases hi : i < w.length
    · exact (maxSuffixPos_foldl_spec w w.length le_rfl (List.length_pos_iff.mpr hw)).2 i hi
    · rw [List.drop_eq_nil_of_le (not_lt.mp hi)]
      exact List.isPrefix_le List.nil_prefix

/-- Every suffix of `w` is lexicographically at most `w.drop (maxSuffixPos w)`. -/
theorem suffix_le_drop_maxSuffixPos {w s : List α} (hs : s <:+ w) :
    s ≤ w.drop (maxSuffixPos w) := by
  rw [List.suffix_iff_eq_drop.mp hs]
  exact drop_le_drop_maxSuffixPos w _

/-- The maximal suffix of `w` starts strictly before every positive period of `w`. -/
theorem maxSuffixPos_lt_of_hasPeriod {w : List α} {p : ℕ} (hp : 0 < p)
    (hper : w.HasPeriod p) :
    maxSuffixPos w < p := by
  by_contra hge
  have hle : p ≤ maxSuffixPos w := not_lt.mp hge
  set l := maxSuffixPos w
  have hw : w ≠ [] := by
    rintro rfl
    simp [l, maxSuffixPos] at hle
    omega
  have hl_lt : l < w.length := maxSuffixPos_lt hw
  have hpref : w.drop l <+: w.drop (l - p) := by
    have hdrop := (hper.infix (List.drop_suffix (l - p) w).isInfix).drop_prefix p
    rwa [List.drop_drop, Nat.sub_add_cancel hle] at hdrop
  have hlt : w.drop l < w.drop (l - p) :=
    lt_of_isPrefix_of_length_lt hpref (by
      simp only [List.length_drop]
      omega)
  exact not_lt_of_ge (drop_le_drop_maxSuffixPos w (l - p)) hlt

private theorem map_lt_map_iff_of_strictMono {β : Type v} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) : ∀ {a b : List α}, a.map f < b.map f ↔ a < b
  | [], [] => by simp
  | [], _ :: _ => by simp [show ([] : List α) < _ from List.Lex.nil,
      show ([] : List β) < _ from List.Lex.nil]
  | _ :: _, [] => by simp [not_lt_of_ge (List.isPrefix_le List.nil_prefix)]
  | x :: xs, y :: ys => by
    change List.Lex (· < ·) (f x :: xs.map f) (f y :: ys.map f) ↔
      List.Lex (· < ·) (x :: xs) (y :: ys)
    rw [List.cons_lex_cons_iff, List.cons_lex_cons_iff, hf.lt_iff_lt, hf.injective.eq_iff]
    exact or_congr_right (and_congr_right fun _ => map_lt_map_iff_of_strictMono hf)

private theorem maxSuffixPos_map_strictMono {β : Type v} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) :
    maxSuffixPos (w.map f) = maxSuffixPos w := by
  simp only [maxSuffixPos, List.length_map]
  congr 1
  funext best i
  simp only [← List.map_drop, map_lt_map_iff_of_strictMono hf]

/-- At a maximal suffix `v₁ = w.drop (maxSuffixPos w)`, no nonempty word prefix-compatible with
`v₁` can be a suffix of `w.take (maxSuffixPos w)`. -/
private theorem not_suffix_take_maxSuffixPos {w r : List α} (hr_ne : r ≠ [])
    (hv_compat : r <+: w.drop (maxSuffixPos w) ∨ w.drop (maxSuffixPos w) <+: r) :
    ¬ (r <:+ w.take (maxSuffixPos w)) := by
  set l₁ := maxSuffixPos w
  set u₁ := w.take l₁
  set v₁ := w.drop l₁
  have hw_eq : u₁ ++ v₁ = w := List.take_append_drop l₁ w
  have hr_pos : 0 < r.length := List.length_pos_iff.mpr hr_ne
  intro hru
  have hrv_suf : r ++ v₁ <:+ w := by
    obtain ⟨s, hs⟩ := hru
    exact ⟨s, by rw [← hw_eq, ← hs, List.append_assoc]⟩
  have hrv_le : r ++ v₁ ≤ v₁ := suffix_le_drop_maxSuffixPos hrv_suf
  rcases hv_compat with ⟨v₁', hv₁'⟩ | hv₁r
  · have hv₁'_suf : v₁' <:+ w := ⟨u₁ ++ r, by rw [← hw_eq, ← hv₁', List.append_assoc]⟩
    have hv₁'_le : v₁' ≤ v₁ := suffix_le_drop_maxSuffixPos hv₁'_suf
    have hrv_le' : r ++ v₁ ≤ r ++ v₁' := by simpa only [hv₁'] using hrv_le
    have hv₁_le : v₁ ≤ v₁' :=
      le_of_not_gt fun hlt => not_lt_of_ge hrv_le' (List.Lex.append_left (· < ·) hlt r)
    have heq : v₁ = v₁' := le_antisymm hv₁_le hv₁'_le
    have := congrArg List.length hv₁'
    simp only [List.length_append, heq] at this
    omega
  · have hv₁_lt : v₁ < r ++ v₁ :=
      lt_of_isPrefix_of_length_lt (hv₁r.trans (List.prefix_append r v₁))
        (by
          simp only [List.length_append]
          omega)
    exact not_lt_of_ge hrv_le hv₁_lt

/-- Core asymmetric step of Crochemore–Perrin Theorem 3.1: when the dual maximal suffix starts at
or before the direct maximal suffix (`l₂ ≤ l₁`), every local period at `(w.take l₁, w.drop l₁)` is
a global period of `w`. -/
private theorem hasPeriod_of_isLocalPeriod_maxSuffix {w : List α} (hw : w ≠ [])
    (hle : maxSuffixPos (w.map OrderDual.toDual) ≤ maxSuffixPos w)
    {d : ℕ} (hloc : IsLocalPeriod (w.take (maxSuffixPos w)) (w.drop (maxSuffixPos w)) d) :
    w.HasPeriod d := by
  set l₁ := maxSuffixPos w
  set l₂ := maxSuffixPos (w.map OrderDual.toDual)
  set u₁ := w.take l₁
  set v₁ := w.drop l₁
  have hw_eq : u₁ ++ v₁ = w := List.take_append_drop l₁ w
  have hu₁_len : u₁.length = l₁ := List.length_take_of_le (maxSuffixPos_lt hw).le
  have hne_split : u₁ ++ v₁ ≠ [] := by rwa [hw_eq]
  obtain ⟨r, hr_len, hr_ne, hu_compat, hv_compat⟩ := hloc
  have hu₁r : u₁ <:+ r := hu_compat.resolve_left (not_suffix_take_maxSuffixPos hr_ne hv_compat)
  have hstr := ((isLocalPeriod_iff hne_split).mp ⟨r, hr_len, hr_ne, Or.inr hu₁r, hv_compat⟩).2
  rw [hasPeriod_iff_getElem]
  rcases hv_compat with ⟨v₁', hv₁'⟩ | hv₁r
  · have hv₁'_pref : v₁' <+: v₁ := by
      by_contra hnp
      have hv₁'_suf : v₁' <:+ w := ⟨u₁ ++ r, by rw [← hw_eq, ← hv₁', List.append_assoc]⟩
      have hdual_lt : v₁.map OrderDual.toDual < v₁'.map OrderDual.toDual :=
        map_toDual_lt_of_le_of_not_isPrefix (suffix_le_drop_maxSuffixPos hv₁'_suf) hnp
      let z := u₁.drop l₂
      have hz_v₁_eq : z ++ v₁ = w.drop l₂ := by
        rw [← hw_eq, List.drop_append_of_le_length (by omega)]
      have hz_v₁'_suf : z ++ v₁' <:+ w := by
        obtain ⟨t, ht⟩ := (List.drop_suffix l₂ u₁).trans hu₁r
        exact ⟨u₁ ++ t, by rw [← hw_eq, ← hv₁', ← ht, List.append_assoc, List.append_assoc]⟩
      have hdual_le : (z ++ v₁').map OrderDual.toDual ≤ (w.map OrderDual.toDual).drop l₂ :=
        suffix_le_drop_maxSuffixPos (hz_v₁'_suf.map OrderDual.toDual)
      rw [← List.map_drop, ← hz_v₁_eq, List.map_append, List.map_append] at hdual_le
      exact not_lt_of_ge hdual_le (List.Lex.append_left (· < ·) hdual_lt (z.map OrderDual.toDual))
    have hv₁_per : v₁.HasPeriod d := by
      have hr_take : v₁.take d = r := by rw [← hv₁', ← hr_len, List.take_left]
      rw [List.HasPeriod, hr_take]
      conv_lhs => rw [← hv₁']
      exact (List.prefix_append_right_inj r).mpr hv₁'_pref
    intro i hi
    by_cases hil : i < l₁
    · have hlj : l₁ ≤ i + d := by
        have := hu₁r.length_le
        omega
      simpa only [hw_eq] using hstr i (i + d) (hu₁_len ▸ hil) (hu₁_len ▸ hlj) (hw_eq.symm ▸ hi) rfl
    · have hget := hasPeriod_iff_getElem.mp hv₁_per (i - l₁) (by
        simp only [v₁, List.length_drop]
        omega)
      simp only [v₁, List.getElem_drop] at hget
      have h1 : l₁ + (i - l₁) = i := by omega
      have h2 : l₁ + (i - l₁ + d) = i + d := by omega
      simpa only [h1, h2] using hget
  · have hu_le : l₁ ≤ d := hu₁_len ▸ hr_len ▸ hu₁r.length_le
    have hv_le : v₁.length ≤ d := hr_len ▸ hv₁r.length_le
    intro i hi
    have hil : i < l₁ := by
      simp only [v₁, List.length_drop] at hv_le
      omega
    have hlj : l₁ ≤ i + d := by omega
    simpa only [hw_eq] using hstr i (i + d) (hu₁_len ▸ hil) (hu₁_len ▸ hlj) (hw_eq.symm ▸ hi) rfl

/-- Critical split position of `w` computed from the lexicographically maximal suffixes under `≤`
and its dual `≥` (`[CrochemorePerrin1991]`, Theorem 3.1): returns the larger prefix length of the
two maximal suffixes (`0` when `w = []` or `w` is unary). -/
def criticalSplitPos (w : List α) : ℕ :=
  max (maxSuffixPos w) (maxSuffixPos (w.map OrderDual.toDual))

/-- For every nonempty word `w`, `criticalSplitPos w < w.length`. -/
theorem criticalSplitPos_lt {w : List α} (hw : w ≠ []) :
    criticalSplitPos w < w.length := by
  have hwd : w.map OrderDual.toDual ≠ [] := by simpa using hw
  exact max_lt (maxSuffixPos_lt hw)
    (by simpa [List.length_map] using maxSuffixPos_lt hwd)

/-- The maximal-suffix critical split lies strictly before every positive period of `w`. -/
theorem criticalSplitPos_lt_of_hasPeriod {w : List α} {p : ℕ} (hp : 0 < p)
    (hper : w.HasPeriod p) :
    criticalSplitPos w < p := by
  have hper_d : (w.map OrderDual.toDual).HasPeriod p :=
    (hasPeriod_map_iff fun _ _ _ _ h => OrderDual.toDual.injective h).mpr hper
  exact max_lt (maxSuffixPos_lt_of_hasPeriod hp hper)
    (maxSuffixPos_lt_of_hasPeriod hp hper_d)

/-- For every nonempty word `w`, `criticalSplitPos w < minPeriod w`. -/
theorem criticalSplitPos_lt_minPeriod {w : List α} (hw : w ≠ []) :
    criticalSplitPos w < minPeriod w :=
  criticalSplitPos_lt_of_hasPeriod (minPeriod_pos hw) (hasPeriod_minPeriod w)

/-- **Maximal-Suffix Critical Factorization Theorem** (`[CrochemorePerrin1991]`, Theorem 3.1):
at the split `l = criticalSplitPos w` of a nonempty word `w`, the local periods coincide with the
positive global periods of `w`. -/
theorem isLocalPeriod_criticalSplitPos_iff {w : List α} (hw : w ≠ []) (d : ℕ) :
    IsLocalPeriod (w.take (criticalSplitPos w)) (w.drop (criticalSplitPos w)) d ↔
      0 < d ∧ w.HasPeriod d := by
  set l := criticalSplitPos w
  have hw_eq : w.take l ++ w.drop l = w := List.take_append_drop l w
  have hne : w.take l ++ w.drop l ≠ [] := by rwa [hw_eq]
  refine ⟨fun hloc => ⟨?_, ?_⟩, fun ⟨hd, hper⟩ =>
    isLocalPeriod_of_hasPeriod hne hd (hw_eq.symm ▸ hper)⟩
  · exact ((isLocalPeriod_iff hne).mp hloc).1
  · rcases le_total (maxSuffixPos (w.map OrderDual.toDual)) (maxSuffixPos w) with hle | hle
    · have hl : l = maxSuffixPos w := max_eq_left hle
      exact hasPeriod_of_isLocalPeriod_maxSuffix hw hle (hl ▸ hloc)
    · have hl : l = maxSuffixPos (w.map OrderDual.toDual) := max_eq_right hle
      set wd := w.map OrderDual.toDual
      have hwd_ne : wd ≠ [] := by simpa [wd] using hw
      have hstrict : StrictMono (OrderDual.toDual ∘ OrderDual.toDual : α → αᵒᵈᵒᵈ) :=
        fun _ _ h => OrderDual.toDual_lt_toDual.mpr (OrderDual.toDual_lt_toDual.mpr h)
      have hdd_eq : maxSuffixPos (wd.map OrderDual.toDual) = maxSuffixPos w := by
        simpa only [wd, List.map_map] using maxSuffixPos_map_strictMono hstrict w
      have hle_dual : maxSuffixPos (wd.map OrderDual.toDual) ≤ maxSuffixPos wd :=
        hdd_eq.symm ▸ hle
      have hloc_d : IsLocalPeriod (wd.take (maxSuffixPos wd)) (wd.drop (maxSuffixPos wd)) d := by
        dsimp only [wd]
        rw [← hl, ← List.map_take, ← List.map_drop]
        exact (isLocalPeriod_map_iff hne
          (fun _ _ _ _ h => OrderDual.toDual.injective h)).mpr hloc
      exact (hasPeriod_map_iff (f := OrderDual.toDual)
        (fun _ _ _ _ h => OrderDual.toDual.injective h)).mp
        (hasPeriod_of_isLocalPeriod_maxSuffix hwd_ne hle_dual hloc_d)

/-- At `criticalSplitPos w`, the minimal local period equals the global minimal period of `w`
(`[CrochemorePerrin1991]`, Theorem 3.1). -/
theorem localPeriod_criticalSplitPos {w : List α} (hw : w ≠ []) :
    localPeriod (w.take (criticalSplitPos w)) (w.drop (criticalSplitPos w)) = minPeriod w := by
  have hw_eq : w.take (criticalSplitPos w) ++ w.drop (criticalSplitPos w) = w :=
    List.take_append_drop _ w
  have hne : w.take (criticalSplitPos w) ++ w.drop (criticalSplitPos w) ≠ [] := by rwa [hw_eq]
  have hle : localPeriod (w.take (criticalSplitPos w)) (w.drop (criticalSplitPos w)) ≤
      minPeriod w := by
    have h := localPeriod_le_minPeriod (w.take (criticalSplitPos w))
      (w.drop (criticalSplitPos w))
    rwa [hw_eq] at h
  refine Nat.le_antisymm hle ?_
  have ⟨hd_pos, hper⟩ :=
    (isLocalPeriod_criticalSplitPos_iff hw _).mp (isLocalPeriod_localPeriod hne)
  exact minPeriod_le_of_hasPeriod hd_pos hper

/-- Whenever `1 < minPeriod w`, the maximal-suffix split position is strictly positive (so the
prefix `w.take (criticalSplitPos w)` is nonempty). -/
theorem criticalSplitPos_pos_of_one_lt_minPeriod {w : List α} (h : 1 < minPeriod w) :
    0 < criticalSplitPos w := by
  have hw : w ≠ [] := by
    rintro rfl
    simp at h
  by_contra h0
  have hzero : criticalSplitPos w = 0 := by omega
  have h1 : maxSuffixPos w = 0 := by
    have : maxSuffixPos w ≤ criticalSplitPos w := le_max_left _ _
    omega
  have h2 : maxSuffixPos (w.map OrderDual.toDual) = 0 := by
    have : maxSuffixPos (w.map OrderDual.toDual) ≤ criticalSplitPos w := le_max_right _ _
    omega
  have head_le : ∀ {β : Type u} [LinearOrder β] {a b : β} {as bs : List β},
      a :: as ≤ b :: bs → a ≤ b := fun hh =>
    (List.cons_le_cons_iff'.mp hh).elim le_of_lt (fun p => p.1.le)
  have hconst : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = w[0]'(List.length_pos_iff.mpr hw) := by
    intro i hi
    have hdrop1 := drop_le_drop_maxSuffixPos w i
    rw [h1, List.drop_zero] at hdrop1
    have hdrop2 := drop_le_drop_maxSuffixPos (w.map OrderDual.toDual) i
    rw [h2, List.drop_zero] at hdrop2
    have hcons_w : w = w[0]'(List.length_pos_iff.mpr hw) :: w.drop 1 := by
      cases w with
      | nil => exact absurd rfl hw
      | cons _ _ => rfl
    have hcons_i : w.drop i = w[i]'hi :: w.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hdrop1' : w[i]'hi :: w.drop (i + 1) ≤ w[0]'(List.length_pos_iff.mpr hw) :: w.drop 1 := by
      simpa only [← hcons_i, ← hcons_w] using hdrop1
    have hle1 : w[i]'hi ≤ w[0]'(List.length_pos_iff.mpr hw) := head_le hdrop1'
    have hle2 : w[0]'(List.length_pos_iff.mpr hw) ≤ w[i]'hi := by
      have hdrop2' : OrderDual.toDual (w[i]'hi) :: (w.drop (i + 1)).map OrderDual.toDual ≤
          OrderDual.toDual (w[0]'(List.length_pos_iff.mpr hw)) ::
            (w.drop 1).map OrderDual.toDual := by
        simpa only [← List.map_cons, ← hcons_i, ← hcons_w, ← List.map_drop] using hdrop2
      exact OrderDual.toDual_le_toDual.mp (head_le hdrop2')
    exact le_antisymm hle1 hle2
  have hper1 : w.HasPeriod 1 :=
    hasPeriod_iff_getElem.mpr fun i hi => (hconst i (by omega)).trans (hconst (i + 1) hi).symm
  have := minPeriod_le_of_hasPeriod Nat.one_pos hper1
  omega

end MaximalSuffix

/-! ## Critical Factorization Theorem (`[ChoffrutKarhumaki1997]`, Theorem 6.2) -/

section CriticalFactorizationTheorem

variable {α : Type u}

/-- **Critical Factorization Theorem** (`[ChoffrutKarhumaki1997]`, Vol. 1, Chapter 6, §6.3,
Theorem 6.2, p. 382): every word `w` of length at least `2` admits a nontrivial factorization
`w = u ++ v` (`u ≠ []`, `v ≠ []`) whose local period equals the global minimal period of `w`;
moreover, whenever `1 < w.minPeriod`, the prefix can be chosen strictly shorter than the
global period (`u.length < w.minPeriod`).

The boundary guard `1 < w.minPeriod` on the strict-prefix clause is sharp: a unary word of
length at least `2` has `w.minPeriod = 1` and still admits a nontrivial critical factorization
(e.g., `u = w.take 1`, `v = w.drop 1`), whereas no nonempty prefix `u` can satisfy `u.length < 1`.
-/
theorem exists_criticalFactorization [DecidableEq α] {w : List α} (hw : 2 ≤ w.length) :
    ∃ u v : List α, u ++ v = w ∧ u ≠ [] ∧ v ≠ [] ∧
      localPeriod u v = minPeriod w ∧
      (1 < minPeriod w → u.length < minPeriod w) := by
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases hgt : 1 < minPeriod w
  · -- Non-unary case: encode letters by first index `List.idxOf` into `ℕ` and apply
    -- `criticalSplitPos`.
    let enc : α → ℕ := fun a => w.idxOf a
    have henc_inj : ∀ a ∈ w, ∀ b ∈ w, enc a = enc b → a = b :=
      fun _ ha _ _ h => (List.idxOf_inj ha).mp h
    let w' : List ℕ := w.map enc
    have hw'_per : minPeriod w' = minPeriod w := minPeriod_map henc_inj
    have hw'_ne : w' ≠ [] := by simpa [w'] using hw_ne
    let l := criticalSplitPos w'
    have hl_pos : 0 < l := criticalSplitPos_pos_of_one_lt_minPeriod (hw'_per ▸ hgt)
    have hl_lt_len : l < w.length := by
      simpa [w', List.length_map] using criticalSplitPos_lt hw'_ne
    have hl_lt_per : l < minPeriod w := hw'_per ▸ criticalSplitPos_lt_minPeriod hw'_ne
    refine ⟨w.take l, w.drop l, List.take_append_drop l w,
      List.ne_nil_of_length_pos (by
        rw [List.length_take]
        omega),
      List.ne_nil_of_length_pos (by
        rw [List.length_drop]
        omega),
      ?_, fun _ => by
        rw [List.length_take]
        omega⟩
    have hloc_map : localPeriod ((w.take l).map enc) ((w.drop l).map enc) =
        localPeriod (w.take l) (w.drop l) :=
      localPeriod_map (by rwa [List.take_append_drop])
    rw [← hloc_map, List.map_take, List.map_drop]
    exact (localPeriod_criticalSplitPos hw'_ne).trans hw'_per
  · -- Unary case (`minPeriod w = 1`): split at position `1`.
    have hp1 : minPeriod w = 1 := by
      have := minPeriod_pos hw_ne
      omega
    refine ⟨w.take 1, w.drop 1, List.take_append_drop 1 w,
      List.ne_nil_of_length_pos (by
        rw [List.length_take]
        omega),
      List.ne_nil_of_length_pos (by
        rw [List.length_drop]
        omega),
      ?_, fun h => absurd h hgt⟩
    have hne : w.take 1 ++ w.drop 1 ≠ [] := by rwa [List.take_append_drop]
    have hle := localPeriod_le_minPeriod (w.take 1) (w.drop 1)
    rw [List.take_append_drop, hp1] at hle
    have hpos := localPeriod_pos hne
    omega

end CriticalFactorizationTheorem

/-! ## Boundary witnesses -/

-- Unary word `[0, 0]`: `minPeriod = 1`, nontrivial critical split `([0], [0])`, and no
-- nonempty prefix can be strictly shorter than period `1`.
private example :
    minPeriod ([0, 0] : List ℕ) = 1 ∧
      localPeriod ([0] : List ℕ) [0] = 1 ∧
      ¬ ∃ u v : List ℕ, u ++ v = [0, 0] ∧ u ≠ [] ∧ u.length < minPeriod ([0, 0] : List ℕ) := by
  have h1 : minPeriod ([0, 0] : List ℕ) = 1 :=
    (minPeriod_eq_iff (by decide)).mpr ⟨Nat.one_pos, by decide, fun _ hq _ => hq⟩
  refine ⟨h1, by decide, ?_⟩
  rintro ⟨u, _, _, hu, hlt⟩
  have : 0 < u.length := List.length_pos_iff.mpr hu
  omega

-- Non-unary word `[0, 1, 0]`: `minPeriod = 2`, `criticalSplitPos = 1 < 2`, critical split.
private example :
    minPeriod ([0, 1, 0] : List ℕ) = 2 ∧
      criticalSplitPos ([0, 1, 0] : List ℕ) = 1 ∧
      localPeriod ([0] : List ℕ) [1, 0] = 2 := by
  have hcrit : criticalSplitPos ([0, 1, 0] : List ℕ) = 1 := by decide
  have hloc : localPeriod ([0] : List ℕ) [1, 0] = 2 := by decide
  have hmin : minPeriod ([0, 1, 0] : List ℕ) = 2 := by
    have := localPeriod_criticalSplitPos (w := ([0, 1, 0] : List ℕ)) (by decide)
    rw [hcrit] at this
    exact this.symm.trans hloc
  exact ⟨hmin, hcrit, hloc⟩

-- Dual-order word `[1, 0, 0, 1]`: `maxSuffixPos = 0` under `≤`, while `criticalSplitPos = 1 < 3`.
private example :
    minPeriod ([1, 0, 0, 1] : List ℕ) = 3 ∧
      maxSuffixPos ([1, 0, 0, 1] : List ℕ) = 0 ∧
      criticalSplitPos ([1, 0, 0, 1] : List ℕ) = 1 ∧
      localPeriod ([1] : List ℕ) [0, 0, 1] = 3 := by
  have hcrit : criticalSplitPos ([1, 0, 0, 1] : List ℕ) = 1 := by decide
  have hloc : localPeriod ([1] : List ℕ) [0, 0, 1] = 3 := by decide
  have hmin : minPeriod ([1, 0, 0, 1] : List ℕ) = 3 := by
    have := localPeriod_criticalSplitPos (w := ([1, 0, 0, 1] : List ℕ)) (by decide)
    rw [hcrit] at this
    exact this.symm.trans hloc
  exact ⟨hmin, by decide, hcrit, hloc⟩

-- Non-critical factorization witness: `[0, 0, 1, 0]` split at position `1` has local period
-- `1 < 3 = minPeriod`.
private example :
    localPeriod ([0] : List ℕ) [0, 1, 0] = 1 ∧
      minPeriod ([0, 0, 1, 0] : List ℕ) = 3 := by
  have hcrit : criticalSplitPos ([0, 0, 1, 0] : List ℕ) = 2 := by decide
  have hloc : localPeriod ([0, 0] : List ℕ) [1, 0] = 3 := by decide
  have hmin : minPeriod ([0, 0, 1, 0] : List ℕ) = 3 := by
    have := localPeriod_criticalSplitPos (w := ([0, 0, 1, 0] : List ℕ)) (by decide)
    rw [hcrit] at this
    exact this.symm.trans hloc
  exact ⟨by decide, hmin⟩

end Cslib.Combinatorics.Words
