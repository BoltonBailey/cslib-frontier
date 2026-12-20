/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.List.Period
import CslibFrontier.Foundations.Data.List.Factors

/-!
# Word Borders, Periods, and the KMP Prefix Function

This module develops the combinatorics of word borders, periods, and the Knuth–Morris–Pratt
prefix (failure) function over lists with decidable equality (`[KnuthMorrisPratt1977]`;
`[CLRS2009]`, Section 32.4).

A length `k < w.length` is a *proper border length* of a word `w` (`IsProperBorderLen w k`) when
the prefix `w.take k` is also a suffix of `w`. Equivalently, `d = w.length - k` is a positive
*period* of `w` (`List.HasPeriod w d`), meaning `w[i] = w[i + d]` whenever `i + d < w.length`.

To treat failure-table construction and text scanning uniformly, we define
`maxPrefixSuffixUpTo p t B` as the largest length `k ≤ B` with `k ≤ p.length` such that `p.take k`
is a suffix of `t`. Specializing `t = w` and `B = w.length - 1` yields the maximum proper border
length `maxBorderLen w` (dual to `Cslib.ForMathlib.List.minPeriod w` via
`minPeriod_add_maxBorderLen`) and the KMP
prefix function `borderLen p q = maxBorderLen (p.take q)` (corresponding to $\pi[q]$ in
`[CLRS2009]`, Section 32.4 for $1 \le q \le |p|$).

## Main definitions

* `Cslib.Algorithms.Lean.KMP.IsProperBorderLen`: `k < w.length` and `w.take k <:+ w`.
* `Cslib.Algorithms.Lean.KMP.maxPrefixSuffixUpTo`: largest `k ≤ B` with `k ≤ |p|` and
  `p.take k <:+ t`.
* `Cslib.Algorithms.Lean.KMP.maxBorderLen`: maximum proper border length of `w` (`0` on `[]`).
* `Cslib.Algorithms.Lean.KMP.borderLen`: KMP prefix value `maxBorderLen (p.take q)`.
* `Cslib.Algorithms.Lean.KMP.borderChain`: strictly decreasing list of all proper border lengths
  of `p.take q` obtained by iterating `k ↦ borderLen p k`.
* `Cslib.Algorithms.Lean.KMP.nextLen`: pure KMP automaton transition updating a matched prefix
  length `k < p.length` upon reading character `c`.
* `Cslib.Algorithms.Lean.KMP.dfaStep`: exact transition function of the string-matching DFA for
  `p` on states `0, …, p.length`.

## Main results

* `Cslib.Algorithms.Lean.KMP.isProperBorderLen_iff_hasPeriod`: `IsProperBorderLen w k` holds iff
  `k < w.length` and `w.HasPeriod (w.length - k)`.
* `Cslib.Algorithms.Lean.KMP.minPeriod_add_maxBorderLen`:
  `Cslib.ForMathlib.List.minPeriod w + maxBorderLen w = w.length`.
* `Cslib.Algorithms.Lean.KMP.IsProperBorderLen.trans` and `IsProperBorderLen.to_take`: proper
  borders of `w` strictly shorter than a proper border `k` are exactly the proper borders of
  `w.take k`.
* `Cslib.Algorithms.Lean.KMP.mem_borderChain_iff` and `pairwise_gt_borderChain`: iterating
  `k ↦ borderLen p k` enumerates all proper border lengths of `p.take q` in strictly decreasing
  order (`[CLRS2009]`, Lemma 32.5).
* `Cslib.Algorithms.Lean.KMP.maxPrefixSuffixUpTo_append_singleton`: extending `t` by one character
  `c` updates `maxPrefixSuffixUpTo p t B` (`B < p.length`) via `nextLen p · c`, specializing both
  to `borderLen_succ` (`[CLRS2009]`, Lemma 32.6 and Corollary 32.7) and to the KMP text-scanning
  step.
* `Cslib.Algorithms.Lean.KMP.dfaStep_eq_maxPrefixSuffixUpTo`, `dfaStep_maxPrefixSuffixUpTo`, and
  `dfaStep_eq_borderLen`: exact prefix-suffix semantics and border-link recurrence
  (`[CrochemoreHancart1997]`, §6.2, Lemma 6.1, p. 424) for `dfaStep`.

## References

* [D. E. Knuth, J. H. Morris, Jr., and V. R. Pratt, *Fast Pattern Matching in
  Strings*][KnuthMorrisPratt1977]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  3rd ed., Section 32.4][CLRS2009]
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §6.2
-/

public section

namespace Cslib.Algorithms.Lean.KMP

open Cslib.ForMathlib.List (hasPeriod_iff_getElem minPeriod minPeriod_eq_iff)

/-! ## One-character suffix extension -/

/-- Extending a prefix `p.take j` (`j < p.length`) to `p.take (j + 1)` matches a suffix of
`t ++ [c]` iff `p.take j <:+ t` and `p[j] = c`. -/
private theorem take_succ_isSuffix_append_iff {α : Type*} {p t : List α} {c : α} {j : ℕ}
    (hj : j < p.length) :
    p.take (j + 1) <:+ t ++ [c] ↔ p.take j <:+ t ∧ p[j] = c := by
  rw [List.take_add_one, getElem?_pos p j hj, Option.toList_some,
    List.append_singleton_isSuffix_iff]

/-! ## Proper borders and periods -/

/-- `k` is a proper border length of `w` if `k < w.length` and the length-`k` prefix `w.take k`
is also a suffix of `w`. -/
@[expose] def IsProperBorderLen {α : Type*} (w : List α) (k : ℕ) : Prop :=
  k < w.length ∧ w.take k <:+ w

theorem isProperBorderLen_zero {α : Type*} {w : List α} (hw : 0 < w.length) :
    IsProperBorderLen w 0 :=
  ⟨hw, List.nil_suffix⟩

theorem not_isProperBorderLen_nil {α : Type*} (k : ℕ) : ¬ IsProperBorderLen ([] : List α) k :=
  fun ⟨hk, _⟩ => Nat.not_lt_zero k hk

theorem isProperBorderLen_iff_take_eq_drop {α : Type*} {w : List α} {k : ℕ} :
    IsProperBorderLen w k ↔ k < w.length ∧ w.take k = w.drop (w.length - k) :=
  and_congr_right fun hk => by
    rw [List.suffix_iff_eq_drop, List.length_take_of_le hk.le]

theorem isProperBorderLen_iff_exists_border {α : Type*} {w : List α} {k : ℕ} :
    IsProperBorderLen w k ↔
      ∃ b : List α, b.length = k ∧ b.length < w.length ∧ b <+: w ∧ b <:+ w :=
  ⟨fun ⟨hk, hsuf⟩ => ⟨w.take k, List.length_take_of_le hk.le,
      (List.length_take_of_le hk.le).trans_lt hk, List.take_prefix k w, hsuf⟩,
    fun ⟨_, hbk, hk, hpref, hsuf⟩ => ⟨hbk ▸ hk, (hbk ▸ List.prefix_iff_eq_take.mp hpref) ▸ hsuf⟩⟩

/-- Border-period duality: `k < w.length` is a proper border length of `w` iff `w.length - k` is
a period of `w`. -/
theorem isProperBorderLen_iff_hasPeriod {α : Type*} {w : List α} {k : ℕ} :
    IsProperBorderLen w k ↔ k < w.length ∧ w.HasPeriod (w.length - k) := by
  rw [isProperBorderLen_iff_take_eq_drop]
  refine and_congr_right fun hk => ?_
  rw [hasPeriod_iff_getElem]
  simp only [List.ext_getElem_iff, List.length_take, List.length_drop, List.getElem_take,
    List.getElem_drop, Nat.min_eq_left hk.le, Nat.sub_sub_self hk.le, true_and]
  exact ⟨fun heq i hi => by
      simpa only [Nat.add_comm] using heq i (by omega) (by omega),
    fun hper i _ _ => by
      simpa only [Nat.add_comm] using hper i (by omega)⟩

/-- A proper border of a proper border of `w` is itself a proper border of `w`. -/
theorem IsProperBorderLen.trans {α : Type*} {w : List α} {j k : ℕ}
    (hjk : IsProperBorderLen (w.take k) j) (hkw : IsProperBorderLen w k) :
    IsProperBorderLen w j := by
  rcases hjk with ⟨hj, hsufj⟩
  simp only [List.length_take, Nat.min_eq_left hkw.1.le] at hj
  rw [List.take_take, Nat.min_eq_left hj.le] at hsufj
  exact ⟨hj.trans hkw.1, hsufj.trans hkw.2⟩

/-- Any proper border of `w` strictly shorter than a proper border `k` of `w` is a proper border
of `w.take k`. -/
theorem IsProperBorderLen.to_take {α : Type*} {w : List α} {j k : ℕ}
    (hjw : IsProperBorderLen w j) (hkw : IsProperBorderLen w k) (hlt : j < k) :
    IsProperBorderLen (w.take k) j := by
  rcases hjw with ⟨hj, hsufj⟩
  rcases hkw with ⟨hk, hsufk⟩
  refine ⟨by simp only [List.length_take]; omega, ?_⟩
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  exact List.suffix_of_suffix_length_le hsufj hsufk (by simp only [List.length_take]; omega)

/-! ## Maximum prefix-suffix lengths, maximum borders, and minimum periods -/

/-- Largest length `k ≤ B` with `k ≤ p.length` such that `p.take k <:+ t`. -/
@[expose] def maxPrefixSuffixUpTo {α : Type*} [DecidableEq α] (p t : List α) : ℕ → ℕ
  | 0 => 0
  | B + 1 =>
    if B + 1 ≤ p.length ∧ p.take (B + 1) <:+ t then B + 1
    else maxPrefixSuffixUpTo p t B

theorem maxPrefixSuffixUpTo_le_bound {α : Type*} [DecidableEq α] (p t : List α) (B : ℕ) :
    maxPrefixSuffixUpTo p t B ≤ B := by
  fun_induction maxPrefixSuffixUpTo p t B <;> omega

theorem maxPrefixSuffixUpTo_le_length {α : Type*} [DecidableEq α] (p t : List α) (B : ℕ) :
    maxPrefixSuffixUpTo p t B ≤ p.length := by
  fun_induction maxPrefixSuffixUpTo p t B <;> omega

theorem take_maxPrefixSuffixUpTo_isSuffix {α : Type*} [DecidableEq α] (p t : List α) (B : ℕ) :
    p.take (maxPrefixSuffixUpTo p t B) <:+ t := by
  fun_induction maxPrefixSuffixUpTo p t B <;> simp_all

@[simp]
theorem maxPrefixSuffixUpTo_nil {α : Type*} [DecidableEq α] (p : List α) (B : ℕ) :
    maxPrefixSuffixUpTo p [] B = 0 := by
  have := (take_maxPrefixSuffixUpTo_isSuffix p [] B).length_le
  rw [List.length_take_of_le (maxPrefixSuffixUpTo_le_length p [] B), List.length_nil] at this
  omega

theorem le_maxPrefixSuffixUpTo {α : Type*} [DecidableEq α] {p t : List α} {B k : ℕ}
    (hkB : k ≤ B) (hkp : k ≤ p.length) (hsuf : p.take k <:+ t) :
    k ≤ maxPrefixSuffixUpTo p t B := by
  fun_induction maxPrefixSuffixUpTo p t B with
  | case1 | case2 => exact hkB
  | case3 B h ih =>
    rcases Nat.eq_or_lt_of_le hkB with rfl | hlt
    · exact absurd ⟨hkp, hsuf⟩ h
    · exact ih (by omega)

theorem maxPrefixSuffixUpTo_eq_length_iff {α : Type*} [DecidableEq α] (p w : List α) :
    maxPrefixSuffixUpTo p w p.length = p.length ↔ p <:+ w :=
  ⟨fun h => by
    simpa only [h, List.take_length] using take_maxPrefixSuffixUpTo_isSuffix p w p.length,
    fun hsuf => le_antisymm (maxPrefixSuffixUpTo_le_length p w p.length)
      (le_maxPrefixSuffixUpTo le_rfl le_rfl (by simpa only [List.take_length] using hsuf))⟩

theorem eq_maxPrefixSuffixUpTo_iff {α : Type*} [DecidableEq α] {p t : List α} {B m : ℕ} :
    m = maxPrefixSuffixUpTo p t B ↔
      m ≤ B ∧ m ≤ p.length ∧ p.take m <:+ t ∧
        ∀ k, m < k → k ≤ B → k ≤ p.length → ¬ (p.take k <:+ t) :=
  ⟨fun h => h ▸ ⟨maxPrefixSuffixUpTo_le_bound p t B, maxPrefixSuffixUpTo_le_length p t B,
      take_maxPrefixSuffixUpTo_isSuffix p t B,
      fun _ hlt hkB hkp hsuf => not_le.mpr hlt (le_maxPrefixSuffixUpTo hkB hkp hsuf)⟩,
    fun ⟨hmB, hmp, hmsuf, hmax⟩ => Nat.le_antisymm (le_maxPrefixSuffixUpTo hmB hmp hmsuf)
      (not_lt.mp fun hlt => hmax _ hlt (maxPrefixSuffixUpTo_le_bound p t B)
        (maxPrefixSuffixUpTo_le_length p t B) (take_maxPrefixSuffixUpTo_isSuffix p t B))⟩

/-- For `q ≤ B` and `q ≤ p.length`, the longest prefix of `p` of length at most `B` that is a
suffix of `p.take q` has length `q`. -/
theorem maxPrefixSuffixUpTo_take_self {α : Type*} [DecidableEq α] (p : List α) {q B : ℕ}
    (hqB : q ≤ B) (hqp : q ≤ p.length) :
    maxPrefixSuffixUpTo p (p.take q) B = q :=
  (eq_maxPrefixSuffixUpTo_iff.mpr ⟨hqB, hqp, List.suffix_rfl, fun k hlt _ hkp hsuf => by
    have := hsuf.length_le
    rw [List.length_take_of_le hkp, List.length_take_of_le hqp] at this
    omega⟩).symm

/-- Maximum proper border length of `w` (`0` when `w = []`). -/
@[expose] def maxBorderLen {α : Type*} [DecidableEq α] (w : List α) : ℕ :=
  maxPrefixSuffixUpTo w w (w.length - 1)

/-- The KMP prefix function $\pi[q]$: maximum proper border length of the prefix `p.take q`. -/
@[expose] def borderLen {α : Type*} [DecidableEq α] (p : List α) (q : ℕ) : ℕ :=
  maxBorderLen (p.take q)

@[simp]
theorem maxBorderLen_nil {α : Type*} [DecidableEq α] : maxBorderLen ([] : List α) = 0 := rfl

@[simp]
theorem maxBorderLen_singleton {α : Type*} [DecidableEq α] (a : α) : maxBorderLen [a] = 0 := rfl

theorem maxBorderLen_le_pred {α : Type*} [DecidableEq α] (w : List α) :
    maxBorderLen w ≤ w.length - 1 :=
  maxPrefixSuffixUpTo_le_bound w w (w.length - 1)

theorem maxBorderLen_lt_length {α : Type*} [DecidableEq α] {w : List α} (hw : 0 < w.length) :
    maxBorderLen w < w.length :=
  (maxBorderLen_le_pred w).trans_lt (Nat.sub_lt hw Nat.one_pos)

theorem isProperBorderLen_maxBorderLen {α : Type*} [DecidableEq α] {w : List α}
    (hw : 0 < w.length) : IsProperBorderLen w (maxBorderLen w) :=
  ⟨maxBorderLen_lt_length hw, take_maxPrefixSuffixUpTo_isSuffix w w (w.length - 1)⟩

theorem le_maxBorderLen_of_isProperBorderLen {α : Type*} [DecidableEq α] {w : List α} {k : ℕ}
    (h : IsProperBorderLen w k) : k ≤ maxBorderLen w :=
  le_maxPrefixSuffixUpTo (Nat.le_sub_one_of_lt h.1) h.1.le h.2

/-- Border-period duality for minimal periods: `minPeriod w + maxBorderLen w = w.length`. -/
theorem minPeriod_add_maxBorderLen {α : Type*} [DecidableEq α] (w : List α) :
    minPeriod w + maxBorderLen w = w.length := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · have hpos : 0 < w.length := List.length_pos_iff.mpr hw
    have hblt : maxBorderLen w < w.length := maxBorderLen_lt_length hpos
    have hmin : minPeriod w = w.length - maxBorderLen w := by
      rw [minPeriod_eq_iff hw]
      refine ⟨by omega,
        (isProperBorderLen_iff_hasPeriod.mp (isProperBorderLen_maxBorderLen hpos)).2,
        fun q hq hper => ?_⟩
      by_cases hqlen : q ≤ w.length
      · have := le_maxBorderLen_of_isProperBorderLen
          (isProperBorderLen_iff_hasPeriod.mpr ⟨by omega, (Nat.sub_sub_self hqlen).symm ▸ hper⟩)
        omega
      · omega
    omega

@[simp]
theorem borderLen_zero {α : Type*} [DecidableEq α] (p : List α) : borderLen p 0 = 0 := rfl

@[simp]
theorem borderLen_one {α : Type*} [DecidableEq α] (p : List α) : borderLen p 1 = 0 := by
  cases p <;> rfl

theorem borderLen_lt {α : Type*} [DecidableEq α] {p : List α} {q : ℕ}
    (hq : 0 < q) (hp : p ≠ []) : borderLen p q < q :=
  (maxBorderLen_lt_length (by grind)).trans_le (List.length_take_le q p)

theorem borderLen_eq_maxPrefixSuffixUpTo {α : Type*} [DecidableEq α] {p : List α} {q : ℕ}
    (hqp : q ≤ p.length) :
    borderLen p q = maxPrefixSuffixUpTo p (p.take q) (q - 1) := by
  apply eq_maxPrefixSuffixUpTo_iff.mpr
  have hlen : (p.take q).length = q := List.length_take_of_le hqp
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · exact ⟨le_rfl, Nat.zero_le _, List.nil_suffix, fun _ hlt hkB _ _ => by omega⟩
  · have hb : IsProperBorderLen (p.take q) (borderLen p q) :=
      isProperBorderLen_maxBorderLen (hqpos.trans_eq hlen.symm)
    have hblt : borderLen p q < q := hb.1.trans_eq hlen
    have htake_eq : p.take (borderLen p q) = (p.take q).take (borderLen p q) := by
      rw [List.take_take, Nat.min_eq_left hblt.le]
    refine ⟨Nat.le_sub_one_of_lt hblt, hblt.le.trans hqp, htake_eq ▸ hb.2,
      fun k hlt hkB _ hsuf => not_le.mpr hlt (le_maxBorderLen_of_isProperBorderLen ?_)⟩
    have hkq : k < q := by omega
    exact ⟨hkq.trans_eq hlen.symm, by rwa [List.take_take, Nat.min_eq_left hkq.le]⟩

/-! ## Prefix-function iteration (`[CLRS2009]`, Lemma 32.5) -/

/-- Strictly decreasing list of all proper border lengths of `p.take q` (empty when `q = 0` or
`p = []`), computed by iterating `k ↦ borderLen p k` (`[CLRS2009]`, Lemma 32.5). -/
def borderChain {α : Type*} [DecidableEq α] (p : List α) (q : ℕ) : List ℕ :=
  if _h : q = 0 ∨ p = [] then []
  else
    let k := borderLen p q
    if k = 0 then [0]
    else k :: borderChain p k
termination_by q
decreasing_by
  have hq : 0 < q := by omega
  have hp : p ≠ [] := fun hp0 => _h (Or.inr hp0)
  exact borderLen_lt hq hp

/-- Prefix-function iteration theorem (`[CLRS2009]`, Lemma 32.5): for `1 ≤ q ≤ p.length`,
`borderChain p q` contains exactly the proper border lengths of `p.take q`. -/
theorem mem_borderChain_iff {α : Type*} [DecidableEq α] {p : List α} {q j : ℕ}
    (hq1 : 1 ≤ q) (hqp : q ≤ p.length) :
    j ∈ borderChain p q ↔ IsProperBorderLen (p.take q) j := by
  fun_induction borderChain p q with
  | case1 => grind
  | case2 q _ k hk0 =>
    have hlen : (p.take q).length = q := List.length_take_of_le hqp
    simp only [List.mem_singleton]
    exact ⟨fun h => h ▸ isProperBorderLen_zero (by rw [hlen]; omega),
      fun hj => le_antisymm (hk0 ▸ le_maxBorderLen_of_isProperBorderLen hj) (Nat.zero_le _)⟩
  | case3 q _ k hk0 ih =>
    have hlen : (p.take q).length = q := List.length_take_of_le hqp
    have hb_proper : IsProperBorderLen (p.take q) k :=
      isProperBorderLen_maxBorderLen (by rw [hlen]; omega)
    have hklt : k < q := hlen ▸ hb_proper.1
    have htake_k : (p.take q).take k = p.take k :=
      List.take_take.trans (congrArg p.take (Nat.min_eq_left hklt.le))
    simp only [List.mem_cons, ih (by omega) (hklt.le.trans hqp), ← htake_k]
    exact ⟨fun h => h.elim (· ▸ hb_proper) (·.trans hb_proper), fun hj =>
      (Nat.eq_or_lt_of_le (le_maxBorderLen_of_isProperBorderLen hj)).imp_right
        (hj.to_take hb_proper)⟩

/-- `borderChain p q` lists proper border lengths in strictly decreasing order. -/
theorem pairwise_gt_borderChain {α : Type*} [DecidableEq α] {p : List α} {q : ℕ}
    (hqp : q ≤ p.length) :
    (borderChain p q).Pairwise (· > ·) := by
  fun_induction borderChain p q with
  | case1 => exact List.Pairwise.nil
  | case2 => exact List.pairwise_singleton _ _
  | case3 q hcond k hk0 ih =>
    have hklt : k < q := borderLen_lt (by omega) fun hp0 => hcond (Or.inr hp0)
    have hkp : k ≤ p.length := by omega
    refine List.Pairwise.cons (fun j hj => ?_) (ih hkp)
    simpa only [List.length_take_of_le hkp] using ((mem_borderChain_iff (by omega) hkp).mp hj).1

/-! ## Pure KMP automaton transition and master step theorem -/

/-- Pure KMP transition: given a matched prefix length `k < p.length` (or `0` when `p = []`) and
input character `c`, falls back along `borderLen p` until matching `p[k] = c` or exhausting
borders. -/
@[expose] def nextLen {α : Type*} [DecidableEq α] (p : List α) (k : ℕ) (c : α) : ℕ :=
  if hk : k < p.length then
    if p[k]'hk = c then k + 1
    else if k = 0 then 0
    else nextLen p (borderLen p k) c
  else 0
termination_by k
decreasing_by
  have hp : p ≠ [] := by grind
  exact borderLen_lt (by omega) hp

theorem nextLen_le_succ {α : Type*} [DecidableEq α] (p : List α) (k : ℕ) (c : α) :
    nextLen p k c ≤ k + 1 := by
  fun_induction nextLen p k c with
  | case3 k hk _ hk0 ih =>
    have hlt : borderLen p k < k := borderLen_lt (by omega) (List.ne_nil_of_length_pos (by omega))
    omega
  | _ => omega

theorem nextLen_le_length {α : Type*} [DecidableEq α] (p : List α) (k : ℕ) (c : α) :
    nextLen p k c ≤ p.length := by
  fun_induction nextLen p k c <;> omega

/-- `maxPrefixSuffixUpTo p t B` depends only on which positive lengths `j + 1 ≤ p.length` are
admissible, that is, at most the bound and naming a prefix of `p` that is a suffix of the word. -/
private theorem maxPrefixSuffixUpTo_congr {α : Type*} [DecidableEq α] {p t t' : List α}
    {B B' : ℕ}
    (h : ∀ j, j + 1 ≤ p.length →
      (j + 1 ≤ B ∧ p.take (j + 1) <:+ t ↔ j + 1 ≤ B' ∧ p.take (j + 1) <:+ t')) :
    maxPrefixSuffixUpTo p t B = maxPrefixSuffixUpTo p t' B' := by
  have h' : ∀ k, k ≤ p.length → (k ≤ B ∧ p.take k <:+ t ↔ k ≤ B' ∧ p.take k <:+ t') := by
    rintro (_ | j) hk
    · simp only [Nat.zero_le, List.take_zero, List.nil_suffix, and_self]
    · exact h j hk
  apply eq_maxPrefixSuffixUpTo_iff.mpr
  have hm := (h' _ (maxPrefixSuffixUpTo_le_length p t B)).mp
    ⟨maxPrefixSuffixUpTo_le_bound p t B, take_maxPrefixSuffixUpTo_isSuffix p t B⟩
  refine ⟨hm.1, maxPrefixSuffixUpTo_le_length p t B, hm.2, fun k hlt hkB hkp hsuf => ?_⟩
  obtain ⟨hkB', hsuf'⟩ := (h' k hkp).mpr ⟨hkB, hsuf⟩
  have := le_maxPrefixSuffixUpTo hkB' hkp hsuf'
  omega

/-- For `B ≤ p.length`, prefixes of `p` of length `j ≤ B` that are suffixes of `t` are exactly
those of length `j ≤ k` that are suffixes of `p.take k`, where `k = maxPrefixSuffixUpTo p t B`. -/
private theorem le_and_take_isSuffix_iff {α : Type*} [DecidableEq α] {p t : List α} {B j : ℕ}
    (hB : B ≤ p.length) :
    j ≤ B ∧ p.take j <:+ t ↔
      j ≤ maxPrefixSuffixUpTo p t B ∧ p.take j <:+ p.take (maxPrefixSuffixUpTo p t B) := by
  have hkB := maxPrefixSuffixUpTo_le_bound p t B
  have hksuf := take_maxPrefixSuffixUpTo_isSuffix p t B
  constructor
  · rintro ⟨hjB, hjsuf⟩
    have hjk := le_maxPrefixSuffixUpTo hjB (by omega) hjsuf
    exact ⟨hjk, List.suffix_of_suffix_length_le hjsuf hksuf
      (by simp only [List.length_take]; omega)⟩
  · rintro ⟨hjk, hjsuf⟩
    exact ⟨by omega, hjsuf.trans hksuf⟩

private theorem nextLen_eq_maxPrefixSuffixUpTo {α : Type*} [DecidableEq α]
    (p : List α) (m : ℕ) (c : α) (hm : m < p.length) :
    nextLen p m c = maxPrefixSuffixUpTo p (p.take m ++ [c]) (m + 1) := by
  fun_induction nextLen p m c with
  | case1 m hm hmatch =>
    exact eq_maxPrefixSuffixUpTo_iff.mpr ⟨Nat.le_refl _, by omega,
      (take_succ_isSuffix_append_iff hm).mpr ⟨List.suffix_rfl, hmatch⟩, fun _ _ _ _ => by omega⟩
  | case2 hm hmatch =>
    apply eq_maxPrefixSuffixUpTo_iff.mpr
    refine ⟨Nat.zero_le _, Nat.zero_le _, List.nil_suffix, fun s hslt hs_le _ hssuf => ?_⟩
    obtain rfl : s = 1 := by omega
    exact hmatch ((take_succ_isSuffix_append_iff hm).mp hssuf).2
  | case3 m hm hmatch hm0 ih =>
    have hblt : borderLen p m < m :=
      borderLen_lt (by omega) (List.ne_nil_of_length_pos (by omega))
    rw [ih (by omega), borderLen_eq_maxPrefixSuffixUpTo (Nat.le_of_lt hm)]
    refine maxPrefixSuffixUpTo_congr fun j hj => ?_
    rw [take_succ_isSuffix_append_iff (by omega), take_succ_isSuffix_append_iff (by omega),
      Nat.add_le_add_iff_right, Nat.add_le_add_iff_right, ← and_assoc, ← and_assoc,
      ← le_and_take_isSuffix_iff (by omega)]
    exact and_congr_left fun hjc => and_congr_left fun _ =>
      ⟨by omega, fun hjm => by
        have : j ≠ m := fun h => hmatch (h ▸ hjc)
        omega⟩
  | case4 m hm' => exact absurd hm hm'

/-- Master KMP step theorem: for any bound `B < p.length` and word `t`, extending `t` by one
character `c` updates `maxPrefixSuffixUpTo p t B` via `nextLen p · c`. -/
theorem maxPrefixSuffixUpTo_append_singleton {α : Type*} [DecidableEq α]
    (p t : List α) (c : α) {B : ℕ} (hB : B < p.length) :
    maxPrefixSuffixUpTo p (t ++ [c]) (B + 1) =
      nextLen p (maxPrefixSuffixUpTo p t B) c := by
  have hkp : maxPrefixSuffixUpTo p t B < p.length :=
    Nat.lt_of_le_of_lt (maxPrefixSuffixUpTo_le_bound p t B) hB
  rw [nextLen_eq_maxPrefixSuffixUpTo p _ c hkp]
  refine maxPrefixSuffixUpTo_congr fun j hj => ?_
  rw [take_succ_isSuffix_append_iff (by omega), take_succ_isSuffix_append_iff (by omega),
    Nat.add_le_add_iff_right, Nat.add_le_add_iff_right, ← and_assoc, ← and_assoc,
    le_and_take_isSuffix_iff (Nat.le_of_lt hB)]

/-- Recurrence for the KMP prefix function (`[CLRS2009]`, Lemma 32.6 and Corollary 32.7): for
`1 ≤ q < p.length`, `borderLen p (q + 1) = nextLen p (borderLen p q) p[q]`. -/
theorem borderLen_succ {α : Type*} [DecidableEq α] {p : List α} {q : ℕ}
    (hq1 : 1 ≤ q) (hqp : q < p.length) :
    borderLen p (q + 1) = nextLen p (borderLen p q) (p[q]'hqp) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [borderLen_eq_maxPrefixSuffixUpTo (Nat.succ_le_of_lt hqp),
    borderLen_eq_maxPrefixSuffixUpTo (Nat.le_of_lt hqp),
    List.take_add_one, getElem?_pos p (r + 1) hqp, Option.toList_some,
    Nat.succ_sub_one, Nat.add_sub_cancel,
    maxPrefixSuffixUpTo_append_singleton p (p.take (r + 1)) (p[r + 1]'hqp) (by omega)]

/-- Resetting a full pattern match `m = p.length` (`0 < p.length`) to `borderLen p p.length`
recovers the longest proper prefix of `p` that is a suffix of `t`. -/
theorem maxPrefixSuffixUpTo_pred_of_eq_length {α : Type*} [DecidableEq α]
    {p t : List α} (_hp : 0 < p.length)
    (hfull : maxPrefixSuffixUpTo p t p.length = p.length) :
    maxPrefixSuffixUpTo p t (p.length - 1) = borderLen p p.length := by
  have hpsuf : p <:+ t := (maxPrefixSuffixUpTo_eq_length_iff p t).mp hfull
  rw [borderLen, maxBorderLen, List.take_length]
  exact maxPrefixSuffixUpTo_congr fun j _ => and_congr_right fun _ =>
    ⟨fun hsuf => List.suffix_of_suffix_length_le hsuf hpsuf (List.length_take_le' _ _),
      (·.trans hpsuf)⟩

/-- When `maxPrefixSuffixUpTo p t p.length < p.length`, restricting the bound to `p.length - 1`
leaves the value unchanged. -/
theorem maxPrefixSuffixUpTo_pred_of_lt_length {α : Type*} [DecidableEq α]
    {p t : List α} (hlt : maxPrefixSuffixUpTo p t p.length < p.length) :
    maxPrefixSuffixUpTo p t (p.length - 1) = maxPrefixSuffixUpTo p t p.length :=
  maxPrefixSuffixUpTo_congr fun _ hj => ⟨fun ⟨_, hsuf⟩ => ⟨hj, hsuf⟩,
    fun ⟨_, hsuf⟩ => ⟨Nat.le_sub_one_of_lt ((le_maxPrefixSuffixUpTo hj hj hsuf).trans_lt hlt),
      hsuf⟩⟩

/-! ## String-matching DFA transition function -/

/-- Exact transition function of the string-matching DFA for pattern `p`: for `q < p.length` it is
`nextLen p q a`, and at the accepting state `q = p.length` (for `p ≠ []`) it falls back to
`borderLen p p.length` before taking `nextLen`. -/
@[expose] def dfaStep {α : Type*} [DecidableEq α] (p : List α) (q : ℕ) (a : α) : ℕ :=
  if q < p.length then
    nextLen p q a
  else if 0 < p.length then
    nextLen p (borderLen p p.length) a
  else
    0

theorem dfaStep_le_length {α : Type*} [DecidableEq α] (p : List α) (q : ℕ) (a : α) :
    dfaStep p q a ≤ p.length := by
  unfold dfaStep
  split_ifs
  · exact nextLen_le_length p q a
  · exact nextLen_le_length p (borderLen p p.length) a
  · exact Nat.zero_le _

/-- `dfaStep p q a` computes the length of the longest prefix of `p` that is a suffix of
`p.take q ++ [a]`. -/
theorem dfaStep_eq_maxPrefixSuffixUpTo {α : Type*} [DecidableEq α]
    (p : List α) (q : ℕ) (a : α) :
    dfaStep p q a = maxPrefixSuffixUpTo p (p.take q ++ [a]) p.length := by
  unfold dfaStep
  split_ifs with hlt hpos
  · have hq : q ≤ p.length := Nat.le_of_lt hlt
    have hstep := maxPrefixSuffixUpTo_append_singleton p (p.take q) a hlt
    rw [maxPrefixSuffixUpTo_take_self p le_rfl hq] at hstep
    rw [← hstep]
    refine eq_maxPrefixSuffixUpTo_iff.mpr ⟨maxPrefixSuffixUpTo_le_length _ _ _,
      maxPrefixSuffixUpTo_le_length _ _ _, take_maxPrefixSuffixUpTo_isSuffix _ _ _,
      fun k hgt _ hkp hsuf => ?_⟩
    have hlen : k ≤ q + 1 := by
      have := hsuf.length_le
      rw [List.length_take_of_le hkp, List.length_append, List.length_take_of_le hq,
        List.length_singleton] at this
      exact this
    exact not_le.mpr hgt (le_maxPrefixSuffixUpTo hlen hkp hsuf)
  · have htake : p.take q = p := List.take_of_length_le (Nat.le_of_not_lt hlt)
    have hB : p.length - 1 < p.length := Nat.sub_lt hpos Nat.one_pos
    have hstep := maxPrefixSuffixUpTo_append_singleton p (p.take p.length) a hB
    rw [Nat.sub_add_cancel hpos, ← borderLen_eq_maxPrefixSuffixUpTo le_rfl,
      List.take_length] at hstep
    rw [htake, hstep]
  · obtain rfl : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl

/-- Stepping from `maxPrefixSuffixUpTo p w p.length` on `a` reaches
`maxPrefixSuffixUpTo p (w ++ [a]) p.length`. -/
theorem dfaStep_maxPrefixSuffixUpTo {α : Type*} [DecidableEq α]
    (p w : List α) (a : α) :
    dfaStep p (maxPrefixSuffixUpTo p w p.length) a = maxPrefixSuffixUpTo p (w ++ [a]) p.length := by
  rcases Nat.eq_zero_or_pos p.length with hp0 | hpos
  · obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp0
    rfl
  · have hB : p.length - 1 < p.length := Nat.sub_lt hpos Nat.one_pos
    have hstep := maxPrefixSuffixUpTo_append_singleton p w a hB
    rw [Nat.sub_add_cancel hpos] at hstep
    rw [hstep]
    have hle := maxPrefixSuffixUpTo_le_length p w p.length
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [dfaStep, ite_eq_left hlt, maxPrefixSuffixUpTo_pred_of_lt_length hlt]
    · rw [dfaStep, heq, ite_eq_right (Nat.lt_irrefl _), ite_eq_left hpos,
        maxPrefixSuffixUpTo_pred_of_eq_length hpos heq]

/-- Spine transition: at `q < p.length`, reading `p[q]` advances to `q + 1`. -/
theorem dfaStep_spine {α : Type*} [DecidableEq α] {p : List α} {q : ℕ} (hq : q < p.length) :
    dfaStep p q (p[q]'hq) = q + 1 := by
  rw [dfaStep, ite_eq_left hq, nextLen, dite_eq_left hq, ite_eq_left rfl]

/-- At state `0`, every character other than `p[0]` transitions to `0`. -/
theorem dfaStep_zero_of_ne {α : Type*} [DecidableEq α] {p : List α} {a : α}
    (hne : p[0]? ≠ some a) :
    dfaStep p 0 a = 0 := by
  unfold dfaStep
  split_ifs with hlt
  · rw [nextLen, dite_eq_left hlt,
      ite_eq_right (fun h => hne (by rw [List.getElem?_eq_getElem hlt, h])), ite_eq_left rfl]
  · rfl

/-- Border-link recurrence for non-spine characters (`[CrochemoreHancart1997]`, §6.2, Lemma 6.1,
p. 424): on any character `a` not equal to `p[q]?`, `dfaStep p q a` equals
`dfaStep p (borderLen p q) a`. -/
theorem dfaStep_eq_borderLen {α : Type*} [DecidableEq α] {p : List α} {q : ℕ} {a : α}
    (hne : p[q]? ≠ some a) :
    dfaStep p q a = dfaStep p (borderLen p q) a := by
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rfl
  · rcases Nat.eq_zero_or_pos p.length with hp0 | hpos
    · obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp0
      rfl
    · have hblt_p : borderLen p q < p.length :=
        (maxBorderLen_lt_length (by rw [List.length_take]; omega)).trans_le
          (List.length_take_le' q p)
      unfold dfaStep
      rw [ite_eq_left hblt_p]
      split_ifs with hlt
      · rw [nextLen, dite_eq_left hlt,
          ite_eq_right (fun h => hne (by rw [List.getElem?_eq_getElem hlt, h])),
          ite_eq_right (by omega)]
      · simp only [borderLen, List.take_of_length_le (Nat.le_of_not_lt hlt), List.take_length]

/-- Every non-spine transition from `q` lands in a state at most `q`. -/
theorem dfaStep_le_of_nonSpine {α : Type*} [DecidableEq α] {p : List α} {q : ℕ} {a : α}
    (hne : p[q]? ≠ some a) :
    dfaStep p q a ≤ q := by
  rcases le_or_gt q p.length with hqp | hgt
  · rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · rw [dfaStep_zero_of_ne hne]
    · rw [dfaStep_eq_borderLen hne]
      have hblt : borderLen p q < q := borderLen_lt hqpos (List.ne_nil_of_length_pos (by omega))
      rw [dfaStep, ite_eq_left (hblt.trans_le hqp)]
      exact (nextLen_le_succ p (borderLen p q) a).trans hblt
  · unfold dfaStep
    split_ifs
    · exact (nextLen_le_length p q a).trans (Nat.le_of_lt hgt)
    · exact (nextLen_le_length p (borderLen p p.length) a).trans (Nat.le_of_lt hgt)
    · exact Nat.zero_le q

end Cslib.Algorithms.Lean.KMP
