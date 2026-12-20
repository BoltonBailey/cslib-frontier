/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.KMP.Search
public import CslibFrontier.Algorithms.Lean.ParameterizedMatching.Basic

/-!
# Parameterized Borders and Parameterized Knuth–Morris–Pratt Matching

Adapts the Knuth–Morris–Pratt failure-table construction and matcher of
`Cslib.Algorithms.Lean.KMP` to parameterized strings over `σ ⊕ α` and `σ ⊕ β`, comparing Baker's
`prev` codes with horizon clipping (`[Baker1996]`, Section 2, p. 30). This is the
previous-occurrence comparison with which `[AmirFarachMuthukrishnan1994]` (Theorem 2.4) run KMP
on parameter-only strings; they reduce static symbols to that case (Lemma 2.3), whereas here the
comparison is applied to `σ ⊕ α` directly. The text is encoded with `pPrevEncode` up front.

Once pattern `p` and text `t` are transformed via `pPrevEncode` into arrays over `σ ⊕ ℕ`, a
prefix match of length `k < |p|` extends across text code `d = (pPrevEncode t)[i]` if and only if
`(pPrevEncode p)[k] = pClipPrev d k`. Because `IsPMatch` is an equivalence relation closed under
`take` and `drop`, proper parameterized borders of `p.take k` form the same strictly decreasing
chain structure as ordinary word borders, allowing fallback via a `0`-indexed failure table `pi`
with `pi[q] = pBorderLen p.toList (q + 1)`.

## Source Conventions

* **Shifts and indexing:** `0`-indexed arrays and shifts, matching `Cslib.Algorithms.Lean.KMP`.
  Empty patterns return `List.range (t.size + 1)`.
* **Heterogeneous parameter types:** pattern parameters `α` and text parameters `β` may have
  distinct types (for instance `Char` and `Fin 24`), since both map into `σ ⊕ ℕ` under
  `pPrevEncode`.
* **Scope:** establishes functional soundness, completeness, strict output ordering, agreement
  with `KMP.kmpMatchesList` on static words, and pure-parameter ("isomorph") crib refutation;
  makes no machine-level running-time claim.

## Main definitions

* `Cslib.Algorithms.Lean.ParameterizedMatching.IsPSuffix`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.IsProperPBorderLen`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.pBorderLen`: parameterized suffix and proper border
  specifications, with the bounded border search
  `Cslib.Algorithms.Lean.ParameterizedMatching.maxPPrefixSuffixUpTo`, its pattern-only form
  `Cslib.Algorithms.Lean.ParameterizedMatching.maxPBorderLen`, the fallback step
  `Cslib.Algorithms.Lean.ParameterizedMatching.pNextLen`, and the table predicate
  `Cslib.Algorithms.Lean.ParameterizedMatching.IsPPrefixTableFor`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.IsPMatchAt`: parameterized occurrence of `p` in `t`
  at `0`-indexed shift `s`.
* `Cslib.Algorithms.Lean.ParameterizedMatching.pAdvance`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.computePPrefix`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.pKmpMatches`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.pKmpSearchWithPrefix`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.pKmpMatchesList`: parameterized KMP automaton step,
  failure-table builder, and exact shift matchers.
* `Cslib.Algorithms.Lean.ParameterizedMatching.isomorphMatchesList`: pure-parameter
  specialization.

## Main results

* `Cslib.Algorithms.Lean.ParameterizedMatching.maxPPrefixSuffixUpTo_append_singleton` and
  `Cslib.Algorithms.Lean.ParameterizedMatching.pBorderLen_succ`: parameterized KMP step and
  prefix-function recurrence.
* `Cslib.Algorithms.Lean.ParameterizedMatching.computePPrefix_size` and
  `Cslib.Algorithms.Lean.ParameterizedMatching.getElem_computePPrefix`: exact specification of the
  parameterized failure table.
* `Cslib.Algorithms.Lean.ParameterizedMatching.mem_pKmpMatches_iff`,
  `Cslib.Algorithms.Lean.ParameterizedMatching.pairwise_lt_pKmpMatches`, and
  `Cslib.Algorithms.Lean.ParameterizedMatching.pKmpMatchesList_eq_filter_range`: unconditional
  soundness, completeness, strict ordering, and kernel-decidable filter form.
* `Cslib.Algorithms.Lean.ParameterizedMatching.pKmpMatchesList_map_inl`: agreement with
  `KMP.kmpMatchesList` when all symbols are static.
* `Cslib.Algorithms.Lean.ParameterizedMatching.mem_isomorphMatchesList_iff` and
  `Cslib.Algorithms.Lean.ParameterizedMatching.no_injOn_infix_of_isomorphMatchesList_eq_nil`:
  pure-parameter matching and monoalphabetic crib refutation.

## Implementation notes

For refutations over many texts with `decide +kernel` through
`isomorphMatchesList_eq_filter_range`, kernel memory grows with the number and length of the
texts checked in one declaration; split large families across several declarations.

## References

* [A. Amir, M. Farach, and S. Muthukrishnan, *Alphabet Dependence in Parameterized
  Matching*][AmirFarachMuthukrishnan1994], Section 2, pp. 112–114 (Lemmas 2.2–2.3, Theorem 2.4)
* [B. S. Baker, *Parameterized Pattern Matching: Algorithms and Applications*][Baker1996],
  Section 2, p. 30
-/

public section

namespace Cslib.Algorithms.Lean.ParameterizedMatching

/-! ## Parameterized suffixes and borders -/

/-- `u` p-matches the length-`|u|` suffix of `w`. -/
@[expose] def IsPSuffix {σ α β : Type*} (u : List (σ ⊕ α)) (w : List (σ ⊕ β)) : Prop :=
  u.length ≤ w.length ∧ IsPMatch u (w.drop (w.length - u.length))

instance {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (u : List (σ ⊕ α)) (w : List (σ ⊕ β)) : Decidable (IsPSuffix u w) :=
  inferInstanceAs (Decidable (u.length ≤ w.length ∧ IsPMatch u (w.drop (w.length - u.length))))

theorem isPSuffix_nil {σ α β : Type*} (w : List (σ ⊕ β)) :
    IsPSuffix ([] : List (σ ⊕ α)) w := by
  refine ⟨Nat.zero_le _, ?_⟩
  simp only [List.length_nil, Nat.sub_zero, List.drop_length, IsPMatch.nil_iff_nil]

theorem isPSuffix_self {σ α : Type*} (w : List (σ ⊕ α)) : IsPSuffix w w := by
  refine ⟨le_rfl, ?_⟩
  simpa only [Nat.sub_self, List.drop_zero] using IsPMatch.refl w

theorem IsPSuffix.trans {σ α β γ : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)}
    {w : List (σ ⊕ γ)} (h₁ : IsPSuffix u v) (h₂ : IsPSuffix v w) : IsPSuffix u w := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  have hdrop := h₂.2.drop (v.length - u.length)
  rw [List.drop_drop] at hdrop
  have hidx : w.length - v.length + (v.length - u.length) = w.length - u.length := by
    have := h₁.1
    have := h₂.1
    omega
  rw [hidx] at hdrop
  exact h₁.2.trans hdrop

theorem IsPSuffix.of_length_le {σ α β γ : Type*} {u : List (σ ⊕ α)} {v : List (σ ⊕ β)}
    {w : List (σ ⊕ γ)} (hu : IsPSuffix u w) (hv : IsPSuffix v w) (hlen : u.length ≤ v.length) :
    IsPSuffix u v := by
  refine ⟨hlen, ?_⟩
  have hdrop := hv.2.symm.drop (v.length - u.length)
  rw [List.drop_drop] at hdrop
  have hidx : w.length - v.length + (v.length - u.length) = w.length - u.length := by
    have := hv.1
    omega
  rw [hidx] at hdrop
  exact hu.2.trans hdrop

/-- One-symbol suffix extension: for `j < p.length`, `p.take (j + 1)` p-matches a suffix of
`t ++ [x]` iff `p.take j` p-matches a suffix of `t` and `(pPrevEncode p)[j]` equals
`pClipPrev (pPrevToken t x) j`. -/
theorem take_succ_isPSuffix_append_iff {σ α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : List (σ ⊕ α)} {t : List (σ ⊕ β)} {x : σ ⊕ β} {j : ℕ} (hj : j < p.length) :
    IsPSuffix (p.take (j + 1)) (t ++ [x]) ↔
      IsPSuffix (p.take j) t ∧
        (pPrevEncode p)[j]'(by rw [length_pPrevEncode]; exact hj) =
          pClipPrev (pPrevToken t x) j := by
  have hlen_j1 : (p.take (j + 1)).length = j + 1 := List.length_take_of_le (Nat.succ_le_of_lt hj)
  have hlen_j : (p.take j).length = j := List.length_take_of_le hj.le
  unfold IsPSuffix
  rw [hlen_j1, hlen_j, List.length_append, List.length_singleton]
  by_cases hjt : j ≤ t.length
  · have hjt1 : j + 1 ≤ t.length + 1 := Nat.succ_le_succ hjt
    have hsub : t.length + 1 - (j + 1) = t.length - j := Nat.succ_sub_succ t.length j
    have hdrop : (t ++ [x]).drop (t.length - j) = t.drop (t.length - j) ++ [x] :=
      List.drop_append_of_le_length (Nat.sub_le t.length j)
    have htake : p.take (j + 1) = p.take j ++ [p[j]'hj] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
    simp only [hjt1, hjt, true_and, hsub, hdrop, htake, ← pPrevEncode_eq_iff_isPMatch,
      pPrevEncode_append_singleton, getElem_pPrevEncode p hj,
      pClipPrev_pPrevToken_eq_drop t x hjt]
    have hl_eq : (pPrevEncode (p.take j)).length =
        (pPrevEncode (t.drop (t.length - j))).length := by
      rw [length_pPrevEncode, length_pPrevEncode, hlen_j, List.length_drop]
      omega
    exact ⟨fun h =>
        ⟨(List.append_inj h hl_eq).1, List.singleton_inj.mp (List.append_inj h hl_eq).2⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  · have hnot1 : ¬ (j + 1 ≤ t.length + 1) := by omega
    simp only [hnot1, hjt, false_and]

/-- `k` is a proper parameterized border length of `w` if `k < w.length` and `w.take k`
p-matches the length-`k` suffix of `w`. -/
@[expose] def IsProperPBorderLen {σ α : Type*} (w : List (σ ⊕ α)) (k : ℕ) : Prop :=
  k < w.length ∧ IsPSuffix (w.take k) w

theorem isProperPBorderLen_zero {σ α : Type*} {w : List (σ ⊕ α)} (hw : 0 < w.length) :
    IsProperPBorderLen w 0 :=
  ⟨hw, isPSuffix_nil w⟩

theorem IsProperPBorderLen.trans {σ α : Type*} {w : List (σ ⊕ α)} {j k : ℕ}
    (hjk : IsProperPBorderLen (w.take k) j) (hkw : IsProperPBorderLen w k) :
    IsProperPBorderLen w j := by
  rcases hjk with ⟨hj, hsufj⟩
  simp only [List.length_take, Nat.min_eq_left hkw.1.le] at hj
  rw [List.take_take, Nat.min_eq_left hj.le] at hsufj
  exact ⟨hj.trans hkw.1, hsufj.trans hkw.2⟩

theorem IsProperPBorderLen.to_take {σ α : Type*} {w : List (σ ⊕ α)} {j k : ℕ}
    (hjw : IsProperPBorderLen w j) (hkw : IsProperPBorderLen w k) (hlt : j < k) :
    IsProperPBorderLen (w.take k) j := by
  rcases hjw with ⟨hj, hsufj⟩
  rcases hkw with ⟨hk, hsufk⟩
  refine ⟨by simp only [List.length_take]; omega, ?_⟩
  rw [List.take_take, Nat.min_eq_left hlt.le]
  exact hsufj.of_length_le hsufk (by simp only [List.length_take]; omega)

/-! ## Maximum parameterized prefix-suffix lengths and `pBorderLen` -/

/-- Largest `k ≤ B` with `k ≤ p.length` such that `IsPSuffix (p.take k) t`. -/
@[expose] def maxPPrefixSuffixUpTo {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) : ℕ → ℕ
  | 0 => 0
  | B + 1 =>
    if B + 1 ≤ p.length ∧ IsPSuffix (p.take (B + 1)) t then B + 1
    else maxPPrefixSuffixUpTo p t B

theorem maxPPrefixSuffixUpTo_le_bound {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) (B : ℕ) :
    maxPPrefixSuffixUpTo p t B ≤ B := by
  fun_induction maxPPrefixSuffixUpTo p t B <;> omega

theorem maxPPrefixSuffixUpTo_le_length {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) (B : ℕ) :
    maxPPrefixSuffixUpTo p t B ≤ p.length := by
  fun_induction maxPPrefixSuffixUpTo p t B <;> omega

theorem take_maxPPrefixSuffixUpTo_isPSuffix {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) (B : ℕ) :
    IsPSuffix (p.take (maxPPrefixSuffixUpTo p t B)) t := by
  fun_induction maxPPrefixSuffixUpTo p t B with
  | case1 => exact isPSuffix_nil t
  | case2 _ h => exact h.2
  | case3 _ _ ih => exact ih

@[simp]
theorem maxPPrefixSuffixUpTo_nil {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (B : ℕ) :
    maxPPrefixSuffixUpTo p ([] : List (σ ⊕ β)) B = 0 := by
  have hlen := (take_maxPPrefixSuffixUpTo_isPSuffix p ([] : List (σ ⊕ β)) B).1
  rw [List.length_take_of_le (maxPPrefixSuffixUpTo_le_length p [] B), List.length_nil] at hlen
  omega

theorem le_maxPPrefixSuffixUpTo {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : List (σ ⊕ α)} {t : List (σ ⊕ β)} {B k : ℕ}
    (hkB : k ≤ B) (hkp : k ≤ p.length) (hsuf : IsPSuffix (p.take k) t) :
    k ≤ maxPPrefixSuffixUpTo p t B := by
  fun_induction maxPPrefixSuffixUpTo p t B with
  | case1 | case2 => exact hkB
  | case3 B h ih =>
    rcases Nat.eq_or_lt_of_le hkB with rfl | hlt
    · exact absurd ⟨hkp, hsuf⟩ h
    · exact ih (by omega)

theorem maxPPrefixSuffixUpTo_eq_length_iff {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (w : List (σ ⊕ β)) :
    maxPPrefixSuffixUpTo p w p.length = p.length ↔ IsPSuffix p w :=
  ⟨fun h => by
    simpa only [h, List.take_length] using take_maxPPrefixSuffixUpTo_isPSuffix p w p.length,
    fun hsuf => le_antisymm (maxPPrefixSuffixUpTo_le_length p w p.length)
      (le_maxPPrefixSuffixUpTo le_rfl le_rfl (by simpa only [List.take_length] using hsuf))⟩

theorem eq_maxPPrefixSuffixUpTo_iff {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : List (σ ⊕ α)} {t : List (σ ⊕ β)} {B m : ℕ} :
    m = maxPPrefixSuffixUpTo p t B ↔
      m ≤ B ∧ m ≤ p.length ∧ IsPSuffix (p.take m) t ∧
        ∀ k, m < k → k ≤ B → k ≤ p.length → ¬ IsPSuffix (p.take k) t :=
  ⟨fun h => h ▸ ⟨maxPPrefixSuffixUpTo_le_bound p t B, maxPPrefixSuffixUpTo_le_length p t B,
      take_maxPPrefixSuffixUpTo_isPSuffix p t B,
      fun _ hlt hkB hkp hsuf => not_le.mpr hlt (le_maxPPrefixSuffixUpTo hkB hkp hsuf)⟩,
    fun ⟨hmB, hmp, hmsuf, hmax⟩ => Nat.le_antisymm (le_maxPPrefixSuffixUpTo hmB hmp hmsuf)
      (not_lt.mp fun hlt => hmax _ hlt (maxPPrefixSuffixUpTo_le_bound p t B)
        (maxPPrefixSuffixUpTo_le_length p t B) (take_maxPPrefixSuffixUpTo_isPSuffix p t B))⟩

/-- Maximum proper parameterized border length of `w` (`0` on `[]`). -/
@[expose] def maxPBorderLen {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (w : List (σ ⊕ α)) : ℕ :=
  maxPPrefixSuffixUpTo w w (w.length - 1)

/-- Parameterized KMP prefix function: maximum proper parameterized border length of `p.take q`. -/
@[expose] def pBorderLen {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (p : List (σ ⊕ α)) (q : ℕ) : ℕ :=
  maxPBorderLen (p.take q)

@[simp]
theorem pBorderLen_zero {σ α : Type*} [DecidableEq σ] [DecidableEq α] (p : List (σ ⊕ α)) :
    pBorderLen p 0 = 0 := rfl

@[simp]
theorem pBorderLen_one {σ α : Type*} [DecidableEq σ] [DecidableEq α] (p : List (σ ⊕ α)) :
    pBorderLen p 1 = 0 := by
  cases p <;> rfl

theorem maxPBorderLen_lt_length {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {w : List (σ ⊕ α)} (hw : 0 < w.length) :
    maxPBorderLen w < w.length :=
  (maxPPrefixSuffixUpTo_le_bound w w (w.length - 1)).trans_lt (Nat.sub_lt hw Nat.one_pos)

theorem isProperPBorderLen_maxPBorderLen {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {w : List (σ ⊕ α)} (hw : 0 < w.length) :
    IsProperPBorderLen w (maxPBorderLen w) :=
  ⟨maxPBorderLen_lt_length hw, take_maxPPrefixSuffixUpTo_isPSuffix w w (w.length - 1)⟩

theorem le_maxPBorderLen_of_isProperPBorderLen {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {w : List (σ ⊕ α)} {k : ℕ} (h : IsProperPBorderLen w k) :
    k ≤ maxPBorderLen w :=
  le_maxPPrefixSuffixUpTo (Nat.le_sub_one_of_lt h.1) h.1.le h.2

theorem pBorderLen_lt {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {p : List (σ ⊕ α)} {q : ℕ} (hq : 0 < q) (hp : p ≠ []) :
    pBorderLen p q < q :=
  (maxPBorderLen_lt_length (by grind)).trans_le (List.length_take_le q p)

theorem pBorderLen_eq_maxPPrefixSuffixUpTo {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {p : List (σ ⊕ α)} {q : ℕ} (hqp : q ≤ p.length) :
    pBorderLen p q = maxPPrefixSuffixUpTo p (p.take q) (q - 1) := by
  apply eq_maxPPrefixSuffixUpTo_iff.mpr
  have hlen : (p.take q).length = q := List.length_take_of_le hqp
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · exact ⟨le_rfl, Nat.zero_le _, isPSuffix_nil _, fun _ hlt hkB _ _ => by omega⟩
  · have hb : IsProperPBorderLen (p.take q) (pBorderLen p q) :=
      isProperPBorderLen_maxPBorderLen (hqpos.trans_eq hlen.symm)
    have hblt : pBorderLen p q < q := hb.1.trans_eq hlen
    have htake_eq : p.take (pBorderLen p q) = (p.take q).take (pBorderLen p q) := by
      rw [List.take_take, Nat.min_eq_left hblt.le]
    refine ⟨Nat.le_sub_one_of_lt hblt, hblt.le.trans hqp, htake_eq ▸ hb.2,
      fun k hlt hkB _ hsuf => not_le.mpr hlt (le_maxPBorderLen_of_isProperPBorderLen ?_)⟩
    have hkq : k < q := by omega
    exact ⟨hkq.trans_eq hlen.symm, by rwa [List.take_take, Nat.min_eq_left hkq.le]⟩

private theorem le_and_take_isPSuffix_iff {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : List (σ ⊕ α)} {t : List (σ ⊕ β)} {B j : ℕ} (hB : B ≤ p.length) :
    j ≤ B ∧ IsPSuffix (p.take j) t ↔
      j ≤ maxPPrefixSuffixUpTo p t B ∧
        IsPSuffix (p.take j) (p.take (maxPPrefixSuffixUpTo p t B)) := by
  have hkB := maxPPrefixSuffixUpTo_le_bound p t B
  have hksuf := take_maxPPrefixSuffixUpTo_isPSuffix p t B
  constructor
  · rintro ⟨hjB, hjsuf⟩
    have hjk := le_maxPPrefixSuffixUpTo hjB (by omega) hjsuf
    exact ⟨hjk, hjsuf.of_length_le hksuf (by simp only [List.length_take]; omega)⟩
  · rintro ⟨hjk, hjsuf⟩
    exact ⟨by omega, hjsuf.trans hksuf⟩

/-! ## Pure parameterized KMP transition and master step theorem -/

/-- Pure parameterized KMP state transition: given matched prefix length `k` and next `prev`-code
`d : σ ⊕ ℕ`, compares `(pPrevEncode p)[k] = pClipPrev d k` and falls back along `pBorderLen p`. -/
@[expose] def pNextLen {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (p : List (σ ⊕ α)) (k : ℕ) (d : σ ⊕ ℕ) : ℕ :=
  if hk : k < p.length then
    if (pPrevEncode p)[k]'(by rw [length_pPrevEncode]; exact hk) = pClipPrev d k then k + 1
    else if k = 0 then 0
    else pNextLen p (pBorderLen p k) d
  else 0
termination_by k
decreasing_by
  exact pBorderLen_lt (by omega) (List.ne_nil_of_length_pos (by omega))

private def AdmissiblePExt {σ α : Type*} [DecidableEq α]
    (p : List (σ ⊕ α)) (m : ℕ) (d : σ ⊕ ℕ) (k : ℕ) : Prop :=
  k = 0 ∨
    ∃ (j : ℕ) (hj : j < p.length),
      k = j + 1 ∧ j ≤ m ∧ IsPSuffix (p.take j) (p.take m) ∧
        (pPrevEncode p)[j]'(by rw [length_pPrevEncode]; exact hj) = pClipPrev d j

private theorem pNextLen_admissible_and_max {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (p : List (σ ⊕ α)) (m : ℕ) (d : σ ⊕ ℕ) (hm : m < p.length) :
    AdmissiblePExt p m d (pNextLen p m d) ∧
      ∀ k, AdmissiblePExt p m d k → k ≤ pNextLen p m d := by
  fun_induction pNextLen p m d with
  | case1 m hm hmatch =>
    refine ⟨Or.inr ⟨m, hm, rfl, le_rfl, isPSuffix_self _, hmatch⟩, ?_⟩
    rintro _ (rfl | ⟨j, _, rfl, hjm, _, _⟩) <;> omega
  | case2 hm hmatch =>
    refine ⟨Or.inl rfl, ?_⟩
    rintro _ (rfl | ⟨j, hj, rfl, hjm, _, hjmatch⟩)
    · exact le_rfl
    · obtain rfl : j = 0 := by omega
      exact (hmatch hjmatch).elim
  | case3 m hm hmatch hm0 ih =>
    have hblt : pBorderLen p m < m :=
      pBorderLen_lt (by omega) (List.ne_nil_of_length_pos (by omega))
    obtain ⟨hadm_b, hmax_b⟩ := ih (hblt.trans hm)
    have hiff (k : ℕ) : AdmissiblePExt p m d k ↔ AdmissiblePExt p (pBorderLen p m) d k := by
      unfold AdmissiblePExt
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨j, hj, rfl, hjm, hjsuf, hjc⟩
        have hj_ne : j ≠ m := fun hEq => hmatch (by subst hEq; exact hjc)
        have hj_lt : j < m := Nat.lt_of_le_of_ne hjm hj_ne
        have hjb : j ≤ m - 1 ∧ IsPSuffix (p.take j) (p.take m) := ⟨by omega, hjsuf⟩
        rw [le_and_take_isPSuffix_iff (by omega : m - 1 ≤ p.length),
          ← pBorderLen_eq_maxPPrefixSuffixUpTo hm.le] at hjb
        exact ⟨j, hj, rfl, hjb.1, hjb.2, hjc⟩
      · rintro ⟨j, hj, rfl, hjb, hjsuf, hjc⟩
        have hpair : j ≤ pBorderLen p m ∧ IsPSuffix (p.take j) (p.take (pBorderLen p m)) :=
          ⟨hjb, hjsuf⟩
        rw [pBorderLen_eq_maxPPrefixSuffixUpTo hm.le,
          ← le_and_take_isPSuffix_iff (by omega : m - 1 ≤ p.length)] at hpair
        exact ⟨j, hj, rfl, by omega, hpair.2, hjc⟩
    exact ⟨(hiff _).mpr hadm_b, fun k hk => hmax_b k ((hiff k).mp hk)⟩
  | case4 m hm' => exact absurd hm hm'

/-- **Master parameterized KMP step theorem**: for `B < p.length`, appending `x` to `t` updates
`maxPPrefixSuffixUpTo p t B` via `pNextLen p · (pPrevToken t x)`. -/
theorem maxPPrefixSuffixUpTo_append_singleton {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) (x : σ ⊕ β) {B : ℕ} (hB : B < p.length) :
    maxPPrefixSuffixUpTo p (t ++ [x]) (B + 1) =
      pNextLen p (maxPPrefixSuffixUpTo p t B) (pPrevToken t x) := by
  let m := maxPPrefixSuffixUpTo p t B
  let d := pPrevToken t x
  have hmB : m ≤ B := maxPPrefixSuffixUpTo_le_bound p t B
  have hmp : m < p.length := Nat.lt_of_le_of_lt hmB hB
  obtain ⟨hadm, hmax⟩ := pNextLen_admissible_and_max p m d hmp
  have hiff (k : ℕ) :
      (k ≤ B + 1 ∧ k ≤ p.length ∧ IsPSuffix (p.take k) (t ++ [x])) ↔
        AdmissiblePExt p m d k := by
    rcases k with _ | j
    · simp only [Nat.zero_le, List.take_zero, isPSuffix_nil, and_self, AdmissiblePExt,
        true_or]
    · unfold AdmissiblePExt
      simp only [Nat.add_one_ne_zero, false_or]
      constructor
      · rintro ⟨hjB1, hjp1, hsuf⟩
        have hj : j < p.length := hjp1
        obtain ⟨hsuf_j, hcode⟩ := (take_succ_isPSuffix_append_iff hj).mp hsuf
        have hpair : j ≤ B ∧ IsPSuffix (p.take j) t := ⟨by omega, hsuf_j⟩
        rw [le_and_take_isPSuffix_iff hB.le] at hpair
        exact ⟨j, hj, rfl, hpair.1, hpair.2, hcode⟩
      · rintro ⟨j', hj', heq, hjm, hjsuf, hcode⟩
        cases Nat.succ.inj heq
        have hpair : j ≤ m ∧ IsPSuffix (p.take j) (p.take m) := ⟨hjm, hjsuf⟩
        rw [← le_and_take_isPSuffix_iff hB.le] at hpair
        exact ⟨by omega, hj', (take_succ_isPSuffix_append_iff hj').mpr ⟨hpair.2, hcode⟩⟩
  symm
  apply eq_maxPPrefixSuffixUpTo_iff.mpr
  obtain ⟨hb1, hlen1, hsuf1⟩ := (hiff (pNextLen p m d)).mpr hadm
  refine ⟨hb1, hlen1, hsuf1, fun k hlt hkB hkp hsuf => ?_⟩
  exact not_le.mpr hlt (hmax k ((hiff k).mp ⟨hkB, hkp, hsuf⟩))

/-- Parameterized KMP prefix-function recurrence: for `1 ≤ q < p.length`,
`pBorderLen p (q + 1) = pNextLen p (pBorderLen p q) (pPrevEncode p)[q]`. -/
theorem pBorderLen_succ {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {p : List (σ ⊕ α)} {q : ℕ} (hq1 : 1 ≤ q) (hqp : q < p.length) :
    pBorderLen p (q + 1) =
      pNextLen p (pBorderLen p q)
        ((pPrevEncode p)[q]'(by rw [length_pPrevEncode]; exact hqp)) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [pBorderLen_eq_maxPPrefixSuffixUpTo (Nat.succ_le_of_lt hqp),
    pBorderLen_eq_maxPPrefixSuffixUpTo hqp.le,
    List.take_add_one, List.getElem?_eq_getElem hqp, Option.toList_some,
    Nat.succ_sub_one, Nat.add_sub_cancel,
    maxPPrefixSuffixUpTo_append_singleton p (p.take (r + 1)) (p[r + 1]'hqp) (by omega),
    getElem_pPrevEncode p hqp]

theorem maxPPrefixSuffixUpTo_pred_of_eq_length {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : List (σ ⊕ α)} {t : List (σ ⊕ β)} (_hp : 0 < p.length)
    (hfull : maxPPrefixSuffixUpTo p t p.length = p.length) :
    maxPPrefixSuffixUpTo p t (p.length - 1) = pBorderLen p p.length := by
  have hpsuf : IsPSuffix p t := (maxPPrefixSuffixUpTo_eq_length_iff p t).mp hfull
  symm
  rw [pBorderLen, maxPBorderLen, List.take_length]
  apply eq_maxPPrefixSuffixUpTo_iff.mpr
  refine ⟨maxPPrefixSuffixUpTo_le_bound p p (p.length - 1),
    maxPPrefixSuffixUpTo_le_length p p (p.length - 1),
    (take_maxPPrefixSuffixUpTo_isPSuffix p p (p.length - 1)).trans hpsuf,
    fun k hlt hkB hkp hsuf => ?_⟩
  have hsuf_p : IsPSuffix (p.take k) p :=
    hsuf.of_length_le hpsuf (List.length_take_le' k p)
  exact not_le.mpr hlt (le_maxPPrefixSuffixUpTo hkB hkp hsuf_p)

theorem maxPPrefixSuffixUpTo_pred_of_lt_length {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : List (σ ⊕ α)} {t : List (σ ⊕ β)}
    (hlt : maxPPrefixSuffixUpTo p t p.length < p.length) :
    maxPPrefixSuffixUpTo p t (p.length - 1) = maxPPrefixSuffixUpTo p t p.length := by
  symm
  apply eq_maxPPrefixSuffixUpTo_iff.mpr
  refine ⟨Nat.le_sub_one_of_lt hlt, maxPPrefixSuffixUpTo_le_length p t p.length,
    take_maxPPrefixSuffixUpTo_isPSuffix p t p.length,
    fun k hgt _ hkp hsuf => not_le.mpr hgt (le_maxPPrefixSuffixUpTo hkp hkp hsuf)⟩

/-! ## Array-level parameterized failure table and KMP search -/

/-- `pi` is a valid partial parameterized KMP failure table for `p` when `pi.size ≤ p.size` and
`pi[j] = pBorderLen p.toList (j + 1)` for `j < pi.size`. -/
@[expose] def IsPPrefixTableFor {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (p : Array (σ ⊕ α)) (pi : Array ℕ) : Prop :=
  pi.size ≤ p.size ∧ ∀ (j : ℕ) (hj : j < pi.size), pi[j]'hj = pBorderLen p.toList (j + 1)

/-- Pattern `p` p-matches text `t` at `0`-indexed shift `s`. -/
@[expose] def IsPMatchAt {σ α β : Type*} (p : Array (σ ⊕ α)) (t : Array (σ ⊕ β)) (s : ℕ) : Prop :=
  s + p.size ≤ t.size ∧ IsPMatch p.toList (t.extract s (s + p.size)).toList

theorem isPMatchAt_iff_toList {σ α β : Type*} {p : Array (σ ⊕ α)} {t : Array (σ ⊕ β)} {s : ℕ} :
    IsPMatchAt p t s ↔
      s + p.size ≤ t.size ∧ IsPMatch p.toList ((t.toList.drop s).take p.size) := by
  unfold IsPMatchAt
  refine and_congr_right fun _ => ?_
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]

theorem toList_isPSuffix_take_iff_isPMatchAt {σ α β : Type*}
    {p : Array (σ ⊕ α)} {t : Array (σ ⊕ β)} {i : ℕ} (hit : i < t.size) :
    IsPSuffix p.toList (t.toList.take (i + 1)) ↔
      p.size ≤ i + 1 ∧ IsPMatchAt p t (i + 1 - p.size) := by
  unfold IsPSuffix
  rw [isPMatchAt_iff_toList]
  by_cases hle : p.size ≤ i + 1
  · have hlen_take : (t.toList.take (i + 1)).length = i + 1 :=
      List.length_take_of_le (by rw [Array.length_toList]; omega)
    have hdrop_take : (t.toList.take (i + 1)).drop (i + 1 - p.size) =
        (t.toList.drop (i + 1 - p.size)).take p.size := by
      rw [List.drop_take, show i + 1 - (i + 1 - p.size) = p.size by omega]
    rw [Array.length_toList, hlen_take, hdrop_take]
    simp only [hle, true_and]
    exact ⟨fun h => ⟨by omega, h⟩, And.right⟩
  · have hnot : ¬ (p.toList.length ≤ (t.toList.take (i + 1)).length) := by
      rw [Array.length_toList]
      have := List.length_take_le (i + 1) t.toList
      omega
    simp only [hnot, hle, false_and]

/-- Single-step parameterized KMP transition operating directly on the pre-encoded pattern array
`pEnc = (pPrevEncode p.toList).toArray` and failure table `pi`. -/
@[expose] def pAdvance {σ : Type*} [DecidableEq σ]
    (pEnc : Array (σ ⊕ ℕ)) (pi : Array ℕ) (k : ℕ) (d : σ ⊕ ℕ) : ℕ :=
  if hk : k < pEnc.size then
    if pEnc[k]'hk = pClipPrev d k then k + 1
    else if k = 0 then 0
    else if hpi : k - 1 < pi.size then
      if _hlt : pi[k - 1]'hpi < k then
        pAdvance pEnc pi (pi[k - 1]'hpi) d
      else 0
    else 0
  else 0
termination_by k

theorem pAdvance_eq_pNextLen {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {p : Array (σ ⊕ α)} {pi : Array ℕ} {k : ℕ} (d : σ ⊕ ℕ)
    (htab : IsPPrefixTableFor p pi) (hkpi : k ≤ pi.size) (hkp : k < p.size) :
    pAdvance (pPrevEncode p.toList).toArray pi k d = pNextLen p.toList k d := by
  have hkenc : k < (pPrevEncode p.toList).toArray.size := by
    simp only [List.size_toArray, length_pPrevEncode, Array.length_toList]
    exact hkp
  have hklist : k < p.toList.length := by simpa only [Array.length_toList] using hkp
  have hentry (hk0 : k ≠ 0) (hpi : k - 1 < pi.size) :
      pi[k - 1]'hpi = pBorderLen p.toList k :=
    (htab.2 (k - 1) hpi).trans
      (congrArg (pBorderLen p.toList) (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)))
  rw [pAdvance, pNextLen]
  simp only [hkenc, hklist, ↓reduceDIte, List.getElem_toArray]
  split_ifs with hmatch hk0 hpi hlt <;> try first | rfl | omega
  · rw [← hentry hk0 hpi]
    exact pAdvance_eq_pNextLen d htab (by omega) (by omega)
  · exact (hlt (hentry hk0 hpi ▸
      pBorderLen_lt (by omega) (List.ne_nil_of_length_pos (by omega)))).elim
termination_by k
decreasing_by exact hlt

private def computePPrefixLoop {σ : Type*} [DecidableEq σ]
    (pEnc : Array (σ ⊕ ℕ)) (q : ℕ) (k : ℕ) (pi : Array ℕ) : Array ℕ :=
  if hq : q < pEnc.size then
    let k' := pAdvance pEnc pi k (pEnc[q]'hq)
    computePPrefixLoop pEnc (q + 1) k' (pi.push k')
  else
    pi
termination_by pEnc.size - q

/-- Construct the parameterized KMP failure table of `p` (`[AmirFarachMuthukrishnan1994]`). -/
def computePPrefix {σ α : Type*} [DecidableEq σ] [DecidableEq α] (p : Array (σ ⊕ α)) : Array ℕ :=
  if p.size = 0 then
    #[]
  else
    computePPrefixLoop (pPrevEncode p.toList).toArray 1 0 #[0]

private theorem computePPrefixLoop_spec {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    {p : Array (σ ⊕ α)} {q k : ℕ} {pi : Array ℕ}
    (hq1 : 1 ≤ q) (hqp : q ≤ p.size) (hsize : pi.size = q)
    (htab : IsPPrefixTableFor p pi) (hk : k = pBorderLen p.toList q) :
    (computePPrefixLoop (pPrevEncode p.toList).toArray q k pi).size = p.size ∧
      IsPPrefixTableFor p (computePPrefixLoop (pPrevEncode p.toList).toArray q k pi) := by
  have henc_size : (pPrevEncode p.toList).toArray.size = p.size := by
    simp only [List.size_toArray, length_pPrevEncode, Array.length_toList]
  fun_induction computePPrefixLoop (pPrevEncode p.toList).toArray q k pi with
  | case2 q k pi hq => exact ⟨hsize.trans (by omega), htab⟩
  | case1 q k pi hqlt k' ih =>
    have hq_p : q < p.size := henc_size ▸ hqlt
    have hqlist : q < p.toList.length := Array.length_toList ▸ hq_p
    have hklt_q : k < q := hk ▸ pBorderLen_lt (by omega) (List.ne_nil_of_length_pos (by omega))
    have hadv_eq : k' = pBorderLen p.toList (q + 1) := by
      dsimp only [k']
      rw [pAdvance_eq_pNextLen _ htab (by omega) (by omega), hk, List.getElem_toArray,
        ← pBorderLen_succ hq1 hqlist]
    refine ih (by omega) (by omega) (by simp only [Array.size_push, hsize])
      ⟨by simp only [Array.size_push]; omega, fun j hj => ?_⟩ hadv_eq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa only [Array.size_push, hsize] using hj))
      with hjlt | rfl
    · exact Array.getElem_push_lt (hsize ▸ hjlt) ▸ htab.2 j (hsize ▸ hjlt)
    · simp only [← hsize, Array.getElem_push_eq, hadv_eq]

theorem isPPrefixTableFor_computePPrefix {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (p : Array (σ ⊕ α)) :
    (computePPrefix p).size = p.size ∧ IsPPrefixTableFor p (computePPrefix p) := by
  unfold computePPrefix
  split_ifs with hp0
  · exact ⟨hp0.symm, Nat.zero_le _, fun _ hj => by simp at hj⟩
  · exact computePPrefixLoop_spec (Nat.le_refl 1) (by omega) rfl
      ⟨Nat.pos_of_ne_zero hp0, fun j hj => by simp [Nat.lt_one_iff.mp hj]⟩
      (pBorderLen_one p.toList).symm

@[simp]
theorem computePPrefix_size {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (p : Array (σ ⊕ α)) :
    (computePPrefix p).size = p.size :=
  (isPPrefixTableFor_computePPrefix p).1

theorem getElem_computePPrefix {σ α : Type*} [DecidableEq σ] [DecidableEq α]
    (p : Array (σ ⊕ α)) (q : ℕ) (hq : q < (computePPrefix p).size) :
    (computePPrefix p)[q]'hq = pBorderLen p.toList (q + 1) :=
  (isPPrefixTableFor_computePPrefix p).2.2 q hq

private def resetPFullMatch (pSize : ℕ) (pi : Array ℕ) : ℕ :=
  if h : pSize - 1 < pi.size then pi[pSize - 1]'h else 0

private def pKmpSearchLoop {σ : Type*} [DecidableEq σ]
    (pEnc : Array (σ ⊕ ℕ)) (pi : Array ℕ) (tEnc : Array (σ ⊕ ℕ)) (i : ℕ) (k : ℕ) : List ℕ :=
  if hi : i < tEnc.size then
    let k' := pAdvance pEnc pi k (tEnc[i]'hi)
    if k' = pEnc.size then
      (i + 1 - pEnc.size) :: pKmpSearchLoop pEnc pi tEnc (i + 1) (resetPFullMatch pEnc.size pi)
    else
      pKmpSearchLoop pEnc pi tEnc (i + 1) k'
  else
    []
termination_by tEnc.size - i

/-- Parameterized KMP search using a precomputed failure table `pi`
(`[AmirFarachMuthukrishnan1994]`). -/
def pKmpSearchWithPrefix {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : Array (σ ⊕ α)) (pi : Array ℕ) (t : Array (σ ⊕ β)) : List ℕ :=
  if p.size = 0 then
    List.range (t.size + 1)
  else
    pKmpSearchLoop (pPrevEncode p.toList).toArray pi (pPrevEncode t.toList).toArray 0 0

/-- Parameterized KMP matcher returning all `0`-indexed match shifts of `p` in `t` in strictly
increasing order. This is the functional-correctness part of
`[AmirFarachMuthukrishnan1994]`, Theorem 2.4, applied to Baker's clipped `prev` codes over
`σ ⊕ α` (`[Baker1996]`, Section 2, p. 30). -/
def pKmpMatches {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : Array (σ ⊕ α)) (t : Array (σ ⊕ β)) : List ℕ :=
  pKmpSearchWithPrefix p (computePPrefix p) t

/-- List interface for parameterized KMP matching. -/
@[expose] def pKmpMatchesList {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) : List ℕ :=
  pKmpMatches p.toArray t.toArray

private theorem pAdvance_eq_maxPPrefixSuffixUpTo_take_succ {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : Array (σ ⊕ α)} {pi : Array ℕ} {t : Array (σ ⊕ β)} {i k : ℕ}
    (hp : 0 < p.size) (hp_pi : pi.size = p.size) (htab : IsPPrefixTableFor p pi)
    (hilt : i < (pPrevEncode t.toList).toArray.size)
    (hk : k = maxPPrefixSuffixUpTo p.toList (t.toList.take i) (p.size - 1)) :
    pAdvance (pPrevEncode p.toList).toArray pi k
        ((pPrevEncode t.toList).toArray[i]'hilt) =
      maxPPrefixSuffixUpTo p.toList (t.toList.take (i + 1)) p.size := by
  have hilt_list : i < t.toList.length := by
    simpa only [List.size_toArray, length_pPrevEncode] using hilt
  have hkp : k < p.size :=
    (hk ▸ maxPPrefixSuffixUpTo_le_bound p.toList (t.toList.take i) (p.size - 1)).trans_lt
      (by omega)
  rw [pAdvance_eq_pNextLen _ htab (by omega) hkp, hk, List.getElem_toArray,
    getElem_pPrevEncode t.toList hilt_list, List.take_add_one,
    List.getElem?_eq_getElem hilt_list, Option.toList_some, ← Nat.sub_add_cancel hp]
  exact (maxPPrefixSuffixUpTo_append_singleton p.toList (t.toList.take i)
    (t.toList[i]'hilt_list) (B := p.size - 1) (by rw [Array.length_toList]; omega)).symm

private theorem pKmpSearchLoop_spec {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : Array (σ ⊕ α)} {pi : Array ℕ} {t : Array (σ ⊕ β)} {i k : ℕ}
    (hp : 0 < p.size) (hp_pi : pi.size = p.size) (htab : IsPPrefixTableFor p pi)
    (hit : i ≤ t.size)
    (hk : k = maxPPrefixSuffixUpTo p.toList (t.toList.take i) (p.size - 1)) :
    (∀ s, s ∈ pKmpSearchLoop (pPrevEncode p.toList).toArray pi
        (pPrevEncode t.toList).toArray i k ↔ i + 1 ≤ s + p.size ∧ IsPMatchAt p t s) ∧
      (pKmpSearchLoop (pPrevEncode p.toList).toArray pi
        (pPrevEncode t.toList).toArray i k).Pairwise (· < ·) := by
  have hp_enc : (pPrevEncode p.toList).toArray.size = p.size := by
    simp only [List.size_toArray, length_pPrevEncode, Array.length_toList]
  have ht_enc : (pPrevEncode t.toList).toArray.size = t.size := by
    simp only [List.size_toArray, length_pPrevEncode, Array.length_toList]
  fun_induction pKmpSearchLoop (pPrevEncode p.toList).toArray pi
      (pPrevEncode t.toList).toArray i k with
  | case3 i k hi =>
    exact ⟨fun _ => iff_of_false List.not_mem_nil fun ⟨_, hs_le, _⟩ => by omega, .nil⟩
  | case1 i k hilt k' hfull ihFull =>
    have hilt_t : i < t.size := ht_enc ▸ hilt
    have hplist : 0 < p.toList.length := Array.length_toList ▸ hp
    have hadv_eq := pAdvance_eq_maxPPrefixSuffixUpTo_take_succ hp hp_pi htab hilt hk
    have hfull_max : maxPPrefixSuffixUpTo p.toList (t.toList.take (i + 1)) p.toList.length =
        p.toList.length := by
      simpa only [Array.length_toList, hp_enc, ← hadv_eq] using hfull
    have hpsuf : IsPSuffix p.toList (t.toList.take (i + 1)) :=
      (maxPPrefixSuffixUpTo_eq_length_iff p.toList (t.toList.take (i + 1))).mp hfull_max
    obtain ⟨hple_i1, hmatch_here⟩ := (toList_isPSuffix_take_iff_isPMatchAt hilt_t).mp hpsuf
    have hpi_idx : p.size - 1 < pi.size := by omega
    have hp_pred : p.size - 1 + 1 = p.toList.length := by rw [Array.length_toList]; omega
    have hkNext_eq : resetPFullMatch (pPrevEncode p.toList).toArray.size pi =
        maxPPrefixSuffixUpTo p.toList (t.toList.take (i + 1)) (p.size - 1) := by
      simp only [hp_enc, resetPFullMatch, hpi_idx, ↓reduceDIte, htab.2 (p.size - 1) hpi_idx]
      rw [hp_pred, ← maxPPrefixSuffixUpTo_pred_of_eq_length hplist hfull_max, Array.length_toList]
    obtain ⟨hmem_rest, hpw_rest⟩ := ihFull (by omega) hkNext_eq
    rw [hp_enc] at hmem_rest hpw_rest ⊢
    refine ⟨fun s => ?_,
      List.Pairwise.cons (fun s hs => by have := ((hmem_rest s).mp hs).1; omega) hpw_rest⟩
    rcases eq_or_ne s (i + 1 - p.size) with rfl | hne
    · simp only [List.mem_cons, true_or, hmatch_here, and_true, true_iff]; omega
    · rw [List.mem_cons, or_iff_right hne, hmem_rest]
      exact and_congr_left fun _ => by omega
  | case2 i k hilt k' hnotfull ih =>
    have hilt_t : i < t.size := ht_enc ▸ hilt
    have hadv_eq := pAdvance_eq_maxPPrefixSuffixUpTo_take_succ hp hp_pi htab hilt hk
    have hk'_lt : maxPPrefixSuffixUpTo p.toList (t.toList.take (i + 1)) p.toList.length <
        p.toList.length :=
      lt_of_le_of_ne (maxPPrefixSuffixUpTo_le_length _ _ _)
        (by simpa only [Array.length_toList, hp_enc, k', hadv_eq] using hnotfull)
    have hk'_pred : k' = maxPPrefixSuffixUpTo p.toList (t.toList.take (i + 1)) (p.size - 1) := by
      simpa only [Array.length_toList, ← hadv_eq] using
        (maxPPrefixSuffixUpTo_pred_of_lt_length hk'_lt).symm
    obtain ⟨hmem_rest, hpw_rest⟩ := ih (by omega) hk'_pred
    refine ⟨fun s => (hmem_rest s).trans (and_congr_left fun hm => ⟨by omega, fun hge => ?_⟩),
      hpw_rest⟩
    by_contra hlt
    obtain rfl : s = i + 1 - p.size := by omega
    have hsuf := (toList_isPSuffix_take_iff_isPMatchAt hilt_t).mpr ⟨by omega, hm⟩
    have := (maxPPrefixSuffixUpTo_eq_length_iff p.toList (t.toList.take (i + 1))).mpr hsuf
    omega

theorem pKmpSearchWithPrefix_spec {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    {p : Array (σ ⊕ α)} {pi : Array ℕ} (t : Array (σ ⊕ β))
    (hsize : pi.size = p.size) (htab : IsPPrefixTableFor p pi) :
    (∀ s, s ∈ pKmpSearchWithPrefix p pi t ↔ IsPMatchAt p t s) ∧
      (pKmpSearchWithPrefix p pi t).Pairwise (· < ·) := by
  unfold pKmpSearchWithPrefix
  split_ifs with hp0
  · obtain rfl : p = #[] := Array.eq_empty_of_size_eq_zero hp0
    refine ⟨fun s => ?_, List.pairwise_lt_range⟩
    rw [IsPMatchAt]
    simp only [Array.size_empty, Nat.add_zero, IsPMatch.nil_iff_nil,
      Array.toList_eq_nil_iff, List.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h, Array.extract_empty_of_stop_le_start le_rfl⟩, And.left⟩
  · obtain ⟨hmem, hpw⟩ := pKmpSearchLoop_spec (t := t) (by omega) hsize htab (Nat.zero_le _)
      (k := 0) (by simp only [List.take_zero, maxPPrefixSuffixUpTo_nil])
    exact ⟨fun s => (hmem s).trans ⟨And.right, fun hm => ⟨by omega, hm⟩⟩, hpw⟩

/-- Unconditional soundness and completeness of `pKmpMatches`:
`s ∈ pKmpMatches p t` iff `p` p-matches `t` at shift `s`. -/
theorem mem_pKmpMatches_iff {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : Array (σ ⊕ α)) (t : Array (σ ⊕ β)) (s : ℕ) :
    s ∈ pKmpMatches p t ↔ IsPMatchAt p t s :=
  let ⟨hsize, htab⟩ := isPPrefixTableFor_computePPrefix p
  (pKmpSearchWithPrefix_spec t hsize htab).1 s

/-- `pKmpMatches p t` lists all match shifts in strictly increasing order. -/
theorem pairwise_lt_pKmpMatches {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : Array (σ ⊕ α)) (t : Array (σ ⊕ β)) :
    (pKmpMatches p t).Pairwise (· < ·) :=
  let ⟨hsize, htab⟩ := isPPrefixTableFor_computePPrefix p
  (pKmpSearchWithPrefix_spec t hsize htab).2

/-- `pKmpMatches p t` contains no duplicate shifts. -/
theorem nodup_pKmpMatches {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : Array (σ ⊕ α)) (t : Array (σ ⊕ β)) :
    (pKmpMatches p t).Nodup :=
  (pairwise_lt_pKmpMatches p t).imp fun h => Nat.ne_of_lt h

/-- Soundness and completeness of `pKmpMatchesList`. -/
theorem mem_pKmpMatchesList_iff {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) (s : ℕ) :
    s ∈ pKmpMatchesList p t ↔
      s + p.length ≤ t.length ∧ IsPMatch p ((t.drop s).take p.length) := by
  rw [pKmpMatchesList, mem_pKmpMatches_iff, isPMatchAt_iff_toList]
  simp only [List.size_toArray]

theorem pairwise_lt_pKmpMatchesList {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) :
    (pKmpMatchesList p t).Pairwise (· < ·) :=
  pairwise_lt_pKmpMatches p.toArray t.toArray

theorem nodup_pKmpMatchesList {σ α β : Type*} [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) :
    (pKmpMatchesList p t).Nodup :=
  nodup_pKmpMatches p.toArray t.toArray

/-- Kernel-decidable filter characterization of `pKmpMatchesList`. -/
theorem pKmpMatchesList_eq_filter_range {σ α β : Type*}
    [DecidableEq σ] [DecidableEq α] [DecidableEq β]
    (p : List (σ ⊕ α)) (t : List (σ ⊕ β)) :
    pKmpMatchesList p t =
      (List.range (t.length + 1)).filter fun s =>
        decide (s + p.length ≤ t.length ∧ IsPMatch p ((t.drop s).take p.length)) :=
  (pairwise_lt_pKmpMatchesList p t).eq_of_mem_iff (List.pairwise_lt_range.filter _) fun s => by
    simp only [mem_pKmpMatchesList_iff, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.lt_succ_iff]
    exact ⟨fun ⟨hle, hm⟩ => ⟨by omega, hle, hm⟩, And.right⟩

/-- When every symbol is static (`.inl`), parameterized KMP agrees identically with standard KMP. -/
theorem pKmpMatchesList_map_inl {σ : Type*} [DecidableEq σ] (p t : List σ) :
    pKmpMatchesList (p.map (.inl : σ → σ ⊕ Empty)) (t.map (.inl : σ → σ ⊕ Empty)) =
      KMP.kmpMatchesList p t := by
  refine (pairwise_lt_pKmpMatchesList _ _).eq_of_mem_iff (KMP.pairwise_lt_kmpMatchesList p t)
    fun s => ?_
  rw [mem_pKmpMatchesList_iff, KMP.mem_kmpMatchesList_iff]
  simp only [List.length_map, ← List.map_drop, ← List.map_take]
  constructor
  · rintro ⟨hle, hpm⟩
    refine ⟨by omega, List.prefix_iff_eq_take.mpr (List.ext_getElem ?_ fun i hi1 hi2 => ?_)⟩
    · rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
    · have hc := (hpm.2.1 i (p[i]'hi1)).mp
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hi1]; rfl)
      rw [List.getElem?_map, List.getElem?_eq_getElem hi2] at hc
      exact (Sum.inl.inj (Option.some.inj hc)).symm
  · rintro ⟨hs, hpref⟩
    have hplen : p.length ≤ (t.drop s).length := hpref.length_le
    have hlen : s + p.length ≤ t.length := by rw [List.length_drop] at hplen; omega
    have heq : p = (t.drop s).take p.length := List.prefix_iff_eq_take.mp hpref
    exact ⟨hlen, heq ▸ IsPMatch.refl _⟩

/-! ## Pure-parameter ("isomorph") KMP matching and crib refutation -/

/-- Pure-parameter KMP matcher on `List α` and `List β`, returning all `0`-indexed shifts `s`
where `p` is isomorphic to `(t.drop s).take p.length`. -/
@[expose] def isomorphMatchesList {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : List α) (t : List β) : List ℕ :=
  pKmpMatchesList (p.map (.inr : α → Empty ⊕ α)) (t.map (.inr : β → Empty ⊕ β))

theorem mem_isomorphMatchesList_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : List α) (t : List β) (s : ℕ) :
    s ∈ isomorphMatchesList p t ↔
      s + p.length ≤ t.length ∧ IsIsomorph p ((t.drop s).take p.length) := by
  rw [isomorphMatchesList, mem_pKmpMatchesList_iff]
  simp only [List.length_map, ← List.map_drop, ← List.map_take, isPMatch_map_inr_iff]

theorem pairwise_lt_isomorphMatchesList {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : List α) (t : List β) :
    (isomorphMatchesList p t).Pairwise (· < ·) :=
  pairwise_lt_pKmpMatchesList _ _

theorem nodup_isomorphMatchesList {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : List α) (t : List β) :
    (isomorphMatchesList p t).Nodup :=
  nodup_pKmpMatchesList _ _

/-- Kernel-decidable filter characterization of `isomorphMatchesList`. -/
theorem isomorphMatchesList_eq_filter_range {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : List α) (t : List β) :
    isomorphMatchesList p t =
      (List.range (t.length + 1)).filter fun s =>
        decide (s + p.length ≤ t.length ∧ IsIsomorph p ((t.drop s).take p.length)) :=
  (pairwise_lt_isomorphMatchesList p t).eq_of_mem_iff (List.pairwise_lt_range.filter _) fun s => by
    simp only [mem_isomorphMatchesList_iff, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.lt_succ_iff]
    exact ⟨fun ⟨hle, hm⟩ => ⟨by omega, hle, hm⟩, And.right⟩

/-- **Monoalphabetic crib refutation**: if `isomorphMatchesList pat ct = []`, then no function
`f : α → β` injective on `pat`'s letters can map `pat` to a contiguous substring of `ct`. -/
theorem no_injOn_infix_of_isomorphMatchesList_eq_nil {α β : Type*}
    [DecidableEq α] [DecidableEq β] {pat : List α} {ct : List β}
    (hempty : isomorphMatchesList pat ct = []) :
    ¬ ∃ (f : α → β), Set.InjOn f {a : α | a ∈ pat} ∧
        ∃ pre suf : List β, ct = pre ++ pat.map f ++ suf := by
  rintro ⟨f, hf, pre, suf, rfl⟩
  have hlen : pre.length + pat.length ≤ (pre ++ pat.map f ++ suf).length := by
    simp only [List.length_append, List.length_map]
    omega
  have hslice : (((pre ++ pat.map f ++ suf).drop pre.length).take pat.length) = pat.map f := by
    rw [List.append_assoc, List.drop_left, List.take_left' (by simp)]
  have hmem : pre.length ∈ isomorphMatchesList pat (pre ++ pat.map f ++ suf) := by
    rw [mem_isomorphMatchesList_iff, hslice]
    exact ⟨hlen, isIsomorph_of_injOn_map pat hf⟩
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

/-! ### Boundary sanity checks -/

-- Heterogeneous `Char` vs `Fin 24` matching and non-vacuous kernel `decide` refutation:
-- `'A'..'Z'` has no global injection from `Char` into `Fin 24`, yet `Set.InjOn` admits matches
-- and refutes mismatches via `isomorphMatchesList_eq_filter_range`.
private example :
    0 ∈ isomorphMatchesList ['M', 'I', 'S', 'S'] ([0, 1, 2, 2, 3, 2, 2] : List (Fin 24)) ∧
      ¬ ∃ (f : Char → Fin 24), Set.InjOn f {c | c ∈ ['A', 'B', 'B', 'A']} ∧
          ∃ pre suf : List (Fin 24),
            [0, 1, 2, 2, 3, 2, 2] = pre ++ ['A', 'B', 'B', 'A'].map f ++ suf :=
  ⟨by rw [isomorphMatchesList_eq_filter_range]; decide,
    no_injOn_infix_of_isomorphMatchesList_eq_nil
      (by rw [isomorphMatchesList_eq_filter_range]; decide)⟩

end Cslib.Algorithms.Lean.ParameterizedMatching
