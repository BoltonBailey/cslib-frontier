/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SuffixAutomaton.Basic
public import Mathlib.Data.Finset.Max

/-!
# Suffix-Link Tree, Trim Minimality, and Online State Splitting for Suffix Automata

This module layers the structural suffix-link tree, trim (co-accessible)
minimality without alphabet nonemptiness, and the online single-character state-splitting
recurrence directly onto
`CslibFrontier.Algorithms.Lean.SuffixAutomaton.Basic`
(`[CrochemoreHancart1997]`, §7; `[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`).

Every definition is completely computable (`0 noncomputable`) and universe-polymorphic over an
arbitrary alphabet with `[DecidableEq α]`.

## Main definitions

* `Cslib.Algorithms.Lean.SuffixAutomaton.fullState`: the active state `endpos w w = {w.length}`
  of the full word `w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.maxLen`, `minLen`: maximum and minimum word lengths in
  an `endpos` equivalence class.
* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixLink`: partial suffix function on `EndposState w`,
  returning `none` precisely at `rootState w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixLinkChain`: chain of states obtained by iterating
  `suffixLink` from `q` to `rootState w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.splitStates`: active `endpos` classes of `w` that split
  into two distinct classes upon appending a single symbol `a`.

## Main results

* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_iff_leftQuotient_eq`: exact bridge between
  `endpos` equivalence and Mathlib's `Language.leftQuotient` for `suffixLang w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_eq_state_iff`: contiguous suffix-interval
  characterization of each `endpos` equivalence class.
* `Cslib.Algorithms.Lean.SuffixAutomaton.eq_suffixLink_iff`, `maxLen_suffixLink_add_one`,
  `maxLen_suffixLink_lt`, `rootState_mem_suffixLinkChain`, `mem_suffixLinkChain_fullState_iff`:
  unique strict-inclusion cover characterization of suffix links, exact `maxLen + 1 = minLen`
  length drop, root reachability, and accepting-state chain characterization.
* `Cslib.Algorithms.Lean.SuffixAutomaton.coaccessible_suffixDFA_iff`,
  `card_endposState_le_coaccessible`: co-accessible state characterization and universal trim
  lower bound valid over both empty and nonempty alphabets.
* `Cslib.Algorithms.Lean.SuffixAutomaton.card_splitStates_le_one`,
  `card_endposClasses_append_singleton`: at most one state splits on single-character extension,
  yielding the exact recurrence
  `|(endposClasses (w ++ [a]))| = |(endposClasses w)| + 1 + |(splitStates w a)|`.

## References

* [A. Blumer, J. Blumer, D. Haussler, A. Ehrenfeucht, M.-T. Chen, and J. Seiferas, *The smallest
  automaton recognizing the subwords of a text*][BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985].
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §7.
-/

public section

assert_not_exists Real

namespace Cslib.Algorithms.Lean.SuffixAutomaton

variable {α : Type*} [DecidableEq α]

/-! ## Left-quotient bridge and contiguous suffix-interval characterization -/

/-- **Myhill–Nerode left-quotient characterization** (`[CrochemoreHancart1997]`, §7): two words
have equal `endpos` sets in `w` iff they have equal Mathlib left quotients for `suffixLang w`. -/
theorem endpos_eq_iff_leftQuotient_eq (w u v : List α) :
    endpos w u = endpos w v ↔
      (suffixLang w).leftQuotient u = (suffixLang w).leftQuotient v :=
  (endpos_eq_iff_suffix_rightCongruence w u v).trans
    ⟨fun h => Set.ext h, fun h z => (Set.ext_iff.mp h z : _)⟩

@[simp]
theorem endpos_self (w : List α) : endpos w w = {w.length} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨length_mem_endpos_iff.mpr List.suffix_rfl,
    fun _ hi => le_antisymm (mem_endpos_iff.mp hi).1 (le_of_mem_endpos hi)⟩

/-- The active state of the full word `w`, whose end-position set is `{w.length}`. -/
@[expose] def fullState (w : List α) : EndposState w :=
  ⟨endpos w w, endpos_mem_endposClasses w List.infix_rfl⟩

/-- Maximum length of a factor in the `endpos` equivalence class `q`
(`[CrochemoreHancart1997]`, §7). -/
@[expose] def maxLen (w : List α) (q : EndposState w) : ℕ :=
  (longestWord w q).length

/-- Minimum length of a factor in the `endpos` equivalence class `q`
(`[CrochemoreHancart1997]`, §7). -/
@[expose] def minLen (w : List α) (q : EndposState w) : ℕ :=
  ((w.factors.filter fun u => endpos w u = q.val).image List.length).min'
    ⟨(longestWord w q).length, Finset.mem_image.mpr
      ⟨longestWord w q, Finset.mem_filter.mpr
        ⟨List.mem_factors.mpr (longestWord_isInfix w q), endpos_longestWord w q⟩, rfl⟩⟩

private theorem minLen_le_length {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) : minLen w q ≤ u.length :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨List.mem_factors.mpr (endpos_nonempty_iff_isInfix.mp
      (hu.symm ▸ nonempty_of_mem_endposClasses q.property)), hu⟩))

theorem minLen_le_maxLen (w : List α) (q : EndposState w) : minLen w q ≤ maxLen w q :=
  minLen_le_length (endpos_longestWord w q)

@[simp]
theorem maxLen_rootState (w : List α) : maxLen w (rootState w) = 0 := by
  simp only [maxLen, longestWord_rootState, List.length_nil]

@[simp]
theorem minLen_rootState (w : List α) : minLen w (rootState w) = 0 :=
  Nat.eq_zero_of_le_zero ((minLen_le_maxLen w (rootState w)).trans_eq (maxLen_rootState w))

/-- Canonical shortest factor in class `q`, obtained by slicing `w` at the minimum end position
of `q`. -/
private def shortestWord (w : List α) (q : EndposState w) : List α :=
  let i := q.val.min' (nonempty_of_mem_endposClasses q.property)
  (w.take i).drop (i - minLen w q)

private theorem shortestWord_spec (w : List α) (q : EndposState w) :
    endpos w (shortestWord w q) = q.val ∧ (shortestWord w q).length = minLen w q := by
  obtain ⟨u, hu, hu_len⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((w.factors.filter fun u => endpos w u = q.val).image List.length) _)
  obtain ⟨_, hu⟩ := Finset.mem_filter.mp hu
  have hi : q.val.min' (nonempty_of_mem_endposClasses q.property) ∈ endpos w u :=
    hu.symm ▸ Finset.min'_mem q.val _
  obtain ⟨hle, hsuf⟩ := mem_endpos_iff.mp hi
  exact (show u = shortestWord w q by
    simpa only [shortestWord, minLen, List.length_take_of_le hle, hu_len] using
      List.suffix_iff_eq_drop.mp hsuf) ▸ ⟨hu, hu_len⟩

private theorem minLen_pos {w : List α} {q : EndposState w} (hq : q ≠ rootState w) :
    0 < minLen w q :=
  (shortestWord_spec w q).2 ▸ List.length_pos_iff.mpr fun h =>
    hq (Subtype.ext ((shortestWord_spec w q).1.symm.trans (h ▸ rfl)))

/-- **Contiguous suffix-interval characterization** (`[CrochemoreHancart1997]`, §7): a word `u`
belongs to the `endpos` equivalence class `q` iff `u` is a suffix of `longestWord w q` of length
at least `minLen w q`. -/
theorem endpos_eq_state_iff {w : List α} {q : EndposState w} {u : List α} :
    endpos w u = q.val ↔ u <:+ longestWord w q ∧ minLen w q ≤ u.length :=
  ⟨fun hu => ⟨suffix_longestWord hu, minLen_le_length hu⟩, fun ⟨hsuf, hmin⟩ =>
    Finset.Subset.antisymm
      ((shortestWord_spec w q).1 ▸ endpos_subset_of_suffix (List.suffix_of_suffix_length_le
        (suffix_longestWord (shortestWord_spec w q).1) hsuf
        ((shortestWord_spec w q).2.trans_le hmin)))
      (endpos_longestWord w q ▸ endpos_subset_of_suffix hsuf)⟩

/-! ## Suffix links and accepting-state chain -/

private theorem endposState_subset_rootState {w : List α} (q : EndposState w) :
    q.val ⊆ (rootState w).val :=
  endpos_longestWord w q ▸ endpos_subset_of_suffix List.nil_suffix

/-- Strict containment on `endpos` classes strictly reverses word lengths. -/
private theorem length_lt_of_ssubset {w : List α} {q r : EndposState w} (hqr : q.val ⊂ r.val)
    {u v : List α} (hu : endpos w u = q.val) (hv : endpos w v = r.val) :
    v.length < u.length := by
  by_contra! hge
  obtain ⟨i, hiq⟩ := nonempty_of_mem_endposClasses q.property
  exact hqr.not_subset (hu ▸ hv ▸ endpos_subset_of_suffix (List.suffix_of_suffix_length_le
    (mem_endpos_iff.mp (hu.symm ▸ hiq)).2 (mem_endpos_iff.mp (hv.symm ▸ hqr.subset hiq)).2 hge))

/-- The partial suffix function (suffix link) on active DAWG states (`[CrochemoreHancart1997]`,
§7): returns `none` at `rootState w` and otherwise maps `q` to the class of the longest proper
suffix of its shortest factor. -/
@[expose] def suffixLink (w : List α) (q : EndposState w) : Option (EndposState w) :=
  if q = rootState w then none
  else
    let i := q.val.min' (nonempty_of_mem_endposClasses q.property)
    let short := (w.take i).drop (i - minLen w q)
    some ⟨endpos w short.tail, endpos_mem_endposClasses w <|
      (List.tail_suffix short).isInfix.trans <|
        (List.drop_suffix _ _).isInfix.trans (List.take_prefix i w).isInfix⟩

@[simp]
theorem suffixLink_rootState (w : List α) : suffixLink w (rootState w) = none := by
  simp only [suffixLink, ite_true]

@[simp]
theorem suffixLink_eq_none_iff {w : List α} {q : EndposState w} :
    suffixLink w q = none ↔ q = rootState w := by
  unfold suffixLink
  split_ifs with h <;> simp [h]

private theorem suffixLink_eq_some_iff {w : List α} {q r : EndposState w} :
    suffixLink w q = some r ↔ q ≠ rootState w ∧ endpos w (shortestWord w q).tail = r.val := by
  unfold suffixLink
  split_ifs with h <;> simp [h, Subtype.ext_iff, shortestWord]

/-- Every suffix link strictly enlarges the `endpos` set. -/
private theorem suffixLink_ssubset {w : List α} {q r : EndposState w}
    (hr : suffixLink w q = some r) :
    q.val ⊂ r.val := by
  obtain ⟨hq, hrv⟩ := suffixLink_eq_some_iff.mp hr
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨hrv ▸ (shortestWord_spec w q).1 ▸ endpos_subset_of_suffix (List.tail_suffix _), fun heq => by
      have := minLen_le_length (hrv.trans heq.symm)
      have := minLen_pos hq
      grind [List.length_tail, (shortestWord_spec w q).2]⟩

private theorem suffixLink_subset_of_ssubset {w : List α} {q r s : EndposState w}
    (hr : suffixLink w q = some r) (hqs : q.val ⊂ s.val) : r.val ⊆ s.val := by
  obtain ⟨_, hrv⟩ := suffixLink_eq_some_iff.mp hr
  obtain ⟨i, hiq⟩ := nonempty_of_mem_endposClasses q.property
  have hlt := length_lt_of_ssubset hqs (shortestWord_spec w q).1 (endpos_longestWord w s)
  exact hrv ▸ endpos_longestWord w s ▸ endpos_subset_of_suffix (List.suffix_of_suffix_length_le
    (mem_endpos_iff.mp ((endpos_longestWord w s).symm ▸ hqs.subset hiq)).2
    ((List.tail_suffix _).trans (mem_endpos_iff.mp ((shortestWord_spec w q).1.symm ▸ hiq)).2)
    (by simp only [List.length_tail]; omega))

/-- **Order-theoretic characterization of suffix links** (`[CrochemoreHancart1997]`, §7):
`suffixLink w q = some r` iff `r` is the unique inclusion-smallest active state strictly
containing `q`. -/
theorem eq_suffixLink_iff {w : List α} {q r : EndposState w} :
    suffixLink w q = some r ↔
      q.val ⊂ r.val ∧ ∀ s : EndposState w, q.val ⊂ s.val → r.val ⊆ s.val :=
  ⟨fun hr => ⟨suffixLink_ssubset hr, fun _ => suffixLink_subset_of_ssubset hr⟩,
    fun ⟨hqr, hmin⟩ => by
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.mp <|
        (suffixLink_eq_none_iff (q := q)).not.mpr fun h =>
          hqr.not_subset (h ▸ endposState_subset_rootState r)
      exact Subtype.ext (Finset.Subset.antisymm (hmin r' (suffixLink_ssubset hr'))
        (suffixLink_subset_of_ssubset hr' hqr)) ▸ hr'⟩

/-- **Exact length drop across suffix links** (`[CrochemoreHancart1997]`, §7): whenever
`suffixLink w q = some r`, the maximum word length of `r` is `minLen w q - 1`. -/
theorem maxLen_suffixLink_add_one {w : List α} {q r : EndposState w}
    (hr : suffixLink w q = some r) : maxLen w r + 1 = minLen w q := by
  obtain ⟨hq, hrv⟩ := suffixLink_eq_some_iff.mp hr
  have := length_le_longestWord hrv
  have := (shortestWord_spec w q).2 ▸
    length_lt_of_ssubset (suffixLink_ssubset hr) (shortestWord_spec w q).1 (endpos_longestWord w r)
  have := minLen_pos hq
  grind [maxLen, List.length_tail, (shortestWord_spec w q).2]

/-- Every suffix link strictly decreases `maxLen`. -/
theorem maxLen_suffixLink_lt {w : List α} {q r : EndposState w}
    (hr : suffixLink w q = some r) : maxLen w r < maxLen w q :=
  (Nat.lt_succ_self _).trans_le ((maxLen_suffixLink_add_one hr).trans_le (minLen_le_maxLen w q))

/-- The chain of active states obtained by iterating `suffixLink` from `q` up to `rootState w`
(`[CrochemoreHancart1997]`, §7). -/
def suffixLinkChain (w : List α) (q : EndposState w) : List (EndposState w) :=
  match _h : suffixLink w q with
  | none => [q]
  | some r => q :: suffixLinkChain w r
termination_by maxLen w q
decreasing_by
  exact maxLen_suffixLink_lt _h

@[simp]
theorem suffixLinkChain_rootState (w : List α) :
    suffixLinkChain w (rootState w) = [rootState w] := by
  rw [suffixLinkChain]
  split <;> simp_all

theorem suffixLinkChain_of_suffixLink_eq_some {w : List α} {q r : EndposState w}
    (hr : suffixLink w q = some r) :
    suffixLinkChain w q = q :: suffixLinkChain w r := by
  conv_lhs => rw [suffixLinkChain]
  split <;> simp_all

/-- The suffix-link chain from `q` consists precisely of the active states containing `q`. -/
theorem mem_suffixLinkChain_iff {w : List α} {q r : EndposState w} :
    r ∈ suffixLinkChain w q ↔ q.val ⊆ r.val := by
  fun_induction suffixLinkChain w q with
  | case1 q hnone =>
    obtain rfl := suffixLink_eq_none_iff.mp hnone
    exact List.mem_singleton.trans ⟨(· ▸ Finset.Subset.rfl),
      fun h => Subtype.ext (Finset.Subset.antisymm (endposState_subset_rootState r) h)⟩
  | case2 q s hs ih =>
    simp only [List.mem_cons, ih]
    refine ⟨fun h => h.elim (· ▸ Finset.Subset.rfl) (suffixLink_ssubset hs).subset.trans,
      fun h => (eq_or_ne r q).imp_right fun hne => suffixLink_subset_of_ssubset hs
        (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => hne (Subtype.ext e).symm⟩)⟩

/-- Every active state reaches `rootState w` along its suffix-link chain. -/
theorem rootState_mem_suffixLinkChain (w : List α) (q : EndposState w) :
    rootState w ∈ suffixLinkChain w q :=
  mem_suffixLinkChain_iff.mpr (endposState_subset_rootState q)

/-- **Accepting-state characterization** (`[CrochemoreHancart1997]`, §7): an active state `r`
is accepting in `suffixDFA w` iff it lies on the suffix-link chain from `fullState w` to
`rootState w`. -/
theorem mem_suffixLinkChain_fullState_iff {w : List α} {r : EndposState w} :
    r ∈ suffixLinkChain w (fullState w) ↔ some r ∈ (suffixDFA w).accept := by
  simp [mem_suffixLinkChain_iff, fullState, suffixDFA]

/-! ## Co-accessibility and trim state minimality (empty and nonempty alphabets) -/

private theorem eval_suffixDFA_longestWord (w : List α) (s : EndposState w) :
    (suffixDFA w).eval (longestWord w s) = some s := by
  simp only [eval_suffixDFA, longestWord_isInfix w s, ↓reduceDIte, endpos_longestWord]

/-- **Co-accessible state characterization**: a state `q` of `suffixDFA w` admits an accepting
continuation iff `q` is an active (`some`) state. Holds over both empty and nonempty alphabets. -/
theorem coaccessible_suffixDFA_iff (w : List α) (q : Option (EndposState w)) :
    ((suffixDFA w).acceptsFrom q).Nonempty ↔ q.isSome := by
  cases q with
  | none =>
    exact iff_of_false (fun ⟨z, hz⟩ => absurd
      ((z.rec rfl fun _ _ ih => ih : (suffixDFA w).evalFrom none z = none) ▸ hz :
        none ∈ (suffixDFA w).accept) (by simp [suffixDFA])) (by simp)
  | some s =>
    obtain ⟨i, hi⟩ := nonempty_of_mem_endposClasses s.property
    refine iff_of_true ⟨w.drop i, ?_⟩ rfl
    rw [← eval_suffixDFA_longestWord w s, ← Language.leftQuotient_accepts_apply, accepts_suffixDFA]
    exact append_isSuffix_iff_mem_endpos.mpr ⟨List.drop_suffix i w, by
      simpa only [List.length_drop,
        Nat.sub_sub_self (mem_endpos_iff.mp ((endpos_longestWord w s).symm ▸ hi)).1,
        endpos_longestWord] using hi⟩

/-- **Universal trim state minimality** (`[CrochemoreHancart1997]`, §7): over any alphabet
(empty or nonempty), every DFA recognizing `suffixLang w` with finitely many co-accessible states
has at least `Fintype.card (EndposState w)` co-accessible states. Complements
`card_le_of_accepts_suffixLang` (which counts the reachable sink state under `[Nonempty α]`). -/
theorem card_endposState_le_coaccessible {Q : Type*} (w : List α) (D : DFA α Q)
    (hAcc : D.accepts = suffixLang w)
    [Fintype { q : Q // (D.acceptsFrom q).Nonempty }] :
    Fintype.card (EndposState w) ≤ Fintype.card { q : Q // (D.acceptsFrom q).Nonempty } :=
  Fintype.card_le_of_injective
    (fun t => ⟨D.eval (longestWord w t), by
      rw [← Language.leftQuotient_accepts_apply, hAcc, ← accepts_suffixDFA w,
        Language.leftQuotient_accepts_apply, eval_suffixDFA_longestWord w t]
      exact (coaccessible_suffixDFA_iff w (some t)).mpr rfl⟩)
    fun t₁ t₂ h => Subtype.ext <| (endpos_longestWord w t₁).symm.trans <|
      ((endpos_eq_iff_leftQuotient_eq w _ _).mpr <| by
        simpa only [← hAcc, Language.leftQuotient_accepts_apply, Function.comp_apply] using
          congrArg (D.acceptsFrom ∘ Subtype.val) h).trans (endpos_longestWord w t₂)

/-! ## Online single-character extension and state-splitting recurrence -/

/-- Extending `w` by a single symbol `a` inserts `w.length + 1` into `endpos w u` iff
`u <:+ w ++ [a]`. -/
theorem endpos_append_singleton_right (w u : List α) (a : α) :
    endpos (w ++ [a]) u =
      if u <:+ w ++ [a] then insert (w.length + 1) (endpos w u) else endpos w u := by
  ext i
  rcases lt_trichotomy i (w.length + 1) with hlt | rfl | hgt
  · have hle : i ≤ w.length := Nat.le_of_lt_succ hlt
    split_ifs <;> simp [mem_endpos_iff, hle, hlt.le, hlt.ne, List.take_append_of_le_length hle]
  · split_ifs with h <;>
      simp [mem_endpos_iff, h,
        List.take_of_length_le (show (w ++ [a]).length ≤ w.length + 1 by simp)]
  · split_ifs <;> simp [mem_endpos_iff, hgt.ne', hgt.not_ge, show ¬ i ≤ w.length by omega]

private theorem erase_endpos_append_singleton_right (w u : List α) (a : α) :
    (endpos (w ++ [a]) u).erase (w.length + 1) = endpos w u := by
  rw [endpos_append_singleton_right]
  split_ifs <;> simp [show w.length + 1 ∉ endpos w u by simp [mem_endpos_iff]]

/-- The active `endpos` classes of `w` that split into two distinct classes (`E` and
`insert (w.length + 1) E`) upon extending `w` to `w ++ [a]` (`[CrochemoreHancart1997]`, §7). -/
@[expose] def splitStates (w : List α) (a : α) : Finset (Finset ℕ) :=
  (endposClasses w).filter fun E =>
    E ∈ endposClasses (w ++ [a]) ∧ insert (w.length + 1) E ∈ endposClasses (w ++ [a])

/-- **State-splitting characterization** (`[CrochemoreHancart1997]`, §7): a set `E` splits upon
appending `a` to `w` iff `E` is a nonempty `endpos` class of `w` containing both a suffix and a
non-suffix of `w ++ [a]`. -/
theorem mem_splitStates_iff {w : List α} {a : α} {E : Finset ℕ} :
    E ∈ splitStates w a ↔
      E.Nonempty ∧ ∃ u v : List α,
        endpos w u = E ∧ endpos w v = E ∧ u <:+ w ++ [a] ∧ ¬ v <:+ w ++ [a] := by
  simp only [splitStates, Finset.mem_filter]
  refine ⟨fun ⟨hEw, hE_in, hE_ins⟩ => ?_, fun ⟨hEne, u, v, huE, hvE, hu_suf, hv_not⟩ => ?_⟩
  · obtain ⟨x, _, rfl⟩ := mem_endposClasses_iff.mp hEw
    obtain ⟨v, _, hv⟩ := mem_endposClasses_iff.mp hE_in
    obtain ⟨u, _, hu⟩ := mem_endposClasses_iff.mp hE_ins
    have hnotm : w.length + 1 ∉ endpos w x := by simp [mem_endpos_iff]
    exact ⟨nonempty_of_mem_endposClasses hEw, u, v,
      by rw [← erase_endpos_append_singleton_right w u a, hu, Finset.erase_insert hnotm],
      by rw [← erase_endpos_append_singleton_right w v a, hv, Finset.erase_eq_of_notMem hnotm],
      length_mem_endpos_iff.mp (by simp [hu]),
      fun h => hnotm (hv ▸ by simpa using length_mem_endpos_iff.mpr h)⟩
  · have hv_inf : v <:+: w := endpos_nonempty_iff_isInfix.mp (hvE.symm ▸ hEne)
    exact ⟨hvE ▸ endpos_mem_endposClasses w hv_inf,
      by simpa only [endpos_append_singleton_right, ite_eq_right hv_not, hvE] using
        endpos_mem_endposClasses (w ++ [a]) (hv_inf.trans (List.prefix_append w [a]).isInfix),
      by simpa only [endpos_append_singleton_right, ite_eq_left hu_suf, huE] using
        endpos_mem_endposClasses (w ++ [a]) hu_suf.isInfix⟩

/-- **Unique state-splitting theorem** (`[CrochemoreHancart1997]`, §7): extending `w` to
`w ++ [a]` splits at most one `endpos` equivalence class of `w`. -/
theorem card_splitStates_le_one (w : List α) (a : α) : (splitStates w a).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun F₁ hF₁ F₂ hF₂ => ?_
  obtain ⟨hne₁, u₁, v₁, rfl, hv₁, hsuf₁, hnsuf₁⟩ := mem_splitStates_iff.mp hF₁
  obtain ⟨hne₂, u₂, v₂, rfl, hv₂, hsuf₂, hnsuf₂⟩ := mem_splitStates_iff.mp hF₂
  clear hF₁ hF₂
  wlog hlen : u₁.length ≤ u₂.length generalizing u₁ v₁ u₂ v₂
  · exact (this u₂ v₂ hne₂ hv₂ hsuf₂ hnsuf₂ u₁ v₁ hne₁ hv₁ hsuf₁ hnsuf₁
      (Nat.le_of_not_ge hlen)).symm
  have hsub := endpos_subset_of_suffix (w := w) (List.suffix_of_suffix_length_le hsuf₁ hsuf₂ hlen)
  obtain ⟨i, hi⟩ := hne₂
  rcases le_total v₁.length u₂.length with h | h
  · exact absurd ((List.suffix_of_suffix_length_le (mem_endpos_iff.mp (hv₁.symm ▸ hsub hi)).2
      (mem_endpos_iff.mp hi).2 h).trans hsuf₂) hnsuf₁
  · exact Finset.Subset.antisymm (hv₁ ▸ endpos_subset_of_suffix (List.suffix_of_suffix_length_le
      (mem_endpos_iff.mp hi).2 (mem_endpos_iff.mp (hv₁.symm ▸ hsub hi)).2 h)) hsub

/-- **Exact online state-count recurrence** (`[CrochemoreHancart1997]`, §7): appending
a single symbol `a` to `w` adds the new full-word class `{w.length + 1}` plus one class for each
split class in `splitStates w a`. -/
theorem card_endposClasses_append_singleton (w : List α) (a : α) :
    (endposClasses (w ++ [a])).card = (endposClasses w).card + 1 + (splitStates w a).card := by
  let m := w.length + 1
  let S := endposClasses w
  let S' := endposClasses (w ++ [a])
  let A := S.filter (· ∈ S')
  let B := S.filter (insert m · ∈ S')
  have hnotm {F} (hF : F ∈ S) : m ∉ F := by
    obtain ⟨u, _, rfl⟩ := mem_endposClasses_iff.mp hF
    simp [mem_endpos_iff, m]
  have hS'_eq : S' = A ∪ (insert ∅ B).image (insert m) := by
    ext E
    simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_filter]
    refine ⟨fun hE => ?_, fun h => h.elim And.right fun ⟨_, hF, hEq⟩ => hEq ▸ hF.elim
      (· ▸ by simpa [S', m] using endpos_mem_endposClasses (w ++ [a]) List.infix_rfl) And.right⟩
    obtain ⟨u, _, rfl⟩ := mem_endposClasses_iff.mp hE
    rw [endpos_append_singleton_right] at hE ⊢
    split_ifs at hE ⊢
    · exact .inr ⟨endpos w u, (endpos w u).eq_empty_or_nonempty.imp_right fun hne =>
        ⟨endpos_mem_endposClasses w (endpos_nonempty_iff_isInfix.mp hne), hE⟩, rfl⟩
    · exact .inl ⟨endpos_mem_endposClasses w
        (endpos_nonempty_iff_isInfix.mp (nonempty_of_mem_endposClasses hE)), hE⟩
  have hAB_union : A ∪ B = S := (Finset.filter_or ..).symm.trans <|
    Finset.filter_true_of_mem fun F hF => by
      obtain ⟨u, hu, rfl⟩ := mem_endposClasses_iff.mp hF
      have h := endpos_mem_endposClasses (w ++ [a]) (hu.trans (List.prefix_append w [a]).isInfix)
      rw [endpos_append_singleton_right] at h
      split_ifs at h <;> simp [h, m, S']
  have hnotm' {F} (hF : F ∈ insert ∅ B) : m ∉ F := (Finset.mem_insert.mp hF).elim
    (· ▸ Finset.notMem_empty m) fun h => hnotm (Finset.mem_filter.mp h).1
  have hAB := Finset.card_union_add_card_inter A B
  rw [show A ∩ B = splitStates w a from (Finset.filter_and ..).symm] at hAB
  simp only [hAB_union] at hAB
  rw [show (endposClasses (w ++ [a])).card = S'.card from rfl, hS'_eq,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hEA hE => by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hE
      exact hnotm (Finset.mem_filter.mp hEA).1 (Finset.mem_insert_self m _)),
    Finset.card_image_of_injOn fun F₁ h₁ F₂ h₂ h => by
      simpa [Finset.erase_insert (hnotm' h₁), Finset.erase_insert (hnotm' h₂)] using
        congrArg (Finset.erase · m) h,
    Finset.card_insert_of_notMem fun h =>
      (nonempty_of_mem_endposClasses (Finset.mem_filter.mp h).1).ne_empty rfl]
  change A.card + (B.card + 1) = S.card + 1 + (splitStates w a).card
  omega

/-! ## Concrete ground evaluations -/

private example :
    (endposClasses ([0, 1] : List ℕ)).card = 3 ∧
    (splitStates ([0, 1] : List ℕ) 1).card = 1 ∧
    (endposClasses ([0, 1, 1] : List ℕ)).card = 5 := by
  decide

private example :
    suffixLink ([0, 1, 1] : List ℕ) (rootState [0, 1, 1]) = none ∧
    minLen ([0, 1, 1] : List ℕ) (fullState [0, 1, 1]) = 2 ∧
    suffixLink ([0, 1, 1] : List ℕ) (fullState [0, 1, 1]) =
      some ⟨endpos [0, 1, 1] [1], endpos_mem_endposClasses [0, 1, 1] ⟨[0], [1], rfl⟩⟩ := by
  decide

end Cslib.Algorithms.Lean.SuffixAutomaton
