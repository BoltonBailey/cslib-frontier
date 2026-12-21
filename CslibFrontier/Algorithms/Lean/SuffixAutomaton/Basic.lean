/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import CslibFrontier.Foundations.Data.List.Factors

/-!
# Suffix Automaton (DAWG) and Factor Automaton

This module formalizes the suffix automaton (Directed Acyclic Word Graph, DAWG) and factor
automaton of a finite word `w : List α` over an arbitrary alphabet with decidable equality
(`[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`; `[CrochemoreHancart1997]`, §7), built
directly on Mathlib's `DFA` and Frontier's computable Myhill–Nerode library
(`CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid`).

Every factor `u <:+: w` is mapped to its nonempty set of right-end positions
`endpos w u = {i ≤ |w| | u <:+ w.take i}`. Two words share the same `endpos` set if and only if
they are right-congruent for `suffixLang w = {u | u <:+ w}`
(`endpos_eq_iff_suffix_rightCongruence`),
so the nonempty `endpos` classes (`EndposState w`) form the exact active states of the minimal
suffix automaton, with `Option (EndposState w)` adding the unique sink state `none` for
non-factors. Single-character transitions `stepEndpos` advance each end position by one where the
next letter matches, making the entire construction completely computable (`0 noncomputable`) with
no representative choice.

Size bounds (`|w| + 1 ≤ |Q| ≤ 2|w| - 1`, `|E| ≤ 3|w| - 4`, tightness witnesses, and the
`2|w| - 2` bound for the minimal factor automaton) are proved in
`CslibFrontier.Algorithms.Lean.SuffixAutomaton.SizeBounds`.

## Main definitions

* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixLang`, `factorLang`: the languages `{u | u <:+ w}`
  of suffixes and `{u | u <:+: w}` of factors of `w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos`: right-end positions `{i ≤ |w| | u <:+ w.take i}`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.stepEndpos`: computable one-letter `endpos` transition.
* `Cslib.Algorithms.Lean.SuffixAutomaton.endposClasses`, `EndposState`, `rootState`, `stepState`:
  active (trim) states and partial transition function of the DAWG.
* `Cslib.Algorithms.Lean.SuffixAutomaton.suffixDFA`: complete DFA on `Option (EndposState w)`
  recognizing `suffixLang w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.factorDFA`: complete DFA on `Option (EndposState w)`
  (same transitions, all active states accepting) recognizing `factorLang w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.dawgTransitions`: finite set of active transitions
  `(p, a, q)` of the DAWG.
* `Cslib.Algorithms.Lean.SuffixAutomaton.longestWord`: computable unique longest factor in an
  `endpos` equivalence class.

## Main results

* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_nonempty_iff_isInfix` and
  `endpos_eq_iff_suffix_rightCongruence`: exact characterization of factors and Myhill–Nerode
  right-congruence for `suffixLang w` via `endpos`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.stepEndpos_endpos` and `eval_suffixDFA`: exact
  transition and state-evaluation semantics.
* `Cslib.Algorithms.Lean.SuffixAutomaton.accepts_suffixDFA`, `accepts_factorDFA`, and
  `patternDist_eq_zero_iff_mem_accepts_factorDFA`: exact suffix recognition, factor recognition,
  and equivalence with zero unit-cost edit-distance pattern matching.
* `Cslib.Algorithms.Lean.SuffixAutomaton.isReduced_suffixDFA`, `isReachable_suffixDFA`,
  `card_le_of_accepts_suffixLang`, and `existsUnique_iso_suffixDFA`: Myhill–Nerode minimality and
  canonical uniqueness of `suffixDFA w`.
* `Cslib.Algorithms.Lean.SuffixAutomaton.endpos_laminar` and `longestWord_spec`: laminar tree
  structure of `endpos` classes and unique longest representative (with prefix closure
  `eq_longestWord_of_append_eq`).

## References

* [A. Blumer, J. Blumer, D. Haussler, A. Ehrenfeucht, M.-T. Chen, and J. Seiferas, *The smallest
  automaton recognizing the subwords of a text*][BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985].
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997], §7.
-/

public section

assert_not_exists Real

namespace Cslib.Algorithms.Lean.SuffixAutomaton

open Cslib.Algorithms.Lean

variable {α : Type*}

/-! ## Suffix and factor languages -/

/-- The language of all suffixes of `w`. -/
@[expose] def suffixLang (w : List α) : Language α :=
  {u | u <:+ w}

/-- The language of all contiguous factors (substrings) of `w`. -/
@[expose] def factorLang (w : List α) : Language α :=
  {u | u <:+: w}

@[simp]
theorem mem_suffixLang {w u : List α} : u ∈ suffixLang w ↔ u <:+ w :=
  Iff.rfl

@[simp]
theorem mem_factorLang {w u : List α} : u ∈ factorLang w ↔ u <:+: w :=
  Iff.rfl

variable [DecidableEq α]

/-! ## End-position sets and right congruence -/

/-- The finite set of right-end positions `i ≤ w.length` where `u` ends as a suffix of
`w.take i`. -/
@[expose] def endpos (w u : List α) : Finset ℕ :=
  (Finset.range (w.length + 1)).filter fun i => u <:+ w.take i

theorem mem_endpos_iff {w u : List α} {i : ℕ} :
    i ∈ endpos w u ↔ i ≤ w.length ∧ u <:+ w.take i := by
  simp only [endpos, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

@[simp]
theorem endpos_nil (w : List α) : endpos w [] = Finset.range (w.length + 1) :=
  Finset.ext fun _ => by simp [mem_endpos_iff]

theorem zero_mem_endpos_iff {w u : List α} : 0 ∈ endpos w u ↔ u = [] := by
  simp [mem_endpos_iff]

theorem length_mem_endpos_iff {w u : List α} : w.length ∈ endpos w u ↔ u <:+ w := by
  simp [mem_endpos_iff]

theorem le_of_mem_endpos {w u : List α} {i : ℕ} (hi : i ∈ endpos w u) : u.length ≤ i := by
  simpa [List.length_take_of_le (mem_endpos_iff.mp hi).1] using (mem_endpos_iff.mp hi).2.length_le

theorem mem_endpos_take_self (w : List α) {k : ℕ} (hk : k ≤ w.length) :
    k ∈ endpos w (w.take k) :=
  mem_endpos_iff.mpr ⟨hk, List.suffix_rfl⟩

theorem endpos_nonempty_iff_isInfix {w u : List α} : (endpos w u).Nonempty ↔ u <:+: w :=
  ⟨fun ⟨_, hi⟩ => (mem_endpos_iff.mp hi).2.isInfix.trans (List.take_prefix _ _).isInfix,
    fun ⟨x, y, h⟩ => h ▸ ⟨(x ++ u).length,
      mem_endpos_iff.mpr ⟨by simp, by simp only [List.take_left, List.suffix_append]⟩⟩⟩

theorem endpos_subset_of_suffix {w u v : List α} (h : u <:+ v) :
    endpos w v ⊆ endpos w u :=
  fun _ hi => mem_endpos_iff.mpr ⟨(mem_endpos_iff.mp hi).1, h.trans (mem_endpos_iff.mp hi).2⟩

/-- Two words sharing an end position are comparable in the suffix order. -/
private theorem suffix_of_mem_endpos_of_length_le {w u v : List α} {i : ℕ}
    (hu : i ∈ endpos w u) (hv : i ∈ endpos w v) (hlen : u.length ≤ v.length) :
    u <:+ v :=
  List.suffix_of_suffix_length_le (mem_endpos_iff.mp hu).2 (mem_endpos_iff.mp hv).2 hlen

/-- A concatenation `u ++ z` is a suffix of `w` iff `z` is a suffix of `w` and `|w| - |z|` lies in
`endpos w u`. -/
theorem append_isSuffix_iff_mem_endpos {w u z : List α} :
    u ++ z <:+ w ↔ z <:+ w ∧ w.length - z.length ∈ endpos w u :=
  ⟨fun ⟨x, hx⟩ => hx ▸ ⟨⟨x ++ u, by simp⟩,
      mem_endpos_iff.mpr ⟨Nat.sub_le _ _, by simp [← List.append_assoc]⟩⟩,
    fun ⟨hz, hu⟩ => (mem_endpos_iff.mp hu).2.elim fun x hx => ⟨x, by
      simpa [← hx, ← List.suffix_iff_eq_drop.mp hz, List.append_assoc] using
        List.take_append_drop (w.length - z.length) w⟩⟩

/-- Exact Myhill–Nerode characterization: two words (factors or non-factors) have equal `endpos`
sets iff they are right-congruent with respect to `suffixLang w`. -/
theorem endpos_eq_iff_suffix_rightCongruence (w u v : List α) :
    endpos w u = endpos w v ↔ ∀ z : List α, u ++ z <:+ w ↔ v ++ z <:+ w := by
  refine ⟨fun h z => by simp only [append_isSuffix_iff_mem_endpos, h],
    fun h => Finset.ext fun i => ?_⟩
  by_cases hi : i ≤ w.length
  · simpa [append_isSuffix_iff_mem_endpos, List.drop_suffix,
      show w.length - (w.length - i) = i by omega] using h (w.drop i)
  · simp [mem_endpos_iff, hi]

/-! ## Computable transition function on end-position sets -/

/-- Single-character transition on end-position sets: shift every position `i ∈ E` where `w[i] = a`
to `i + 1`. -/
@[expose] def stepEndpos (w : List α) (E : Finset ℕ) (a : α) : Finset ℕ :=
  (E.filter fun i => ∃ h : i < w.length, w[i]'h = a).image (· + 1)

theorem mem_stepEndpos_iff {w : List α} {E : Finset ℕ} {a : α} {j : ℕ} :
    j ∈ stepEndpos w E a ↔ ∃ i ∈ E, ∃ h : i < w.length, w[i]'h = a ∧ i + 1 = j := by
  simp [stepEndpos, and_assoc]

/-- `stepEndpos` tracks right-extension by one character exactly on `endpos`. -/
theorem stepEndpos_endpos (w u : List α) (a : α) :
    stepEndpos w (endpos w u) a = endpos w (u ++ [a]) := by
  ext (_ | i)
  · simp [mem_stepEndpos_iff, mem_endpos_iff]
  · by_cases hlt : i < w.length
    · simp only [mem_stepEndpos_iff, mem_endpos_iff, Nat.add_right_cancel_iff,
        exists_and_right, ← and_assoc, exists_eq_right, hlt, hlt.le, List.take_add_one,
        List.getElem?_eq_getElem, Option.toList_some, List.append_singleton_isSuffix_iff,
        exists_true_left, Nat.succ_le_iff, true_and]
      exact and_congr_right fun _ => eq_comm
    · simp [mem_stepEndpos_iff, mem_endpos_iff, hlt, show ¬ i + 1 ≤ w.length by omega]

/-! ## Active states, `suffixDFA`, and `factorDFA` -/

/-- The finite set of all nonempty `endpos` equivalence classes of `w`. -/
@[expose] def endposClasses (w : List α) : Finset (Finset ℕ) :=
  w.factors.image (endpos w)

theorem mem_endposClasses_iff {w : List α} {E : Finset ℕ} :
    E ∈ endposClasses w ↔ ∃ u, u <:+: w ∧ endpos w u = E := by
  simp only [endposClasses, Finset.mem_image, List.mem_factors]

theorem endpos_mem_endposClasses (w : List α) {u : List α} (hu : u <:+: w) :
    endpos w u ∈ endposClasses w :=
  mem_endposClasses_iff.mpr ⟨u, hu, rfl⟩

theorem nonempty_of_mem_endposClasses {w : List α} {E : Finset ℕ} (hE : E ∈ endposClasses w) :
    E.Nonempty :=
  (mem_endposClasses_iff.mp hE).elim fun _ ⟨hu, h⟩ => h ▸ endpos_nonempty_iff_isInfix.mpr hu

/-- Any two `endpos` classes in `endposClasses w` are either disjoint or nested (laminar family). -/
theorem endpos_laminar {w : List α} {E₁ E₂ : Finset ℕ}
    (h₁ : E₁ ∈ endposClasses w) (h₂ : E₂ ∈ endposClasses w) :
    Disjoint E₁ E₂ ∨ E₁ ⊆ E₂ ∨ E₂ ⊆ E₁ := by
  obtain ⟨u, _, rfl⟩ := mem_endposClasses_iff.mp h₁
  obtain ⟨v, _, rfl⟩ := mem_endposClasses_iff.mp h₂
  rw [or_iff_not_imp_left, Finset.not_disjoint_iff]
  exact fun ⟨_, hiu, hiv⟩ => (le_total v.length u.length).imp
    (fun h => endpos_subset_of_suffix (suffix_of_mem_endpos_of_length_le hiv hiu h))
    (fun h => endpos_subset_of_suffix (suffix_of_mem_endpos_of_length_le hiu hiv h))

/-- An active (trim) state of the suffix automaton / DAWG of `w`: a nonempty `endpos` class. -/
abbrev EndposState (w : List α) : Type :=
  {E : Finset ℕ // E ∈ endposClasses w}

/-- The initial (root) active state `endpos w [] = {0, …, |w|}`. -/
@[expose] def rootState (w : List α) : EndposState w :=
  ⟨endpos w [], endpos_mem_endposClasses w List.nil_infix⟩

/-- Partial deterministic transition on active DAWG states: returns `none` when no factor in `q`
can be extended by `a` within `w`. -/
@[expose] def stepState (w : List α) (q : EndposState w) (a : α) : Option (EndposState w) :=
  if h : (stepEndpos w q.val a).Nonempty then
    some ⟨stepEndpos w q.val a, by
      obtain ⟨u, _, hEu⟩ := mem_endposClasses_iff.mp q.property
      rw [← hEu, stepEndpos_endpos] at h ⊢
      exact endpos_mem_endposClasses w (endpos_nonempty_iff_isInfix.mp h)⟩
  else
    none

/-- The complete deterministic suffix automaton of `w` on `Option (EndposState w)` (`none` is the
dead/sink state for non-factors; `[CrochemoreHancart1997]`, §7). -/
@[expose] def suffixDFA (w : List α) : DFA α (Option (EndposState w)) where
  step q a := q.bind fun s => stepState w s a
  start := some (rootState w)
  accept := {q | ∃ s : EndposState w, q = some s ∧ w.length ∈ s.val}

/-- The factor (subword) automaton obtained from `suffixDFA w` by making every active state
accepting (`[CrochemoreHancart1997]`, §7; `[BlumerBlumerHausslerEhrenfeuchtChenSeiferas1985]`). -/
@[expose] def factorDFA (w : List α) : DFA α (Option (EndposState w)) where
  step := (suffixDFA w).step
  start := (suffixDFA w).start
  accept := {q | q.isSome}

/-- Evaluation invariant of `suffixDFA w`: a word `u` reaches `some ⟨endpos w u, _⟩` iff `u` is a
factor of `w`, and reaches the sink `none` otherwise. -/
theorem eval_suffixDFA (w u : List α) :
    (suffixDFA w).eval u =
      if h : u <:+: w then some ⟨endpos w u, endpos_mem_endposClasses w h⟩ else none := by
  induction u using List.reverseRecOn with
  | nil => simp [DFA.eval, suffixDFA, rootState]
  | append_singleton t a ih =>
    rw [DFA.eval_append_singleton, ih]
    by_cases ht : t <:+: w
    · simp [ht, suffixDFA, stepState, stepEndpos_endpos, endpos_nonempty_iff_isInfix]
    · simp [ht, suffixDFA,
        show ¬ t ++ [a] <:+: w from fun h => ht ((List.prefix_append t [a]).isInfix.trans h)]

@[simp]
theorem eval_factorDFA (w u : List α) :
    (factorDFA w).eval u = (suffixDFA w).eval u :=
  rfl

/-- Exact suffix recognition: `suffixDFA w` accepts `u` iff `u` is a suffix of `w`. -/
theorem mem_accepts_suffixDFA_iff (w u : List α) :
    u ∈ (suffixDFA w).accepts ↔ u <:+ w := by
  rw [DFA.mem_accepts, eval_suffixDFA]
  split_ifs with hu
  · simp [suffixDFA, length_mem_endpos_iff, endpos_mem_endposClasses w hu]
  · exact iff_of_false (by simp [suffixDFA]) fun hsuf => hu hsuf.isInfix

/-- Language of `suffixDFA w`: `(suffixDFA w).accepts = suffixLang w`. -/
theorem accepts_suffixDFA (w : List α) : (suffixDFA w).accepts = suffixLang w :=
  Set.ext (mem_accepts_suffixDFA_iff w)

/-- Exact factor (substring) recognition: `factorDFA w` accepts `u` iff `u` is a contiguous
factor of `w`. -/
theorem mem_accepts_factorDFA_iff (w u : List α) :
    u ∈ (factorDFA w).accepts ↔ u <:+: w := by
  rw [DFA.mem_accepts, eval_factorDFA, eval_suffixDFA]
  split_ifs <;> simp_all [factorDFA]

/-- Language of `factorDFA w`: `(factorDFA w).accepts = factorLang w`. -/
theorem accepts_factorDFA (w : List α) : (factorDFA w).accepts = factorLang w :=
  Set.ext (mem_accepts_factorDFA_iff w)

/-- Zero unit-cost edit-distance pattern matching agrees with factor automaton acceptance. -/
theorem patternDist_eq_zero_iff_mem_accepts_factorDFA (u w : List α) :
    EditDistance.patternDist u w = 0 ↔ u ∈ (factorDFA w).accepts := by
  rw [EditDistance.patternDist_eq_zero_iff, mem_accepts_factorDFA_iff]

/-! ## Myhill–Nerode minimality and canonical uniqueness of `suffixDFA` -/

private theorem evalFrom_suffixDFA_none (w z : List α) :
    (suffixDFA w).evalFrom none z = none :=
  List.rec rfl (fun _ _ => id) z

private theorem exists_eval_suffixDFA_eq_some {w : List α} (s : EndposState w) :
    ∃ u, u <:+: w ∧ endpos w u = s.val ∧ (suffixDFA w).eval u = some s := by
  obtain ⟨u, hu, hEu⟩ := mem_endposClasses_iff.mp s.property
  exact ⟨u, hu, hEu, by simp [eval_suffixDFA, hu, hEu]⟩

/-- `suffixDFA w` is unconditionally reduced: distinct states in `Option (EndposState w)` have
distinct residual suffix languages. -/
theorem isReduced_suffixDFA (w : List α) : (suffixDFA w).IsReduced := by
  have hacc (u z) : z ∈ (suffixDFA w).acceptsFrom ((suffixDFA w).eval u) ↔ u ++ z <:+ w := by
    rw [DFA.mem_acceptsFrom, DFA.eval, ← DFA.evalFrom_of_append, ← DFA.eval, ← DFA.mem_accepts,
      mem_accepts_suffixDFA_iff]
  have hsome (s : EndposState w)
      (hEq : (suffixDFA w).acceptsFrom (some s) = (suffixDFA w).acceptsFrom none) : False := by
    obtain ⟨u, ⟨x, y, hxy⟩, _, hev⟩ := exists_eval_suffixDFA_eq_some s
    exact absurd (evalFrom_suffixDFA_none w y ▸ (DFA.mem_acceptsFrom (suffixDFA w)).mp
      (hEq ▸ hev ▸ (hacc u y).mpr ⟨x, by simpa using hxy⟩)) (by simp [suffixDFA])
  rintro (_ | s₁) (_ | s₂) hEq
  · rfl
  · exact (hsome s₂ hEq.symm).elim
  · exact (hsome s₁ hEq).elim
  · obtain ⟨u₁, _, hE₁, hev₁⟩ := exists_eval_suffixDFA_eq_some s₁
    obtain ⟨u₂, _, hE₂, hev₂⟩ := exists_eval_suffixDFA_eq_some s₂
    exact congrArg some (Subtype.ext <| hE₁ ▸ hE₂ ▸
      (endpos_eq_iff_suffix_rightCongruence ..).mpr fun z => by
        rw [← hacc, ← hacc, hev₁, hev₂, hEq])

/-- Over any nonempty alphabet, every state of `suffixDFA w` (including the sink `none`) is
reachable. -/
theorem isReachable_suffixDFA [Nonempty α] (w : List α) : (suffixDFA w).IsReachable :=
  fun | none => ⟨List.replicate (w.length + 1) (Classical.arbitrary α), by
          simp [eval_suffixDFA,
            show ¬ List.replicate (w.length + 1) (Classical.arbitrary α) <:+: w from
              fun h => Nat.not_succ_le_self w.length (by simpa using h.length_le)]⟩
      | some s => (exists_eval_suffixDFA_eq_some s).imp fun _ h => h.2.2

/-- **State-count minimality of `suffixDFA w`** (`[CrochemoreHancart1997]`, §7): over any nonempty
alphabet, every complete finite DFA recognizing `suffixLang w` has at least
`Fintype.card (EndposState w) + 1` states. -/
theorem card_le_of_accepts_suffixLang [Nonempty α] {Q : Type*} [Fintype Q] (w : List α)
    (D : DFA α Q) (hAcc : D.accepts = suffixLang w) :
    Fintype.card (EndposState w) + 1 ≤ Fintype.card Q := by
  simpa only [Fintype.card_option] using DFA.card_le_of_isReachable_isReduced (suffixDFA w) D
    (isReachable_suffixDFA w) (isReduced_suffixDFA w) ((accepts_suffixDFA w).trans hAcc.symm)

/-- **Canonical uniqueness of `suffixDFA w`**: over any nonempty alphabet, every reachable reduced
complete DFA recognizing `suffixLang w` admits a unique DFA isomorphism to `suffixDFA w`. -/
theorem existsUnique_iso_suffixDFA [Nonempty α] {Q : Type*} (w : List α) (D : DFA α Q)
    (hR : D.IsReachable) (hRed : D.IsReduced) (hAcc : D.accepts = suffixLang w) :
    ∃! _e : DFA.Iso D (suffixDFA w), True :=
  DFA.existsUnique_iso_of_accepts_eq D (suffixDFA w) hR hRed (isReachable_suffixDFA w)
    (isReduced_suffixDFA w) (hAcc.trans (accepts_suffixDFA w).symm)

/-! ## Active transitions and longest class representatives -/

/-- The finite set of active (non-sink) transitions `(p, a, q)` of the DAWG of `w`. -/
@[expose] def dawgTransitions (w : List α) : Finset (EndposState w × α × EndposState w) :=
  ((Finset.univ : Finset (EndposState w)) ×ˢ
    (w.toFinset ×ˢ (Finset.univ : Finset (EndposState w)))).filter fun ⟨p, a, q⟩ =>
      stepState w p a = some q

theorem mem_dawgTransitions_iff {w : List α} {p q : EndposState w} {a : α} :
    (p, a, q) ∈ dawgTransitions w ↔ stepState w p a = some q := by
  simp only [dawgTransitions, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    List.mem_toFinset, true_and, and_true, and_iff_right_iff_imp]
  intro h
  unfold stepState at h
  split_ifs at h with hne
  obtain ⟨_, _, hlt, rfl, _⟩ := mem_stepEndpos_iff.mp hne.choose_spec
  exact List.getElem_mem hlt

/-- Words belonging to a given `endpos` equivalence class `q`. -/
private def classWordList (w : List α) (q : EndposState w) : List (List α) :=
  w.factorList.filter fun u => endpos w u = q.val

private theorem mem_classWordList_iff {w : List α} {q : EndposState w} {u : List α} :
    u ∈ classWordList w q ↔ endpos w u = q.val := by
  simp only [classWordList, List.mem_filter, List.mem_factorList, decide_eq_true_eq,
    and_iff_right_iff_imp]
  exact fun h => endpos_nonempty_iff_isInfix.mp (h ▸ nonempty_of_mem_endposClasses q.property)

private def longestOfList (u₀ : List α) (rest : List (List α)) : List α :=
  rest.foldl (fun best u => if best.length < u.length then u else best) u₀

omit [DecidableEq α] in
private theorem longestOfList_spec (u₀ : List α) (rest : List (List α)) :
    longestOfList u₀ rest ∈ u₀ :: rest ∧
      ∀ u ∈ u₀ :: rest, u.length ≤ (longestOfList u₀ rest).length := by
  induction rest generalizing u₀ with
  | nil => simp [longestOfList]
  | cons a rest ih =>
    obtain ⟨hmem, hmax⟩ := ih (if u₀.length < a.length then a else u₀)
    change longestOfList _ rest ∈ _ ∧ ∀ u : List α, u ∈ _ → u.length ≤ (longestOfList _ rest).length
    grind

/-- The unique longest factor of `w` in the `endpos` equivalence class `q` (computable). -/
def longestWord (w : List α) (q : EndposState w) : List α :=
  match classWordList w q with
  | [] => []
  | u₀ :: rest => longestOfList u₀ rest

/-- `longestWord w q` lies in class `q` and has maximum length among words with
`endpos w u = q.val`. -/
theorem longestWord_spec (w : List α) (q : EndposState w) :
    endpos w (longestWord w q) = q.val ∧
      ∀ u : List α, endpos w u = q.val → u.length ≤ (longestWord w q).length := by
  unfold longestWord
  rcases h : classWordList w q with _ | ⟨u₀, rest⟩
  · obtain ⟨u, _, hEu⟩ := mem_endposClasses_iff.mp q.property
    exact absurd (h ▸ mem_classWordList_iff.mpr hEu) List.not_mem_nil
  · simpa [← h, mem_classWordList_iff] using longestOfList_spec u₀ rest

theorem endpos_longestWord (w : List α) (q : EndposState w) :
    endpos w (longestWord w q) = q.val :=
  (longestWord_spec w q).1

theorem longestWord_isInfix (w : List α) (q : EndposState w) :
    longestWord w q <:+: w :=
  endpos_nonempty_iff_isInfix.mp (endpos_longestWord w q ▸ nonempty_of_mem_endposClasses q.property)

theorem length_le_longestWord {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) : u.length ≤ (longestWord w q).length :=
  (longestWord_spec w q).2 u hu

/-- Every word in class `q` is a suffix of `longestWord w q`. -/
theorem suffix_longestWord {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) : u <:+ longestWord w q :=
  (nonempty_of_mem_endposClasses q.property).elim fun _ hi =>
    suffix_of_mem_endpos_of_length_le (hu.symm ▸ hi) ((endpos_longestWord w q).symm ▸ hi)
      (length_le_longestWord hu)

/-- Uniqueness of the longest word in an `endpos` class. -/
theorem eq_longestWord_of_length_eq {w : List α} {q : EndposState w} {u : List α}
    (hu : endpos w u = q.val) (hlen : u.length = (longestWord w q).length) :
    u = longestWord w q :=
  (suffix_longestWord hu).eq_of_length hlen

@[simp]
theorem longestWord_rootState (w : List α) : longestWord w (rootState w) = [] := by
  rw [← zero_mem_endpos_iff (w := w), endpos_longestWord]
  exact zero_mem_endpos_iff.mpr rfl

theorem longestWord_ne_nil_of_ne_root {w : List α} {q : EndposState w} (hq : q ≠ rootState w) :
    longestWord w q ≠ [] :=
  fun hnil => hq (Subtype.ext ((endpos_longestWord w q).symm.trans (hnil ▸ rfl)))

/-- Prefix closure of longest representatives: if `u ++ v = longestWord w q`, then `u` is the
longest word in its own `endpos` class. -/
theorem eq_longestWord_of_append_eq {w : List α} {q : EndposState w} {u v : List α}
    (huv : u ++ v = longestWord w q) :
    u = longestWord w ⟨endpos w u, endpos_mem_endposClasses w
      ((List.prefix_append u v).isInfix.trans (huv ▸ longestWord_isInfix w q))⟩ := by
  generalize_proofs hpu
  have h1 : endpos w (longestWord w ⟨endpos w u, hpu⟩ ++ v) = q.val :=
    ((endpos_eq_iff_suffix_rightCongruence ..).mpr fun z => by
      simpa only [List.append_assoc] using
        (endpos_eq_iff_suffix_rightCongruence ..).mp (endpos_longestWord w ⟨_, hpu⟩) (v ++ z)).trans
      (huv ▸ endpos_longestWord w q)
  exact eq_longestWord_of_length_eq rfl (Nat.le_antisymm (length_le_longestWord rfl)
    (by simpa [← huv] using length_le_longestWord h1))

end Cslib.Algorithms.Lean.SuffixAutomaton
