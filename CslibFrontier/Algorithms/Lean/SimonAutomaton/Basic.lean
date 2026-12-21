/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.KMP.Search
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Simon's Sparse String-Matching Automaton

This module formalizes Imre Simon's sparse representation of the deterministic string-matching
automaton (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.2–§6.3, pp. 424–428) over an arbitrary
alphabet with decidable equality, building directly on the Knuth–Morris–Pratt prefix function in
`CslibFrontier.Algorithms.Lean.KMP.Basic` and `CslibFrontier.Algorithms.Lean.KMP.Search`.

For a pattern `p` of length `m`, the deterministic string-matching automaton recognizing `Σ* p`
has `m + 1` states `0, 1, …, m` and transition function
`KMP.dfaStep p q a = maxPrefixSuffixUpTo p (p.take q ++ [a]) m`. Rather than tabulating all
`(m + 1) · |Σ|` transitions, Simon's automaton (`Automaton`) reads each of the `m` forward
(spine) transitions `(q, p[q]) ↦ q + 1` directly from `p` and stores for each state `q` only its
sparse list `backEdges[q]` of *non-trivial backward transitions* `(a, r)` with `r > 0` (and
`a ≠ p[q]` when `q < m`), matching the *significant backward edges* of
`[CrochemoreHancart1997]`, §6.3, p. 426. The backward-edge list of state `q ≥ 1` is constructed
directly from that of its KMP border state `ℓ = borderLen p q` (`[CrochemoreHancart1997]`, §6.2,
Lemma 6.1, p. 424): prepend `(p[ℓ], ℓ + 1)` to `backEdges[ℓ]` and, when `q < m`, drop key `p[q]`.

The central structural theorem (`totalBackEdges_le`, `totalNonAcceptingBackEdges_le`,
`totalNonzeroTransitions_le`; `[CrochemoreHancart1997]`, §6.3, Proposition 6.1 and Lemma 6.2,
p. 426) proves Simon's linear transition bound completely independent of the alphabet size
(including infinite alphabets): the shift map `(q, (a, r)) ↦ q + 1 - r` injects all non-trivial
backward transitions into `{1, …, m}` (and into `{1, …, m - 1}` for non-accepting states `q < m`),
so the automaton has at most `m` backward transitions and at most `2m` total non-zero
(significant) transitions. Both bounds are sharp for every pattern `a :: rest` whose first letter
does not recur in `rest` (`a ∉ rest`; `totalBackEdges_extremal`,
`totalNonzeroTransitions_extremal`), matching the exact extremal condition of
`[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426.

The size bounds proved here are structural automaton transition-count bounds, not machine-level
running-time or extra-space bounds (the `O(|p|)` construction time / constant extra-space claims
of `[CrochemoreHancart1997]`, §6.3, Theorem 6.4, p. 427 and §6.5 search bounds are not claimed
here); the library's certified linear-time Word-RAM string matchers live in
`CslibFrontier.Algorithms.WordRAM.KMP` and `CslibFrontier.Algorithms.WordRAM.AhoCorasick`.

## Main definitions

* `Cslib.Algorithms.Lean.SimonAutomaton.Edge`: a single sparse transition `(char, target)`.
* `Cslib.Algorithms.Lean.SimonAutomaton.Automaton`: pattern plus per-state sparse backward
  transition lists.
* `Cslib.Algorithms.Lean.SimonAutomaton.build`: computable construction of Simon's sparse automaton
  from `KMP.computePrefix`.
* `Cslib.Algorithms.Lean.SimonAutomaton.Automaton.step`, `Automaton.run`,
  `Automaton.findMatchesWith`, `findMatches`: transition, run, and exact pattern matcher returning
  all `0`-indexed match shifts in strictly increasing order.
* `Cslib.Algorithms.Lean.SimonAutomaton.Automaton.totalBackEdges`,
  `Automaton.totalNonAcceptingBackEdges`, `Automaton.totalNonzeroTransitions`: structural
  transition counts of an `Automaton`.

## Main results

* `Cslib.Algorithms.Lean.SimonAutomaton.step_build_eq_dfaStep`: sparse lookup in `build p` agrees
  identically with `KMP.dfaStep p` on every state `q ≤ p.length` and every character `a`
  (`[CrochemoreHancart1997]`, §6.3, Theorem 6.4, p. 427, correctness part).
* `Cslib.Algorithms.Lean.SimonAutomaton.run_build_eq_maxPrefixSuffixUpTo` and
  `run_build_eq_length_iff`: running `build p` on `w` reaches `maxPrefixSuffixUpTo p w p.length`,
  reaching `p.length` iff `p <:+ w`.
* `Cslib.Algorithms.Lean.SimonAutomaton.mem_findMatches_iff`, `pairwise_lt_findMatches`,
  `nodup_findMatches`, `findMatches_eq_kmpMatchesList`: exact match specification and equality with
  `KMP.kmpMatchesList`.
* `Cslib.Algorithms.Lean.SimonAutomaton.totalNonAcceptingBackEdges_le`, `totalBackEdges_le`,
  `totalNonzeroTransitions_le`: Simon's transition-sparsity bounds (`≤ m - 1`, `≤ m`, and `≤ 2m`;
  `[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426).
* `Cslib.Algorithms.Lean.SimonAutomaton.totalBackEdges_extremal`,
  `totalNonzeroTransitions_extremal`: tightness of the bounds whenever `a ∉ rest` for `a :: rest`
  (`[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426).

## References

* [I. Simon, *String Matching Algorithms and Automata*][Simon1994]
* [M. Crochemore and C. Hancart, *Automata for Matching Patterns*][CrochemoreHancart1997],
  §6.2–§6.3, pp. 424–428
* [D. E. Knuth, J. H. Morris, Jr., and V. R. Pratt, *Fast Pattern Matching in
  Strings*][KnuthMorrisPratt1977]
-/

public section

namespace Cslib.Algorithms.Lean.SimonAutomaton

open Cslib.Algorithms.Lean.KMP

/-! ## Simon's sparse automaton data structure and construction -/

/-- A single sparse backward transition `(char, target)` stored at a state of Simon's automaton. -/
structure Edge (α : Type*) where
  /-- Input character labeling the transition. -/
  char : α
  /-- Nonzero target state (`1 ≤ target ≤ pattern.length`). -/
  target : ℕ
  deriving DecidableEq

/-- Simon's sparse string-matching automaton (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
pp. 426–428): stores the pattern `pattern` (encoding all forward spine edges
`(q, pattern[q]) ↦ q + 1`) together with, for each state `q ∈ {0, …, pattern.length}`, the sparse
list `backEdges[q]` of non-trivial backward transitions. -/
structure Automaton (α : Type*) where
  /-- The pattern `p` matched by the automaton. -/
  pattern : List α
  /-- Sparse backward-edge lists for states `0, …, pattern.length`. -/
  backEdges : Array (List (Edge α))

section Construction

variable {α : Type*} [DecidableEq α]

/-- Look up character `a` in a sparse edge list, defaulting to state `0`. -/
@[expose] def lookupEdge (edges : List (Edge α)) (a : α) : ℕ :=
  match edges.find? fun e => decide (e.char = a) with
  | some e => e.target
  | none => 0

/-- Build sparse backward-edge lists iteratively for states `q = acc.size, …, p.length` using the
precomputed KMP failure table `pi`. -/
@[expose] def buildLoop (p : List α) (pi : Array ℕ) :
    ℕ → Array (List (Edge α)) → Array (List (Edge α))
  | 0, acc => acc
  | rem + 1, acc =>
    let q := acc.size
    let ell := pi.getD (q - 1) 0
    let ellEdges := acc.getD ell []
    let base :=
      match p[ell]? with
      | some c => ⟨c, ell + 1⟩ :: ellEdges
      | none => ellEdges
    let qEdges :=
      match p[q]? with
      | some cq => base.filter fun e => decide (e.char ≠ cq)
      | none => base
    buildLoop p pi rem (acc.push qEdges)

/-- Construct Simon's sparse string-matching automaton for `p` (`[Simon1994]`;
`[CrochemoreHancart1997]`, §6.3, Fig. 6.4, p. 428).

Unlike `LINEARSTRINGMATCHINGAUTOMATON` in Fig. 6.4—which constructs one adjacency list `G[q]` of
all significant (forward and backward) edges online in a single pass via `r ← δ(t, a)`—`build`
precomputes `KMP.computePrefix` and stores forward spine edges implicitly in `pattern` with only
significant backward edges in `backEdges[q]`, realizing the same transition function
(`step_build_eq_dfaStep`). -/
@[expose] def build (p : List α) : Automaton α :=
  let pi := computePrefix p.toArray
  ⟨p, buildLoop p pi p.length #[[]]⟩

@[simp]
theorem pattern_build (p : List α) : (build p).pattern = p := rfl

/-- Kernel-reducible characterization of `build p` via `KMP.computePrefix_eq_ofFn`, allowing
external `module` clients to evaluate `build` by `decide` without unfolding `KMP.computePrefix`. -/
theorem build_eq (p : List α) :
    build p =
      ⟨p, buildLoop p (Array.ofFn (n := p.length) fun q => borderLen p (q.val + 1))
        p.length #[[]]⟩ := by
  simp only [build, computePrefix_eq_ofFn]
  rfl

namespace Automaton

/-- One transition step of Simon's automaton from state `q` on character `a`. -/
@[expose] def step (A : Automaton α) (q : ℕ) (a : α) : ℕ :=
  match A.pattern[q]? with
  | some c => if c = a then q + 1 else lookupEdge (A.backEdges.getD q []) a
  | none => lookupEdge (A.backEdges.getD q []) a

/-- Run Simon's automaton on word `w` from initial state `0`. -/
@[expose] def run (A : Automaton α) (w : List α) : ℕ :=
  w.foldl A.step 0

/-- Text-scanning loop emitting every `0`-indexed match shift in strictly increasing order. -/
@[expose] def scanLoop (A : Automaton α) : List α → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | c :: cs, i, q =>
    let q' := A.step q c
    if q' = A.pattern.length then
      (i + 1 - A.pattern.length) :: A.scanLoop cs (i + 1) q'
    else
      A.scanLoop cs (i + 1) q'

/-- Find all `0`-indexed match shifts of `A.pattern` in `t` using Simon's automaton (returning
`List.range (t.length + 1)` when `A.pattern = []`, matching `KMP.kmpMatchesList`). -/
@[expose] def findMatchesWith (A : Automaton α) (t : List α) : List ℕ :=
  if A.pattern = [] then List.range (t.length + 1) else A.scanLoop t 0 0

/-- Total number of stored backward transitions across non-accepting states `0, …, |p| - 1`. -/
@[expose] def totalNonAcceptingBackEdges (A : Automaton α) : ℕ :=
  ((List.range A.pattern.length).map fun q => (A.backEdges.getD q []).length).sum

/-- Total number of stored backward transitions across all states `0, …, |p|`. -/
@[expose] def totalBackEdges (A : Automaton α) : ℕ :=
  ((List.range (A.pattern.length + 1)).map fun q => (A.backEdges.getD q []).length).sum

/-- Total number of non-zero transitions (forward spine edges plus stored backward edges). -/
@[expose] def totalNonzeroTransitions (A : Automaton α) : ℕ :=
  A.pattern.length + A.totalBackEdges

end Automaton

/-- Build Simon's sparse string-matching automaton for `p` and return all `0`-indexed match shifts
of `p` in `t` in strictly increasing order. -/
@[expose] def findMatches (p t : List α) : List ℕ :=
  (build p).findMatchesWith t

end Construction

/-! ## Correctness of the sparse automaton construction -/

section Correctness

variable {α : Type*} [DecidableEq α]

/-- Specification of the sparse backward-edge list at state `q` of `p`: distinct character keys,
containing exactly the non-spine characters with nonzero `dfaStep`. -/
private def EdgeListSpec (p : List α) (q : ℕ) (edges : List (Edge α)) : Prop :=
  (edges.map Edge.char).Nodup ∧
    ∀ e : Edge α, e ∈ edges ↔ p[q]? ≠ some e.char ∧ 0 < e.target ∧ dfaStep p q e.char = e.target

private theorem edgeListSpec_step {p : List α} {q : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p.length)
    {ellEdges : List (Edge α)} (hell : EdgeListSpec p (borderLen p q) ellEdges) :
    let ell := borderLen p q
    let base := match p[ell]? with | some c => ⟨c, ell + 1⟩ :: ellEdges | none => ellEdges
    let qEdges := match p[q]? with
      | some cq => base.filter fun e => decide (e.char ≠ cq)
      | none => base
    EdgeListSpec p q qEdges := by
  have hblt : borderLen p q < p.length :=
    (borderLen_lt hq1 (List.ne_nil_of_length_pos (by omega))).trans_le hqp
  set base : List (Edge α) := ⟨p[borderLen p q], borderLen p q + 1⟩ :: ellEdges
  have hbase_nd : (base.map Edge.char).Nodup := List.nodup_cons.mpr ⟨fun h => by
    obtain ⟨e, he, hc⟩ := List.mem_map.mp h
    exact ((hell.2 e).mp he).1 (by rw [List.getElem?_eq_getElem hblt, hc]), hell.1⟩
  have hbase_mem (e : Edge α) :
      e ∈ base ↔ 0 < e.target ∧ dfaStep p (borderLen p q) e.char = e.target := by
    cases e with | mk c t =>
    rcases eq_or_ne c p[borderLen p q] with rfl | hc
    · simp only [base, List.mem_cons, Edge.mk.injEq, hell.2, List.getElem?_eq_getElem hblt,
        dfaStep_spine hblt, ne_eq, not_true_eq_false, false_and, or_false, true_and]; omega
    · simp [base, hell.2, List.getElem?_eq_getElem hblt, hc, Ne.symm hc]
  dsimp only
  rw [List.getElem?_eq_getElem hblt]
  cases hget_q : p[q]? with
  | none =>
    refine ⟨hbase_nd, fun e => ?_⟩
    rw [hbase_mem, dfaStep_eq_borderLen (show p[q]? ≠ some e.char by simp [hget_q]), hget_q]
    simp
  | some cq =>
    refine ⟨hbase_nd.sublist (List.filter_sublist.map _), fun e => ?_⟩
    rw [List.mem_filter, decide_eq_true_eq, hbase_mem, hget_q]
    by_cases hne : e.char = cq
    · simp [hne]
    · simp [hne, Ne.symm hne,
        dfaStep_eq_borderLen (show p[q]? ≠ some e.char by simp [hget_q, Ne.symm hne])]

private theorem buildLoop_spec (p : List α) :
    ∀ rem (acc : Array (List (Edge α))),
      0 < acc.size → acc.size + rem = p.length + 1 →
      (∀ q < acc.size, EdgeListSpec p q (acc.getD q [])) →
      (buildLoop p (computePrefix p.toArray) rem acc).size = p.length + 1 ∧
        ∀ q ≤ p.length, EdgeListSpec p q ((buildLoop p (computePrefix p.toArray) rem acc).getD q [])
  | 0, acc, _, hsz, hinv => ⟨by simpa [buildLoop] using hsz, fun q hq => hinv q (by omega)⟩
  | rem + 1, acc, hpos, hsz, hinv => by
    dsimp only [buildLoop]
    rw [show (computePrefix p.toArray).getD (acc.size - 1) 0 = borderLen p acc.size by
      have hlt : acc.size - 1 < (computePrefix p.toArray).size := by simp; omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt,
        getElem_computePrefix, Nat.sub_add_cancel hpos]]
    refine buildLoop_spec p rem (acc.push _) (by simp) (by simp; omega) fun k hk => ?_
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hk)) with hlt | rfl
    · simpa [Array.getD, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt] using hinv k hlt
    · simpa [Array.getD] using edgeListSpec_step hpos (by omega)
        (hinv _ (borderLen_lt hpos (List.ne_nil_of_length_pos (by omega))))

private theorem backEdges_spec (p : List α) :
    (build p).backEdges.size = p.length + 1 ∧
      ∀ q ≤ p.length, EdgeListSpec p q ((build p).backEdges.getD q []) := by
  refine buildLoop_spec p p.length #[[]] (by simp) (by simp [Nat.add_comm]) fun q hq => ?_
  obtain rfl : q = 0 := by simpa using hq
  exact ⟨List.nodup_nil, fun e => iff_of_false List.not_mem_nil fun ⟨hne, hpos, hstep⟩ => by
    simp only [dfaStep_zero_of_ne hne] at hstep; omega⟩

/-- Every state's backward-edge list in `build p` has distinct character keys. -/
theorem nodup_backEdges_keys (p : List α) (q : ℕ) :
    (((build p).backEdges.getD q []).map Edge.char).Nodup := by
  by_cases hq : q ≤ p.length
  · exact ((backEdges_spec p).2 q hq).1
  · simp [Array.getD,
      show ¬ q < (build p).backEdges.size by simp only [(backEdges_spec p).1]; omega]

/-- Membership characterization of the sparse backward-edge lists in `build p`. -/
theorem mem_backEdges_iff (p : List α) {q : ℕ} (hq : q ≤ p.length) (e : Edge α) :
    e ∈ (build p).backEdges.getD q [] ↔
      p[q]? ≠ some e.char ∧ 0 < e.target ∧ dfaStep p q e.char = e.target :=
  ((backEdges_spec p).2 q hq).2 e

/-- **Exact transition correctness** (`[CrochemoreHancart1997]`, §6.3, Theorem 6.4, p. 427,
correctness part): sparse transition lookup in `build p` agrees identically with `KMP.dfaStep p`
on every state `q ≤ p.length` and every character `a`. -/
theorem step_build_eq_dfaStep (p : List α) {q : ℕ} (hq : q ≤ p.length) (a : α) :
    (build p).step q a = dfaStep p q a := by
  by_cases hspine : p[q]? = some a
  · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hspine
    simp [Automaton.step, hspine, dfaStep_spine hlt]
  · rw [show (build p).step q a = lookupEdge ((build p).backEdges.getD q []) a by
        unfold Automaton.step
        cases h : p[q]? <;> simp_all]
    unfold lookupEdge
    cases hfind : ((build p).backEdges.getD q []).find? (fun e => decide (e.char = a)) with
    | some e =>
      exact (by simpa using List.find?_some hfind : e.char = a) ▸
        ((mem_backEdges_iff p hq e).mp (List.mem_of_find?_eq_some hfind)).2.2.symm
    | none =>
      by_contra hnz
      simpa using List.find?_eq_none.mp hfind ⟨a, dfaStep p q a⟩
        ((mem_backEdges_iff p hq ⟨a, dfaStep p q a⟩).mpr
          ⟨hspine, Nat.pos_of_ne_zero (Ne.symm hnz), rfl⟩)

private theorem foldl_step_build_eq (p u w : List α) :
    w.foldl (build p).step (maxPrefixSuffixUpTo p u p.length) =
      maxPrefixSuffixUpTo p (u ++ w) p.length := by
  induction w generalizing u with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons, step_build_eq_dfaStep p (maxPrefixSuffixUpTo_le_length p u p.length) a,
      dfaStep_maxPrefixSuffixUpTo, ih (u ++ [a]), List.append_assoc, List.singleton_append]

/-- **Run invariant**: running `build p` on `w` from state `0` reaches
`maxPrefixSuffixUpTo p w p.length`. -/
theorem run_build_eq_maxPrefixSuffixUpTo (p w : List α) :
    (build p).run w = maxPrefixSuffixUpTo p w p.length := by
  simpa only [Automaton.run, maxPrefixSuffixUpTo_nil, List.nil_append] using
    foldl_step_build_eq p [] w

/-- Language recognition: running `build p` on `w` reaches the accepting state `p.length` iff
`p` is a suffix of `w`. -/
theorem run_build_eq_length_iff (p w : List α) :
    (build p).run w = p.length ↔ p <:+ w := by
  rw [run_build_eq_maxPrefixSuffixUpTo, maxPrefixSuffixUpTo_eq_length_iff]

private theorem scanLoop_eq (p : List α) :
    ∀ (rest pref : List α),
      (build p).scanLoop rest pref.length (maxPrefixSuffixUpTo p pref p.length) =
        ((List.range' pref.length rest.length).filter
          (fun i => decide (p <:+ (pref ++ rest).take (i + 1)))).map (· + 1 - p.length)
  | [], _ => rfl
  | c :: rest, pref => by
    have hrec := scanLoop_eq p rest (pref ++ [c])
    simp only [List.length_append, List.length_singleton] at hrec
    simp only [Automaton.scanLoop, pattern_build,
      step_build_eq_dfaStep p (maxPrefixSuffixUpTo_le_length p pref p.length) c,
      dfaStep_maxPrefixSuffixUpTo, List.length_cons, List.range'_succ, List.filter_cons,
      show pref ++ c :: rest = (pref ++ [c]) ++ rest by simp,
      List.take_left' (show (pref ++ [c]).length = pref.length + 1 by simp), hrec,
      maxPrefixSuffixUpTo_eq_length_iff]
    split_ifs <;> simp_all

/-- Exact agreement between Simon's sparse automaton matcher and `KMP.kmpMatchesList`. -/
theorem findMatches_eq_kmpMatchesList (p t : List α) : findMatches p t = kmpMatchesList p t := by
  rw [kmpMatchesList_eq_filter_range]
  unfold findMatches Automaton.findMatchesWith
  rw [pattern_build]
  split_ifs with hp
  · simp [hp]
  · rw [show (build p).scanLoop t 0 0 = ((List.range t.length).filter
          (fun i => decide (p <:+ t.take (i + 1)))).map (· + 1 - p.length) by
        simpa [← List.range_eq_range'] using scanLoop_eq p t []]
    have hiff {i : ℕ} (hi : i < t.length) :
        p <:+ t.take (i + 1) ↔ p.length ≤ i + 1 ∧ p <+: t.drop (i + 1 - p.length) := by
      have h := toList_isSuffix_take_iff_isMatchAt (p := p.toArray) (t := t.toArray) hi
      simp only [List.size_toArray, isMatchAt_iff_toList] at h
      exact h.trans (and_congr_right fun hle => by
        simp [show i + 1 - p.length + p.length ≤ t.length by omega])
    refine (List.pairwise_map.mpr <| (List.pairwise_lt_range.filter _).imp_of_mem fun hi _ hlt => by
      have := List.length_take ▸ (of_decide_eq_true (List.mem_filter.mp hi).2).length_le
      omega).eq_of_mem_iff (List.pairwise_lt_range.filter _) fun s => ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]
    refine ⟨fun ⟨i, ⟨hi, hsuf⟩, hEq⟩ => ⟨by omega, hEq ▸ ((hiff hi).mp hsuf).2⟩,
      fun ⟨hs, hpref⟩ => ?_⟩
    have hpos : 0 < p.length := List.length_pos_iff.mpr hp
    have hlen : p.length ≤ t.length - s := List.length_drop ▸ hpref.length_le
    exact ⟨s + p.length - 1, ⟨by omega, (hiff (by omega)).mpr ⟨by omega,
      by simpa [show s + p.length - 1 + 1 - p.length = s by omega] using hpref⟩⟩, by omega⟩

/-- **Match soundness and completeness** (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
pp. 426–428): `s ∈ findMatches p t` iff `s ≤ t.length` and `p <+: t.drop s`. -/
theorem mem_findMatches_iff (p t : List α) (s : ℕ) :
    s ∈ findMatches p t ↔ s ≤ t.length ∧ p <+: t.drop s := by
  rw [findMatches_eq_kmpMatchesList, mem_kmpMatchesList_iff]

/-- `findMatches p t` lists all match shifts in strictly increasing order. -/
theorem pairwise_lt_findMatches (p t : List α) : (findMatches p t).Pairwise (· < ·) :=
  findMatches_eq_kmpMatchesList p t ▸ pairwise_lt_kmpMatchesList p t

/-- `findMatches p t` contains no duplicate shifts. -/
theorem nodup_findMatches (p t : List α) : (findMatches p t).Nodup :=
  findMatches_eq_kmpMatchesList p t ▸ nodup_kmpMatchesList p t

end Correctness

/-! ## Simon's linear transition-sparsity theorem and sharpness -/

section SizeBounds

variable {α : Type*} [DecidableEq α]

/-- The list of all backward transitions of `build p` with source state `< N`, tagged by state. -/
private def taggedBackEdges (p : List α) (N : ℕ) : List (ℕ × Edge α) :=
  (List.range N).flatMap fun q => ((build p).backEdges.getD q []).map (q, ·)

private theorem length_taggedBackEdges (p : List α) (N : ℕ) :
    (taggedBackEdges p N).length =
      ((List.range N).map fun q => ((build p).backEdges.getD q []).length).sum := by
  simp [taggedBackEdges, List.length_flatMap]

private theorem nodup_taggedBackEdges (p : List α) (N : ℕ) :
    (taggedBackEdges p N).Nodup :=
  List.nodup_flatMap.mpr ⟨fun q _ => ((nodup_backEdges_keys p q).of_map Edge.char).map
      fun _ _ h => (Prod.mk.inj h).2,
    List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hne _ h₁ h₂ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨_, _, h⟩ := List.mem_map.mp h₂
      exact hne (Prod.mk.inj h).1.symm⟩

private theorem taggedEdge_props {p : List α} {N : ℕ} (hN : N ≤ p.length + 1)
    {q : ℕ} {e : Edge α} (hte : (q, e) ∈ taggedBackEdges p N) :
    q < N ∧ q ≤ p.length ∧ p[q]? ≠ some e.char ∧ 1 ≤ e.target ∧ e.target ≤ q ∧
      p[e.target - 1]? = some e.char ∧ (p.take q).HasPeriod (q + 1 - e.target) := by
  simp only [taggedBackEdges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hte
  obtain ⟨q, hq, e, he, rfl, rfl⟩ := hte
  have hqp : q ≤ p.length := by omega
  obtain ⟨hne, hpos, hstep⟩ := (mem_backEdges_iff p hqp e).mp he
  have hle : e.target ≤ q := hstep ▸ dfaStep_le_of_nonSpine hne
  have hsuf : p.take e.target <:+ p.take q ++ [e.char] :=
    hstep ▸ dfaStep_eq_maxPrefixSuffixUpTo p q e.char ▸ take_maxPrefixSuffixUpTo_isSuffix ..
  have hlt : e.target - 1 < p.length := by omega
  rw [← Nat.sub_add_cancel hpos, List.take_add_one, List.getElem?_eq_getElem hlt,
    Option.toList_some, ← List.reverse_prefix] at hsuf
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons_prefix_cons, List.reverse_prefix] at hsuf
  exact ⟨hq, hqp, hne, hpos, hle, by rw [List.getElem?_eq_getElem hlt, hsuf.1], by
    simpa only [List.length_take_of_le hqp, show q - (e.target - 1) = q + 1 - e.target by omega]
      using ((isProperBorderLen_iff_hasPeriod (w := p.take q) (k := e.target - 1)).mp
        ⟨by simp only [List.length_take_of_le hqp]; omega,
          by simpa only [List.take_take, Nat.min_eq_left (show e.target - 1 ≤ q by omega)] using
            hsuf.2⟩).2⟩

/-- **Simon's shift-injection lemma** (`[CrochemoreHancart1997]`, §6.3, Lemma 6.2, p. 426):
the shift `state + 1 - target` is injective on all non-trivial backward transitions of `build p`. -/
private theorem shift_inj_taggedBackEdges {p : List α} {N : ℕ} (hN : N ≤ p.length + 1)
    {e₁ e₂ : ℕ × Edge α} (h₁ : e₁ ∈ taggedBackEdges p N) (h₂ : e₂ ∈ taggedBackEdges p N)
    (heq : e₁.1 + 1 - e₁.2.target = e₂.1 + 1 - e₂.2.target) :
    e₁ = e₂ := by
  wlog hle : e₁.1 ≤ e₂.1 generalizing e₁ e₂
  · exact (this h₂ h₁ heq.symm (by omega)).symm
  obtain ⟨_, h1p, h1ne, h1pos, h1le, h1char, _⟩ := taggedEdge_props hN h₁
  obtain ⟨_, h2p, _, h2pos, h2le, h2char, h2per⟩ := taggedEdge_props hN h₂
  rcases eq_or_lt_of_le hle with hst | hlt
  · have htgt : e₁.2.target = e₂.2.target := by omega
    have hch : e₁.2.char = e₂.2.char := Option.some.inj (h1char.symm.trans (htgt ▸ h2char))
    exact match e₁, e₂, hst, hch, htgt with | ⟨_, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩⟩, rfl, rfl, rfl => rfl
  · have hget := List.hasPeriod_iff_getElem?.mp h2per (e₁.2.target - 1)
      (by simp only [List.length_take_of_le h2p]; omega)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      show e₁.2.target - 1 + (e₂.1 + 1 - e₂.2.target) = e₁.1 by omega, h1char] at hget
    exact (h1ne hget.symm).elim

private theorem length_taggedBackEdges_le (p : List α) {N : ℕ} (hN : N ≤ p.length + 1) :
    (taggedBackEdges p N).length ≤ N - 1 := by
  simpa only [List.length_map, List.length_range'] using (List.subperm_of_subset
    (l₂ := List.range' 1 (N - 1))
    ((nodup_taggedBackEdges p N).map_on fun _ h₁ _ h₂ => shift_inj_taggedBackEdges hN h₁ h₂)
    fun _ hd => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hNlt, _, _, hpos, hle, _, _⟩ := taggedEdge_props hN he
      exact List.mem_range'.mpr ⟨e.1 - e.2.target, by omega, by omega⟩).length_le

/-- **Simon's bound on non-accepting backward transitions** (`[Simon1994]`;
`[CrochemoreHancart1997]`, §6.3, Lemma 6.2 and Proposition 6.1, p. 426): states `0, …, |p| - 1`
have at most `|p| - 1` non-trivial backward transitions in total, independent of alphabet size. -/
theorem totalNonAcceptingBackEdges_le (p : List α) :
    (build p).totalNonAcceptingBackEdges ≤ p.length - 1 := by
  simpa only [Automaton.totalNonAcceptingBackEdges, pattern_build, ← length_taggedBackEdges] using
    length_taggedBackEdges_le p (Nat.le_succ _)

/-- **Simon's bound on all backward transitions** (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
Proposition 6.1, p. 426): states `0, …, |p|` have at most `|p|` non-trivial backward transitions
in total, independent of alphabet size. -/
theorem totalBackEdges_le (p : List α) :
    (build p).totalBackEdges ≤ p.length := by
  simpa only [Automaton.totalBackEdges, pattern_build, ← length_taggedBackEdges,
    Nat.add_sub_cancel] using length_taggedBackEdges_le p le_rfl

/-- **Simon's `2|p|` transition-sparsity theorem** (`[Simon1994]`; `[CrochemoreHancart1997]`, §6.3,
Proposition 6.1, p. 426): Simon's string-matching automaton has at most `2 * |p|` non-zero
(significant) transitions in total (`|p|` forward spine transitions plus at most `|p|` backward
transitions), independent of alphabet size. -/
theorem totalNonzeroTransitions_le (p : List α) :
    (build p).totalNonzeroTransitions ≤ 2 * p.length := by
  have := totalBackEdges_le p
  simp only [Automaton.totalNonzeroTransitions, pattern_build]; omega

/-- Sharpness characterization (`[CrochemoreHancart1997]`, §6.3, Proposition 6.1, p. 426):
whenever the first letter `a` of `a :: rest` does not recur in `rest` (`a ∉ rest`), the automaton
attains the maximum `rest.length + 1` backward transitions (`totalBackEdges = |a :: rest|`). -/
theorem totalBackEdges_extremal {a : α} {rest : List α} (ha : a ∉ rest) :
    (build (a :: rest)).totalBackEdges = rest.length + 1 := by
  refine le_antisymm (totalBackEdges_le (a :: rest)) ?_
  have hsum := List.sum_le_sum (l := List.range' 1 (rest.length + 1)) (f := fun _ => 1)
    (g := fun q => ((build (a :: rest)).backEdges.getD q []).length) fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_range'.mp hq
      refine List.length_pos_of_mem <| (mem_backEdges_iff (a :: rest) (by simp; omega) ⟨a, 1⟩).mpr
        ⟨fun h => ha (List.mem_of_getElem? (by simpa [Nat.add_comm] using h)), Nat.one_pos,
          (dfaStep_eq_maxPrefixSuffixUpTo ..).trans (eq_maxPrefixSuffixUpTo_iff.mpr
            ⟨by simp, by simp, ⟨(a :: rest).take (1 + q'), by simp⟩,
              fun k hgt _ hkp hsuf => ?_⟩).symm⟩
      dsimp only at hgt
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp at hkp ⊢; omega), Option.toList_some,
        ← List.reverse_prefix] at hsuf
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons_prefix_cons, List.getElem_cons_succ] at hsuf
      exact ha (hsuf.1 ▸ List.getElem_mem _)
  rw [Automaton.totalBackEdges, pattern_build, List.range_eq_range', List.range'_succ,
    Nat.zero_add, List.map_cons, List.sum_cons]
  simpa using hsum.trans (Nat.le_add_left _ _)

/-- Sharpness of the `2|p|` total transition bound whenever `a ∉ rest` (`[CrochemoreHancart1997]`,
§6.3, Proposition 6.1, p. 426). -/
theorem totalNonzeroTransitions_extremal {a : α} {rest : List α} (ha : a ∉ rest) :
    (build (a :: rest)).totalNonzeroTransitions = 2 * (rest.length + 1) := by
  simp only [Automaton.totalNonzeroTransitions, pattern_build, totalBackEdges_extremal ha,
    List.length_cons]; omega

end SizeBounds

/-! ## Checked boundary witnesses -/

section Examples

-- Empty pattern boundary.
private example : findMatches ([] : List Nat) [0, 1, 2] = [0, 1, 2, 3] := by
  rw [findMatches, build_eq]
  decide

private example : (build ([] : List Nat)).totalNonzeroTransitions = 0 := by
  rw [build_eq]
  decide

-- Overlapping matches (`[0, 1, 0]` in `[0, 1, 0, 1, 0]`) and periodic pattern (`[0, 1, 0, 1]`).
private example : findMatches [0, 1, 0] [0, 1, 0, 1, 0] = [0, 2] := by
  rw [findMatches, build_eq]
  decide

private example : findMatches [0, 1, 0, 1] [0, 1, 0, 1, 0, 1] = [0, 2] := by
  rw [findMatches, build_eq]
  decide

private example : (build [0, 1, 0]).totalBackEdges = 3 := by
  rw [build_eq]
  decide

private example : (build [0, 1, 0, 1]).totalBackEdges = 3 := by
  rw [build_eq]
  decide

-- Unary pattern `[7, 7, 7]` has `0` non-accepting backward edges and `1` accepting self-loop.
private example : (build [7, 7, 7]).totalNonAcceptingBackEdges = 0 := by
  rw [build_eq]
  decide

private example : (build [7, 7, 7]).totalBackEdges = 1 := by
  rw [build_eq]
  decide

private example : findMatches [7, 7] [7, 7, 7, 7] = [0, 1, 2] := by
  rw [findMatches, build_eq]
  decide

-- Extremal pattern `[0, 1, 1, 1]` attains `totalBackEdges = 4` and `totalNonzeroTransitions = 8`.
private example : (build [0, 1, 1, 1]).totalBackEdges = 4 := by
  rw [build_eq]
  decide

private example : (build [0, 1, 1, 1]).totalNonzeroTransitions = 8 := by
  rw [build_eq]
  decide

-- Length-1 pattern over a unary alphabet `Unit` instantiates `totalBackEdges_extremal` (`() ∉ []`).
private example : (build [()]).totalBackEdges = 1 :=
  totalBackEdges_extremal List.not_mem_nil

private example : (build [()]).totalNonzeroTransitions = 2 := by
  rw [build_eq]
  decide

end Examples

end Cslib.Algorithms.Lean.SimonAutomaton
