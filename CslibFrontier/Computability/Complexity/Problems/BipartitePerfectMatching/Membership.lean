/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen

/-!
# Bipartite perfect matching is in P

A multi-tape Turing machine decides `Cslib.Complexity.BipartitePerfectMatching` in polynomial
time on the plain bit encoding `encBits`
(`Cslib.Complexity.BipartitePerfectMatching.mem_P`). The decider
(`Cslib.Complexity.BipartitePerfectMatching.decider`) takes `n = ⌊√|w|⌋`, computes a maximum
matching of the `n × n` adjacency matrix read from `w`, and accepts when `n * n = |w|` and the
matching covers every left vertex.

The maximum matching (`Cslib.Complexity.BipartitePerfectMatching.maximumMatching`) is built by
augmenting paths, as lists of pairs of natural numbers. One round labels the left vertices by
alternating paths: the free left vertices get the empty path, and in each of `n` synchronous passes
an unlabelled left vertex `u` matched to `v` gets the path of a labelled neighbour `u'` of `v`
extended by the edge `(u', v)`. If some labelled vertex has a free neighbour, the round augments
along the first such path, growing the matching by one edge. Otherwise the labelled vertices are the
breadth-first alternating layers and no layer reaches a free right vertex, so the counting lemma of
the Hopcroft–Karp development (`Cslib.Algorithms.Lean.MaxFlow.card_mul_le_of_noShortAug`, which
replaces the alternating-cycle argument in Berge's theorem [Berge1957]) shows the matching is
maximum. A matching has at most `n` edges, so `n` rounds from the empty matching reach a maximum
matching. This is the augmenting-path method for maximum bipartite matching ([CLRS2009],
Section 26.3) with one augmentation per breadth-first round, not the `O(√n)`-phase schedule of
Hopcroft and Karp [HopcroftKarp1973], which the polynomial bound does not need.

Both loops are polynomial-time by the iteration rules for plain computability, with all edges
written in unary and their endpoints below `n`. After `i` labelling passes every label is a path of
at most `i` edges, so the labelling stays within a cubic bound in the input length. An augmentation
round adds the at most `n + 1` edges of one path and only removes matching edges, so the encoded
matching grows by at most `(n + 1)(6n + 1)` bits per round over the `n` rounds.

The algorithm's definitions are `@[expose]` so that `decide +kernel` can run the decider on small
instances in the tests.

## Main definitions

* `Cslib.Complexity.BipartitePerfectMatching.maximumMatching`: a maximum matching of the graph of a
  word, as a list of edges.
* `Cslib.Complexity.BipartitePerfectMatching.decider`: the decider.
* `Cslib.Complexity.BipartitePerfectMatching.edgeSet`: the edges of `K_{n,n}` listed by a list of
  pairs.
* `Cslib.Complexity.BipartitePerfectMatching.encUnaryEdges`: the encoding of an edge list.

## Main results

* `Cslib.Complexity.BipartitePerfectMatching.isMaxMatching_maximumMatching`: the algorithm computes
  a maximum matching.
* `Cslib.Complexity.BipartitePerfectMatching.decider_eq_true_iff`: the decider decides the
  language.
* `Cslib.Complexity.BipartitePerfectMatching.computableInPolyTime_maximumMatching`,
  `Cslib.Complexity.BipartitePerfectMatching.computableInPolyTime_decider`: both are
  polynomial-time.
* `Cslib.Complexity.BipartitePerfectMatching.mem_P`: bipartite perfect matching is in `P`.

## References

* [C. Berge, *Two Theorems in Graph Theory*][Berge1957]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, C. Stein,
  *Introduction to Algorithms*][CLRS2009]
* [J. E. Hopcroft, R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
-/

public section

namespace Cslib.Complexity.BipartitePerfectMatching

open Turing.MultiTapeTM

/-! ### The algorithm -/

/-- A labelling of the left vertices `0, …, n - 1`: entry `u` is `some q` when `u` has been reached
by the alternating path whose non-matching edges are `q`, and `none` while it is unreached. -/
abbrev Labelling := List (Option (List (ℕ × ℕ)))

/-- The candidate labels of the left vertex `u`: for each `v` with `(u, v) ∈ M` and each labelled
`u'` adjacent to `v`, the label of `u'` extended by the edge `(u', v)`. -/
@[expose] def labelCandidates (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (lab : Labelling)
    (u : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range n).flatMap fun v =>
    if decide ((u, v) ∈ M) then
      ((List.range n).filter fun u' => (lab.getD u' none).isSome && adj w n u' v).map
        fun u' => (lab.getD u' none).getD [] ++ [(u', v)]
    else []

/-- One synchronous labelling pass: a labelled vertex keeps its label, and an unlabelled one takes
its first candidate label, if any. -/
@[expose] def labelStep (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (lab : Labelling) :
    Labelling :=
  (List.range n).map fun u =>
    if (lab.getD u none).isSome then lab.getD u none else (labelCandidates w n M lab u).head?

/-- The initial labelling: the free left vertices get the empty path. -/
@[expose] def initialLabelling (n : ℕ) (M : List (ℕ × ℕ)) : Labelling :=
  (List.range n).map fun u => if M.any (fun e => decide (e.1 = u)) then none else some []

/-- The labelling after `n` passes. -/
@[expose] def labelling (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) : Labelling :=
  (labelStep w n M)^[n] (initialLabelling n M)

/-- The augmenting paths read from a labelling: for each labelled `u` adjacent to a free right
vertex `v`, the label of `u` extended by the edge `(u, v)`. -/
@[expose] def augmentingPaths (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (lab : Labelling) :
    List (List (ℕ × ℕ)) :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
        (lab.getD u none).isSome && adj w n u v && !(M.any fun e => decide (e.2 = v))).map
      fun v => (lab.getD u none).getD [] ++ [(u, v)]

/-- Augment `M` along the non-matching edges `p` of a path: add `p` and drop the edges of `M` at
the left vertices of `p`. -/
@[expose] def augmentAlong (M p : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  p ++ M.filter fun e => !(p.any fun f => decide (f.1 = e.1))

/-- One augmentation round: augment along the first augmenting path found, if any. -/
@[expose] def augmentStep (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  augmentAlong M ((augmentingPaths w n M (labelling w n M)).headD [])

/-- A maximum matching of the graph `graph w n`, by `n` augmentation rounds from the empty
matching (`isMaxMatching_maximumMatching`). -/
@[expose] def maximumMatching (w : List Bool) (n : ℕ) : List (ℕ × ℕ) := (augmentStep w n)^[n] []

/-- Acceptance at side length `n`: `n * n` is the length of `w`, and `M` covers every left
vertex. -/
@[expose] def acceptsAt (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) : Bool :=
  decide (n * n = w.length) && (List.range n).all fun u => M.any fun e => decide (e.1 = u)

/-- The decider at side length `n`. -/
@[expose] def deciderAt (w : List Bool) (n : ℕ) : Bool := acceptsAt w n (maximumMatching w n)

/-- **The decider for bipartite perfect matching**: at side length `n = ⌊√|w|⌋`, accept when
`n * n = |w|` and a maximum matching of `graph w n` covers every left vertex. -/
@[expose] def decider (w : List Bool) : Bool := deciderAt w w.length.sqrt

/-! ### Polynomial time -/

/-- An edge list, as a list of pairs of unary natural numbers. -/
abbrev encUnaryEdges : List (ℕ × ℕ) ↪ List Bool := encList (encProd encUnary encUnary)

/-- An edge, as a pair of unary natural numbers. -/
private abbrev encEdge : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary

/-- A labelling: a list of optional edge lists. -/
private abbrev encLabelling : Labelling ↪ List Bool := encList (encSilentOption (encList encEdge))

/-- The input of a round: the word, the unary side length and the matching. -/
private abbrev encRound : List Bool × ℕ × List (ℕ × ℕ) ↪ List Bool :=
  encProd encBits (encProd encUnary (encList encEdge))

private theorem computableInPolyTime_labelStep : ComputableInPolyTime
    (fun p : (List Bool × ℕ × List (ℕ × ℕ)) × Labelling => labelStep p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encProd encRound encLabelling) encLabelling := by
  polytime [labelStep, labelCandidates, adj]

private theorem computableInPolyTime_initialLabelling : ComputableInPolyTime
    (fun x : List Bool × ℕ × List (ℕ × ℕ) => initialLabelling x.2.1 x.2.2) encRound
      encLabelling := by
  polytime [initialLabelling]

private theorem mem_labelCandidates {w : List Bool} {n : ℕ} {M : List (ℕ × ℕ)} {lab : Labelling}
    {u : ℕ} {q : List (ℕ × ℕ)} :
    q ∈ labelCandidates w n M lab u ↔ ∃ v < n, (u, v) ∈ M ∧ ∃ u' < n,
      (lab.getD u' none).isSome ∧ adj w n u' v = true ∧
        q = (lab.getD u' none).getD [] ++ [(u', v)] := by
  simp only [labelCandidates, List.mem_flatMap, List.mem_range]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  by_cases hM : (u, v) ∈ M <;> simp [hM]
  grind

private theorem mem_augmentingPaths {w : List Bool} {n : ℕ} {M : List (ℕ × ℕ)} {lab : Labelling}
    {p : List (ℕ × ℕ)} :
    p ∈ augmentingPaths w n M lab ↔ ∃ u < n, ∃ v < n, (lab.getD u none).isSome ∧
      adj w n u v = true ∧ M.any (fun e => decide (e.2 = v)) = false ∧
        p = (lab.getD u none).getD [] ++ [(u, v)] := by
  simp only [augmentingPaths, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  grind

/-- A labelling after `i` passes: `n` entries, each a path of at most `i` edges with endpoints
below `n`. -/
private def LabellingSize (n i : ℕ) (lab : Labelling) : Prop :=
  lab.length = n ∧ ∀ o ∈ lab, ∀ q ∈ o, q.length ≤ i ∧ ∀ e ∈ q, e.1 < n ∧ e.2 < n

private theorem LabellingSize.getD {n i : ℕ} {lab : Labelling} (h : LabellingSize n i lab)
    (u : ℕ) :
    ((lab.getD u none).getD []).length ≤ i ∧
      ∀ e ∈ (lab.getD u none).getD [], e.1 < n ∧ e.2 < n := by
  rw [List.getD_eq_getElem?_getD]
  match hu : lab[u]? with
  | none | some none => simp
  | some (some q) => exact h.2 _ (List.mem_of_getElem? hu) q rfl

private theorem labellingSize_initialLabelling (n : ℕ) (M : List (ℕ × ℕ)) :
    LabellingSize n 0 (initialLabelling n M) := by
  refine ⟨by simp [initialLabelling], fun o ho q hq => ?_⟩
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ho
  split at hq <;> simp_all

private theorem labellingSize_labelStep {w : List Bool} {n i : ℕ} {M : List (ℕ × ℕ)}
    {lab : Labelling} (h : LabellingSize n i lab) :
    LabellingSize n (i + 1) (labelStep w n M lab) := by
  refine ⟨by simp [labelStep], fun o ho q hq => ?_⟩
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ho
  split at hq
  · have ⟨hl, he⟩ := h.getD u
    rw [Option.mem_def.mp hq, Option.getD_some] at hl he
    exact ⟨by omega, he⟩
  · obtain ⟨v, hv, _, u', hu', _, _, rfl⟩ := mem_labelCandidates.mp (List.mem_of_mem_head? hq)
    have ⟨hl, he⟩ := h.getD u'
    exact ⟨by grind, by grind⟩

private theorem labellingSize_iterate (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (i : ℕ) :
    LabellingSize n i ((labelStep w n M)^[i] (initialLabelling n M)) :=
  Nat.rec (labellingSize_initialLabelling n M)
    (fun _ ih => Function.iterate_succ_apply' .. ▸ labellingSize_labelStep ih) i

private theorem length_encPath_le {n i : ℕ} {q : List (ℕ × ℕ)} (hq : q.length ≤ i)
    (he : ∀ e ∈ q, e.1 < n ∧ e.2 < n) :
    (encList encEdge q).length ≤ i * (6 * n + 1) :=
  (length_encList_le encEdge q (b := 3 * n) fun e h => by
    have := he e h
    enc_len [encEdge]).trans (Nat.mul_le_mul hq (by omega))

private theorem length_encLabelling_le {n i : ℕ} {lab : Labelling} (h : LabellingSize n i lab) :
    (encLabelling lab).length ≤ n * (2 * (1 + i * (6 * n + 1)) + 1) :=
  h.1 ▸ length_encList_le (encSilentOption (encList encEdge)) lab (b := 1 + i * (6 * n + 1))
    fun o ho => match o with
      | none => by simp
      | some q => by
        have ⟨h1, h2⟩ := h.2 _ ho q rfl
        simp only [encSilentOption_some, List.length_cons]
        linarith [length_encPath_le h1 h2]

@[local fun_prop]
private theorem computableInPolyTime_labelling : ComputableInPolyTime
    (fun x : List Bool × ℕ × List (ℕ × ℕ) => labelling x.1 x.2.1 x.2.2) encRound
      encLabelling := by
  refine ComputableInPolyTime.iterateWith ComputableInPolyTime.id' (by fun_prop)
    computableInPolyTime_initialLabelling computableInPolyTime_labelStep
    (bound := fun x => 15 * ((encRound x).length + 1) ^ 3)
    (PolyBounded.of_forall_le 15 3 fun _ => le_rfl) fun x i hi => ?_
  have hn : x.2.1 ≤ (encRound x).length := by enc_len [encRound]
  refine (length_encLabelling_le (labellingSize_iterate x.1 x.2.1 x.2.2 i)).trans
    ((show _ ≤ (encRound x).length *
        (2 * (1 + (encRound x).length * (6 * (encRound x).length + 1)) + 1) by
      gcongr
      omega).trans ?_)
  ring_nf
  omega

private theorem augmentStep_path_size (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) :
    ((augmentingPaths w n M (labelling w n M)).headD []).length ≤ n + 1 ∧
      ∀ e ∈ (augmentingPaths w n M (labelling w n M)).headD [], e.1 < n ∧ e.2 < n := by
  rcases hP : augmentingPaths w n M (labelling w n M) with _ | ⟨p, P⟩
  · simp
  · obtain ⟨u, hu, v, hv, _, _, _, rfl⟩ := mem_augmentingPaths.mp (hP ▸ List.mem_cons_self)
    have ⟨hl, he⟩ := (labellingSize_iterate w n M n).getD u
    exact ⟨by grind [labelling], fun e hm => by
      simp only [List.headD_cons, List.mem_append, List.mem_singleton] at hm
      exact hm.elim (he e) (· ▸ ⟨hu, hv⟩)⟩

@[local fun_prop]
private theorem computableInPolyTime_augmentStep : ComputableInPolyTime
    (fun x : List Bool × ℕ × List (ℕ × ℕ) => augmentStep x.1 x.2.1 x.2.2) encRound
      (encList encEdge) := by
  polytime [augmentStep, augmentAlong, augmentingPaths, adj]

/-- **A maximum bipartite matching is polynomial-time computable** from the word and the unary
side length, with the matching written as a list of unary pairs. -/
theorem computableInPolyTime_maximumMatching :
    ComputableInPolyTime (fun x : List Bool × ℕ => maximumMatching x.1 x.2)
      (encProd encBits encUnary) encUnaryEdges := by
  refine ComputableInPolyTime.iterateWith_of_bounded_growth ComputableInPolyTime.id'
    (ComputableInPolyTime.snd encBits encUnary) (ComputableInPolyTime.const [])
    (by polytime) (growth := fun x => (x.2 + 1) * (6 * x.2 + 1))
    (PolyBounded.of_forall_le 7 2 fun x => by
      have : x.2 ≤ (encProd encBits encUnary x).length := by enc_len
      nlinarith)
    fun x M => ?_
  have ⟨h1, h2⟩ := augmentStep_path_size x.1 x.2 M
  simp only [augmentStep, augmentAlong, encUnaryEdges, encList_append, List.length_append]
  rw [add_comm]
  exact Nat.add_le_add
    (length_encList_sublist encEdge List.filter_sublist) (length_encPath_le h1 h2)

attribute [local fun_prop] computableInPolyTime_maximumMatching

@[local fun_prop]
private theorem computableInPolyTime_deciderAt :
    ComputableInPolyTime (fun x : List Bool × ℕ => deciderAt x.1 x.2)
      (encProd encBits encUnary) encBool := by
  polytime [deciderAt, acceptsAt]

@[local fun_prop]
private theorem computableInPolyTime_sqrt_length :
    ComputableInPolyTime (fun w : List Bool => w.length.sqrt) encBits encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (bound := fun w => w.length)
    (ComputableInPolyTime.binary_sqrt' (by polytime))
    (by fun_prop) fun _ => Nat.sqrt_le_self _

/-- **The decider runs in polynomial time** on a multi-tape Turing machine. -/
theorem computableInPolyTime_decider : ComputableInPolyTime decider encBits encBool := by
  polytime [decider]

/-! ### Correctness -/

section Correctness

open Cslib.Algorithms.Lean.MaxFlow

/-- The edges `(u, v)` of `K_{n,n}` with `(↑u, ↑v) ∈ M`. -/
def edgeSet (n : ℕ) (M : List (ℕ × ℕ)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => ((e.1 : ℕ), (e.2 : ℕ)) ∈ M

@[simp]
theorem mem_edgeSet {n : ℕ} {M : List (ℕ × ℕ)} {e : Fin n × Fin n} :
    e ∈ edgeSet n M ↔ ((e.1 : ℕ), (e.2 : ℕ)) ∈ M := by
  simp [edgeSet]

/-- Every listed edge has both endpoints below `n`. -/
private def EdgesBelow (n : ℕ) (M : List (ℕ × ℕ)) : Prop := ∀ e ∈ M, e.1 < n ∧ e.2 < n

private theorem any_fst_iff {n : ℕ} {M : List (ℕ × ℕ)} (hM : EdgesBelow n M) (u : Fin n) :
    M.any (fun e => decide (e.1 = u)) = true ↔ u ∈ matchedLeft (edgeSet n M) := by
  simp only [List.any_eq_true, decide_eq_true_eq, mem_matchedLeft, mem_edgeSet]
  exact ⟨fun ⟨⟨_, b⟩, he, h⟩ => ⟨⟨b, (hM _ he).2⟩, h ▸ he⟩, fun ⟨v, hv⟩ => ⟨_, hv, rfl⟩⟩

private theorem any_snd_iff {n : ℕ} {M : List (ℕ × ℕ)} (hM : EdgesBelow n M) (v : Fin n) :
    M.any (fun e => decide (e.2 = v)) = true ↔ v ∈ matchedRight (edgeSet n M) := by
  simp only [List.any_eq_true, decide_eq_true_eq, mem_matchedRight, mem_edgeSet]
  exact ⟨fun ⟨⟨a, _⟩, he, h⟩ => ⟨⟨a, (hM _ he).1⟩, h ▸ he⟩, fun ⟨u, hu⟩ => ⟨_, hu, rfl⟩⟩

/-- An edge of `K_{n,n}` as a pair of natural numbers. -/
private def toNatEdge {n : ℕ} (e : Fin n × Fin n) : ℕ × ℕ := ((e.1 : ℕ), (e.2 : ℕ))

/-- The labelling invariant after `t` passes: the labelled vertices are the alternating layers up
to `t`, and every label is a layered alternating prefix from a free left vertex. -/
private def LabelInv (w : List Bool) (n : ℕ) (M : List (ℕ × ℕ)) (t : ℕ) (lab : Labelling) :
    Prop :=
  ∀ u : Fin n, ((lab.getD u none).isSome ↔ u ∈ altLeft (graph w n) (edgeSet n M) t) ∧
    ∀ q ∈ lab.getD u none, ∃ r j Q,
      IsLayeredPrefix (graph w n) (edgeSet n M) ∅ r u j Q ∧ Q.map toNatEdge = q

private theorem getD_map_range {β : Type*} (f : ℕ → Option β) {n u : ℕ} (hu : u < n) :
    ((List.range n).map f).getD u none = f u := by
  simp [List.getD_eq_getElem?_getD, hu]

private theorem labelInv_initialLabelling (w : List Bool) {n : ℕ} {M : List (ℕ × ℕ)}
    (hM : EdgesBelow n M) : LabelInv w n M 0 (initialLabelling n M) := fun u => by
  rw [initialLabelling, getD_map_range _ u.isLt]
  split_ifs with h
  · simp [mem_altLeft_zero, (any_fst_iff hM u).mp h]
  · have hu : u ∉ matchedLeft (edgeSet n M) := fun h' => h ((any_fst_iff hM u).mpr h')
    exact ⟨by simp [mem_altLeft_zero, hu], fun q hq =>
      ⟨u, 0, [], .root (isLayer_zero.mpr hu), Option.some.inj hq⟩⟩

private theorem labelInv_labelStep {w : List Bool} {n : ℕ} {M : List (ℕ × ℕ)} {t : ℕ}
    {lab : Labelling} (h : LabelInv w n M t lab) :
    LabelInv w n M (t + 1) (labelStep w n M lab) := fun u => by
  obtain ⟨hiff, hpre⟩ := h u
  rw [labelStep, getD_map_range _ u.isLt]
  split_ifs with hs
  · exact ⟨⟨fun _ => altLeft_mono (Nat.le_succ t) (hiff.mp hs), fun _ => hs⟩, hpre⟩
  · have hnot : u ∉ altLeft (graph w n) (edgeSet n M) t := fun h' => hs (hiff.mpr h')
    rcases hE : labelCandidates w n M lab u with _ | ⟨q₀, E⟩
    · refine ⟨iff_of_false (by simp) fun hu =>
          (mem_altLeft_succ.mp hu).elim hnot fun ⟨v, huv, hv⟩ => ?_,
        by simp⟩
      obtain ⟨u', hu', hG⟩ := mem_altRight.mp hv
      exact List.not_mem_nil (hE ▸ mem_labelCandidates.mpr
        ⟨v, v.isLt, mem_edgeSet.mp huv, u', u'.isLt, (h u').1.mpr hu', hG, rfl⟩)
    · obtain ⟨v, hv, huv, u', hu', hsu', ha, hq⟩ := mem_labelCandidates.mp (hE ▸ List.mem_cons_self)
      have huv' : (u, (⟨v, hv⟩ : Fin n)) ∈ edgeSet n M := mem_edgeSet.mpr huv
      have hu'alt := (h ⟨u', hu'⟩).1.mp hsu'
      refine ⟨by simp [mem_altLeft_succ_of_mem huv' (mem_altRight.mpr ⟨⟨u', hu'⟩, hu'alt, ha⟩)],
        fun q hqq => ?_⟩
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hsu'
      obtain ⟨r, j, Q, hQ, hQq⟩ := (h ⟨u', hu'⟩).2 q' hq'
      have hj : j ≤ t := hQ.isLayer.le_of_mem hu'alt
      exact ⟨r, j + 1, Q ++ [((⟨u', hu'⟩ : Fin n), (⟨v, hv⟩ : Fin n))],
        .snoc hQ ha huv' (Finset.notMem_empty _)
          ⟨mem_altLeft_succ_of_mem huv' (mem_altRight.mpr ⟨⟨u', hu'⟩, hQ.isLayer.1, ha⟩),
            fun _ hi hui => hnot (altLeft_mono (by omega) hui)⟩,
        by simp only [Option.some.inj hqq ▸ hq, hq', Option.getD_some, List.map_append, hQq,
          List.map_cons, List.map_nil, toNatEdge]⟩

private theorem labelInv_iterate (w : List Bool) {n : ℕ} {M : List (ℕ × ℕ)} (hM : EdgesBelow n M)
    (t : ℕ) : LabelInv w n M t ((labelStep w n M)^[t] (initialLabelling n M)) :=
  Nat.rec (labelInv_initialLabelling w hM)
    (fun _ ih => Function.iterate_succ_apply' .. ▸ labelInv_labelStep ih) t

private theorem edgeSet_augmentAlong {n : ℕ} {M : List (ℕ × ℕ)} (P : List (Fin n × Fin n)) :
    edgeSet n (augmentAlong M (P.map toNatEdge)) = augment (edgeSet n M) P.toFinset := by
  ext ⟨u, v⟩
  simp only [mem_edgeSet, mem_augment, List.mem_toFinset, mem_matchedLeft, augmentAlong,
    List.mem_append, List.mem_filter, List.mem_map, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, decide_eq_true_eq, toNatEdge, Prod.mk.injEq, Fin.val_inj]
  grind

/-- One augmentation round either grows the matching, or leaves it unchanged and it is
maximum. -/
private theorem augmentStep_spec {w : List Bool} {n : ℕ} {M : List (ℕ × ℕ)}
    (hM : EdgesBelow n M) (hmatch : IsMatching (graph w n) (edgeSet n M)) :
    EdgesBelow n (augmentStep w n M) ∧ IsMatching (graph w n) (edgeSet n (augmentStep w n M)) ∧
      ((edgeSet n M).card < (edgeSet n (augmentStep w n M)).card ∨
        (augmentStep w n M = M ∧ IsMaxMatching (graph w n) (edgeSet n M))) := by
  have hlab : LabelInv w n M n (labelling w n M) := labelInv_iterate w hM n
  rcases hP : augmentingPaths w n M (labelling w n M) with _ | ⟨p, P⟩
  · rw [show augmentStep w n M = M by simp [augmentStep, hP, augmentAlong]]
    refine ⟨hM, hmatch, .inr ⟨rfl, hmatch, fun M' hM' => ?_⟩⟩
    have hno : NoShortAug (graph w n) (edgeSet n M) (n + 1) := fun j hj v hv => by
      obtain ⟨u, hu, hG⟩ := mem_altRight.mp (altRight_mono (Nat.lt_succ_iff.mp hj) hv)
      exact Classical.byContradiction fun hfree => List.not_mem_nil (hP ▸ mem_augmentingPaths.mpr
        ⟨u, u.isLt, v, v.isLt, (hlab u).1.mpr hu, hG,
          Bool.eq_false_iff.mpr fun h => hfree ((any_snd_iff hM v).mp h), rfl⟩)
    nlinarith [card_mul_le_of_noShortAug hmatch hM' hno,
      hmatch.card_le_card_left.trans_eq (Fintype.card_fin n)]
  · obtain ⟨u, hu, v, hv, hs, ha, hf, hpq⟩ := mem_augmentingPaths.mp (hP ▸ List.mem_cons_self)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨r, j, Q, hQ, hQq⟩ := (hlab ⟨u, hu⟩).2 q hq
    let e : Fin n × Fin n := (⟨u, hu⟩, ⟨v, hv⟩)
    have haug := (hQ.append (show IsLayeredPath _ _ _ _ _ _ [e] from
      .last hQ.isLayer ha
        (fun h' => Bool.false_ne_true (hf.symm.trans ((any_snd_iff hM e.2).mpr h')))
        (Finset.notMem_empty _))).isAugmentingPath hmatch
    have hstep : augmentStep w n M = augmentAlong M ((Q ++ [e]).map toNatEdge) := by
      simp only [augmentStep, hP, List.headD_cons, hpq, hq, Option.getD_some, List.map_append,
        hQq, List.map_cons, List.map_nil, toNatEdge, e]
    have hsem := hstep ▸ edgeSet_augmentAlong (M := M) (Q ++ [e])
    exact ⟨hstep ▸ fun a ha => (List.mem_append.mp ha).elim
        (fun h => (List.mem_map.mp h).elim fun b hb => hb.2 ▸ ⟨b.1.isLt, b.2.isLt⟩)
        (fun h => hM a (List.mem_filter.mp h).1),
      hsem ▸ haug.isMatching_augment hmatch, .inl (hsem ▸ haug.card_augment hmatch)⟩

/-- The invariant after `t` rounds: a matching at least as large as `min t |M'|` for every
matching `M'`. -/
private def MatchInv (w : List Bool) (n t : ℕ) (M : List (ℕ × ℕ)) : Prop :=
  EdgesBelow n M ∧ IsMatching (graph w n) (edgeSet n M) ∧
    ∀ M' : Finset (Fin n × Fin n), IsMatching (graph w n) M' → min t M'.card ≤ (edgeSet n M).card

private theorem matchInv_iterate (w : List Bool) (n t : ℕ) :
    MatchInv w n t ((augmentStep w n)^[t] []) := by
  induction t with
  | zero => exact ⟨by simp [EdgesBelow], ⟨by simp [edgeSet], by simp [edgeSet], by simp [edgeSet]⟩,
      fun _ _ => by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hB', hmatch', hcases⟩ := augmentStep_spec ih.1 ih.2.1
    exact ⟨hB', hmatch', fun M' hM' => hcases.elim
      (fun hlt => by linarith [ih.2.2 M' hM', (by omega : min (t + 1) M'.card ≤ min t M'.card + 1)])
      fun ⟨heq, hmax⟩ => heq.symm ▸ (min_le_right _ _).trans (hmax.2 M' hM')⟩

/-- Every edge listed by `maximumMatching w n` has both endpoints below `n`, so
`edgeSet n (maximumMatching w n)` is all of it. -/
theorem lt_of_mem_maximumMatching {w : List Bool} {n : ℕ} {e : ℕ × ℕ}
    (he : e ∈ maximumMatching w n) : e.1 < n ∧ e.2 < n :=
  (matchInv_iterate w n n).1 e he

/-- **The algorithm computes a maximum matching** of the graph read from the word. -/
theorem isMaxMatching_maximumMatching (w : List Bool) (n : ℕ) :
    IsMaxMatching (graph w n) (edgeSet n (maximumMatching w n)) :=
  have ⟨_, hmatch, hmin⟩ := matchInv_iterate w n n
  ⟨hmatch, fun M' hM' =>
    min_eq_right (hM'.card_le_card_left.trans_eq (Fintype.card_fin n)) ▸ hmin M' hM'⟩

private theorem deciderAt_eq_true_iff (w : List Bool) (n : ℕ) :
    deciderAt w n = true ↔ n * n = w.length ∧
      Cslib.Circuits.BipartiteMatching.HasPerfectMatching (graph w n) := by
  obtain ⟨hB, hmatch, hmin⟩ := show MatchInv w n n (maximumMatching w n) from matchInv_iterate w n n
  rw [deciderAt, acceptsAt, Bool.and_eq_true, decide_eq_true_eq,
    hasPerfectMatching_iff_exists_matching_card, Fintype.card_fin, List.all_eq_true]
  refine and_congr_right fun _ => ?_
  have hall : (∀ u ∈ List.range n, (maximumMatching w n).any (fun e => decide (e.1 = u)) = true) ↔
      matchedLeft (edgeSet n (maximumMatching w n)) = Finset.univ :=
    (Iff.intro (fun h u => (any_fst_iff hB u).mp (h u (List.mem_range.mpr u.isLt)))
      fun h u hu => (any_fst_iff hB ⟨u, List.mem_range.mp hu⟩).mpr (h _)).trans
      Finset.eq_univ_iff_forall.symm
  rw [hall]
  refine ⟨fun h => ⟨_, hmatch, by simp [← card_matchedLeft hmatch, h]⟩,
    fun ⟨M', hM', hcard⟩ => Finset.eq_univ_of_card _ ?_⟩
  linarith [hcard ▸ hmin M' hM', hmatch.card_le_card_left.trans_eq (Fintype.card_fin n),
    card_matchedLeft hmatch, Fintype.card_fin n, min_self n]

/-- **The decider decides bipartite perfect matching.** -/
theorem decider_eq_true_iff (w : List Bool) : decider w = true ↔ w ∈ BipartitePerfectMatching := by
  rw [decider, deciderAt_eq_true_iff, mem_iff]
  refine ⟨fun h => ⟨_, h⟩, fun ⟨n, hn, h⟩ => ?_⟩
  rw [← hn, Nat.sqrt_eq]
  exact ⟨rfl, h⟩

end Correctness

/-- **Bipartite perfect matching is in `P`**: under the plain bit encoding, a multi-tape Turing
machine decides in polynomial time whether a word of length `n * n`, read as the row-major
adjacency matrix of a subgraph of `K_{n,n}`, describes a graph with a perfect matching. -/
theorem mem_P : (BipartitePerfectMatching : Set (List Bool)) ∈ P encBits :=
  ⟨decider, computableInPolyTime_decider, fun w => (decider_eq_true_iff w).symm⟩

end Cslib.Complexity.BipartitePerfectMatching
