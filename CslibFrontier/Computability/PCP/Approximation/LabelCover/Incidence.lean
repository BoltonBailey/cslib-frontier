/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.Approximation.MaxCSP
public import CslibFrontier.Computability.PCP.Encoded.ParallelEdges
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Tactic.PolyTime

/-!
# Incidence projections from binary CSP to Label Cover

Each edge occurrence becomes a left vertex carrying a pair of symbols, and two total projection
edges check the two endpoint labels. Invalid pair labels retract to a satisfying pair, using a
fixed exhaustive list. A relation with no satisfying pair instead produces a fixed contradictory
projection instance. Loops and parallel edges retain their occurrence identities. The output has
no parallel edges (`Cslib.PCP.Encoded.Graph.NoParallelEdges`) whenever the input is loopless
(`noParallelEdges_reduce`), which parallel repetition requires.

The construction and factor-two gap bound are original library adaptations to the existing
executable graph and total-projection APIs. The source hardness theorem is the already-proved
`Cslib.Complexity.GapTwoCSP_npHard`. This is a constant-gap prerequisite for small-soundness Label
Cover, which applies parallel repetition after loop removal in
`CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness`.

## Main definitions

* `Cslib.PCP.Encoded.LabelCoverIncidence.repair`: retract pair labels to satisfying pairs.
* `Cslib.PCP.Encoded.LabelCoverIncidence.incidence`: the two projections per edge occurrence.
* `Cslib.PCP.Encoded.LabelCoverIncidence.reduce`: handle empty relations explicitly.

## Main results

* `Cslib.PCP.Encoded.LabelCoverIncidence.satisfiable_reduce`: perfect completeness.
* `Cslib.PCP.Encoded.LabelCoverIncidence.half_unsatVal_le_reduce`: the factor-two gap bound.
* `Cslib.PCP.Encoded.LabelCoverIncidence.noParallelEdges_reduce`: loopless inputs give outputs
  without parallel edges.
* `Cslib.PCP.Encoded.LabelCoverIncidence.isPolyTime_reduce`: native polynomial-time compilation
  under the existing framed graph/table encodings, for a fixed finite alphabet.
* `Cslib.Complexity.GapLabelCover_npHard`: constant-gap hardness with `128²` left labels and
  `128` right labels, at soundness `1 - 2⁻⁶²`.
-/

@[expose] public section

namespace Cslib.PCP.Encoded.LabelCoverIncidence

open Cslib.Complexity Finset Turing.MultiTapeTM

variable {α : Type}

/-- Keep satisfying pairs; repair any other pair using the first satisfying pair in `pairs`.
The fallback is read only when no such pair exists. -/
def repair (pairs : List (α × α)) (fallback : α × α) (R : α → α → Bool) (p : α × α) : α × α :=
  if R p.1 p.2 then p else (pairs.find? fun q => R q.1 q.2).getD fallback

/-- Repair fixes every pair that already satisfies the relation. -/
theorem repair_eq (pairs : List (α × α)) (fallback : α × α) {R : α → α → Bool}
    {p : α × α} (hp : R p.1 p.2 = true) : repair pairs fallback R p = p := by
  simp [repair, hp]

/-- A nonempty relation makes every repaired pair satisfying. -/
theorem satisfies_repair (pairs : List (α × α)) (fallback : α × α) {R : α → α → Bool}
    (hR : pairs.any (fun p => R p.1 p.2) = true) (p : α × α) :
    R (repair pairs fallback R p).1 (repair pairs fallback R p).2 = true := by
  unfold repair
  split_ifs with hp
  · exact hp
  · cases hfind : pairs.find? (fun q => R q.1 q.2) with
    | none => exact absurd (List.any_eq_true.mp hR) (by simpa [List.find?_eq_none] using hfind)
    | some q => simpa only [Option.getD_some] using List.find?_some hfind

/-- The two incidence projections associated to source edge occurrence `i`. -/
def block (pairs : List (α × α)) (fallback : α × α) (d : Edge (α → α → Bool))
    (i : ℕ) : List (Edge (α × α → α)) :=
  [⟨i, d.src, fun p => (repair pairs fallback d.constraint p).1⟩,
   ⟨i, d.dst, fun p => (repair pairs fallback d.constraint p).2⟩]

/-- The occurrence-indexed incidence graph. Left and right vertex numbers are separate, as in
`GapLabelCover`; an original loop still yields two distinct incidence edge occurrences. -/
def incidence (pairs : List (α × α)) (fallback : α × α)
    (g : Graph (α → α → Bool)) : Graph (α × α → α) :=
  ⟨g.vertices + g.edges.length, g.edges.zipIdx.flatMap fun p => block pairs fallback p.1 p.2⟩

/-- Each input edge occurrence contributes two projection edges. -/
theorem length_edges_incidence (pairs : List (α × α)) (fallback : α × α)
    (g : Graph (α → α → Bool)) :
    (incidence pairs fallback g).edges.length = 2 * g.edges.length := by
  rw [incidence, List.length_flatMap_of_forall_length_eq (k := 2) (fun _ _ => rfl),
    List.length_zipIdx, Nat.mul_comm]

/-- Two constant projections to distinct symbols cannot both be satisfied: two left vertices
`0` and `1` project to the symbols `a` and `b` at the same right vertex `0`. The two edges have
different left ends, so the instance has no parallel edges. -/
def contradiction (a b : α) : Graph (α × α → α) :=
  ⟨2, [⟨0, 0, fun _ => a⟩, ⟨1, 0, fun _ => b⟩]⟩

/-- The contradictory instance has no parallel edges. -/
theorem noParallelEdges_contradiction (a b : α) : (contradiction a b).NoParallelEdges := by
  simp [contradiction, Graph.NoParallelEdges]

/-- Within an occurrence block the two edges have different right ends when the source edge is not
a loop, and blocks of different occurrences have different left ends. -/
theorem noParallelEdges_incidence (pairs : List (α × α)) (fallback : α × α)
    {g : Graph (α → α → Bool)} (hg : g.IsLoopless) :
    (incidence pairs fallback g).NoParallelEdges := by
  rw [Graph.NoParallelEdges, incidence, List.map_flatMap, List.nodup_flatMap]
  exact ⟨fun p hp => by simp [block, hg p.1 (List.fst_mem_of_mem_zipIdx hp)],
    List.Pairwise.of_map Prod.snd (fun p q hne => by simp [Function.onFun, block, Ne.symm hne])
      (by simpa only [List.zipIdx_map_snd, List.Nodup] using List.nodup_range')⟩

/-- Send an empty relation to the contradictory instance; otherwise take incidence projections. -/
def reduce (pairs : List (α × α)) (a b : α) (g : Graph (α → α → Bool)) :
    Graph (α × α → α) :=
  if g.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) then
    contradiction a b
  else incidence pairs (a, a) g

/-- **The reduction of a loopless binary constraint graph is a Label Cover instance without
parallel edges.** -/
theorem noParallelEdges_reduce (pairs : List (α × α)) (a b : α) {g : Graph (α → α → Bool)}
    (hg : g.IsLoopless) : (reduce pairs a b g).NoParallelEdges := by
  unfold reduce
  split
  · exact noParallelEdges_contradiction a b
  · exact noParallelEdges_incidence pairs (a, a) hg

variable [DecidableEq α]

/-- The fixed contradictory instance has unsatisfied value exactly one half. -/
theorem unsatVal_contradiction (a b : α) (hab : a ≠ b) :
    ((contradiction a b).toGraph projectionEval).unsatVal = 1 / 2 := by
  let : Nonempty α := ⟨a⟩
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_)
  · have h := ((contradiction a b).toGraph projectionEval).unsatVal_le fun _ => ((a, a), a)
    rw [Graph.unsatFrac_toGraph] at h
    simpa [contradiction, projectionEval, hab, hab.symm] using h
  · rw [Graph.unsatFrac_toGraph]
    by_cases ha : a = (τ 0).2 <;> by_cases hb : b = (τ 0).2
    · exact absurd (ha.trans hb.symm) hab
    all_goals norm_num [contradiction, projectionEval, ha, hb]

private theorem count_violations_le_incidence (pairs : List (α × α)) (fallback : α × α)
    (g : Graph (α → α → Bool))
    (hR : ∀ d ∈ g.edges, pairs.any (fun p => d.constraint p.1 p.2) = true)
    (τ : ℕ → (α × α) × α) :
    g.edges.countP (fun d => !d.constraint (τ d.src).2 (τ d.dst).2) ≤
      (incidence pairs fallback g).edges.countP
        (fun d => !projectionEval d.constraint (τ d.src) (τ d.dst)) := by
  rw [← List.zipIdx_map_fst (l := g.edges), List.countP_map, incidence, List.countP_flatMap]
  refine List.countP_le_sum_map fun ⟨d, i⟩ hdi hbad => ?_
  have hgood := satisfies_repair pairs fallback (hR d (List.fst_mem_of_mem_zipIdx hdi)) (τ i).1
  by_cases h₁ : (repair pairs fallback d.constraint (τ i).1).1 = (τ d.src).2 <;>
    by_cases h₂ : (repair pairs fallback d.constraint (τ i).1).2 = (τ d.dst).2
  · simp_all
  all_goals simp [block, projectionEval, h₁, h₂]

/-- Every labelling of the incidence graph decodes to a source labelling with at most twice its
violated fraction. The label of each source vertex is the right component of the target label. -/
theorem half_unsatVal_le_incidence (pairs : List (α × α)) (fallback : α × α)
    (g : Graph (α → α → Bool))
    (hR : ∀ d ∈ g.edges, pairs.any (fun p => d.constraint p.1 p.2) = true) :
    (g.toGraph id).unsatVal / 2 ≤
      ((incidence pairs fallback g).toGraph projectionEval).unsatVal := by
  let : Nonempty α := ⟨fallback.1⟩
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ => ?_
  have hval : (g.toGraph id).unsatVal ≤
      (g.edges.countP (fun d => !d.constraint (τ d.src).2 (τ d.dst).2) : ℝ) / g.edges.length := by
    simpa only [Graph.unsatFrac_toGraph, id_eq] using (g.toGraph id).unsatVal_le fun v => (τ v).2
  have hcount := count_violations_le_incidence pairs fallback g hR τ
  rw [Graph.unsatFrac_toGraph, length_edges_incidence, Nat.cast_mul, Nat.cast_ofNat,
    mul_comm (2 : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right (hval.trans (by gcongr)) (by positivity)

/-- Source satisfiability gives a satisfying pair at every edge occurrence and hence a satisfying
labelling of the incidence projections. -/
theorem satisfiable_incidence (pairs : List (α × α)) (fallback : α × α)
    {g : Graph (α → α → Bool)} (hg : (g.toGraph id).Satisfiable) :
    ((incidence pairs fallback g).toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hg
  refine (satisfiable_toGraph_projectionEval_iff _).2
    ⟨fun i => (σ (g.edges.getD i ⟨0, 0, fun _ _ => false⟩).src,
      σ (g.edges.getD i ⟨0, 0, fun _ _ => false⟩).dst), σ, fun e he => ?_⟩
  obtain ⟨⟨_, i⟩, hdi, he⟩ := List.mem_flatMap.mp he
  have hget := List.mk_mem_zipIdx_iff_getElem?.mp hdi
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    simp [List.getD_eq_getElem?_getD, hget, repair_eq pairs fallback (R := g.edges[i].constraint)
      (p := (σ g.edges[i].src, σ g.edges[i].dst)) (hσ ⟨i, hi⟩)]

/-- The reduction retains at least half the source unsatisfied value, including an empty relation
or an empty edge list. -/
theorem half_unsatVal_le_reduce (pairs : List (α × α)) (a b : α) (hab : a ≠ b)
    (g : Graph (α → α → Bool)) :
    (g.toGraph id).unsatVal / 2 ≤ ((reduce pairs a b g).toGraph projectionEval).unsatVal := by
  by_cases hnone : g.edges.any (fun d => !(pairs.any fun p => d.constraint p.1 p.2)) = true
  · rw [reduce, ite_eq_left hnone, unsatVal_contradiction a b hab]
    linarith [(g.toGraph id).unsatVal_le_one]
  · rw [reduce, ite_eq_right hnone]
    exact half_unsatVal_le_incidence pairs (a, a) g fun d hd => by
      simpa using List.any_eq_false.mp (Bool.eq_false_iff.mpr hnone) d hd

/-- An exhaustive pair list ensures that satisfiable source instances never enter the empty
relation branch. -/
theorem satisfiable_reduce (pairs : List (α × α)) (hpairs : ∀ p, p ∈ pairs) (a b : α)
    {g : Graph (α → α → Bool)} (hg : (g.toGraph id).Satisfiable) :
    ((reduce pairs a b g).toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hg
  rw [reduce, List.any_eq_false.mpr fun d hd => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hd
    simpa using ⟨σ (g.edges.get i).src, σ (g.edges.get i).dst, hpairs _, hσ i⟩]
  exact satisfiable_incidence pairs (a, a) ⟨σ, hσ⟩

section Runtime

variable [Fintype α]

omit [DecidableEq α] in
/-- The incidence reduction is polynomial-time for every fixed finite alphabet and fixed pair
list. Unary endpoints, the input edge list and the complete finite projection tables are
charged under the existing graph encodings. -/
@[fun_prop]
theorem isPolyTime_reduce (pairs : List (α × α)) (a b : α) (encA : α ↪ List Bool) :
    ComputableInPolyTime (reduce pairs a b)
      (Graph.encoding encConstraintTable) (Graph.encoding (encPi encA)) := by
  have htest : ComputableInPolyTime (fun R : α → α → Bool => !(pairs.any fun p => R p.1 p.2))
      (encPi (encPi encBool)) encBool := .of_finite _
  have hp (f : α × α → α) := (ComputableInPolyTime.of_finite (encIn := encConstraintTable)
      (encOut := encPi encA) fun R q => f (repair pairs (a, a) R q)).comp
    (by polytime : ComputableInPolyTime
      (fun p : Edge (α → α → Bool) × ℕ => p.1.constraint)
      (encProd (Edge.encoding encConstraintTable) encUnary) encConstraintTable)
  have hblock : ComputableInPolyTime (fun p : Edge (α → α → Bool) × ℕ => block pairs (a, a) p.1 p.2)
      (encProd (Edge.encoding encConstraintTable) encUnary)
      (encList (Edge.encoding (encPi encA))) :=
    (Edge.encoding_mk_polyTime _ (by polytime) (by polytime) (hp Prod.fst)).cons'
      ((Edge.encoding_mk_polyTime _ (by polytime) (by polytime) (hp Prod.snd)).cons' (.const []))
  polytime [reduce, incidence, encConstraintTable]

end Runtime

end Cslib.PCP.Encoded.LabelCoverIncidence

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

/-- Constant-gap binary CSP reduces to total-projection Label Cover, preserving perfect
completeness and losing a factor of at most two in unsatisfied fraction. -/
theorem polyTimeReducible_GapTwoCSP_GapLabelCover {α : Type} [Fintype α] [DecidableEq α]
    (pairs : List (α × α)) (hpairs : ∀ p, p ∈ pairs) (a b : α) (hab : a ≠ b)
    (encA : α ↪ List Bool) (s : ℝ) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encConstraintTable)
      (Graph.encoding (encPi encA)) (GapTwoCSP α s)
      (GapLabelCover (α × α) α 1 ((1 + s) / 2)) := by
  refine ⟨LabelCoverIncidence.reduce pairs a b,
    LabelCoverIncidence.isPolyTime_reduce pairs a b encA, fun g hg => ?_, fun g hg => ?_⟩
  · simp only [GapLabelCover, PromiseProblem.mem_yes_gapMax,
      (ConstraintGraph.unsatVal_eq_zero_iff _).mpr
        (LabelCoverIncidence.satisfiable_reduce pairs hpairs a b (mem_yes_GapTwoCSP.mp hg))]
    norm_num
  · simp only [GapTwoCSP, GapLabelCover, PromiseProblem.mem_no_gapMax] at hg ⊢
    constructor <;> linarith [LabelCoverIncidence.half_unsatVal_le_reduce pairs a b hab g]

/-- Label Cover with left alphabet of `128²` symbols and right alphabet of `128` symbols is
NP-hard at the constant soundness `1 - 2⁻⁶²`. Arbitrarily small soundness, with growing alphabets,
is `Cslib.Complexity.exists_GapLabelCover_npHard`. -/
theorem GapLabelCover_npHard :
    PromiseProblem.NPHard
      (Graph.encoding (encPi (encProd encBool (encPi encBool))))
      (GapLabelCover ((Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
        (Bool × (Fin 6 → Bool)) 1 (1 - 1 / 2 ^ 62)) := by
  simpa only [show (1 + (1 - 1 / 2 ^ 61) : ℝ) / 2 = 1 - 1 / 2 ^ 62 by norm_num] using
    GapTwoCSP_npHard.trans (polyTimeReducible_GapTwoCSP_GapLabelCover Finset.univ.toList
      (by simp) (false, fun _ => false) (true, fun _ => false) (by decide)
      (encProd encBool (encPi encBool)) (1 - 1 / 2 ^ 61))

end Cslib.Complexity
