/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredSearch
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortInvariants
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutPreBound
import CslibFrontier.Computability.Circuit.Boolean.CompareSwapCode

/-!
# Predicate search at the roots of a traced sorter

`Dag.argPrevPredDesc` searches the argument slots of a node for the last one that reads an input
wire satisfying a predicate, and answers `unknown` when its fuel or its fallback budget runs out.
This file bounds the budget that this search needs at the sort roots of
`DagState.buildSortTraceAux`.

At depth one the sorter is one comparator layer, chained twice with identity wirings. Every
composition in it either has an earlier part whose outputs are all gates, where the search goes to
that earlier part only (`Dag.argPrevPredDesc_comp_allGates`), or an earlier part without argument
slots that passes its outputs through, where the search goes to the later part only. So the search
reaches the single comparator, which reads every input wire, without spending its budget.

A sort root of depth `d + 1` reads `2 ^ d` comparator leaves of `2 * r` input wires each. From
depth two on, the search at a sort root passes, through compositions with gates, to the parallel
pair of the two sort roots one level below. There it searches the second half first, and falls
back on the first half, at the cost of one unit of budget, when the second half misses and the
searched interval reaches into the first half. If the leaves in an interval of leaf indices all
read a wire satisfying the predicate, a fallback is needed only for leaves outside that interval,
so a budget covering the leaves before it and after it that meet the searched interval suffices
(`Dag.PredSearchComplete`). The induction on the depth also tracks searches without guaranteed
hits and searches that must hit.

## Main definitions

* `Dag.PredSearchHits D K w i lo hi`: the search at node `i` over `[lo, hi)` never answers
  `unknown`, and it hits when its cutoff is at least the argument count of `i` and some input wire
  below `w` in `[lo, hi)` satisfies the predicate.
* `Dag.leafOverlapCount r lo hi loQ hiQ`: the number of comparator leaves `q` in `[loQ, hiQ)`,
  reading the wires in `[2 * q * r, (2 * q + 2) * r)`, that meet `[lo, hi)`.
* `Dag.LeafPredHits`: every leaf in an interval of leaf indices reads a wire in `[lo, hi)` that
  satisfies the predicate.
* `Dag.PredSearchComplete D K i r leaves`: the search at node `i` never answers `unknown` when the
  leaves in a nonempty interval meet `Dag.LeafPredHits` and the budget is positive and at least
  the `Dag.leafOverlapCount` of the leaves before and of those after that interval.
* `Dag.PredSearchUnrestricted D K i r leaves`: the search at node `i` never answers `unknown`, hit
  or not, when the budget is at least the `Dag.leafOverlapCount` of all leaves, less one.

## Main results

* `Dag.argPrevPredDesc_comp_arity_zero`: at a composition whose earlier part has no argument
  slots and is unmarked, a search step passes to the later part on the image of the interval.
* `Dag.buildSortTraceAux_one_predSearchHits`: at both sort roots of the traced sorter of depth one,
  built from two leaf comparators that read every input wire and are marked in `Dag.allGates`,
  the search over every interval meets `Dag.PredSearchHits` for the input wires below `r + r`.
* `Dag.leafOverlapCount_le_of_subset`: the leaves meeting an interval number at most the length
  of any interval of leaf indices that contains them; `Dag.leafOverlapCount_le_of_mul_le`: the
  bound for an interval within `[cLo * r, cHi * r)`; `Dag.leafOverlapCount_self`: an empty range
  of leaves meets nothing.
* `Dag.PredSearchComplete.comp_allGates`, `Dag.PredSearchUnrestricted.comp_allGates`: the search at
  a composition whose earlier part is marked in `Dag.allGates` meets either property wherever the
  search at that part does.
* `Dag.buildSortTrace_sortRootBudget`: the root of `DagState.buildSortTrace` of depth `d` meets
  `Dag.SortRootBudget` at depth `d`.
* `Dag.buildSortTrace_predSearchComplete`, `Dag.buildSortTrace_predSearchUnrestricted`: for
  `1 ≤ d`, the search at the root of `DagState.buildSortTrace` of depth `d` meets
  `Dag.PredSearchComplete` for its `2 ^ (d - 1)` comparator leaves, and on records of positive
  width also `Dag.PredSearchUnrestricted`.
-/

public section

namespace Cslib.Circuits.Boolean.Dag

open Circuit WireExpr
open scoped DagState

variable {F : Type*} [DagCodeFamily F]

/-! ### One search step at a composition -/

variable [DagCodeFamilySums F]

/-- At a composition whose earlier part `c` has no argument slots and is not marked in `AG`, one
step of `Dag.argPrevPredDesc` on a nonempty interval with a positive limit traces the predicate
through the outputs of `c` into the later part `d`, on the image `Dag.childSupportImage` of the
interval. -/
theorem argPrevPredDesc_comp_arity_zero {D : Dag WireExpr SubstExpr F} {K : DagCache}
    {AG : List Bool} {outFuel fuel budget i n d c target lo hi lim : ℕ} {steps : List PredStep}
    (hx : D.nodes[i]? = some (.comp n d c)) (hAc : K.arity c = 0)
    (hAG : AG.getD c false = false) (hlim : 0 < lim) (hlo : lo < hi) :
    D.argPrevPredDesc K AG outFuel (fuel + 1) budget i steps target lo hi lim =
      D.argPrevPredDesc K AG outFuel fuel budget d (.out c (some n) :: steps) target
        (D.childSupportImage K c lo hi).1 (D.childSupportImage K c lo hi).2 lim := by
  conv_lhs => unfold argPrevPredDesc
  simp only [show ¬ (lim = 0 ∨ hi ≤ lo) by omega, ↓reduceIte, hx, hAc, hAG, Nat.sub_zero,
    show ¬ (lim ≤ 0 ∨ false = true) by simpa using hlim.ne']
  cases D.argPrevPredDesc K AG outFuel fuel budget d (.out c (some n) :: steps) target
      (D.childSupportImage K c lo hi).1 (D.childSupportImage K c lo hi).2 lim <;> simp

-- A replicated node with a single copy passes the search on to the copy.
private theorem argPrevPredDesc_replicate_one {D : Dag WireExpr SubstExpr F} {K : DagCache}
    {AG : List Bool} {outFuel fuel budget i n c target hi lim : ℕ} {steps : List PredStep}
    (hx : D.nodes[i]? = some (.replicate n 1 c)) (hn : 0 < n) (hAc : 0 < K.arity c)
    (hlim : 0 < lim) (hhi : 0 < hi) :
    D.argPrevPredDesc K AG outFuel (fuel + 1) budget i steps target 0 hi lim =
      D.argPrevPredDesc K AG outFuel fuel budget c (.shift 0 :: steps) target 0 (min n hi)
        (min (K.arity c) lim) := by
  have hq : 1 ≤ (hi + n - 1) / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
  conv_lhs => unfold argPrevPredDesc
  simp only [show ¬ (lim = 0 ∨ hi ≤ 0) by omega, ↓reduceIte, hx, replicatePrevSearch,
    show ¬ (lim = 0 ∨ K.arity c = 0 ∨ 1 = 0 ∨ n = 0) by omega, Nat.zero_div,
    show min 1 ((hi + n - 1) / n) = 1 by omega, show ¬ (1 ≤ 0) by omega, Nat.sub_self,
    Nat.zero_min, Nat.lt_irrefl, Nat.zero_mul, Nat.sub_zero]
  unfold replicatePrevLoop
  simp only [↓reduceIte, Nat.zero_mul, Nat.sub_zero, Nat.zero_add, le_refl]
  cases D.argPrevPredDesc K AG outFuel fuel budget c (.shift 0 :: steps) target 0 (min n hi)
      (min (K.arity c) lim) <;> rfl

section Search

variable [DagCodeFamilyGates F] {D : Dag WireExpr SubstExpr F} {K : DagCache}

-- The paired identity wirings: a composition on `2 * r` inputs without argument slots or gate
-- marks, whose support image is all of its `2 * r` outputs, the output `u` being the input `u`.
private theorem buildHalves_id_props (hD : D.ChildrenEarlier) (hK : K.Valid D) {r id0 : ℕ}
    (hr : 0 < r) (hid0x : D.nodes[id0]? = some (.wire r r idE))
    {st s : DagState WireExpr SubstExpr F} {hs : ℕ} (h : st.buildHalves 0 0 1 r id0 id0 = (s, hs))
    (hIn : s.InDag D) :
    K.arity hs = 0 ∧ D.allGates.getD hs false = false ∧ D.inputs hs = 2 * r ∧
      (∀ lo hi, D.childSupportImage K hs lo hi = (0, 2 * r)) ∧
      ∀ u < r + r, D.outDesc K D.nodes.length hs u = some u := by
  have hcode := buildHalves_id_code hD hid0x h hIn
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildHalves] at hIn hcode ⊢
  peel_pushes hIn => [h1x, h2x, h3x]
  obtain ⟨h3lt, -⟩ := List.getElem?_eq_some_iff.mp h3x
  refine ⟨?_, (hD.allGates_eq h3x).trans ?_, (D.inputs_of_getElem? h3x).trans rfl,
    fun lo hi => ?_, fun u hu => ?_⟩
  · rw [hK.arity_eq, hcode, argWires_nil_fst, List.length_nil]
  · simp only [DagNode.allGatesStep, hD.allGates_eq h2x, hD.allGates_eq h1x, hD.allGates_eq hid0x,
      Bool.and_self, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  · rw [childSupportImage, h3x]
    exact congrArg (Prod.mk 0) ((hK _).2.1.trans (by rw [hcode, List.length_range]))
  rw [outDesc_eq hD hK D.nodes.length _ h3lt u, hcode, List.getElem?_range (by omega)]

/-! ### The sorter of depth one -/

/-- The search `Dag.argPrevPredDesc` at node `i` over the interval `[lo, hi)`, with any fuel above
`i` and any budget, never answers `unknown`, and it answers a hit when its cutoff is at least the
argument count of `i` and some input wire below `w` in `[lo, hi)` satisfies the predicate. The
search reads the table `Dag.allGates` and traces output steps with fuel `D.nodes.length`. -/
abbrev PredSearchHits (D : Dag WireExpr SubstExpr F) (K : DagCache) (w i lo hi : ℕ) : Prop :=
  ∀ fuel budget steps target lim, i < fuel →
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget i steps target lo hi lim ≠
      .unknown ∧
    (K.arity i ≤ lim →
      (∃ u < w, lo ≤ u ∧ u < hi ∧ D.evalPred K D.nodes.length steps target u = true) →
      ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fuel budget i steps target lo hi lim =
        .hit j)

-- A composition whose earlier part `c` is marked in `Dag.allGates` and has an argument slot, and
-- whose later part `a` has none, has the argument slots of `c` and searches as `c` does.
private theorem predSearchHits_comp_allGates (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {w x n a c lo hi : ℕ} (hx : D.nodes[x]? = some (.comp n a c)) (hAa : K.arity a = 0)
    (hAGc : D.allGates.getD c false = true) (hApos : 0 < K.arity c)
    (hc : D.PredSearchHits K w c lo hi) :
    K.arity x = K.arity c ∧ D.PredSearchHits K w x lo hi := by
  have hAx : K.arity x = K.arity c := by
    rw [hK.arity_of_getElem? hD hx, DagNode.aritySumStep, hAa, Nat.add_zero]
  refine ⟨hAx, fun fuel budget steps target lim hfuel => ?_⟩
  have hlt := hD.lt hx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [argPrevPredDesc_comp_allGates hx hAGc, hAx]
  split_ifs with htriv
  · exact ⟨by simp, fun hge ⟨u, _, hlo, hhi, _⟩ => by omega⟩
  have hres := hc fuel budget steps target (min lim (K.arity c)) (by omega)
  exact ⟨hres.1, fun hge hex => hres.2 (by omega) hex⟩

-- A composition whose earlier part `c` has no argument slots, is not marked in `Dag.allGates` and
-- passes its first `w` inputs through has the argument slots of its later part `d`, and searches
-- as `d` does over the support image of the interval in the outputs of `c`.
private theorem predSearchHits_comp_id (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {w x n d c lo hi : ℕ} (hx : D.nodes[x]? = some (.comp n d c)) (hAc : K.arity c = 0)
    (hAGc : D.allGates.getD c false = false) (hwn : w ≤ n) (hwc : w ≤ D.inputs c)
    (hApos : 0 < K.arity d) (hcOut : ∀ u < w, D.outDesc K D.nodes.length c u = some u)
    (hd : D.PredSearchHits K w d (D.childSupportImage K c lo hi).1
      (D.childSupportImage K c lo hi).2) :
    K.arity x = K.arity d ∧ D.PredSearchHits K w x lo hi := by
  have hAx : K.arity x = K.arity d := by
    rw [hK.arity_of_getElem? hD hx, DagNode.aritySumStep, hAc, Nat.zero_add]
  refine ⟨hAx, fun fuel budget steps target lim hfuel => ?_⟩
  have hlt := hD.lt hx (List.mem_cons_self ..)
  have hclt := (hD.lt hx (List.mem_cons_of_mem _ (List.mem_singleton_self _))).trans
    (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [hAx]
  by_cases htriv : lim = 0 ∨ hi ≤ lo
  · simp only [argPrevPredDesc, htriv, ↓reduceIte]
    exact ⟨by simp, fun hge ⟨u, _, hlo, hhi, _⟩ => by omega⟩
  rw [argPrevPredDesc_comp_arity_zero hx hAc hAGc (by omega) (by omega)]
  have hres := hd fuel budget (.out c (some n) :: steps) target lim (by omega)
  refine ⟨hres.1, fun hge ⟨u, hu, hlo, hhi, hev⟩ => hres.2 hge ⟨u, hu, ?_⟩⟩
  have hco : (D.code c).2[u]? = some u := by
    rw [← outDesc_eq hD hK D.nodes.length c hclt u]
    exact hcOut u hu
  obtain ⟨h1, h2⟩ := childSupportImage_spec hK hco (by omega) hlo hhi
  refine ⟨h1, h2, ?_⟩
  simp only [evalPred_out_some, hcOut u hu, decide_eq_true (show u < n by omega), Bool.true_and,
    hev]

-- One copy of a comparator `cmp` on `r + r` inputs that reads every input wire has an argument
-- slot, and the search there finds the last slot whose wire satisfies the predicate.
private theorem replicate_leaf_predSearchHits (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r cmp rep hi : ℕ} {cd : List (Op × List ℕ) × List ℕ} (hr : 0 < r)
    (hcmpx : D.nodes[cmp]? = some (.leaf (r + r) cd)) (hread : ∀ u < r + r, u ∈ argWires cd)
    (hrep : D.nodes[rep]? = some (.replicate (r + r) 1 cmp)) (hhi : 0 < hi) :
    0 < K.arity rep ∧ D.PredSearchHits K (r + r) rep 0 hi := by
  have hAc : K.arity cmp = (argWires cd).length := by
    rw [hK.arity_eq, hD.code_eq hcmpx]
    rfl
  have hApos : 0 < K.arity cmp := hAc ▸ List.length_pos_of_mem (hread 0 (by omega))
  have hArep : K.arity rep = K.arity cmp := by
    rw [hK.arity_of_getElem? hD hrep, DagNode.aritySumStep, Nat.one_mul]
  refine ⟨hArep ▸ hApos, fun fuel budget steps target lim hfuel => ?_⟩
  have hlt := hD.lt hrep (List.mem_singleton_self _)
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  rw [hArep]
  by_cases hlim0 : lim = 0
  · simp only [argPrevPredDesc, hlim0, true_or, ↓reduceIte]
    exact ⟨by simp, fun hge _ => by omega⟩
  rw [argPrevPredDesc_replicate_one hrep (by omega) hApos (by omega) hhi]
  simp only [argPrevPredDesc, show ¬ (min (K.arity cmp) lim = 0 ∨ min (r + r) hi ≤ 0) by omega,
    ↓reduceIte, hcmpx]
  set Q := fun u => decide (u < r + r) && D.evalPred K D.nodes.length (.shift 0 :: steps) target u
  cases hopt : listPrevIdx? (argWires cd) Q (min (K.arity cmp) lim) with
  | none =>
    refine ⟨by simp [PrevResult.ofOption], fun hge ⟨u, hu, _, _, hev⟩ => ?_⟩
    rw [show min (K.arity cmp) lim = (argWires cd).length by omega,
      listPrevIdx?_eq_none_iff, List.take_of_length_le le_rfl] at hopt
    have hT : Q u = true := by
      simp only [Q, decide_eq_true hu, Bool.true_and, evalPred_shift, Nat.zero_add, hev]
    exact absurd (hT.symm.trans (hopt u (hread u hu))) (by decide)
  | some j => exact ⟨by simp [PrevResult.ofOption], fun _ _ => ⟨j, rfl⟩⟩

-- The gather wiring of one pair keeps the first `r + r` of its `2 * r` inputs, has no argument
-- slots and no gate mark, and the support image of `[0, 2 * r)` starts at `0` and is nonempty.
private theorem gather_one_props (hD : D.ChildrenEarlier) (hK : K.Valid D) {r g : ℕ} (hr : 0 < r)
    (hg : D.nodes[g]? = some (.wire ((1 + 1) * r) (1 * (r + r)) (DagSort.gatherExpr 1 r))) :
    K.arity g = 0 ∧ D.allGates.getD g false = false ∧ r + r ≤ D.inputs g ∧
      (∀ u < r + r, D.outDesc K D.nodes.length g u = some u) ∧
      (D.childSupportImage K g 0 (2 * r)).1 = 0 ∧ 0 < (D.childSupportImage K g 0 (2 * r)).2 := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hg
  have hin : r + r ≤ D.inputs g := by
    rw [D.inputs_of_getElem? hg]
    simp only [DagNode.inputs]
    omega
  have hOut (u : ℕ) (hu : u < r + r) : D.outDesc K D.nodes.length g u = some u := by
    rw [outDesc_eq hD hK D.nodes.length g hlt u, hD.code_eq hg]
    simp only [DagNode.eval, getElem?_map_range, show u < 1 * (r + r) by omega, ↓reduceIte,
      WireExpr.wire_eq_eval, DagSort.eval_gatherExpr_one hu]
  have hsup := childSupportImage_spec hK (lo := 0) (hi := 2 * r)
    ((outDesc_eq hD hK D.nodes.length g hlt 0).symm.trans (hOut 0 (by omega))) (by omega) le_rfl
    (by omega)
  refine ⟨hK.arity_of_getElem? hD hg, (hD.allGates_eq hg).trans ?_, hin, hOut, by omega,
    by omega⟩
  simp only [DagNode.allGatesStep, beq_eq_false_iff_ne]
  omega

-- A comparator layer of one pair: the gather wiring `g`, then one copy of the comparator, then the
-- scatter wiring. The root is marked in `Dag.allGates`, and the search there reaches the
-- comparator.
private theorem buildLayer_one_predSearchHits (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r cmp : ℕ} {cd : List (Op × List ℕ) × List ℕ} (hr : 0 < r)
    (hcmpx : D.nodes[cmp]? = some (.leaf (r + r) cd)) (hAGc : D.allGates.getD cmp false = true)
    (hread : ∀ u < r + r, u ∈ argWires cd) {st s : DagState WireExpr SubstExpr F} {l : ℕ}
    (h : st.buildLayer r 1 cmp = (s, l)) (hIn : s.InDag D) :
    D.allGates.getD l false = true ∧ 0 < K.arity l ∧
      D.PredSearchHits K (r + r) l 0 (2 * r) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildLayer] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  obtain ⟨hAg, hAGg, hin, hgOut, hsup1, hsup2⟩ := gather_one_props hD hK hr h1x
  obtain ⟨hArep, hrep⟩ := replicate_leaf_predSearchHits hD hK hr hcmpx hread h2x hsup2
  obtain ⟨hAinner, hinner⟩ := predSearchHits_comp_id hD hK h3x hAg hAGg (by omega) hin hArep
    hgOut (lo := 0) (hi := 2 * r) (by rwa [hsup1])
  have hAGinner := allGates_comp_left hD h3x (allGates_replicate hD h2x hAGc)
  obtain ⟨hAl, hl⟩ := predSearchHits_comp_allGates hD hK h5x (hK.arity_of_getElem? hD h4x)
    hAGinner (hAinner ▸ hArep) hinner
  exact ⟨allGates_comp_right hD h5x hAGinner, hAl ▸ hAinner ▸ hArep, hl⟩

-- The merge chain of depth one: the layer `l`, then the identity on the paired merges `hm` of
-- depth zero, which have no argument slots. The search passes to `l`.
private theorem buildChain_merge_one (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r l hm m : ℕ} {st s : DagState WireExpr SubstExpr F}
    (h : st.buildChain ((1 + 1) * r) 1 (0 + 0) (1 + 1) (1 + 1) r l hm = (s, m))
    (hIn : s.InDag D) (hAGl : D.allGates.getD l false = true) (hApos : 0 < K.arity l)
    (hAhm : K.arity hm = 0) (hl : D.PredSearchHits K (r + r) l 0 (2 * r)) :
    D.allGates.getD m false = true ∧ 0 < K.arity m ∧
      D.PredSearchHits K (r + r) m 0 (2 * r) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildChain] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hAGinner := allGates_comp_right hD h3x hAGl
  have hApar := (hK.arity_of_getElem? hD h2x).trans (show _ = 0 by
    rw [DagNode.aritySumStep, hAhm, hK.arity_of_getElem? hD h1x]
    rfl)
  obtain ⟨hAinner, hinner⟩ := predSearchHits_comp_allGates hD hK h3x hApar hAGl hApos hl
  obtain ⟨hAm, hm⟩ := predSearchHits_comp_allGates hD hK h5x (hK.arity_of_getElem? hD h4x)
    hAGinner (hAinner ▸ hApos) hinner
  exact ⟨allGates_comp_right hD h5x hAGinner, hAm ▸ hAinner ▸ hApos, hm⟩

-- A parallel node whose first part `a` has no inputs and no argument slots has the argument
-- slots of its second part `b` and searches as `b` does.
private theorem predSearchHits_parallel_left_empty (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {w p n q a b lo hi : ℕ} (hp : D.nodes[p]? = some (.parallel n q a b)) (hn : n = 0)
    (hAa : K.arity a = 0) (hApos : 0 < K.arity b) (hb : D.PredSearchHits K w b lo hi) :
    K.arity p = K.arity b ∧ D.PredSearchHits K w p lo hi := by
  subst hn
  have hAp : K.arity p = K.arity b := by
    rw [hK.arity_of_getElem? hD hp, DagNode.aritySumStep, hAa, Nat.zero_add]
  refine ⟨hAp, fun fuel budget steps target lim hfuel => ?_⟩
  have hlt := hD.lt hp (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [hAp]
  by_cases htriv : lim = 0 ∨ hi ≤ lo
  · simp only [argPrevPredDesc, htriv, ↓reduceIte]
    exact ⟨by simp, fun hge ⟨u, _, hlo, hhi, _⟩ => by omega⟩
  simp only [argPrevPredDesc, htriv, ↓reduceIte, hp, hAa, Nat.sub_zero, Nat.zero_le,
    show ¬ (lim ≤ 0 ∨ hi ≤ 0) by omega]
  have hres := hb fuel budget (.shift 0 :: steps) target lim (by omega)
  cases hmr : D.argPrevPredDesc K D.allGates D.nodes.length fuel budget b (.shift 0 :: steps)
      target lo hi lim with
  | hit j => exact ⟨by simp, fun _ _ => ⟨_, rfl⟩⟩
  | unknown => exact absurd hmr hres.1
  | miss =>
    refine ⟨by simp, fun hge ⟨u, hu, hlo, hhi, hev⟩ => ?_⟩
    obtain ⟨j, hj⟩ := hres.2 hge ⟨u, hu, hlo, hhi, by
      simp only [evalPred_shift, Nat.zero_add, hev]⟩
    rw [hmr] at hj
    cases hj

-- The sort chain of depth one: the paired identity wirings `hs`, which keep every wire and have
-- no argument slots, then the identity beside the merge root `m`. The search traces the predicate
-- through `hs` and passes to `m` over `[0, 2 * r)`.
private theorem buildChain_sort_one (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r hs m x : ℕ} {st s : DagState WireExpr SubstExpr F}
    (h : st.buildChain ((1 + 1) * r) (0 + 0) 1 (1 + 1) (1 + 1) r hs m = (s, x))
    (hIn : s.InDag D) (hAhs : K.arity hs = 0) (hAGhs : D.allGates.getD hs false = false)
    (hinhs : D.inputs hs = 2 * r) (hsup : ∀ lo hi, D.childSupportImage K hs lo hi = (0, 2 * r))
    (hhsOut : ∀ u < r + r, D.outDesc K D.nodes.length hs u = some u)
    (hAGm : D.allGates.getD m false = true) (hApos : 0 < K.arity m)
    (hm : D.PredSearchHits K (r + r) m 0 (2 * r)) :
    0 < K.arity x ∧ ∀ lo hi, D.PredSearchHits K (r + r) x lo hi := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildChain] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hAGidn : D.allGates.getD _ false = true := (hD.allGates_eq h1x).trans (by rfl)
  have hAGinner := allGates_comp_left hD h3x (allGates_parallel hD h2x hAGidn hAGm)
  obtain ⟨hApar, hpar⟩ :=
    predSearchHits_parallel_left_empty hD hK h2x rfl ((hK.arity_of_getElem? hD h1x).trans rfl)
      hApos hm
  have hinner (lo hi : ℕ) := predSearchHits_comp_id hD hK h3x hAhs hAGhs (by omega) (by omega)
    (hApar ▸ hApos) hhsOut (lo := lo) (hi := hi) (hsup lo hi ▸ hpar)
  refine ⟨?_, fun lo hi => (predSearchHits_comp_allGates hD hK h5x (hK.arity_of_getElem? hD h4x)
    hAGinner ((hinner 0 0).1 ▸ hApar ▸ hApos) (hinner lo hi).2).2⟩
  rw [hK.arity_of_getElem? hD h5x, DagNode.aritySumStep, (hinner 0 0).1, hApar]
  omega

-- One direction of the sorter of depth one: the layer `l` on the comparator `cmp`, the merge
-- chain `m` over the paired identities `hm`, and the sort chain `x` over the paired identities
-- `hs`.
private theorem sortRoot_one_predSearchHits (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r cmp id0 : ℕ} (hr : 0 < r) {cd : List (Op × List ℕ) × List ℕ}
    (hcmp : D.nodes[cmp]? = some (.leaf (r + r) cd)) (hAGc : D.allGates.getD cmp false = true)
    (hread : ∀ u < r + r, u ∈ argWires cd) (hid0x : D.nodes[id0]? = some (.wire r r idE))
    {sa sb sc sd se sf sg sh si sj : DagState WireExpr SubstExpr F} {l hm m hs x : ℕ}
    (hL : sa.buildLayer r 1 cmp = (sb, l)) (hLIn : sb.InDag D)
    (hH : sc.buildHalves 0 0 1 r id0 id0 = (sd, hm)) (hHIn : sd.InDag D)
    (hM : se.buildChain ((1 + 1) * r) 1 (0 + 0) (1 + 1) (1 + 1) r l hm = (sf, m))
    (hMIn : sf.InDag D) (hHs : sg.buildHalves 0 0 1 r id0 id0 = (sh, hs)) (hHsIn : sh.InDag D)
    (hS : si.buildChain ((1 + 1) * r) (0 + 0) 1 (1 + 1) (1 + 1) r hs m = (sj, x))
    (hSIn : sj.InDag D) : 0 < K.arity x ∧ ∀ lo hi, D.PredSearchHits K (r + r) x lo hi := by
  obtain ⟨hAGl, hAl, hl⟩ := buildLayer_one_predSearchHits hD hK hr hcmp hAGc hread hL hLIn
  obtain ⟨hAGm, hAm, hm⟩ := buildChain_merge_one hD hK hM hMIn hAGl hAl
    (buildHalves_id_props hD hK hr hid0x hH hHIn).1 hl
  obtain ⟨hA, hAG, hin, hsup, hout⟩ := buildHalves_id_props hD hK hr hid0x hHs hHsIn
  exact buildChain_sort_one hD hK hS hSIn hA hAG hin hsup hout hAGm hAm hm

/-- **Search at the roots of a traced sorter of depth one.** Let `D` have its children before
their parents, let `K` be a valid cache for it, and let `0 < r`. Let the comparator nodes `cmpT`
and `cmpF` be leaves on `r + r` inputs that are marked in `Dag.allGates` and whose codes read every
input wire. Let `DagState.buildSortTraceAux` of depth one return the state `next` and the roots
`mergeT`, `mergeF`, `sortT` and `sortF`, and let `next` sit in `D`. Then each sort root `i` has an
argument slot, and for every interval `[lo, hi)` the search at `i` meets `Dag.PredSearchHits` for
the input wires below `r + r`: it never answers `unknown`, and it answers a hit when the cutoff is
at least the argument count of `i` and an input wire below `r + r` in `[lo, hi)` satisfies the
predicate. -/
theorem buildSortTraceAux_one_predSearchHits (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r cmpT cmpF : ℕ} (hr : 0 < r) {cdT cdF : List (Op × List ℕ) × List ℕ}
    (hcmpT : D.nodes[cmpT]? = some (.leaf (r + r) cdT))
    (hcmpF : D.nodes[cmpF]? = some (.leaf (r + r) cdF))
    (hAGcT : D.allGates.getD cmpT false = true) (hAGcF : D.allGates.getD cmpF false = true)
    (hreadT : ∀ u < r + r, u ∈ argWires cdT) (hreadF : ∀ u < r + r, u ∈ argWires cdF)
    {st next : DagState WireExpr SubstExpr F} {mergeT mergeF sortT sortF : ℕ}
    (h : DagState.buildSortTraceAux r cmpT cmpF 1 st = (next, mergeT, mergeF, sortT, sortF))
    (hIn : next.InDag D) {i : ℕ} (hroot : i = sortT ∨ i = sortF) :
    0 < K.arity i ∧ ∀ lo hi, D.PredSearchHits K (r + r) i lo hi := by
  have hone := DagState.buildSortTraceAux_one_cases h hIn (P := fun cmp x =>
      ∀ {cd}, D.nodes[cmp]? = some (.leaf (r + r) cd) → D.allGates.getD cmp false = true →
        (∀ u < r + r, u ∈ argWires cd) →
          0 < K.arity x ∧ ∀ lo hi, D.PredSearchHits K (r + r) x lo hi)
    fun hid0x hL hLIn hH hHIn hM hMIn hHs hHsIn hS hSIn _ hcmp hAGc hread =>
      sortRoot_one_predSearchHits hD hK hr hcmp hAGc hread hid0x hL hLIn hH hHIn hM hMIn hHs hHsIn
        hS hSIn
  rcases hroot with rfl | rfl
  · exact hone.1 hcmpT hAGcT hreadT
  · exact hone.2 hcmpF hAGcF hreadF

/-! ### Comparator leaves meeting an interval -/

/-- The number of leaf comparators `q` in `[loQ, hiQ)` whose input interval
`[2 * q * r, (2 * q + 2) * r)` meets `[lo, hi)`. -/
def leafOverlapCount (r lo hi loQ hiQ : ℕ) : ℕ :=
  ((List.range' loQ (hiQ - loQ)).filter fun q =>
    decide (lo < (2 * q + 2) * r ∧ 2 * q * r < hi)).length

/-- An empty range of leaves meets nothing. -/
@[simp] theorem leafOverlapCount_self (r lo hi q : ℕ) : leafOverlapCount r lo hi q q = 0 := by
  simp [leafOverlapCount]

/-- If every leaf in `[qLo, qHi)` that meets `[lo, hi)` lies in `[start, start + len)`, then at
most `len` leaves meet `[lo, hi)`. -/
theorem leafOverlapCount_le_of_subset {r lo hi qLo qHi start len : ℕ}
    (subset : ∀ q, qLo ≤ q → q < qHi → lo < (2 * q + 2) * r → 2 * q * r < hi →
      start ≤ q ∧ q < start + len) :
    leafOverlapCount r lo hi qLo qHi ≤ len := by
  unfold leafOverlapCount
  conv_rhs => rw [← List.length_range' (s := start) (step := 1) (n := len)]
  refine (List.Nodup.filter _ (List.nodup_range' 1)).length_le_of_subset fun q hq => ?_
  rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hq
  exact List.mem_range'_1.mpr (subset q hq.1.1 (by omega) hq.2.1 hq.2.2)

/-- If `[lo, hi)` lies within `[cLo * r, cHi * r)`, then the leaves in `[qLo, qHi)` meeting it lie
in `[cLo / 2, (cHi + 1) / 2)`. -/
theorem leafOverlapCount_le_of_mul_le {r lo hi qLo qHi cLo cHi : ℕ} (hlo : cLo * r ≤ lo)
    (hhi : hi ≤ cHi * r) :
    leafOverlapCount r lo hi qLo qHi ≤ min qHi ((cHi + 1) / 2) - max qLo (cLo / 2) :=
  leafOverlapCount_le_of_subset (start := max qLo (cLo / 2)) fun q hq₁ hq₂ hu₁ hu₂ => by
    have := Nat.lt_of_mul_lt_mul_right (hlo.trans_lt hu₁)
    have := Nat.lt_of_mul_lt_mul_right (hu₂.trans_le hhi)
    omega

private theorem leafOverlapCount_zero_of_disj {r lo hi loQ hiQ : ℕ}
    (h : hi ≤ 2 * loQ * r ∨ 2 * hiQ * r ≤ lo) :
    leafOverlapCount r lo hi loQ hiQ = 0 := by
  unfold leafOverlapCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range'_1] at hq
  have := Nat.mul_le_mul_right r (show 2 * loQ ≤ 2 * q by omega)
  have := Nat.mul_le_mul_right r (show 2 * q + 2 ≤ 2 * hiQ by omega)
  simp only [decide_eq_true_eq]
  omega

private theorem leafOverlapCount_split {r lo hi loQ mid hiQ : ℕ}
    (h1 : loQ ≤ mid) (h2 : mid ≤ hiQ) :
    leafOverlapCount r lo hi loQ hiQ =
      leafOverlapCount r lo hi loQ mid + leafOverlapCount r lo hi mid hiQ := by
  unfold leafOverlapCount
  rw [show hiQ - loQ = (mid - loQ) + (hiQ - mid) by omega, ← List.range'_append_1,
    Nat.add_sub_of_le h1, List.filter_append, List.length_append]

private theorem leafOverlapCount_shift {r lo hi loQ hiQ off : ℕ} :
    leafOverlapCount r (lo - 2 * off * r) (hi - 2 * off * r) loQ hiQ =
      leafOverlapCount r lo hi (off + loQ) (off + hiQ) := by
  by_cases hr0 : r = 0
  · rw [leafOverlapCount_zero_of_disj (Or.inr (by simp [hr0])),
      leafOverlapCount_zero_of_disj (Or.inr (by simp [hr0]))]
  unfold leafOverlapCount
  rw [Nat.add_sub_add_left, ← List.map_add_range', List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun q _ => ?_
  have hpos : 0 < (2 * q + 2) * r := Nat.mul_pos (by omega) (by omega)
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, decide_eq_true_eq,
    show 2 * (off + q) * r = 2 * off * r + 2 * q * r by ring,
    show (2 * (off + q) + 2) * r = 2 * off * r + (2 * q + 2) * r by ring]
  omega

private theorem leafOverlapCount_min_hi {r lo hi loQ hiQ off : ℕ} (h : hiQ ≤ off) :
    leafOverlapCount r lo (min hi (2 * off * r)) loQ hiQ = leafOverlapCount r lo hi loQ hiQ := by
  unfold leafOverlapCount
  congr 1
  refine List.filter_congr fun q hq => ?_
  rw [List.mem_range'] at hq
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  by_cases hr : r = 0
  · simp [hr]
  have hlt := Nat.mul_lt_mul_of_pos_right (show 2 * q < 2 * off by omega)
    (show 0 < r by omega)
  omega

private theorem leafOverlapCount_pos_of_mem {r lo hi loQ hiQ q : ℕ}
    (h1 : loQ ≤ q) (h2 : q < hiQ) (h3 : lo < (2 * q + 2) * r) (h4 : 2 * q * r < hi) :
    1 ≤ leafOverlapCount r lo hi loQ hiQ := by
  unfold leafOverlapCount
  have hmem : q ∈ (List.range' loQ (hiQ - loQ)).filter fun q =>
      decide (lo < (2 * q + 2) * r ∧ 2 * q * r < hi) := by
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨h1, by omega⟩, by simp [h3, h4]⟩
  exact List.length_pos_of_mem hmem

-- Two halves of `mid` leaves each: the count over `[first, last)` is the count of the first half
-- over the clipped interval plus the count of the second half over the shifted one.
private theorem leafOverlapCount_parallel {r lo hi first last : ℕ} (mid : ℕ)
    (h : first ≤ last) :
    leafOverlapCount r lo hi first last =
      leafOverlapCount r lo (min hi (2 * mid * r)) (min first mid) (min last mid) +
      leafOverlapCount r (lo - 2 * mid * r) (hi - 2 * mid * r) (first - mid) (last - mid) := by
  rw [leafOverlapCount_min_hi (min_le_right ..), leafOverlapCount_shift]
  rcases le_total last mid with hl | hl
  · simp [min_eq_left hl, min_eq_left (h.trans hl), Nat.sub_eq_zero_of_le hl,
      Nat.sub_eq_zero_of_le (h.trans hl), leafOverlapCount]
  rcases le_total mid first with hf | hf
  · simp [min_eq_right hf, min_eq_right hl, Nat.add_sub_of_le hf, Nat.add_sub_of_le hl,
      leafOverlapCount]
  rw [min_eq_left hf, min_eq_right hl, Nat.sub_eq_zero_of_le hf, Nat.add_zero,
    Nat.add_sub_of_le hl, leafOverlapCount_split hf hl]

-- The suffix count of `2 * mid` leaves, split between the two halves.
private theorem leafOverlapCount_suffix {r lo hi q mid : ℕ} (hq : q ≤ 2 * mid) :
    leafOverlapCount r lo hi q (2 * mid) =
      leafOverlapCount r lo (min hi (2 * mid * r)) (min q mid) mid +
      leafOverlapCount r (lo - 2 * mid * r) (hi - 2 * mid * r) (q - mid) mid := by
  simpa only [show min (2 * mid) mid = mid by omega, show 2 * mid - mid = mid by omega] using
    leafOverlapCount_parallel (r := r) (lo := lo) (hi := hi) mid hq

-- An interval that straddles the boundary of the halves meets the first leaf of the second half.
private theorem one_le_leafOverlapCount_right {r lo hi mid : ℕ} (hr : 0 < r) (hmid : 0 < mid)
    (hlo : lo < 2 * mid * r) (hhi : 2 * mid * r < hi) :
    1 ≤ leafOverlapCount r (lo - 2 * mid * r) (hi - 2 * mid * r) 0 mid := by
  refine leafOverlapCount_pos_of_mem (q := 0) le_rfl hmid ?_ ?_
  · rw [Nat.sub_eq_zero_of_le hlo.le]
    exact Nat.mul_pos (by omega) hr
  · simpa using Nat.sub_pos_of_lt hhi

-- If the interval straddles the boundary, the suffix count of the first half is at most the
-- suffix count of all `2 * mid` leaves, less one.
private theorem leafOverlapCount_left_suffix_le {r lo hi last mid b : ℕ} (hr : 0 < r)
    (hmid : 0 < mid) (hlo : lo < 2 * mid * r) (hhi : 2 * mid * r < hi)
    (hbg : leafOverlapCount r lo hi last (2 * mid) ≤ b + 1) :
    leafOverlapCount r lo (min hi (2 * mid * r)) (min last mid) mid ≤ b := by
  rcases le_total mid last with h | h
  · simp [min_eq_right h, leafOverlapCount]
  rw [leafOverlapCount_suffix (by omega), Nat.sub_eq_zero_of_le h] at hbg
  have := one_le_leafOverlapCount_right hr hmid hlo hhi
  omega

/-! ### Search over the comparator leaves of a sorter -/

/-- Every leaf `q` in `[first, last)`, standing for the wires in `[2 * q * r, (2 * q + 2) * r)`,
holds a wire in `[lo, hi)` that satisfies the predicate of `Dag.argPrevPredDesc` given by `steps`
and `target`. -/
abbrev LeafPredHits (D : Dag WireExpr SubstExpr F) (K : DagCache) (r : ℕ) (steps : List PredStep)
    (target lo hi first last : ℕ) : Prop :=
  ∀ q, first ≤ q → q < last →
    ∃ u, 2 * q * r ≤ u ∧ u < (2 * q + 2) * r ∧ lo ≤ u ∧ u < hi ∧
      D.evalPred K D.nodes.length steps target u = true

omit [DagCodeFamilyGates F] in
private theorem LeafPredHits.left {r : ℕ} {steps : List PredStep} {target lo hi first last : ℕ}
    (hits : D.LeafPredHits K r steps target lo hi first last) (mid : ℕ) :
    D.LeafPredHits K r steps target lo (min hi (2 * mid * r)) (min first mid) (min last mid) := by
  intro q hq₁ hq₂
  obtain ⟨u, hu₁, hu₂, hlo, hhi, hev⟩ := hits q (by omega) (by omega)
  have hmid : q + 1 ≤ mid := lt_of_lt_of_le hq₂ (min_le_right ..)
  have endLe : (2 * q + 2) * r ≤ 2 * mid * r :=
    Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hmid)
  exact ⟨u, hu₁, hu₂, hlo, lt_min hhi (hu₂.trans_le endLe), hev⟩

omit [DagCodeFamilyGates F] in
private theorem LeafPredHits.right {r : ℕ} {steps : List PredStep} {target lo hi first last : ℕ}
    (hits : D.LeafPredHits K r steps target lo hi first last) (mid : ℕ) :
    D.LeafPredHits K r (.shift (2 * mid * r) :: steps) target (lo - 2 * mid * r)
      (hi - 2 * mid * r) (first - mid) (last - mid) := by
  intro q hq₁ hq₂
  obtain ⟨u, hu₁, hu₂, hlo, hhi, hev⟩ := hits (mid + q) (by omega) (by omega)
  have startEq : 2 * (mid + q) * r = 2 * mid * r + 2 * q * r := by ring
  have endEq : (2 * (mid + q) + 2) * r = 2 * mid * r + (2 * q + 2) * r := by ring
  refine ⟨u - 2 * mid * r, by omega, by omega, by omega, by omega, ?_⟩
  rwa [evalPred_shift, Nat.add_sub_of_le (show 2 * mid * r ≤ u by omega)]

/-- The search `Dag.argPrevPredDesc` at node `idx`, with any fuel above `idx` and any cutoff,
does not answer `unknown` in the following case. Here leaf `q` stands for the wires in
`[2 * q * r, (2 * q + 2) * r)`. The leaves in a nonempty interval `[qHitLo, qHitHi)` with
`qHitHi ≤ leaves` all read a wire in `[lo, hi)` satisfying the predicate (`Dag.LeafPredHits`), and
the budget is positive and at least the number of leaves below `qHitLo`, and the number of leaves
in `[qHitHi, leaves)`, that meet `[lo, hi)` (`Dag.leafOverlapCount`). -/
abbrev PredSearchComplete (D : Dag WireExpr SubstExpr F) (K : DagCache) (idx r leaves : ℕ) :
    Prop :=
  ∀ fuel budget steps target lo hi lim qHitLo qHitHi, idx < fuel →
    qHitLo < qHitHi → qHitHi ≤ leaves →
    D.LeafPredHits K r steps target lo hi qHitLo qHitHi →
    max 1 (max (leafOverlapCount r lo hi 0 qHitLo) (leafOverlapCount r lo hi qHitHi leaves)) ≤
      budget →
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx steps target lo hi lim ≠
      .unknown

/-- The search `Dag.argPrevPredDesc` at node `idx`, with any fuel above `idx` and any cutoff,
does not answer `unknown`, whether or not any leaf reads a wire satisfying the predicate, when the
budget is at least the number of leaves meeting `[lo, hi)` (`Dag.leafOverlapCount`), less one.
Here leaf `q` stands for the wires in `[2 * q * r, (2 * q + 2) * r)`. -/
abbrev PredSearchUnrestricted (D : Dag WireExpr SubstExpr F) (K : DagCache)
    (idx r leaves : ℕ) : Prop :=
  ∀ fuel budget steps target lo hi lim, idx < fuel →
    leafOverlapCount r lo hi 0 leaves - 1 ≤ budget →
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx steps target lo hi lim ≠
      .unknown

-- At a composition whose earlier part `c` is marked, the search goes to `c` with one less fuel.
private theorem argPrevPredDesc_comp_allGates_ne_unknown (hD : D.ChildrenEarlier)
    {i n a c fuel budget target lo hi lim : ℕ} {steps : List PredStep}
    (hx : D.nodes[i]? = some (.comp n a c)) (hAG : D.allGates.getD c false = true)
    (hfuel : i < fuel)
    (hc : c < fuel - 1 → ∀ lim', D.argPrevPredDesc K D.allGates D.nodes.length (fuel - 1) budget
      c steps target lo hi lim' ≠ .unknown) :
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget i steps target lo hi lim ≠
      .unknown := by
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hlt := hD.lt hx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [argPrevPredDesc_comp_allGates hx hAG]
  split_ifs
  · simp
  · exact hc (by omega) _

/-- **Completeness through gates.** At a composition whose earlier part `c` is marked in
`Dag.allGates`, the search goes to `c` only, so it is complete wherever the search at `c` is. -/
theorem PredSearchComplete.comp_allGates (hD : D.ChildrenEarlier) {i n a c r leaves : ℕ}
    (hx : D.nodes[i]? = some (.comp n a c)) (hAG : D.allGates.getD c false = true)
    (hc : D.PredSearchComplete K c r leaves) : D.PredSearchComplete K i r leaves :=
  fun _ budget steps target lo hi _ qHitLo qHitHi hfuel hqlt hqle hhit hbg =>
    argPrevPredDesc_comp_allGates_ne_unknown hD hx hAG hfuel fun hc' _ =>
      hc _ budget steps target lo hi _ qHitLo qHitHi hc' hqlt hqle hhit hbg

/-- **Unrestricted search through gates.** At a composition whose earlier part `c` is marked in
`Dag.allGates`, the search goes to `c` only, so it meets `Dag.PredSearchUnrestricted` wherever the
search at `c` does. -/
theorem PredSearchUnrestricted.comp_allGates (hD : D.ChildrenEarlier) {i n a c r leaves : ℕ}
    (hx : D.nodes[i]? = some (.comp n a c)) (hAG : D.allGates.getD c false = true)
    (hc : D.PredSearchUnrestricted K c r leaves) : D.PredSearchUnrestricted K i r leaves :=
  fun _ budget steps target lo hi _ hfuel hbg =>
    argPrevPredDesc_comp_allGates_ne_unknown hD hx hAG hfuel fun hc' _ =>
      hc _ budget steps target lo hi _ hc' hbg

-- A search with guaranteed hits on `[first, last)` and a cutoff covering every argument hits,
-- and it pays for the suffix only.
private abbrev SearchFull (D : Dag WireExpr SubstExpr F) (K : DagCache) (idx r leaves : ℕ) :
    Prop :=
  ∀ fuel budget steps target lo hi lim first last, idx < fuel →
    first < last → last ≤ leaves → K.arity idx ≤ lim →
    D.LeafPredHits K r steps target lo hi first last →
    leafOverlapCount r lo hi last leaves ≤ budget →
    ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx steps target lo hi lim =
      .hit j

-- The induction over the sorter tracks three ways to pay for the search on a group of leaves.
-- An unrestricted search charges the overlap of the whole group. A full search with guaranteed
-- hits pays for the suffix. A truncated one also accounts for the prefix.
private structure SortSearch (D : Dag WireExpr SubstExpr F) (K : DagCache) (idx r leaves : ℕ) :
    Prop where
  unrestricted : D.PredSearchUnrestricted K idx r leaves
  full : SearchFull D K idx r leaves
  truncated : D.PredSearchComplete K idx r leaves

-- Clipping a nonempty hit interval to one child may leave it empty at either endpoint. Then the
-- prefix or suffix already pays for unrestricted search.
private theorem SortSearch.clipped {idx r leaves : ℕ} (search : SortSearch D K idx r leaves)
    (fuel budget lim : ℕ) {steps : List PredStep} {target lo hi first last : ℕ}
    (hits : D.LeafPredHits K r steps target lo hi first last) (hfuel : idx < fuel)
    (hclip : first < last ∨ first = leaves ∨ last = 0) (hle : last ≤ leaves)
    (hbg : 1 ≤ budget) (hpre : leafOverlapCount r lo hi 0 first ≤ budget)
    (hsuf : leafOverlapCount r lo hi last leaves ≤ budget) :
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx steps target lo hi lim ≠
      .unknown := by
  rcases hclip with h | h | h
  · exact search.truncated fuel budget steps target lo hi lim first last hfuel h hle hits
      (max_le hbg (max_le hpre hsuf))
  · rw [h] at hpre
    exact search.unrestricted fuel budget steps target lo hi lim hfuel ((Nat.sub_le ..).trans hpre)
  · rw [h] at hsuf
    exact search.unrestricted fuel budget steps target lo hi lim hfuel ((Nat.sub_le ..).trans hsuf)

-- The search at a parallel pair after the second half answered: a hit is shifted, and a miss
-- falls back on the first half when the interval reaches into it and the budget allows.
private theorem parallel_fallback {P : PrevResult → Prop}
    {fuel budget n sT sF target lo hi lim : ℕ} {steps : List PredStep} (hHit : ∀ j, P (.hit j))
    (hMiss : n ≤ lo → P .miss)
    (hFne : D.argPrevPredDesc K D.allGates D.nodes.length fuel budget sF
      (.shift n :: steps) target (lo - n) (hi - n) (lim - K.arity sT) ≠ .unknown)
    (onMiss : lo < n → ∃ b, budget = b + 1 ∧
      P (D.argPrevPredDesc K D.allGates D.nodes.length fuel b sT steps target lo (min hi n)
        (K.arity sT))) :
    P (match (generalizing := false) D.argPrevPredDesc K D.allGates D.nodes.length fuel budget sF
        (.shift n :: steps) target (lo - n) (hi - n) (lim - K.arity sT) with
      | .hit j => PrevResult.hit (K.arity sT + j)
      | .unknown => .unknown
      | .miss =>
          if n ≤ lo then .miss
          else match (generalizing := false) budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K D.allGates D.nodes.length fuel b' sT
                steps target lo (min hi n) (K.arity sT)) := by
  cases hres : D.argPrevPredDesc K D.allGates D.nodes.length fuel budget sF
      (.shift n :: steps) target (lo - n) (hi - n) (lim - K.arity sT) with
  | hit _ => exact hHit _
  | unknown => exact absurd hres hFne
  | miss =>
    dsimp only
    split
    · exact hMiss (by assumption)
    · obtain ⟨b, rfl, hok⟩ := onMiss (by omega)
      exact hok

-- The unrestricted search at a parallel pair of two halves of `mid` leaves each.
private theorem SortSearch.parallel_unrestricted (hD : D.ChildrenEarlier) {r mid par sT sF : ℕ}
    (hr : 0 < r) (hmid : 0 < mid)
    (hparx : D.nodes[par]? = some (.parallel (2 * mid * r) (2 * mid * r) sT sF))
    (left : SortSearch D K sT r mid) (right : SortSearch D K sF r mid) :
    D.PredSearchUnrestricted K par r (2 * mid) := by
  intro fuel budget steps target lo hi lim hfuel hbg
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hT := hD.lt hparx (List.mem_cons_self ..)
  have hF := hD.lt hparx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [leafOverlapCount_suffix (Nat.zero_le _), Nat.zero_min, Nat.zero_sub] at hbg
  by_cases htriv : lim = 0 ∨ hi ≤ lo
  · simp [argPrevPredDesc, htriv]
  simp only [argPrevPredDesc, htriv, ↓reduceIte, hparx]
  split
  · exact left.unrestricted fuel budget steps target lo _ _ (by omega) (by omega)
  refine parallel_fallback (P := (· ≠ .unknown)) (fun _ => by simp) (fun _ => by simp)
    (right.unrestricted fuel budget (.shift (2 * mid * r) :: steps) target (lo - 2 * mid * r)
      (hi - 2 * mid * r) (lim - K.arity sT) (by omega) (by omega)) fun hlo => ?_
  have hR := one_le_leafOverlapCount_right (hi := hi) hr hmid hlo (by omega)
  have hL : 1 ≤ leafOverlapCount r lo (min hi (2 * mid * r)) 0 mid := by
    rw [min_eq_right (by omega : 2 * mid * r ≤ hi)]
    refine leafOverlapCount_pos_of_mem (q := mid - 1) (Nat.zero_le _) (by omega) ?_
      (Nat.mul_lt_mul_of_pos_right (by omega) hr)
    rw [show 2 * (mid - 1) + 2 = 2 * mid by omega]
    omega
  obtain _ | b := budget
  · omega
  exact ⟨b, rfl, left.unrestricted fuel b steps target lo _ _ (by omega) (by omega)⟩

-- The full search at a parallel pair of two halves of `mid` leaves each.
private theorem SortSearch.parallel_full (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r mid par sT sF : ℕ} (hr : 0 < r) (hmid : 0 < mid)
    (hparx : D.nodes[par]? = some (.parallel (2 * mid * r) (2 * mid * r) sT sF))
    (hFpos : 0 < K.arity sF) (left : SortSearch D K sT r mid) (right : SortSearch D K sF r mid) :
    SearchFull D K par r (2 * mid) := by
  intro fuel budget steps target lo hi lim first last hfuel hlt hle hlim hits hbg
  have harity : K.arity par = K.arity sT + K.arity sF := hK.arity_of_getElem? hD hparx
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hT := hD.lt hparx (List.mem_cons_self ..)
  have hF := hD.lt hparx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  obtain ⟨u, _, hu', hlu, hhu, _⟩ := hits first le_rfl hlt
  simp only [argPrevPredDesc, show ¬ (lim = 0 ∨ hi ≤ lo) by omega, ↓reduceIte, hparx]
  have hsplit := leafOverlapCount_suffix (r := r) (lo := lo) (hi := hi) hle
  split
  · have hfirst : first < mid := by
      by_contra! h
      have : 2 * mid * r ≤ 2 * first * r := Nat.mul_le_mul_right r (by omega)
      omega
    exact left.full fuel budget steps target lo _ _ _ _ (by omega) (by omega) (min_le_right ..)
      (by omega) (hits.left mid) (by omega)
  by_cases hlast : mid < last
  · obtain ⟨j, hj⟩ := right.full fuel budget (.shift (2 * mid * r) :: steps) target
      (lo - 2 * mid * r) (hi - 2 * mid * r) (lim - K.arity sT) _ _ (by omega)
      (by omega) (by omega) (by omega) (hits.right mid) (by omega)
    rw [hj]
    exact ⟨K.arity sT + j, rfl⟩
  have hlo : lo < 2 * mid * r := hlu.trans_lt (hu'.trans_le (Nat.mul_le_mul_right r (by omega)))
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt hlast)] at hsplit
  have hR := one_le_leafOverlapCount_right (hi := hi) hr hmid hlo (by omega)
  refine parallel_fallback (P := fun r => ∃ j, r = .hit j) (fun j => ⟨j, rfl⟩)
    (fun h => absurd h (not_le.mpr hlo))
    (right.unrestricted fuel budget (.shift (2 * mid * r) :: steps) target (lo - 2 * mid * r)
      (hi - 2 * mid * r) (lim - K.arity sT) (by omega) (by omega)) fun _ => ?_
  obtain ⟨b, rfl⟩ : ∃ b, budget = b + 1 := ⟨budget - 1, by omega⟩
  exact ⟨b, rfl, left.full fuel b steps target lo _ (K.arity sT) _ _ (by omega) (by omega)
    (min_le_right ..) le_rfl (hits.left mid) (by omega)⟩

-- The truncated search at a parallel pair of two halves of `mid` leaves each.
private theorem SortSearch.parallel_truncated (hD : D.ChildrenEarlier) {r mid par sT sF : ℕ}
    (hr : 0 < r) (hmid : 0 < mid)
    (hparx : D.nodes[par]? = some (.parallel (2 * mid * r) (2 * mid * r) sT sF))
    (left : SortSearch D K sT r mid) (right : SortSearch D K sF r mid) :
    D.PredSearchComplete K par r (2 * mid) := by
  intro fuel budget steps target lo hi lim first last hfuel hlt hle hits hbg
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hT := hD.lt hparx (List.mem_cons_self ..)
  have hF := hD.lt hparx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  by_cases htriv : lim = 0 ∨ hi ≤ lo
  · simp [argPrevPredDesc, htriv]
  simp only [argPrevPredDesc, htriv, ↓reduceIte, hparx]
  rw [max_le_iff, max_le_iff] at hbg
  obtain ⟨hbudget, hpre, hsuf⟩ := hbg
  have hp := (leafOverlapCount_parallel (r := r) (lo := lo) (hi := hi) mid
    (Nat.zero_le first)).ge.trans hpre
  rw [Nat.zero_min, Nat.zero_sub] at hp
  have hs := (leafOverlapCount_suffix (r := r) (lo := lo) (hi := hi) hle).ge.trans hsuf
  split
  · exact left.clipped fuel budget _ (hits.left mid) (by omega) (by omega) (min_le_right ..)
      hbudget (Nat.le_of_add_right_le hp) (Nat.le_of_add_right_le hs)
  refine parallel_fallback (P := (· ≠ .unknown)) (fun _ => by simp) (fun _ => by simp)
    (right.clipped fuel budget (lim - K.arity sT) (hits.right mid) (by omega) (by omega)
      (by omega) hbudget (Nat.le_of_add_left_le hp) (Nat.le_of_add_left_le hs)) fun hlo => ?_
  obtain _ | b := budget
  · omega
  refine ⟨b, rfl, ?_⟩
  by_cases hfirst : first < mid
  · obtain ⟨j, hj⟩ := left.full fuel b steps target lo _ (K.arity sT) _ _ (by omega) (by omega)
      (min_le_right ..) le_rfl (hits.left mid)
      (leafOverlapCount_left_suffix_le hr hmid hlo (by omega) hsuf)
    simp [hj]
  rw [min_eq_right (le_of_not_gt hfirst)] at hp
  exact left.unrestricted fuel b steps target lo _ _ (by omega) (by omega)

-- A parallel pair of two sorters on `mid` leaves each searches as a sorter on `2 * mid` leaves.
private theorem SortSearch.parallel (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {r mid par sT sF : ℕ} (hr : 0 < r) (hmid : 0 < mid)
    (hparx : D.nodes[par]? = some (.parallel (2 * mid * r) (2 * mid * r) sT sF))
    (hFpos : 0 < K.arity sF) (left : SortSearch D K sT r mid) (right : SortSearch D K sF r mid) :
    SortSearch D K par r (2 * mid) :=
  ⟨SortSearch.parallel_unrestricted hD hr hmid hparx left right,
    SortSearch.parallel_full hD hK hr hmid hparx hFpos left right,
    SortSearch.parallel_truncated hD hr hmid hparx left right⟩

-- The sort root `sN` of a level: the identity chains in front of the paired halves `par` of the
-- level below pass the search on to `par`.
private abbrev SortPeel (D : Dag WireExpr SubstExpr F) (K : DagCache) (n r sT sF sN : ℕ) :
    Prop :=
  K.arity sT + K.arity sF ≤ K.arity sN ∧
  ∃ par, D.nodes[par]? = some (.parallel (n * r) (n * r) sT sF) ∧
    ∀ fuel budget steps target lo hi lim, sN < fuel →
      ∃ fuel', par < fuel' ∧
        D.argPrevPredDesc K D.allGates D.nodes.length fuel budget sN steps target lo hi lim =
          if lim = 0 ∨ hi ≤ lo then .miss
          else D.argPrevPredDesc K D.allGates D.nodes.length fuel' budget par steps target lo hi
            (min lim (K.arity sT + K.arity sF))

-- Both sort directions chain the same paired halves `hs`, so we take the two membership proofs
-- separately: the second chain can start in a later state.
private theorem peel_sort_chain (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {n stz mt' r sT sF m' hs sN : ℕ} {start after before finish : DagState WireExpr SubstExpr F}
    (hAGsT : D.allGates.getD sT false = true) (hAGsF : D.allGates.getD sF false = true)
    (hPos : 0 < K.arity sT + K.arity sF)
    (halves : start.buildHalves stz stz n r sT sF = (after, hs)) (halvesIn : after.InDag D)
    (chain : before.buildChain ((n + n) * r) (stz + stz) mt' (n + n) (n + n) r hs m' =
      (finish, sN))
    (hIn : finish.InDag D) : SortPeel D K n r sT sF sN := by
  obtain ⟨_, _, hparx, hwHx, hhsx⟩ := DagState.buildHalves_nodes halves halvesIn
  obtain ⟨_, _, _, _, -, -, hinx, -, hNx⟩ := DagState.buildChain_nodes chain hIn
  have hAGpar := allGates_parallel hD hparx hAGsT hAGsF
  have hAGhs := allGates_comp_right hD hhsx hAGpar
  have hApar : K.arity _ = K.arity sT + K.arity sF := hK.arity_of_getElem? hD hparx
  have hAw : K.arity _ = 0 := hK.arity_of_getElem? hD hwHx
  have hAhs : K.arity hs = K.arity _ + K.arity _ := hK.arity_of_getElem? hD hhsx
  have hAin : K.arity _ = K.arity _ + K.arity _ := hK.arity_of_getElem? hD hinx
  have hAsN : K.arity sN = K.arity _ + K.arity _ := hK.arity_of_getElem? hD hNx
  have hlt1 := hD.lt hNx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hlt2 := hD.lt hinx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hlt3 := hD.lt hhsx (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  refine ⟨by omega, _, hparx, fun fuel budget steps target lo hi lim hfuel => ?_⟩
  obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  refine ⟨fuel, by omega, ?_⟩
  rw [argPrevPredDesc_comp_allGates hNx (allGates_comp_right hD hinx hAGhs)]
  split_ifs with htriv
  · rfl
  rw [argPrevPredDesc_comp_allGates hinx hAGhs, ite_eq_right (by omega),
    argPrevPredDesc_comp_allGates hhsx hAGpar, ite_eq_right (by omega),
    show min (min (min lim (K.arity _)) (K.arity hs)) (K.arity _) =
      min lim (K.arity sT + K.arity sF) by omega]

-- A sort root that passes the search on to a parallel pair of sorters searches as the pair does.
private theorem SortSearch.of_peel (hD : D.ChildrenEarlier) (hK : K.Valid D)
    {n r sT sF sN leaves : ℕ} (hPos : 0 < K.arity sT + K.arity sF)
    (hpeel : SortPeel D K n r sT sF sN)
    (hstep : ∀ par, D.nodes[par]? = some (.parallel (n * r) (n * r) sT sF) →
      SortSearch D K par r leaves) :
    SortSearch D K sN r leaves := by
  obtain ⟨hAge, par, hparx, hp⟩ := hpeel
  have step := hstep par hparx
  have harity : K.arity par = K.arity sT + K.arity sF := hK.arity_of_getElem? hD hparx
  refine ⟨fun fuel budget steps target lo hi lim hfuel hbg => ?_,
    fun fuel budget steps target lo hi lim first last hfuel hlt hle hlim hits hbg => ?_,
    fun fuel budget steps target lo hi lim first last hfuel hlt hle hits hbg => ?_⟩
  all_goals obtain ⟨fuel', hpar, heq⟩ := hp fuel budget steps target lo hi lim hfuel
  · rw [heq]
    split_ifs
    · simp
    · exact step.unrestricted fuel' budget steps target lo hi _ hpar hbg
  · obtain ⟨u, _, _, hlo, hhi, _⟩ := hits first le_rfl hlt
    rw [heq, ite_eq_right (by omega)]
    exact step.full fuel' budget steps target lo hi _ first last hpar hlt hle (by omega) hits hbg
  · rw [heq]
    split_ifs
    · simp
    · exact step.truncated fuel' budget steps target lo hi _ first last hpar hlt hle hits hbg

end Search

/-! ### Sorters of any depth -/

section Sorter

variable [DagCodeFamilyPrev F] {D : Dag WireExpr SubstExpr F} {K : DagCache}

-- A comparator leaf is marked in `Dag.allGates`, lists at most one output for every wire and
-- costs one search step.
private theorem comparator_invariants (hD : D.ChildrenEarlier) {budget k r cmp : ℕ}
    {key : Fin k → Fin r} {asc : Bool}
    (hcmp :
      D.nodes[cmp]? = some (.leaf (r + r) (bitonicSortTraceCircuit.comparator key asc).code)) :
    D.allGates.getD cmp false = true ∧ D.OutPreBound K cmp 1 ∧ D.ArgPrevOk K budget cmp 1 :=
  ⟨allGates_leaf hD hcmp (bitonicSortTraceCircuit.le_of_mem_comparator_code_snd key asc),
    outPreBound_leaf_nodup hcmp (bitonicSortTraceCircuit.nodup_pair_code_snd _ asc),
    argPrevOk_leaf hcmp⟩

-- The induction on the depth: both sort roots of depth `d' + 1` have an argument slot and search
-- as sorters on `2 ^ d'` leaves.
private theorem buildSortTraceAux_sortSearch (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {k r cmpT cmpF : ℕ} {key : Fin k → Fin r} (hr : 0 < r)
    (hcmpT :
      D.nodes[cmpT]? = some (.leaf (r + r) (bitonicSortTraceCircuit.comparator key true).code))
    (hcmpF :
      D.nodes[cmpF]? = some (.leaf (r + r) (bitonicSortTraceCircuit.comparator key false).code)) :
    ∀ d' (st : DagState WireExpr SubstExpr F),
      (DagState.buildSortTraceAux r cmpT cmpF (d' + 1) st).1.InDag D → ∀ b : Bool,
        let roots := (DagState.buildSortTraceAux r cmpT cmpF (d' + 1) st).2.2.2
        let idx := if b then roots.1 else roots.2
        0 < K.arity idx ∧ SortSearch D K idx r (2 ^ d')
  | 0, st, hIn => by
    intro b
    generalize hres : DagState.buildSortTraceAux r cmpT cmpF (0 + 1) st = res at hIn ⊢
    obtain ⟨next, mT, mF, sT, sF⟩ := res
    dsimp only
    obtain ⟨hPos, hP⟩ := buildSortTraceAux_one_predSearchHits hD hK hr hcmpT hcmpF
      (comparator_invariants (K := K) (budget := 0) hD hcmpT).1
      (comparator_invariants (K := K) (budget := 0) hD hcmpF).1
      (fun _ hu => bitonicSortTraceCircuit.mem_argWires_pair_code _ true hu)
      (fun _ hu => bitonicSortTraceCircuit.mem_argWires_pair_code _ false hu) hres hIn
      (i := if b then sT else sF) (by cases b <;> simp)
    refine ⟨hPos, fun fuel budget steps target lo hi lim hfuel _ =>
      (hP lo hi fuel budget steps target lim hfuel).1,
      fun fuel budget steps target lo hi lim first last hfuel hlt hle hlim hits _ => ?_,
      fun fuel budget steps target lo hi lim _ _ hfuel _ _ _ _ =>
        (hP lo hi fuel budget steps target lim hfuel).1⟩
    obtain ⟨u, _, hu2, hlo, hhi, hev⟩ := hits first le_rfl hlt
    rw [pow_zero] at hle
    rw [show first = 0 by omega] at hu2
    exact (hP lo hi fuel budget steps target lim hfuel).2 hlim ⟨u, by omega, hlo, hhi, hev⟩
  | d' + 1, st, hIn => by
    obtain ⟨hAGcT, hPrecT, hArgcT⟩ := comparator_invariants (K := K) (budget := 0) hD hcmpT
    obtain ⟨hAGcF, hPrecF, hArgcF⟩ := comparator_invariants (K := K) (budget := 0) hD hcmpF
    refine DagState.buildSortTraceAux_succ_cases hIn ?_
    clear hIn
    intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
      s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
      s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn hres
    rw [hres]
    clear hres
    dsimp only
    have hInv := buildSortTraceAux_sortRootBudget hD hB hK hAGcT hAGcF hPrecT hPrecF hArgcT hArgcF
      hr0 hIn0
    have hAGsT := hInv.1.allGates (by omega)
    have hAGsF := hInv.2.allGates (by omega)
    have hIH := buildSortTraceAux_sortSearch hD hB hK hr hcmpT hcmpF d' st (by rwa [hr0])
    rw [hr0] at hIH
    obtain ⟨hTpos, hSearchT⟩ := hIH true
    obtain ⟨hFpos, hSearchF⟩ := hIH false
    simp only [↓reduceIte] at hTpos hSearchT
    simp only [↓reduceIte, Bool.false_eq_true] at hFpos hSearchF
    have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := pow_succ' _ _
    have hneq : n * r = 2 * 2 ^ d' * r := by simp [n, hpow]
    intro b
    have peel : SortPeel D K n r sT sF (if b then sT' else sF') := by
      cases b
      · exact peel_sort_chain hD hK hAGsT hAGsF (by omega) hr7 hIn7 hr9 hIn
      · exact peel_sort_chain hD hK hAGsT hAGsF (by omega) hr7 hIn7 hr8 hIn8
    refine ⟨hTpos.trans_le ((Nat.le_add_right _ _).trans peel.1),
      SortSearch.of_peel hD hK (by omega) peel fun par hparx => ?_⟩
    rw [hneq] at hparx
    simpa only [← hpow] using
      SortSearch.parallel hD hK hr (Nat.two_pow_pos d') hparx hFpos hSearchT hSearchF

-- The root of `DagState.buildSortTrace` of depth `d ≥ 1` searches as a sorter on `2 ^ (d - 1)`
-- leaves.
private theorem buildSortTrace_sortSearch (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {k r d : ℕ} {key : Fin k → Fin r} (hr : 0 < r) (hd : 1 ≤ d)
    {st : DagState WireExpr SubstExpr F} (hIn : (st.buildSortTrace key d).1.InDag D) :
    SortSearch D K (st.buildSortTrace key d).2 r (2 ^ (d - 1)) := by
  dsimp only [DagState.buildSortTrace] at hIn ⊢
  have hIn2 : (st.push _ |>.1.push _).1.InDag D :=
    ((PureBuilder.buildSortTraceAux r _ _ d).extends _).inDag hIn
  peel_pushes hIn2 => [hcmpT, hcmpF]
  obtain _ | d' := d
  · omega
  exact (buildSortTraceAux_sortSearch hD hB hK hr hcmpT hcmpF d' _ hIn true).2

/-- **Search budgets at the root of a traced sorter.** Let `D` have its children before their
parents and bounded wires, and let `K` be a valid cache for it. If the state after
`DagState.buildSortTrace` of depth `d` sits in `D`, then its root meets `Dag.SortRootBudget` at
depth `d` for every fallback budget. -/
theorem buildSortTrace_sortRootBudget (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget k r d : ℕ} {key : Fin k → Fin r}
    {st : DagState WireExpr SubstExpr F} (hIn : (st.buildSortTrace key d).1.InDag D) :
    D.SortRootBudget K budget d (st.buildSortTrace key d).2 := by
  dsimp only [DagState.buildSortTrace] at hIn ⊢
  have hIn2 : (st.push _ |>.1.push _).1.InDag D :=
    ((PureBuilder.buildSortTraceAux r _ _ d).extends _).inDag hIn
  peel_pushes hIn2 => [hcmpT, hcmpF]
  obtain ⟨hAGcT, hPrecT, hArgcT⟩ := comparator_invariants (K := K) (budget := budget) hD hcmpT
  obtain ⟨hAGcF, hPrecF, hArgcF⟩ := comparator_invariants (K := K) (budget := budget) hD hcmpF
  exact (buildSortTraceAux_sortRootBudget hD hB hK hAGcT hAGcF hPrecT hPrecF hArgcT hArgcF rfl
    hIn).1

/-- **Complete search at the root of a traced sorter.** Let `D` have its children before their
parents and bounded wires, let `K` be a valid cache for it, and let `1 ≤ d`. If the state after
`DagState.buildSortTrace` of depth `d` on records of `r` wires sits in `D`, then the search at its
root meets `Dag.PredSearchComplete` for its `2 ^ (d - 1)` comparator leaves. -/
theorem buildSortTrace_predSearchComplete (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {k r d : ℕ} {key : Fin k → Fin r} (hd : 1 ≤ d)
    {st : DagState WireExpr SubstExpr F} (hIn : (st.buildSortTrace key d).1.InDag D) :
    D.PredSearchComplete K (st.buildSortTrace key d).2 r (2 ^ (d - 1)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro _ _ _ _ _ _ _ qHitLo _ _ hqlt _ hhit _
    obtain ⟨u, -, hu, -⟩ := hhit qHitLo le_rfl hqlt
    simp at hu
  exact (buildSortTrace_sortSearch hD hB hK hr hd hIn).truncated

/-- **Unrestricted search at the root of a traced sorter.** Let `D` have its children before their
parents and bounded wires, let `K` be a valid cache for it, and let `1 ≤ d`. If the state after
`DagState.buildSortTrace` of depth `d` on records of `r > 0` wires sits in `D`, then the search at
its root meets `Dag.PredSearchUnrestricted` for its `2 ^ (d - 1)` comparator leaves. -/
theorem buildSortTrace_predSearchUnrestricted (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {k r d : ℕ} {key : Fin k → Fin r} (hr : 0 < r) (hd : 1 ≤ d)
    {st : DagState WireExpr SubstExpr F} (hIn : (st.buildSortTrace key d).1.InDag D) :
    D.PredSearchUnrestricted K (st.buildSortTrace key d).2 r (2 ^ (d - 1)) :=
  (buildSortTrace_sortSearch hD hB hK hr hd hIn).unrestricted

end Sorter

end Cslib.Circuits.Boolean.Dag
