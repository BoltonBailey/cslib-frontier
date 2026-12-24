/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredSearch
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder

/-!
# Predicate search at the roots of a traced sorter of depth one

`Dag.argPrevPredDesc` searches the argument slots of a node for the last one that reads an input
wire satisfying a predicate, and answers `unknown` when its fuel or its fallback budget runs out.
This file shows that at the two sort roots of `DagState.buildSortTraceAux` of depth one, the
search never answers `unknown`, whatever its budget, and finds a slot whenever some input wire in
the searched interval satisfies the predicate.

At depth one the sorter is one comparator layer, chained twice with identity wirings. Every
composition in it either has an earlier part whose outputs are all gates, where the search goes to
that earlier part only (`Dag.argPrevPredDesc_comp_allGates`), or an earlier part without argument
slots that passes its outputs through, where the search goes to the later part only. So the search
reaches the single comparator, which reads every input wire, without spending its budget.

## Main definitions

* `Dag.PredSearchHits D K w i lo hi`: the search at node `i` over `[lo, hi)` never answers
  `unknown`, and it hits when its cutoff is at least the argument count of `i` and some input wire
  below `w` in `[lo, hi)` satisfies the predicate.

## Main results

* `Dag.buildSortTraceAux_one_predSearchHits`: at both sort roots of the traced sorter of depth one,
  built from two leaf comparators that read every input wire and are marked in `Dag.allGates`,
  the search over every interval meets `Dag.PredSearchHits` for the input wires below `r + r`.
-/

public section

namespace Cslib.Circuits.Boolean.Dag

open Circuit WireExpr
open scoped DagState

variable {F : Type*} [DagCodeFamily F]

/-! ### Identity wirings -/

/-- Pairing two copies of the identity wiring `id0` of width `r` with the trivial collection
`DagSort.collectExpr 0 0 1 r` gives the identity code of width `2 * r`. -/
theorem buildHalves_id_code {S : Type*} [DagSubstMap S] {D : Dag WireExpr S F}
    (hD : D.ChildrenEarlier) {r id0 : ℕ} (hid0x : D.nodes[id0]? = some (.wire r r idE))
    {st s : DagState WireExpr S F} {hs : ℕ} (h : st.buildHalves 0 0 1 r id0 id0 = (s, hs))
    (hIn : s.InDag D) :
    D.code hs = ([], List.range (2 * r)) := by
  have hidWire : (DagWireMap.wire idE : ℕ → ℕ) = _root_.id :=
    funext fun x => by simp [idE, WireExpr.eval_affine]
  have hIdCode : D.code id0 = ([], List.range r) := by
    rw [hD.code_eq hid0x]
    simp [DagNode.eval, hidWire]
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildHalves] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x]
  have hpar : D.code (st.push (.parallel (1 * r) (1 * r) id0 id0)).2 =
      ([], List.range (2 * r)) := by
    rw [hD.code_eq h1x]
    simp only [DagNode.eval, hIdCode, Nat.one_mul, parallelCode_eq_shift, appendCode,
      Circuit.appendCode, shiftCode, List.map_nil, List.nil_append, List.length_nil,
      shiftCodeWire_zero, List.map_id, Prod.mk.injEq, true_and]
    rw [show 2 * r = r + r by omega, List.range_add]
    congr 1
    · conv_rhs => rw [← List.map_id (List.range r)]
      exact List.map_congr_left fun j hj => by simp [shiftCodeWire, List.mem_range.mp hj]
    · exact List.map_congr_left fun j _ => by simp [shiftCodeWire, Nat.add_comm]
  have collectWire : (DagWireMap.wire (DagSort.collectExpr 0 0 1 r) : ℕ → ℕ) = _root_.id :=
    funext fun j => by
      simp only [WireExpr.wire_eq_eval, DagSort.collectExpr, WireExpr.eval, Nat.mod_zero, id_eq]
      split_ifs <;> omega
  rw [hD.code_eq h3x, DagNode.eval, hD.code_eq h2x, hpar]
  simp only [DagNode.eval, collectWire, List.map_id]
  exact compCode_range_left _ _ _ (by simp)

/-! ### One search step at a composition -/

variable [DagCodeFamilySums F]

-- At a composition whose earlier part `c` has no argument slots and is not marked, the search
-- traces the predicate through the outputs of `c` into the later part `d`.
private theorem argPrevPredDesc_comp_arity_zero {D : Dag WireExpr SubstExpr F} {K : DagCache}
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
  have hIn' : (DagState.buildSortTraceAux r cmpT cmpF (0 + 1) st).1.InDag D := by
    rw [show 0 + 1 = 1 from rfl, h]
    exact hIn
  refine DagState.buildSortTraceAux_succ_cases hIn' ?_
  intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
    s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
    s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn9 hres
  have hroots := h.symm.trans hres
  simp only [Prod.mk.injEq] at hroots
  obtain ⟨-, -, -, rfl, rfl⟩ := hroots
  rcases hp : st.push (.wire r r idE) with ⟨s, id0⟩
  simp only [DagState.buildSortTraceAux, hp, Prod.mk.injEq] at hr0
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr0
  obtain ⟨-, hid0x⟩ := hIn0.of_push hp
  rcases hroot with rfl | rfl
  · exact sortRoot_one_predSearchHits hD hK hr hcmpT hAGcT hreadT hid0x hr1 hIn1 hr3 hIn3 hr5 hIn5
      hr7 hIn7 hr8 hIn8
  · exact sortRoot_one_predSearchHits hD hK hr hcmpF hAGcF hreadF hid0x hr2 hIn2 hr4 hIn4 hr6 hIn6
      hr7 hIn7 hr9 hIn9

end Cslib.Circuits.Boolean.Dag
