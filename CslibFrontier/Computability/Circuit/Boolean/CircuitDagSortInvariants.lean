/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSearchBudget
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutPreBound
import CslibFrontier.Computability.Circuit.Boolean.CompareSwapCode

/-!
# Search budgets at the roots of a traced bitonic sorter and of its reversal

`DagState.buildSortTraceAux` appends the traced bitonic merges and sorts of depth `d` to a circuit
DAG, from two comparator nodes, by comparator layers, paired halves and chains. This file bounds,
at the four roots it returns, the number of outputs that `Dag.outPreimagesDesc` lists for a wire
(`Dag.OutPreBound`) and the cost of the previous argument slot search `Dag.argPrevDesc`
(`Dag.ArgPrevOk`, `Dag.InputArgPrevOk`). It bounds the same at the root of the reversal
`DagState.buildUnsort`, built from a switch node by reversed layers, paired halves and chains.

* Every wiring in these steps is injective on its outputs (`DagSort.injOn_eval_gatherExpr`,
  `DagSort.injOn_eval_layerScatterExpr`, `DagSort.injective_eval_collectExpr`, or the identity,
  and in the reversal `DagSort.injOn_eval_unlayerGatherExpr`, `DagSort.injOn_eval_scatterExpr`
  and `DagSort.strictMono_selectExpr`), so every step lists at most one output for every wire
  when its children do.
* When the comparators are marked in `Dag.allGates`, so are the layers, and from depth one on so
  are the merge and sort roots. At a composition whose earlier code is marked, an input wire is
  never searched in the later code (`Dag.inputArgPrevOk_comp_allGates`).
* Each level adds a constant number of steps to the search, so its cost grows linearly in `d`.
* In the reversal, the two halves of a paired step select disjoint wires
  (`DagSort.preimages_selectExpr_eq_nil_or`), and so do the two halves of a chain
  (`Dag.code_unchain_disj`), so each wire is output by one half only. A reversed sort chains the
  reversed sort below it with a reversed merge, so its cost grows quadratically in `d`.

## Main definitions

* `Dag.SortRootBudget`: the bounds at a sort root of depth `d`. It lists at most one output for
  every wire, its search costs `max 1 (25 * d)` steps and `18 + 4 * d` for input wires, and from
  depth one on it is marked in `Dag.allGates`.

## Main results

* `Dag.buildSortTraceAux_sortRootBudget`: let `D` have its children before their parents and
  bounded wires, and let the cache `K` be valid for `D`. If the comparators are marked in
  `Dag.allGates`, list at most one output for every wire and cost one search step, and the state
  after the traced sorter of depth `d` sits in `D`, then both sort roots meet
  `Dag.SortRootBudget` at depth `d`.
* `Dag.buildUnsort_outPreBound_argPrevOk`: under the same conditions on `D` and `K`, if the state
  after the reversed traced sorter `DagState.buildUnsort` of depth `d` sits in `D`, then its root
  lists at most one output for every wire and its search costs `1 + 22 * d + 9 * d * d` steps.
-/

public section

namespace Cslib.Circuits.Boolean.Dag

open WireExpr
open scoped DagState

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]
  {D : Dag WireExpr SubstExpr F} {K : DagCache}

/-! ### Nodes with bound one -/

private theorem outPreBound_idE {i n m : ℕ} (hx : D.nodes[i]? = some (.wire n m idE)) :
    D.OutPreBound K i 1 :=
  outPreBound_wire_inj hx fun _ _ _ _ h => by simpa using h

private theorem outPreBound_comp_one (hD : D.ChildrenEarlier) {i n d c : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hc : D.OutPreBound K c 1) (hd : D.OutPreBound K d 1) : D.OutPreBound K i 1 := by
  simpa using outPreBound_comp hD hx hc hd

private theorem outPreBound_parallel_one (hD : D.ChildrenEarlier) {i n p a b : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (ha : D.OutPreBound K a 1) (hb : D.OutPreBound K b 1) : D.OutPreBound K i 1 := by
  simpa using outPreBound_parallel hD hx ha hb

private theorem argPrevOk_comp_one (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget i n d c Cc Cd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hPc : D.OutPreBound K c 1)
    (hAc : D.ArgPrevOk K budget c Cc) (hAd : D.ArgPrevOk K budget d Cd) :
    D.ArgPrevOk K budget i (1 + Cc + Cd) :=
  (argPrevOk_comp_outPre hD hB hK hx hPc hAc hAd hAd.toInput).mono (by omega)

-- A bound on the output preimages of `c` says that `Dag.outPreimagesDesc` answers at `c`.
private theorem exists_outPreimagesDesc {c n B : ℕ} (hPc : D.OutPreBound K c B) :
    ∀ fuel w, c < fuel → fuel ≤ D.nodes.length → w < n →
      ∃ os, D.outPreimagesDesc K D.allGates fuel c w = some os :=
  fun fuel w hf hfn _ => (hPc fuel w hf hfn).imp fun _ h => h.1

/-! ### Layers, paired halves and chains -/

-- A comparator layer or its reverse: copies of the marked node `sub` between two wirings `fG` and
-- `fW`, each injective on its outputs.
private theorem layer_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {budget nIn nG wIn k sub nW nOut g rep inner w idx : ℕ} {fG fW : WireExpr}
    (h1x : D.nodes[g]? = some (.wire nIn nG fG)) (h2x : D.nodes[rep]? = some (.replicate wIn k sub))
    (h3x : D.nodes[inner]? = some (.comp nIn rep g)) (h4x : D.nodes[w]? = some (.wire nW nOut fW))
    (h5x : D.nodes[idx]? = some (.comp nIn w inner))
    (hinjG : Set.InjOn fG.eval (Set.Iio nG)) (hinjW : Set.InjOn fW.eval (Set.Iio nOut))
    (hAGsub : D.allGates.getD sub false = true) (hPreSub : D.OutPreBound K sub 1)
    (hArgSub : D.ArgPrevOk K budget sub 1) :
    D.allGates.getD idx false = true ∧ D.OutPreBound K idx 1 ∧
      D.ArgPrevOk K budget idx 6 ∧ D.InputArgPrevOk K budget idx 5 := by
  have hAGinner := allGates_comp_left hD h3x (allGates_replicate hD h2x hAGsub)
  have hPreInner := outPreBound_comp_allGates hD h3x (allGates_replicate hD h2x hAGsub)
    (outPreBound_replicate hD h2x hPreSub)
  have hArgInner := argPrevOk_comp_one hD hB hK h3x (outPreBound_wire_inj h1x hinjG)
    (argPrevOk_wire h1x) (argPrevOk_replicate hD h2x hArgSub)
  exact ⟨allGates_comp_right hD h5x hAGinner,
    outPreBound_comp_one hD h5x hPreInner (outPreBound_wire_inj h4x hinjW),
    (argPrevOk_comp_one hD hB hK h5x hPreInner hArgInner (argPrevOk_wire h4x)).mono (by omega),
    (inputArgPrevOk_comp_allGates hD hB hK h5x hAGinner (exists_outPreimagesDesc hPreInner)
      hArgInner.toInput).mono (by omega)⟩

private theorem buildLayer_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget r n cmp idx : ℕ} {st s : DagState WireExpr SubstExpr F}
    (h : st.buildLayer r n cmp = (s, idx)) (hIn : s.InDag D)
    (hAGcmp : D.allGates.getD cmp false = true) (hPreCmp : D.OutPreBound K cmp 1)
    (hArgCmp : D.ArgPrevOk K budget cmp 1) :
    D.allGates.getD idx false = true ∧ D.OutPreBound K idx 1 ∧
      D.ArgPrevOk K budget idx 6 ∧ D.InputArgPrevOk K budget idx 5 := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildLayer] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  exact layer_invariants hD hB hK h1x h2x h3x h4x h5x (DagSort.injOn_eval_gatherExpr n r)
    (DagSort.injOn_eval_layerScatterExpr n r) hAGcmp hPreCmp hArgCmp

private theorem buildHalves_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget a b n r l rt Cl Crt idx : ℕ} {st s : DagState WireExpr SubstExpr F}
    (h : st.buildHalves a b n r l rt = (s, idx)) (hIn : s.InDag D)
    (hPrel : D.OutPreBound K l 1) (hPrer : D.OutPreBound K rt 1)
    (hArgl : D.ArgPrevOk K budget l Cl) (hArgr : D.ArgPrevOk K budget rt Crt) :
    D.OutPreBound K idx 1 ∧ D.ArgPrevOk K budget idx (3 + max Cl Crt) ∧
      (D.allGates.getD l false = true → D.allGates.getD rt false = true → ∀ {ClIn CrtIn},
        D.InputArgPrevOk K budget l ClIn → D.InputArgPrevOk K budget rt CrtIn →
        D.allGates.getD idx false = true ∧
          D.InputArgPrevOk K budget idx (2 + max ClIn CrtIn)) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildHalves] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x]
  have hPrePar := outPreBound_parallel_one hD h1x hPrel hPrer
  have hArgPar := argPrevOk_parallel hD h1x hArgl hArgr
  refine ⟨outPreBound_comp_one hD h3x hPrePar
      (outPreBound_wire_inj h2x fun _ _ _ _ heq => DagSort.injective_eval_collectExpr a b n r heq),
    (argPrevOk_comp_one hD hB hK h3x hPrePar hArgPar (argPrevOk_wire h2x)).mono (by omega),
    fun hAGl hAGr _ _ hInl hInr => ?_⟩
  obtain ⟨hlIn, hrIn⟩ := hB.parallel _ _ _ _ _ h1x
  have hAGpar := allGates_parallel hD h1x hAGl hAGr
  exact ⟨allGates_comp_right hD h3x hAGpar,
    (inputArgPrevOk_comp_allGates hD hB hK h3x hAGpar (exists_outPreimagesDesc hPrePar)
      (inputArgPrevOk_parallel hD h1x hlIn hrIn hInl hInr)).mono (by omega)⟩

/-- Let `fst` and `snd` list at most one output for every wire, let their searches cost `Cf` and
`Cs` steps, and let the input wires of `snd` cost `CsIn` steps. Their chain lists at most one
output for every wire and its search costs `5 + max Cs (CsIn + Cf)` steps. It is marked in
`Dag.allGates` when `fst` is, or when its control block is empty and `snd` is. Its input wires cost
two steps more than those of `fst` when `fst` is marked. -/
private theorem buildChain_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget input a b n m r fst snd Cf Cs CsIn idx : ℕ}
    {st s : DagState WireExpr SubstExpr F}
    (h : st.buildChain input a b n m r fst snd = (s, idx)) (hIn : s.InDag D)
    (hAG : D.allGates.getD fst false = true ∨ a = 0 ∧ D.allGates.getD snd false = true)
    (hPref : D.OutPreBound K fst 1) (hPres : D.OutPreBound K snd 1)
    (hArgf : D.ArgPrevOk K budget fst Cf) (hArgs : D.ArgPrevOk K budget snd Cs)
    (hIns : D.InputArgPrevOk K budget snd CsIn) :
    D.allGates.getD idx false = true ∧ D.OutPreBound K idx 1 ∧
      D.ArgPrevOk K budget idx (5 + max Cs (CsIn + Cf)) ∧
      (D.allGates.getD fst false = true → ∀ {CfIn}, D.InputArgPrevOk K budget fst CfIn →
        D.InputArgPrevOk K budget idx (2 + CfIn)) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  dsimp only [DagState.buildChain] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  obtain ⟨hidIn, hsndIn⟩ := hB.parallel _ _ _ _ _ h2x
  have hAGinner : D.allGates.getD _ false = true :=
    hAG.elim (allGates_comp_right hD h3x) fun ⟨ha, hAGs⟩ =>
      allGates_comp_left hD h3x (allGates_parallel hD h2x
        ((hD.allGates_eq h1x).trans (by simp [DagNode.allGatesStep, ha])) hAGs)
  have hPreInner := outPreBound_comp_one hD h3x hPref
    (outPreBound_parallel_one hD h2x (outPreBound_idE h1x) hPres)
  have hArgId := argPrevOk_wire (K := K) (budget := budget) h1x
  have hArgInner := argPrevOk_comp_outPre hD hB hK h3x hPref hArgf
    (argPrevOk_parallel hD h2x hArgId hArgs)
    (inputArgPrevOk_parallel hD h2x hidIn hsndIn hArgId.toInput hIns)
  refine ⟨allGates_comp_right hD h5x hAGinner,
    outPreBound_comp_one hD h5x hPreInner (outPreBound_idE h4x),
    (argPrevOk_comp_one hD hB hK h5x hPreInner hArgInner (argPrevOk_wire h4x)).mono (by omega),
    fun hAGf _ hInf => ?_⟩
  exact (inputArgPrevOk_comp_allGates hD hB hK h5x hAGinner (exists_outPreimagesDesc hPreInner)
    (inputArgPrevOk_comp_allGates hD hB hK h3x hAGf (exists_outPreimagesDesc hPref)
      hInf)).mono (by omega)

/-! ### Traced merges and sorts -/

-- One merge level: a comparator layer, the paired halves of the merge below, and their chain.
private theorem merge_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget r n mt cmp l m hm m' cM : ℕ}
    {sa sb sc sd se sf : DagState WireExpr SubstExpr F}
    (hAGc : D.allGates.getD cmp false = true) (hPrec : D.OutPreBound K cmp 1)
    (hArgc : D.ArgPrevOk K budget cmp 1)
    (hPm : D.OutPreBound K m 1) (hAm : D.ArgPrevOk K budget m cM)
    (hL : sa.buildLayer r n cmp = (sb, l)) (hLIn : sb.InDag D)
    (hH : sc.buildHalves mt mt n r m m = (sd, hm)) (hHIn : sd.InDag D)
    (hC : se.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r l hm = (sf, m'))
    (hCIn : sf.InDag D) :
    D.allGates.getD m' false = true ∧ D.OutPreBound K m' 1 ∧
      D.ArgPrevOk K budget m' (14 + cM) ∧ D.InputArgPrevOk K budget m' 7 := by
  have hLv := buildLayer_invariants hD hB hK hL hLIn hAGc hPrec hArgc
  have hHv := buildHalves_invariants hD hB hK hH hHIn hPm hPm hAm hAm
  have hCv := buildChain_invariants hD hB hK hC hCIn (.inl hLv.1) hLv.2.1 hHv.1 hLv.2.2.1
    hHv.2.1 hHv.2.1.toInput
  exact ⟨hCv.1, hCv.2.1, hCv.2.2.1.mono (by omega), (hCv.2.2.2 hLv.1 hLv.2.2.2).mono (by omega)⟩

-- One sort level: the chain of the paired halves of the sorts `sT` and `sF` of depth `d` with a
-- merge root. At depth zero the sorts have no controls, and above it they are marked.
private theorem sortChain_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget r d n a b p sT sF hs m x : ℕ}
    {sa sb sc sd : DagState WireExpr SubstExpr F}
    (hPsT : D.OutPreBound K sT 1) (hPsF : D.OutPreBound K sF 1)
    (hAsT : D.ArgPrevOk K budget sT (1 + 25 * d)) (hAsF : D.ArgPrevOk K budget sF (1 + 25 * d))
    (hLow : d = 0 ∧ a = 0 ∨ D.allGates.getD sT false = true ∧ D.allGates.getD sF false = true ∧
      D.InputArgPrevOk K budget sT (18 + 4 * d) ∧ D.InputArgPrevOk K budget sF (18 + 4 * d))
    (hH : sa.buildHalves p p n r sT sF = (sb, hs)) (hHIn : sb.InDag D)
    (hm : D.allGates.getD m false = true ∧ D.OutPreBound K m 1 ∧
      D.ArgPrevOk K budget m (15 + 17 * d) ∧ D.InputArgPrevOk K budget m 7)
    (hC : sc.buildChain ((n + n) * r) a b (n + n) (n + n) r hs m = (sd, x)) (hCIn : sd.InDag D) :
    D.allGates.getD x false = true ∧ D.OutPreBound K x 1 ∧
      D.ArgPrevOk K budget x (25 * (d + 1)) ∧ D.InputArgPrevOk K budget x (18 + 4 * (d + 1)) := by
  have hHS := buildHalves_invariants hD hB hK hH hHIn hPsT hPsF hAsT hAsF
  have hCv := buildChain_invariants hD hB hK hC hCIn
    (hLow.symm.imp (fun h => (hHS.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2).1) fun h => ⟨h.2, hm.1⟩)
    hHS.1 hm.2.1 hHS.2.1 hm.2.2.1 hm.2.2.2
  refine ⟨hCv.1, hCv.2.1, hCv.2.2.1.mono (by omega), ?_⟩
  rcases hLow with ⟨rfl, -⟩ | ⟨hAGsT, hAGsF, hIsT, hIsF⟩
  · exact hCv.2.2.1.toInput.mono (by omega)
  have hHSi := hHS.2.2 hAGsT hAGsF hIsT hIsF
  exact (hCv.2.2.2 hHSi.1 hHSi.2).mono (by omega)

-- The induction behind `buildSortTraceAux_sortRootBudget`, over the merge and sort roots. From
-- depth one on the sorts are marked and their input wires cost `18 + 4 * d` steps.
private theorem buildSortTraceAux_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget r cmpT cmpF : ℕ}
    (hAGcT : D.allGates.getD cmpT false = true) (hAGcF : D.allGates.getD cmpF false = true)
    (hPrecT : D.OutPreBound K cmpT 1) (hPrecF : D.OutPreBound K cmpF 1)
    (hArgcT : D.ArgPrevOk K budget cmpT 1) (hArgcF : D.ArgPrevOk K budget cmpF 1) :
    ∀ d (st : DagState WireExpr SubstExpr F),
      (DagState.buildSortTraceAux r cmpT cmpF d st).1.InDag D →
      let (_, mergeT, mergeF, sortT, sortF) := DagState.buildSortTraceAux r cmpT cmpF d st
      D.OutPreBound K mergeT 1 ∧ D.OutPreBound K mergeF 1 ∧
        D.OutPreBound K sortT 1 ∧ D.OutPreBound K sortF 1 ∧
        D.ArgPrevOk K budget mergeT (max 1 (17 * d)) ∧
        D.ArgPrevOk K budget mergeF (max 1 (17 * d)) ∧
        D.ArgPrevOk K budget sortT (max 1 (25 * d)) ∧
        D.ArgPrevOk K budget sortF (max 1 (25 * d)) ∧
        (d = 0 ∨ D.allGates.getD sortT false = true ∧ D.allGates.getD sortF false = true ∧
          D.InputArgPrevOk K budget sortT (18 + 4 * d) ∧
          D.InputArgPrevOk K budget sortF (18 + 4 * d))
  | 0, st, hIn => by
    dsimp only [DagState.buildSortTraceAux] at hIn ⊢
    peel_pushes hIn => [h0x]
    have hPre0 : D.OutPreBound K _ 1 := outPreBound_idE h0x
    have hArg0 : D.ArgPrevOk K budget _ 1 := argPrevOk_wire h0x
    exact ⟨hPre0, hPre0, hPre0, hPre0, hArg0, hArg0, hArg0, hArg0, .inl rfl⟩
  | d + 1, st, hIn => by
    refine DagState.buildSortTraceAux_succ_cases hIn ?_
    clear hIn
    intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
      s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
      s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn hres
    rw [hres]
    clear hres
    dsimp only
    have hIH := buildSortTraceAux_invariants hD hB hK hAGcT hAGcF hPrecT hPrecF hArgcT hArgcF d st
      (by rwa [hr0])
    rw [hr0] at hIH
    obtain ⟨hPmT, hPmF, hPsT, hPsF, hAmT, hAmF, hAsT, hAsF, hLow⟩ := hIH
    -- At depth zero the sorts have no controls.
    replace hLow : d = 0 ∧ stz + stz = 0 ∨ _ :=
      hLow.imp_left fun hd => ⟨hd, by simp [stz, hd, BitonicSort.sortTraceSize]⟩
    have hMT' := merge_invariants hD hB hK hAGcT hPrecT hArgcT hPmT hAmT
      hr1 hIn1 hr3 hIn3 hr5 hIn5
    have hMF' := merge_invariants hD hB hK hAGcF hPrecF hArgcF hPmF hAmF
      hr2 hIn2 hr4 hIn4 hr6 hIn6
    have hST' := sortChain_invariants hD hB hK hPsT hPsF (hAsT.mono (by omega))
      (hAsF.mono (by omega)) hLow hr7 hIn7
      ⟨hMT'.1, hMT'.2.1, hMT'.2.2.1.mono (by omega), hMT'.2.2.2⟩ hr8 hIn8
    have hSF' := sortChain_invariants hD hB hK hPsT hPsF (hAsT.mono (by omega))
      (hAsF.mono (by omega)) hLow hr7 hIn7
      ⟨hMF'.1, hMF'.2.1, hMF'.2.2.1.mono (by omega), hMF'.2.2.2⟩ hr9 hIn
    exact ⟨hMT'.2.1, hMF'.2.1, hST'.2.1, hSF'.2.1, hMT'.2.2.1.mono (by omega),
      hMF'.2.2.1.mono (by omega), hST'.2.2.1.mono (by omega), hSF'.2.2.1.mono (by omega),
      .inr ⟨hST'.1, hSF'.1, hST'.2.2.2, hSF'.2.2.2⟩⟩

/-- The search budget at a sort root `i` of depth `d` with fallback budget `budget`. -/
structure SortRootBudget (D : Dag WireExpr SubstExpr F) (K : DagCache) (budget d i : ℕ) :
    Prop where
  /-- `Dag.outPreimagesDesc` lists at most one output of `i` for every wire. -/
  outPreBound : D.OutPreBound K i 1
  /-- The previous argument slot search at `i` costs `25 * d` steps, and at least one. -/
  argPrevOk : D.ArgPrevOk K budget i (max 1 (25 * d))
  /-- The previous argument slot search at `i` costs `18 + 4 * d` steps for input wires. -/
  inputArgPrevOk : D.InputArgPrevOk K budget i (18 + 4 * d)
  /-- From depth one on, `i` is marked in `Dag.allGates`. -/
  allGates : 1 ≤ d → D.allGates.getD i false = true

/-- **Search budgets at the roots of a traced sorter.** Let `D` have its children before their
parents and bounded wires, and let `K` be a valid cache for it. Let the comparator nodes `cmpT` and
`cmpF` be marked in `Dag.allGates`, list at most one output for every wire, and cost one search
step with fallback budget `budget`. If `DagState.buildSortTraceAux` of depth `d` returns the state
`next` and the roots `mergeT`, `mergeF`, `sortT` and `sortF`, and `next` sits in `D`, then `sortT`
and `sortF` meet `Dag.SortRootBudget` at depth `d`. -/
theorem buildSortTraceAux_sortRootBudget (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget r cmpT cmpF : ℕ}
    (hAGcT : D.allGates.getD cmpT false = true) (hAGcF : D.allGates.getD cmpF false = true)
    (hPrecT : D.OutPreBound K cmpT 1) (hPrecF : D.OutPreBound K cmpF 1)
    (hArgcT : D.ArgPrevOk K budget cmpT 1) (hArgcF : D.ArgPrevOk K budget cmpF 1)
    {d mergeT mergeF sortT sortF : ℕ} {st next : DagState WireExpr SubstExpr F}
    (h : DagState.buildSortTraceAux r cmpT cmpF d st = (next, mergeT, mergeF, sortT, sortF))
    (hIn : next.InDag D) :
    D.SortRootBudget K budget d sortT ∧ D.SortRootBudget K budget d sortF := by
  have hInv := buildSortTraceAux_invariants hD hB hK hAGcT hAGcF hPrecT hPrecF hArgcT hArgcF d st
    (by rwa [h])
  rw [h] at hInv
  obtain ⟨-, -, hPT, hPF, -, -, hAT, hAF, hLow⟩ := hInv
  rcases hLow with rfl | ⟨hGT, hGF, hIT, hIF⟩
  · exact ⟨⟨hPT, hAT, hAT.toInput.mono (by omega), fun hd => by omega⟩,
      ⟨hPF, hAF, hAF.toInput.mono (by omega), fun hd => by omega⟩⟩
  exact ⟨⟨hPT, hAT, hIT, fun _ => hGT⟩, ⟨hPF, hAF, hIF, fun _ => hGF⟩⟩

/-! ### Reversed layers, paired halves and chains -/

private theorem outPreBound_selectExpr {i inp m a t r α β : ℕ}
    (hx : D.nodes[i]? = some (.wire inp m (DagSort.selectExpr a t r α β))) (hle : α + a ≤ t) :
    D.OutPreBound K i 1 :=
  outPreBound_wire_inj hx fun _ _ _ _ heq => (DagSort.strictMono_selectExpr hle).injective heq

omit [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
/-- The two halves of a reversed chain `DagState.buildUnchain` never output the same input wire.
Let `w` be the identity wiring onto the first `a` control pairs, and let `sc` compose a code after
the selection of the last `b` control pairs and the records. Then for every input wire, `w` or
`sc` has no output carrying it. -/
theorem code_unchain_disj (hD : D.ChildrenEarlier) {inp a b r m w sel snd sc : ℕ}
    (h1x : D.nodes[w]? = some (.wire inp (a * 2) idE))
    (h2x : D.nodes[sel]? = some (.wire inp m (DagSort.selectExpr b (a + b) r a 0)))
    (h3x : D.nodes[sc]? = some (.comp inp snd sel)) :
    ∀ x < inp, (∀ o : ℕ, (D.code w).2[o]? ≠ some x) ∨ (∀ o : ℕ, (D.code sc).2[o]? ≠ some x) := by
  intro x hx
  by_cases hlt : x < a * 2
  · refine .inr (code_comp_wire_ne hD h3x h2x hx (List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_))
    have h := WireExpr.mem_preimages.1 hy
    rw [DagSort.eval_selectExpr] at h
    split_ifs at h <;> omega
  · refine .inl fun o ho => ?_
    rw [hD.code_eq h1x] at ho
    simp only [DagNode.eval, getElem?_map_range] at ho
    split_ifs at ho
    simp only [WireExpr.wire_eq_eval, idE, WireExpr.eval, Option.some.injEq] at ho
    omega

private theorem buildUnlayer_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget r n sw : ℕ} {st : DagState WireExpr SubstExpr F}
    (hIn : (st.buildUnlayer r n sw).1.InDag D)
    (hAGsw : D.allGates.getD sw false = true) (hPreSw : D.OutPreBound K sw 1)
    (hArgSw : D.ArgPrevOk K budget sw 1) :
    D.OutPreBound K (st.buildUnlayer r n sw).2 1 ∧
      D.ArgPrevOk K budget (st.buildUnlayer r n sw).2 6 := by
  dsimp only [DagState.buildUnlayer] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  obtain ⟨-, hPre, hArg, -⟩ := layer_invariants hD hB hK h1x h2x h3x h4x h5x
    (DagSort.injOn_eval_unlayerGatherExpr n r) (DagSort.injOn_eval_scatterExpr n r) hAGsw hPreSw
    hArgSw
  exact ⟨hPre, hArg⟩

private theorem buildUnhalves_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget a b n r l rt Cl Crt : ℕ} {st : DagState WireExpr SubstExpr F}
    (hIn : (st.buildUnhalves a b n r l rt).1.InDag D)
    (hPrel : D.OutPreBound K l 1) (hPrer : D.OutPreBound K rt 1)
    (hArgl : D.ArgPrevOk K budget l Cl) (hArgr : D.ArgPrevOk K budget rt Crt) :
    D.OutPreBound K (st.buildUnhalves a b n r l rt).2 1 ∧
      D.ArgPrevOk K budget (st.buildUnhalves a b n r l rt).2 (7 + max Cl Crt) := by
  dsimp only [DagState.buildUnhalves] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x]
  have hdisj (x : ℕ) (_ : x < (a + b) * 2 + (n + n) * r) :=
    DagSort.preimages_selectExpr_eq_nil_or a b n r x
  have hPreSl := outPreBound_selectExpr (K := K) h1x (by omega)
  have hPreSr := outPreBound_selectExpr (K := K) h2x (by omega)
  have hPreApp : D.OutPreBound K _ 1 := (outPreBound_append_wireComp_disj hD hB hK h5x h3x h4x
    h1x h2x (outPreBound_comp_one hD h3x hPreSl hPrel) (outPreBound_comp_one hD h4x hPreSr hPrer)
    hdisj).mono (by omega)
  have hArgApp := argPrevOk_append_wireComp_disj hD hK h5x h3x h4x h1x h2x
    (argPrevOk_comp_one hD hB hK h3x hPreSl (argPrevOk_wire h1x) hArgl)
    (argPrevOk_comp_one hD hB hK h4x hPreSr (argPrevOk_wire h2x) hArgr) hdisj
  exact ⟨outPreBound_comp_one hD h7x hPreApp (outPreBound_idE h6x),
    (argPrevOk_comp_one hD hB hK h7x hPreApp hArgApp (argPrevOk_wire h6x)).mono (by omega)⟩

private theorem buildUnchain_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget a b n r fst snd Cf Cs : ℕ} {st : DagState WireExpr SubstExpr F}
    (hIn : (st.buildUnchain a b n r fst snd).1.InDag D)
    (hPref : D.OutPreBound K fst 1) (hPres : D.OutPreBound K snd 1)
    (hArgf : D.ArgPrevOk K budget fst Cf) (hArgs : D.ArgPrevOk K budget snd Cs) :
    D.OutPreBound K (st.buildUnchain a b n r fst snd).2 1 ∧
      D.ArgPrevOk K budget (st.buildUnchain a b n r fst snd).2 (5 + Cf + Cs) := by
  dsimp only [DagState.buildUnchain] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hPreSel := outPreBound_selectExpr (K := K) h2x le_rfl
  have hPreApp : D.OutPreBound K _ 1 := (outPreBound_append_disj hD hB hK h4x (outPreBound_idE h1x)
    (outPreBound_comp_one hD h3x hPreSel hPres) (code_unchain_disj hD h1x h2x h3x)).mono (by omega)
  have hArgApp := argPrevOk_append hD h4x (argPrevOk_wire h1x)
    (argPrevOk_comp_one hD hB hK h3x hPreSel (argPrevOk_wire h2x) hArgs)
  exact ⟨outPreBound_comp_one hD h5x hPreApp hPref,
    (argPrevOk_comp_one hD hB hK h5x hPreApp hArgApp hArgf).mono (by omega)⟩

/-! ### Reversed merges and sorts -/

-- The induction behind `buildUnsort_outPreBound_argPrevOk`, over the reversed merge and sort roots.
private theorem buildUnsortAux_invariants (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget r sw : ℕ} (hAGsw : D.allGates.getD sw false = true)
    (hPreSw : D.OutPreBound K sw 1) (hArgSw : D.ArgPrevOk K budget sw 1) :
    ∀ d (st : DagState WireExpr SubstExpr F), (DagState.buildUnsortAux r sw d st).1.InDag D →
      let (_, unmerge, unsort) := DagState.buildUnsortAux r sw d st
      D.OutPreBound K unmerge 1 ∧ D.OutPreBound K unsort 1 ∧
        D.ArgPrevOk K budget unmerge (1 + 18 * d) ∧
        D.ArgPrevOk K budget unsort (1 + 22 * d + 9 * d * d)
  | 0, st, hIn => by
    dsimp only [DagState.buildUnsortAux] at hIn ⊢
    peel_pushes hIn => [h0x]
    have hPre0 : D.OutPreBound K _ 1 := outPreBound_idE h0x
    have hArg0 : D.ArgPrevOk K budget _ 1 := argPrevOk_wire h0x
    exact ⟨hPre0, hPre0, hArg0, hArg0⟩
  | d + 1, st, hIn => by
    dsimp only [DagState.buildUnsortAux] at hIn ⊢
    have hIn4 := ((PureBuilder.buildUnchain ..).extends _).inDag hIn
    have hIn3 := ((PureBuilder.buildUnhalves ..).extends _).inDag hIn4
    have hIn2 := ((PureBuilder.buildUnchain ..).extends _).inDag hIn3
    have hIn1 := ((PureBuilder.buildUnhalves ..).extends _).inDag hIn2
    have hIn0 := ((PureBuilder.buildUnlayer ..).extends _).inDag hIn1
    obtain ⟨hPum, hPus, hAum, hAus⟩ :=
      buildUnsortAux_invariants hD hB hK hAGsw hPreSw hArgSw d st hIn0
    have hUL := buildUnlayer_invariants hD hB hK hIn1 hAGsw hPreSw hArgSw
    have hUHM := buildUnhalves_invariants hD hB hK hIn2 hPum hPum hAum hAum
    have hUM' := buildUnchain_invariants hD hB hK hIn3 hUL.1 hUHM.1 hUL.2 hUHM.2
    have hUHS := buildUnhalves_invariants hD hB hK hIn4 hPus hPus hAus hAus
    have hUS' := buildUnchain_invariants hD hB hK hIn hUHS.1 hUM'.1 hUHS.2 hUM'.2
    refine ⟨hUM'.1, hUS'.1, hUM'.2.mono (by omega), hUS'.2.mono ?_⟩
    have hsq : 9 * (d + 1) * (d + 1) = 9 * d * d + 18 * d + 9 := by ring
    omega

/-- **Search budgets at the root of a reversed traced sorter.** Let `D` have its children before
their parents and bounded wires, and let `K` be a valid cache for it. If the state after
`DagState.buildUnsort` of width `width` and depth `d` sits in `D`, then `Dag.outPreimagesDesc`
lists at most one output of its root for every wire, and the previous argument slot search at the
root with fallback budget `budget` costs `1 + 22 * d + 9 * d * d` steps. -/
theorem buildUnsort_outPreBound_argPrevOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget width d : ℕ} {st : DagState WireExpr SubstExpr F}
    (hIn : (st.buildUnsort width d).1.InDag D) :
    D.OutPreBound K (st.buildUnsort width d).2 1 ∧
      D.ArgPrevOk K budget (st.buildUnsort width d).2 (1 + 22 * d + 9 * d * d) := by
  dsimp only [DagState.buildUnsort] at hIn ⊢
  have hIn1 : (st.push _).1.InDag D := ((PureBuilder.buildUnsortAux width _ d).extends _).inDag hIn
  peel_pushes hIn1 => [hswx]
  have hAux := buildUnsortAux_invariants hD hB hK
    (allGates_leaf hD hswx (compareSwapCircuit.le_of_mem_switch_code_snd width))
    (outPreBound_leaf_nodup hswx (compareSwapCircuit.nodup_switch_code_snd width))
    (argPrevOk_leaf (budget := budget) hswx) d _ hIn
  exact ⟨hAux.2.1, hAux.2.2.2⟩

end Cslib.Circuits.Boolean.Dag
