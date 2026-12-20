/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Layout
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BoruvkaStages
public import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Decomp
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BaseOps
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.PartitionEval
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.Outer
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Subperm
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Borůvka–Partition Outer Loop Body for Optimal MSF

Word-RAM outer loop body (`pr02LoopBodyProg`) toward Section 2.1 (p. 18), Section 3.2
(pp. 21–22), Section 5 (pp. 23–24), and Section 5.1 (pp. 25–27, Theorem 5.8 p. 27) of
[PettieRamachandran2002] (#8624).

Each outer iteration executes three Borůvka contraction stages (`boruvkaThreeStageProg`), checks the
dense/small stopping criterion (`0 < m' ∧ 64 < n' ∧ 2 * m' < n' * r0`), and when still sparse and
large invokes `partitionProg`, decision-tree evaluation (`pr02EvalDTLoop`), remainder-graph MSF
solving (`pr02SolveHRemProg`), edge concatenation (`concatThreeProg`), deduplication
(`dedupSimpleEdgesProg`), and isolated-vertex compaction (`compactVerticesProg`). Using three
Borůvka stages (`8×` vertex reduction) adapts the paper's two-round Boruvka2 on connected graphs
to `Partition`'s fixed `ε = 1 / 16` (`partRankThreshold = 8`) on general non-isolated multigraphs
(`n ≤ 2 * m`). Together these cut vertices by at least `8×`, halve edges, halve `optDepthMN`,
preserve `MSFLiftInv`, preserve `tableFrontier` and already-written selected edge IDs
`selBuf[0..st.selLen)`, and amortize total memory operations and frontier growth against
`20000 * m + 5000 * n + 30 * optDepthMN m n + 110`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PR02LoopEnv`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encPR02LoopEnv`: loop environment record and its
  3-word encoding `[r0, tableBase, selBuf]`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PR02LoopState`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encPR02LoopState`: loop state record and its
  5-word encoding `[cont, numVerts, numEdges, edgeBase, selLen]`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02LoopBodyProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02LoopBodyProgSafe`: Word-RAM outer loop body
  and its safety precondition.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_pr02LoopBodyProg`: uniform
  `Realizes .exact` (`work = 0`) certificate for `pr02LoopBodyProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02LoopBodyProg_spec`: framed specification
  for `pr02LoopBodyProg` establishing `MSFLiftInv` preservation, halving/potential drop, and tight
  `Set.Ico (env.selBuf + st.selLen) (env.selBuf + es.length)` framing.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02OuterLoop_spec`: framed potential
  specification for the `boundedWhile` Borůvka–partition outer loop over `pr02LoopBodyProg`,
  establishing the dense/small exit condition in
  `O(es₀.length + n₀ + optDepthMN es₀.length n₀)` memory operations.

## References

* [PettieRamachandran2002]: Seth Pettie and Vijaya Ramachandran, "An Optimal Minimum Spanning
  Tree Algorithm", *JACM* 49(1), 2002, Section 2.1 (p. 18), Section 3.2 (pp. 21–22), Section 5
  (pp. 23–24), and Section 5.1 (pp. 25–27, Theorem 5.8 p. 27).
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.ForMathlib.List (subperm_map)
open Cslib.ForMathlib.List.Subperm (flatten_of_forall₂ nodup)

/-! ## Section 1: Public Loop Records and Private Merging Subroutines -/

/-- Environment record for the `OptimalMSF` outer Borůvka–partition loop: precomputation vertex
threshold `r0`, precomputed decision-tree lookup table `tableBase`, and base address `selBuf`
of the selected original edge-ID accumulator buffer. -/
structure PR02LoopEnv where
  /-- Vertex threshold `r0 = Nat.iterLog 3 n₀`. -/
  r0 : ℕ
  /-- Base address of precomputed decision-tree lookup table. -/
  tableBase : ℕ
  /-- Base address of accumulated selected original edge IDs. -/
  selBuf : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `PR02LoopEnv` as `[r0, tableBase, selBuf]`. -/
word_enc_structure encPR02LoopEnv : PR02LoopEnv where
  r0 : wordWords,
  tableBase : wordWords,
  selBuf : wordWords

/-- Registered `WordEncoding` instance for `PR02LoopEnv`. -/
instance : WordEncoding PR02LoopEnv := ⟨3, encPR02LoopEnv⟩

/-- State record carried across iterations of the `OptimalMSF` outer loop: continuation flag
`cont`, active vertex count `numVerts`, active edge count `numEdges`, active stride-4
`IndexedEdge` array base `edgeBase`, and accumulated selected-ID count `selLen`. -/
structure PR02LoopState where
  /-- Continuation flag (`1` to continue, `0` when dense/small exit triggers). -/
  cont : ℕ
  /-- Current active vertex count `nCur`. -/
  numVerts : ℕ
  /-- Current active simple-edge count `mCur`. -/
  numEdges : ℕ
  /-- Base address of current active stride-4 `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Number of selected original edge IDs currently written in `selBuf[0..selLen)`. -/
  selLen : ℕ
  deriving DecidableEq

/-- Faithful 5-word encoding of `PR02LoopState` as
`[cont, numVerts, numEdges, edgeBase, selLen]`. -/
word_enc_structure encPR02LoopState : PR02LoopState where
  cont : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  selLen : wordWords

/-- Registered `WordEncoding` instance for `PR02LoopState`. -/
instance : WordEncoding PR02LoopState := ⟨5, encPR02LoopState⟩

private structure MergeNextArgs where
  numVerts : ℕ
  fcBase : ℕ
  fcLen : ℕ
  hlBase : ℕ
  hlLen : ℕ
  mcBase : ℕ
  mcLen : ℕ
  deriving DecidableEq

private word_enc_structure encMergeNextArgs : MergeNextArgs where
  numVerts : wordWords,
  fcBase : wordWords,
  fcLen : wordWords,
  hlBase : wordWords,
  hlLen : wordWords,
  mcBase : wordWords,
  mcLen : wordWords

private instance : WordEncoding MergeNextArgs := ⟨7, encMergeNextArgs⟩

private theorem optDepthMN_halves_potential {m m' n n' : ℕ} (hm : 2 * m' ≤ m) (hn : 8 * n' ≤ n) :
    2 * optDepthMN m' n' ≤ optDepthMN m n :=
  (two_mul_optDepthMN_le m' n').trans ((optDepthMN_mono_m hm).trans (optDepthMN_mono_n (by omega)))

private def pr02MergeNextProg (a : MergeNextArgs) : Memory.Prog GraphSlice := do
  let merged ← concatThreeProg ⟨a.fcBase, a.fcLen, a.hlBase, a.hlLen, a.mcBase, a.mcLen⟩
  let dd ← dedupSimpleEdgesProg ⟨a.numVerts, a.fcLen + a.hlLen + a.mcLen, merged.base⟩
  let cp ← compactVerticesProg dd
  pure ⟨cp.numVertices, dd.numEdges, cp.edgeBase⟩

private def pr02MergeNextProgSafe (w : ℕ) (a : MergeNextArgs) (s : Memory.State) : Prop :=
  let tot := a.fcLen + a.hlLen + a.mcLen
  Fits w 16 ∧
  concatThreeProgSafe w ⟨a.fcBase, a.fcLen, a.hlBase, a.hlLen, a.mcBase, a.mcLen⟩ s ∧
  let merged := (Memory.spec 0).clientResult s
    (concatThreeProg ⟨a.fcBase, a.fcLen, a.hlBase, a.hlLen, a.mcBase, a.mcLen⟩)
  let s₁ := (Memory.spec 0).clientState s
    (concatThreeProg ⟨a.fcBase, a.fcLen, a.hlBase, a.hlLen, a.mcBase, a.mcLen⟩)
  merged.base + 4 * tot ≤ s₁.frontier ∧
  Fits w (s₁.frontier + (13 * tot + 2 * a.numVerts)) ∧
  (∀ j < tot, s₁.mem (merged.base + 4 * j) < a.numVerts ∧
    s₁.mem (merged.base + 4 * j + 1) < a.numVerts) ∧
  let dd := (Memory.spec 0).clientResult s₁ (dedupSimpleEdgesProg ⟨a.numVerts, tot, merged.base⟩)
  let s₂ := (Memory.spec 0).clientState s₁ (dedupSimpleEdgesProg ⟨a.numVerts, tot, merged.base⟩)
  dd.edgeBase + 4 * dd.numEdges ≤ s₂.frontier ∧
  Fits w (s₂.frontier + (dd.numVertices + 4 * dd.numEdges + 1)) ∧
  ∀ j < dd.numEdges, s₂.mem (dd.edgeBase + 4 * j) < dd.numVertices ∧
    s₂.mem (dd.edgeBase + 4 * j + 1) < dd.numVertices

private theorem realizes_pr02MergeNextProg : Realizes .exact
    pr02MergeNextProg WordEncoding.encode WordEncoding.encode
    pr02MergeNextProgSafe (fun _ _ => 0) := by
  unfold pr02MergeNextProg
  realize [realizes_concatThreeProg, realizes_dedupSimpleEdgesProg, realizes_compactVerticesProg]
  all_goals
    rcases h with ⟨h16, hc, hmg, hfit1, hbd1, hdd, hfit2, hbd2⟩
    have hfront := hmem.frontier_fits
    first
    | exact h16 | exact hc | exact hmg | exact hfit1 | exact hbd1
    | exact hdd | exact hfit2 | exact hbd2 | fits

private theorem pr02MergeNextProg_spec {w n_orig n' nConglom fcBase hlBase mcBase : ℕ}
    {es : List (WeightedEdge n_orig ℕ)} {accIds : List (Fin es.length)}
    {es' : List (IndexedEdge n')}
    {rounds : List (PartitionRoundWitness n')} {H_rem : List (IndexedEdge n')}
    {conglomFn : Fin n' → Fin nConglom}
    {F_comps : List (List (IndexedEdge n'))} {H_lift : List (IndexedEdge n')}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hinv : MSFLiftInv es accIds es')
    (hperm : ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
      (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm es')
    (hcov : ∀ x : Fin n', ∃ r ∈ rounds, x ∈ r.verts)
    (hconglom_rel : ∀ x y : Fin n', conglomFn x = conglomFn y ↔
      (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true)
    (hrounds_part : ∀ i : Fin rounds.length,
      let r := rounds[i.val]'i.isLt
      r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted) ∧
      (∀ x ∈ r.verts, x ∈ (Finset.univ.filter fun j : Fin rounds.length =>
          j.val < i.val).biUnion (fun j => rounds[j.val].verts) →
        ∃ hpos : 0 < r.tree.numSteps,
          x = r.tree.vOut ⟨r.tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩))
    (huncorr_rem : ∀ i : Fin rounds.length, ∀ e ∈ H_rem,
      ¬(e.u ∈ (rounds[i.val]'i.isLt).verts ∧ e.v ∈ (rounds[i.val]'i.isLt).verts) ∧
      ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
        (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
          e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
        (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight)
    (huncorr_tree : ∀ i j : Fin rounds.length, i.val < j.val →
      ∀ e ∈ (rounds[j.val]'j.isLt).tree.treeEdges,
        ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
          (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
            e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
          (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight)
    (hF_len : F_comps.length = rounds.length)
    (hF_sub : ∀ i : Fin rounds.length,
      (F_comps[i.val]'(by omega)).Subperm (rounds[i.val]'i.isLt).compGlobal)
    (hF_msf : ∀ i : Fin rounds.length,
      IsMinSpanningForest ((rounds[i.val]'i.isLt).compGlobal.map IndexedEdge.toWeighted)
        ((F_comps[i.val]'(by omega)).map IndexedEdge.toWeighted))
    (hHL_sub : H_lift.Subperm H_rem)
    (hHL_msf : IsMinSpanningForest
      (contractEdgeList conglomFn (H_rem.map IndexedEdge.toWeighted))
      (contractEdgeList conglomFn (H_lift.map IndexedEdge.toWeighted)))
    (hfc_holds : HoldsIndexedEdges fcBase F_comps.flatten s.mem)
    (hfc_lt : fcBase + 4 * F_comps.flatten.length ≤ s.frontier)
    (hhl_holds : HoldsIndexedEdges hlBase H_lift s.mem)
    (hhl_lt : hlBase + 4 * H_lift.length ≤ s.frontier)
    (hmc_holds : HoldsIndexedEdges mcBase (rounds.flatMap PartitionRoundWitness.corrEdges) s.mem)
    (hmc_lt : mcBase + 4 * (rounds.flatMap PartitionRoundWitness.corrEdges).length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 21 * (F_comps.flatten.length + H_lift.length +
      (rounds.flatMap PartitionRoundWitness.corrEdges).length) + 3 * n' + 1)) :
    let M_C := rounds.flatMap PartitionRoundWitness.corrEdges
    let a : MergeNextArgs := ⟨n', fcBase, F_comps.flatten.length, hlBase, H_lift.length, mcBase,
      M_C.length⟩
    pr02MergeNextProgSafe w a s ∧
    Memory.FramedTriple w s (pr02MergeNextProg a)
      (63 * (F_comps.flatten.length + H_lift.length + M_C.length) + 9 * n' + 9) ∅
      fun nxt s' =>
        nxt.numVertices ≤ 2 * nxt.numEdges ∧
        nxt.numVertices ≤ n' ∧
        nxt.numEdges ≤ F_comps.flatten.length + H_lift.length + M_C.length ∧
        s.frontier ≤ nxt.edgeBase ∧
        nxt.edgeBase + 4 * nxt.numEdges ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + 21 * (F_comps.flatten.length + H_lift.length + M_C.length) +
          3 * n' ∧
        Memory.WellFormed w s' ∧
        ∃ esNext : List (IndexedEdge nxt.numVertices),
          esNext.length = nxt.numEdges ∧
          HoldsIndexedEdges nxt.edgeBase esNext s'.mem ∧
          IsSimple (edgeEnds (esNext.map IndexedEdge.toWeighted)) ∧
          MSFLiftInv es accIds esNext := by
  set F_C := F_comps.flatten
  set M_C := rounds.flatMap PartitionRoundWitness.corrEdges
  -- Stage 1: the three lists are concatenated into a fresh block at `s.frontier`.
  obtain ⟨merged, s₁, h_mg, h_s1, h1, -, hmerged_eq, -, hs1_fr, hwf1, hholds1⟩ :=
    (concatThreeProg_spec (L1 := F_C) (L2 := H_lift) (L3 := M_C) hwf hfc_holds hfc_lt hhl_holds
      hhl_lt hmc_holds hmc_lt (hfit.of_le (by omega))).exists_eq
  set L_merged := F_C ++ H_lift ++ M_C
  have hmg_len : L_merged.length = F_C.length + H_lift.length + M_C.length := by
    simp [L_merged, Nat.add_assoc]
  have hmg_base : merged.base = s.frontier := congrArg Block.base hmerged_eq
  -- Stage 2: duplicate edges are removed.
  obtain ⟨dd, s₂, h_dd, h_s2, h2, hmod2, hdd_n, hdd_end, hs2_fr, hwf2, es_dd, hdd_len, hdd_sub,
    hholds2, hdedup_rep, hsimp2, -⟩ :=
    (dedupSimpleEdgesProg_spec h16 hwf1 hholds1 (by omega) (hfit.of_le (by omega))).exists_eq
  rw [hmg_len] at h_dd h_s2 h2
  have hs12 : s₁.frontier ≤ s₂.frontier := hmod2.1
  have hm_dd_le : es_dd.length ≤ F_C.length + H_lift.length + M_C.length :=
    hmg_len ▸ hdd_sub.length_le
  -- Stage 3: isolated vertices are dropped and the others renumbered.
  have hdd_eq : (⟨n', es_dd.length, dd.edgeBase⟩ : GraphSlice) = dd := by rw [hdd_len, ← hdd_n]
  obtain ⟨cp, t₃, -, -, h3, -, -, hcp_eb, hcp_n, ht3_fr, hwt3, lift_next, esNext, hlift_inj,
    hnext_len, hholds3, -, hnoiso, hlift_eq⟩ :=
    (compactVerticesProg_spec h16 hwf2 hholds2 (by omega) (hfit.of_le (by omega))).exists_eq
  rw [hdd_eq] at h3
  refine ⟨?_, ?_⟩
  · unfold pr02MergeNextProgSafe concatThreeProgSafe
    dsimp only
    rw [h_mg, h_s1]
    refine ⟨h16, ⟨h16, hfit.of_le (by omega), hfc_lt, hhl_lt, hmc_lt⟩, by omega,
      hfit.of_le (by omega), fun j hj => hholds1.endpoints_lt j (by omega), ?_⟩
    rw [h_dd, h_s2, hdd_n, ← hdd_len]
    exact ⟨by omega, hfit.of_le (by omega), hholds2.endpoints_lt⟩
  dsimp only [pr02MergeNextProg]
  framed_triple
  have hinv_next : MSFLiftInv es accIds esNext := by
    have hFC_sub : F_C.Subperm (rounds.flatMap PartitionRoundWitness.compGlobal) := by
      rw [List.flatMap_def]
      exact flatten_of_forall₂ (List.forall₂_iff_get.mpr ⟨by simp [hF_len],
        fun i hi1 hi2 => by simpa using hF_sub ⟨i, by omega⟩⟩)
    have hmerged_sub : L_merged.Subperm es' :=
      ((hFC_sub.append hHL_sub).append (List.Subperm.refl M_C)).trans hperm.subperm
    have hnext_id_sub : (esNext.map IndexedEdge.id).Subperm (es'.map IndexedEdge.id) := by
      simpa only [← hlift_eq, List.map_map, Function.comp_def] using
        subperm_map IndexedEdge.id (hdd_sub.trans hmerged_sub)
    have hmem_id {e} (he : e ∈ esNext) : ∃ e' ∈ es', e'.id = e.id :=
      List.mem_map.mp (hnext_id_sub.subset (List.mem_map.mpr ⟨e, he, rfl⟩))
    refine ⟨hinv.1, nodup hnext_id_sub hinv.2.1,
      fun e he => (hmem_id he).elim fun e' ⟨he', heq⟩ => heq ▸ hinv.2.2.1 e' he',
      fun i hi e he => (hmem_id he).elim fun e' ⟨he', heq⟩ => heq ▸ hinv.2.2.2.1 i hi e' he',
      fun L_next hL_sub hL_msf => ?_⟩
    let L_dd : List (IndexedEdge n') :=
      L_next.map fun e => ⟨lift_next e.u, lift_next e.v, e.weight, e.id⟩
    have hLdd_sub_es' : L_dd.Subperm es' :=
      ((hlift_eq ▸ subperm_map _ hL_sub).trans hdd_sub).trans hmerged_sub
    have hm1 : L_dd.map IndexedEdge.toWeighted =
        contractEdgeList lift_next (L_next.map IndexedEdge.toWeighted) := by
      simp [L_dd, contractEdgeList, List.map_map, Function.comp, contractEdge,
        IndexedEdge.toWeighted]
    have hLdd_msf_merged : IsMinSpanningForest (L_merged.map IndexedEdge.toWeighted)
        (L_dd.map IndexedEdge.toWeighted) :=
      isMinSpanningForest_of_dedupSimpleEdges _ _
        (hdedup_rep ▸ hm1.symm ▸ compactVertices_isMinSpanningForest hlift_inj hlift_eq hL_msf)
    have hm_eq : L_merged.map IndexedEdge.toWeighted =
        (F_comps.map (List.map IndexedEdge.toWeighted)).flatten ++
          H_lift.map IndexedEdge.toWeighted ++ M_C.map IndexedEdge.toWeighted := by
      simp [L_merged, F_C, List.map_append, List.map_flatten]
    have hLdd_msf_es' := partition_isMinSpanningForest (hperm.map _) hcov hconglom_rel hrounds_part
      huncorr_rem huncorr_tree (by simp [hF_len]) (fun i => by simpa using hF_msf i)
      (subperm_map _ hHL_sub) hHL_msf (hm_eq ▸ hLdd_msf_merged)
    obtain ⟨remIds, hrem_val, hrem_msf⟩ := hinv.2.2.2.2 L_dd hLdd_sub_es' hLdd_msf_es'
    exact ⟨remIds, hrem_val.trans (by simp [L_dd, List.map_map, Function.comp]), hrem_msf⟩
  have hc := card_le_two_mul_of_noIsolated hnoiso
  dsimp only
  exact ⟨by omega, hcp_n, by omega, by omega, by omega, by omega, hwt3, esNext,
    hnext_len.trans hdd_len, hholds3, compactVertices_isSimple hlift_eq hsimp2, hinv_next⟩

private def pr02LoopAfterBoruvka (p : PR02LoopEnv × BoruvkaStageResult) :
    Memory.Prog PR02LoopState := do
  let part ← partitionProg ⟨p.2.numVertices, p.2.numEdges, p.2.edgeBase, p.1.r0⟩
  let fcBase ← Memory.allocDirty (4 * p.2.numVertices)
  let fcLen ← pr02EvalDTLoop
    ⟨part.numComps, p.1.tableBase, part.compMetaBase, part.liftMetaBase, fcBase⟩
  let hl ← pr02SolveHRemProg ⟨part.nConglom, part.hRemBase, part.hRemLen, part.conglomBase⟩
  let nxt ← pr02MergeNextProg
    ⟨p.2.numVertices, fcBase, fcLen, hl.edgeBase, hl.numEdges, part.mcBase, part.mcLen⟩
  pure ⟨1, nxt.numVertices, nxt.numEdges, nxt.edgeBase, p.2.selOff⟩

private def pr02LoopAfterBoruvkaSafe (w : ℕ) (p : PR02LoopEnv × BoruvkaStageResult)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧
  partitionProgSafe w ⟨p.2.numVertices, p.2.numEdges, p.2.edgeBase, p.1.r0⟩ s ∧
  let part := (Memory.spec 0).clientResult s
    (partitionProg ⟨p.2.numVertices, p.2.numEdges, p.2.edgeBase, p.1.r0⟩)
  let s₁ := (Memory.spec 0).clientState s
    (partitionProg ⟨p.2.numVertices, p.2.numEdges, p.2.edgeBase, p.1.r0⟩)
  Fits w (s₁.frontier + 4 * p.2.numVertices) ∧
  let fcBase := s₁.frontier
  let s₂ : Memory.State := ⟨s₁.mem, s₁.frontier + 4 * p.2.numVertices⟩
  pr02EvalDTLoopSafe w
    ⟨part.numComps, p.1.tableBase, part.compMetaBase, part.liftMetaBase, fcBase⟩ s₂ ∧
  let fcLen := (Memory.spec 0).clientResult s₂
    (pr02EvalDTLoop ⟨part.numComps, p.1.tableBase, part.compMetaBase, part.liftMetaBase, fcBase⟩)
  let s₃ := (Memory.spec 0).clientState s₂
    (pr02EvalDTLoop ⟨part.numComps, p.1.tableBase, part.compMetaBase, part.liftMetaBase, fcBase⟩)
  pr02SolveHRemProgSafe w ⟨part.nConglom, part.hRemBase, part.hRemLen, part.conglomBase⟩ s₃ ∧
  let hl := (Memory.spec 0).clientResult s₃
    (pr02SolveHRemProg ⟨part.nConglom, part.hRemBase, part.hRemLen, part.conglomBase⟩)
  let s₄ := (Memory.spec 0).clientState s₃
    (pr02SolveHRemProg ⟨part.nConglom, part.hRemBase, part.hRemLen, part.conglomBase⟩)
  pr02MergeNextProgSafe w
    ⟨p.2.numVertices, fcBase, fcLen, hl.edgeBase, hl.numEdges, part.mcBase, part.mcLen⟩ s₄

private theorem realizes_pr02LoopAfterBoruvka : Realizes .exact
    pr02LoopAfterBoruvka
    (appendWords (WordEncoding.encode (α := PR02LoopEnv))
      (WordEncoding.encode (α := BoruvkaStageResult)))
    (WordEncoding.encode (α := PR02LoopState))
    pr02LoopAfterBoruvkaSafe (fun _ _ => 0) := by
  unfold pr02LoopAfterBoruvka
  realize [realizes_partitionProg, realizes_pr02EvalDTLoop, realizes_pr02SolveHRemProg,
    realizes_pr02MergeNextProg]
  all_goals
    rcases h with ⟨h16, hp, hf, hev, hrem, hmg⟩
    have hfront := hmem.frontier_fits
    first
    | exact hp | exact hev | exact hrem | exact hmg | fits

private theorem pr02LoopAfterBoruvka_spec {w n_orig n₀ r0 tableFrontier n_prev m_prev : ℕ}
    {es : List (WeightedEdge n_orig ℕ)} {env : PR02LoopEnv} {b3 : BoruvkaStageResult}
    {accIds : List (Fin es.length)} {es' : List (IndexedEdge b3.numVertices)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hr0_env : env.r0 = r0) (hr0_ge : 24 ≤ r0)
    (hr0_log : max 1 (Nat.iterLog 3 n₀) ≤ r0)
    (hn_8 : 8 * b3.numVertices ≤ n_prev) (hn_4m : 4 * b3.numVertices ≤ m_prev)
    (hn_le_n0 : b3.numVertices ≤ n₀) (hm_le_prev : b3.numEdges ≤ m_prev)
    (hn_pos : 64 < b3.numVertices)
    (htab : HoldsDTTable r0 env.tableBase s.mem)
    (htib : DTTableInBounds r0 env.tableBase tableFrontier s.mem)
    (htf : tableFrontier ≤ s.frontier)
    (hes'_len : es'.length = b3.numEdges)
    (hholds_es' : HoldsIndexedEdges b3.edgeBase es' s.mem)
    (hedges_fr : b3.edgeBase + 4 * b3.numEdges ≤ s.frontier)
    (hsimp_es' : IsSimple (edgeEnds (es'.map IndexedEdge.toWeighted)))
    (hinv : MSFLiftInv es accIds es')
    (hfit : Fits w (s.frontier + 1100 * m_prev + 201 * n_prev + m_prev * r0 + 1100)) :
    pr02LoopAfterBoruvkaSafe w (env, b3) s ∧
    Memory.FramedTriple w s (pr02LoopAfterBoruvka (env, b3))
      (9747 * m_prev + 2982 * n_prev + 15 * optDepthMN m_prev n_prev + 26) ∅
      fun st' s' =>
        st'.cont = 1 ∧
        st'.selLen = b3.selOff ∧
        8 * st'.numVerts ≤ n_prev ∧
        2 * st'.numEdges ≤ m_prev ∧
        st'.numVerts ≤ 2 * st'.numEdges ∧
        st'.numVerts ≤ n₀ ∧
        s'.frontier ≤ s.frontier + 439 * m_prev + 201 * n_prev + m_prev * r0 + 75 ∧
        st'.edgeBase + 4 * st'.numEdges ≤ s'.frontier ∧
        Memory.WellFormed w s' ∧
        2 * optDepthMN st'.numEdges st'.numVerts ≤ optDepthMN m_prev n_prev ∧
        ∃ esNext : List (IndexedEdge st'.numVerts),
          esNext.length = st'.numEdges ∧
          HoldsIndexedEdges st'.edgeBase esNext s'.mem ∧
          IsSimple (edgeEnds (esNext.map IndexedEdge.toWeighted)) ∧
          MSFLiftInv es accIds esNext := by
  rcases env with ⟨r0', tableBase, selBuf⟩
  dsimp only at hr0_env htab htib ⊢
  subst r0'
  have hmul_b3 : b3.numEdges * r0 ≤ m_prev * r0 := Nat.mul_le_mul_right r0 hm_le_prev
  -- Stage 1: `partitionProg` splits the graph into rounds, the remainder `H_rem` and the
  -- corrupted edges; its specification is stated through the interpreter, so name its run.
  have hp := partitionProg_spec (es := es') (maxsize := r0) h16 hwf (by omega) hholds_es'
    (by omega) (hfit.of_le (by omega)) hsimp_es'
  dsimp only at hp
  rw [hes'_len] at hp
  generalize h_part : (Memory.spec 0).clientResult s
    (partitionProg ⟨b3.numVertices, b3.numEdges, b3.edgeBase, r0⟩) = part at hp
  generalize h_s2 : (Memory.spec 0).clientState s
    (partitionProg ⟨b3.numVertices, b3.numEdges, b3.edgeBase, r0⟩) = s₂ at hp
  obtain ⟨hsafe_p, hv_p, hwf₂, hmod₂, hs2_ge, hs2_fr, hcost_p, hnumComps, hmcLen, hhRemLen,
    hnConglom, hcm_end, hlm_end, hmc_end, hhr_end, hcg_end, hne_bases, rounds, H_rem, conglomFn,
    hrounds_len, hhRem_len, -, hperm, hMC_len, hMC_holds, hHR_holds, hcg_mem, -, hcg_rel, hcov,
    hrounds_meta, hrounds_bounds, hstop, huncorr_rem, hshared_last, huncorr_tree⟩ := hp
  obtain ⟨-, -, hmc_ge, hhr_ge, hcg_ge⟩ := hne_bases (by omega)
  -- Stage 2: the decision trees evaluate the components into a block allocated at `s₂.frontier`.
  have hfit_s3 : Fits w (s₂.frontier + 4 * b3.numVertices) := hfit.of_le (by omega)
  have hmem₂ : ∀ a < tableFrontier, s₂.mem a = s.mem a := fun a ha => hmod₂ a (ha.trans_le htf)
  obtain ⟨hsafe_ev, hev⟩ := pr02EvalDTLoop_spec (r0 := r0) (m' := b3.numEdges) (H_rem := H_rem)
    (fcBase := s₂.frontier) (s := ⟨s₂.mem, s₂.frontier + 4 * b3.numVertices⟩) h16
    ⟨hfit_s3, hwf₂.mem_fits⟩ hsimp_es' hperm hes'_len.le (hrounds_len ▸ hnumComps)
    (htab.congr htib hmem₂) (htib.mono le_rfl hmem₂) (htf.trans hs2_ge) (by omega) (by omega)
    le_rfl hrounds_meta (fun i => ⟨(hrounds_bounds i).1, (hrounds_bounds i).2.1⟩)
    (hfit.of_le (by dsimp only; omega))
  obtain ⟨fcLen, s₄, h_fcl, h_s4, hev, hmod_ev, hfcl_le, hs4_ge, hs4_fr, hwf₄, F_comps, hF_len,
    hF_flat, hF_holds, hF_msf⟩ := hev.exists_eq
  dsimp only at hs4_ge hs4_fr
  rw [hrounds_len] at hsafe_ev hev h_fcl h_s4
  have hmem₄ : ∀ a < s₂.frontier, s₄.mem a = s₂.mem a := fun a ha =>
    hmod_ev.2 a (by dsimp only; omega) fun h => not_le.mpr ha h.1
  -- Stage 3: the remainder `H_rem` is solved on the conglomerates.
  obtain ⟨hsafe_hr, hrem⟩ := pr02SolveHRemProg_spec (n₀ := n₀) (r0 := r0) (rounds := rounds) h16
    hwf₄ hn_le_n0 hnConglom hr0_log (hHR_holds.congr fun a _ _ => hmem₄ a (by omega)) (by omega)
    (fun u => (hmem₄ _ (by omega)).trans (hcg_mem u)) (by omega) hcov hcg_rel hstop
    (hfit.of_le (by omega))
  rw [hhRem_len] at hsafe_hr hrem
  obtain ⟨hl, s₅, h_hl, h_s5, hrem, hmod_hr, hhl_end, hhl_mul, hhl_le_rem, hs5_ge, hs5_fr, hwf₅,
    H_lift, hHl_len, hHl_holds, hHl_sub, hHl_msf⟩ := hrem.exists_eq
  have hmem₅ : ∀ a < s₄.frontier, s₅.mem a = s₄.mem a := fun a ha => hmod_hr.2 a ha (by simp)
  have h24 : hl.numEdges * 24 ≤ hl.numEdges * r0 := Nat.mul_le_mul_left _ hr0_ge
  -- Stage 4: the forest edges, the lifted remainder and the corrupted edges are merged.
  obtain ⟨hsafe_mg, hmrg⟩ := pr02MergeNextProg_spec (es := es) (accIds := accIds)
    (fcBase := s₂.frontier) h16 hwf₅ hinv hperm hcov hcg_rel
    (fun i => ⟨(hrounds_bounds i).2.2.2.2.2, hshared_last i⟩) huncorr_rem huncorr_tree hF_len
    (fun i => (hF_msf i).1) (fun i => (hF_msf i).2) hHl_sub hHl_msf
    (hF_holds.congr fun a _ _ => hmem₅ a (by omega)) (by omega) hHl_holds (by omega)
    (hMC_holds.congr fun a _ _ => (hmem₅ a (by omega)).trans (hmem₄ a (by omega))) (by omega)
    (hfit.of_le (by omega))
  rw [hF_flat, hHl_len, hMC_len] at hsafe_mg hmrg
  obtain ⟨nxt, s₆, -, -, hmrg, -, hnxt_2m, hnxt_n', hnxt_m, -, hnxt_end, hs6_fr, hwf₆,
    esNext, hnext_len, hnext_holds, hnext_simp, hinv_next⟩ := hmrg.exists_eq
  have hopt_cur : optDepthMN b3.numEdges b3.numVertices ≤ optDepthMN m_prev n_prev :=
    (optDepthMN_mono_m hm_le_prev).trans (optDepthMN_mono_n (by omega))
  have hnxt_2m_prev : 2 * nxt.numEdges ≤ m_prev := by omega
  have hnxt_8n_prev : 8 * nxt.numVertices ≤ n_prev := by omega
  refine ⟨⟨h16, hsafe_p, h_part ▸ h_s2 ▸
    ⟨hfit_s3, hsafe_ev, h_fcl ▸ h_s4 ▸ ⟨hsafe_hr, h_hl ▸ h_s5 ▸ hsafe_mg⟩⟩⟩, ?_⟩
  unfold pr02LoopAfterBoruvka
  apply Memory.FramedTriple.drop_fresh
  apply Memory.FramedTriple.mono _ _ (fun _ _ h => h)
  swap
  · apply (framedTriple_iff_realization.mpr ⟨hv_p, hcost_p,
      h_s2 ▸ ⟨hs2_ge, fun a ha _ => hmod₂ a ha⟩, h_part, h_s2⟩).call_eq (Set.empty_subset _)
    apply Memory.FramedTriple.allocDirty_bind hfit_s3
    apply hev.call_eq fun _ ha => Or.inr (hs2_ge.trans ha.1)
    apply hrem.call_eq (Set.empty_subset _)
    apply hmrg.call_eq (Set.empty_subset _)
    exact Memory.FramedTriple.pure (c := 0)
      ⟨rfl, rfl, hnxt_8n_prev, hnxt_2m_prev, hnxt_2m, hnxt_n'.trans hn_le_n0,
        by omega, hnxt_end, hwf₆, optDepthMN_halves_potential hnxt_2m_prev hnxt_8n_prev,
        esNext, hnext_len, hnext_holds, hnext_simp, hinv_next⟩
  · omega

/-! ## Section 2: Outer Loop Body (`pr02LoopBodyProg`) and Framed Potential Specification -/

/-- One outer Borůvka–partition iteration of `OptimalMSF`: executes three Borůvka contraction
stages via `boruvkaThreeStageProg`, tests whether the active graph remains large and sparse
(`0 < b3.numEdges ∧ 64 < b3.numVertices ∧ 2 * b3.numEdges < b3.numVertices * env.r0`), and either
runs a full partition–DT–remainder–compaction round (`cont = 1`) or halts (`cont = 0`). -/
def pr02LoopBodyProg (p : PR02LoopEnv × PR02LoopState) : Memory.Prog PR02LoopState := do
  let b3 ← boruvkaThreeStageProg
    ⟨p.2.numVerts, p.2.numEdges, p.2.edgeBase, p.1.selBuf, p.2.selLen⟩
  if 0 < b3.numEdges ∧ 64 < b3.numVertices ∧ 2 * b3.numEdges < b3.numVertices * p.1.r0 then
    pr02LoopAfterBoruvka (p.1, b3)
  else
    pure ⟨0, b3.numVertices, b3.numEdges, b3.edgeBase, b3.selOff⟩

/-- Word-RAM safety precondition for `pr02LoopBodyProg`. -/
def pr02LoopBodyProgSafe (w : ℕ) (p : PR02LoopEnv × PR02LoopState) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w 64 ∧
  boruvkaThreeStageProgSafe w ⟨p.2.numVerts, p.2.numEdges, p.2.edgeBase, p.1.selBuf, p.2.selLen⟩ s ∧
  let b3 := (Memory.spec 0).clientResult s
    (boruvkaThreeStageProg ⟨p.2.numVerts, p.2.numEdges, p.2.edgeBase, p.1.selBuf, p.2.selLen⟩)
  let s₁ := (Memory.spec 0).clientState s
    (boruvkaThreeStageProg ⟨p.2.numVerts, p.2.numEdges, p.2.edgeBase, p.1.selBuf, p.2.selLen⟩)
  (0 < b3.numEdges → 64 < b3.numVertices →
    Fits w (2 * b3.numEdges) ∧ Fits w (b3.numVertices * p.1.r0)) ∧
  (0 < b3.numEdges ∧ 64 < b3.numVertices ∧ 2 * b3.numEdges < b3.numVertices * p.1.r0 →
    pr02LoopAfterBoruvkaSafe w (p.1, b3) s₁)

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `pr02LoopBodyProg`. -/
theorem realizes_pr02LoopBodyProg : Realizes .exact
    pr02LoopBodyProg
    (appendWords (WordEncoding.encode (α := PR02LoopEnv))
      (WordEncoding.encode (α := PR02LoopState)))
    (WordEncoding.encode (α := PR02LoopState))
    pr02LoopBodyProgSafe (fun _ _ => 0) := by
  unfold pr02LoopBodyProg
  realize [realizes_boruvkaThreeStageProg, realizes_pr02LoopAfterBoruvka]
  all_goals
    rcases h with ⟨h16, h64, hb3, hmul, haf⟩
    have hfront := hmem.frontier_fits
    first
    | exact hb3
    | exact haf ⟨by assumption, by assumption, by assumption⟩
    | fits

/-- Framed specification of one outer Borůvka–partition iteration `pr02LoopBodyProg`: runs
`boruvkaThreeStageProg`, preserves `MSFLiftInv`, `tableFrontier`, and previously accumulated IDs
`selBuf[0..st.selLen)` (modifying only `Set.Ico (env.selBuf + st.selLen) (env.selBuf + es.length)`),
halves edges and `optDepthMN` while reducing vertices by `8×` on continuation (`st'.cont = 1`),
and satisfies the closed-form cost and frontier potential inequalities. -/
theorem pr02LoopBodyProg_spec {w n_orig n₀ r0 tableFrontier nCur : ℕ}
    {es : List (WeightedEdge n_orig ℕ)} {env : PR02LoopEnv} {st : PR02LoopState}
    {accIds : List (Fin es.length)} {esCur : List (IndexedEdge nCur)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hr0_env : env.r0 = r0) (hr0_ge : 24 ≤ r0)
    (hr0_log : max 1 (Nat.iterLog 3 n₀) ≤ r0)
    (hn_eq : st.numVerts = nCur) (hm_eq : st.numEdges = esCur.length)
    (hn_le_n0 : nCur ≤ n₀) (hn_le_2m : nCur ≤ 2 * esCur.length)
    (htab : HoldsDTTable r0 env.tableBase s.mem)
    (htib : DTTableInBounds r0 env.tableBase tableFrontier s.mem)
    (htf : tableFrontier ≤ s.frontier)
    (htf_sel : tableFrontier ≤ env.selBuf)
    (hsel_fr : env.selBuf + es.length ≤ s.frontier)
    (hholds : HoldsIndexedEdges st.edgeBase esCur s.mem)
    (hedges_fr : st.edgeBase + 4 * esCur.length ≤ s.frontier)
    (hacc_len : accIds.length = st.selLen)
    (hacc_mem : ∀ j (hj : j < accIds.length), s.mem (env.selBuf + j) = accIds[j].val)
    (hinv : MSFLiftInv es accIds esCur)
    (hfit : Fits w (s.frontier + 1200 * esCur.length + 750 * nCur + 2 * esCur.length * r0 + 100)) :
    let prog := pr02LoopBodyProg (env, st)
    pr02LoopBodyProgSafe w (env, st) s ∧
    Memory.FramedTriple w s prog
      (20000 * esCur.length + 5000 * nCur + 30 * optDepthMN esCur.length nCur + 110)
      (Set.Ico (env.selBuf + st.selLen) (env.selBuf + es.length)) fun st' s' =>
      s.frontier ≤ s'.frontier ∧
      s'.frontier + (if st'.cont = 1 then
        1200 * st'.numEdges + 750 * st'.numVerts + 2 * st'.numEdges * r0 + 100 else 0) ≤
        s.frontier + 1200 * esCur.length + 750 * nCur + 2 * esCur.length * r0 + 100 ∧
      (st'.cont = 0 ∨ st'.cont = 1) ∧
      (st'.cont = 0 →
        st'.numEdges = 0 ∨ st'.numVerts ≤ 64 ∨ st'.numVerts * r0 ≤ 2 * st'.numEdges) ∧
      (st'.cont = 1 → 1 ≤ esCur.length ∧ 8 * st'.numVerts ≤ nCur ∧ 2 * st'.numEdges ≤ esCur.length ∧
        st'.numVerts ≤ 2 * st'.numEdges ∧ st'.numVerts ≤ n₀) ∧
      st'.numVerts ≤ n₀ ∧
      st'.numEdges ≤ esCur.length ∧
      st'.edgeBase + 4 * st'.numEdges ≤ s'.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ a < tableFrontier, s'.mem a = s.mem a) ∧
      memoryCost prog s + (if st'.cont = 1 then
        20000 * st'.numEdges + 5000 * st'.numVerts + 30 * optDepthMN st'.numEdges st'.numVerts + 110
        else 0) ≤
        20000 * esCur.length + 5000 * nCur + 30 * optDepthMN esCur.length nCur + 110 ∧
      ∃ (accIds' : List (Fin es.length)) (esNext : List (IndexedEdge st'.numVerts)),
        esNext.length = st'.numEdges ∧
        HoldsIndexedEdges st'.edgeBase esNext s'.mem ∧
        IsSimple (edgeEnds (esNext.map IndexedEdge.toWeighted)) ∧
        accIds'.length = st'.selLen ∧
        (∀ j (hj : j < accIds'.length), s'.mem (env.selBuf + j) = accIds'[j].val) ∧
        MSFLiftInv es accIds' esNext := by
  subst r0
  have hsum_le : accIds.length + esCur.length ≤ es.length := hinv.sum_le
  obtain ⟨cont, nV, mE, eb, sl⟩ := st
  dsimp only at hn_eq hm_eq hacc_len hholds hedges_fr ⊢
  subst nV mE sl
  have hsafe_b3 :
      boruvkaThreeStageProgSafe w ⟨nCur, esCur.length, eb, env.selBuf, accIds.length⟩ s := by
    dsimp only [boruvkaThreeStageProgSafe]
    exact ⟨h16, hedges_fr, by omega, hfit.of_le (by omega), hholds.endpoints_lt⟩
  -- Three Borůvka stages contract the graph and append the selected identifiers.
  obtain ⟨b3, s₁, h_b3, h_s1, hb3, hmod_b3, hn'_8, hoff_ge, hsum_b3, -, heb'_fr, hs1_fr, hwf₁, acc1,
    es', hes'_len, hholds_es', hsimp_es', hacc1_len, hacc1_mem, hinv1⟩ :=
    (boruvkaThreeStageProg_spec (es := es) h16 hwf hholds hedges_fr hacc_mem (by omega) hinv
      (hfit.of_le (by omega))).exists_eq
  have hmod_tf_s1 : ∀ a < tableFrontier, s₁.mem a = s.mem a := fun a ha =>
    hmod_b3.2 a (ha.trans_le htf) fun h =>
      not_le.mpr (ha.trans_le htf_sel) (Nat.le_trans (Nat.le_add_right _ _) h.1)
  have hs1_ge := hmod_b3.1
  have hm'_le_m : b3.numEdges ≤ esCur.length := by omega
  have h2mul : 2 * esCur.length * env.r0 = 2 * (esCur.length * env.r0) := Nat.mul_assoc _ _ _
  have hmul_b3 := Nat.mul_le_mul_right env.r0 (by omega : b3.numVertices ≤ esCur.length)
  have hfit_mul : 0 < b3.numEdges → 64 < b3.numVertices →
      Fits w (2 * b3.numEdges) ∧ Fits w (b3.numVertices * env.r0) := fun _ _ =>
    ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩
  set prog := pr02LoopBodyProg (env, ⟨cont, nCur, esCur.length, eb, accIds.length⟩)
  unfold pr02LoopBodyProgSafe
  dsimp only
  rw [h_b3, h_s1]
  by_cases hcont : 0 < b3.numEdges ∧ 64 < b3.numVertices ∧ 2 * b3.numEdges < b3.numVertices * env.r0
  · -- The graph stays large and sparse: a partition round follows.
    have hn_gt512 : 512 < nCur := by omega
    obtain ⟨hsafe_af, hafter⟩ := pr02LoopAfterBoruvka_spec (n₀ := n₀) (n_prev := nCur)
      (m_prev := esCur.length) h16 hwf₁ rfl hr0_ge hr0_log hn'_8 (by omega) (by omega)
      hm'_le_m hcont.2.1 (htab.congr htib hmod_tf_s1) (htib.mono le_rfl hmod_tf_s1)
      (htf.trans hs1_ge) hes'_len hholds_es' heb'_fr hsimp_es' hinv1 (hfit.of_le (by omega))
    obtain ⟨nxt, s₂, -, -, hafter, hmod_af, hnxt_cont, hnxt_sel, hnxt_8n, hnxt_2m_prev, hnxt_2m,
      hnxt_n0, hs2_fr, hnxt_eb, hwf₂, hopt_halve, esNext, hnext_len, hnext_holds, hnext_simp,
      hinv_next⟩ := hafter.exists_eq
    have hT : Memory.FramedTriple w s prog
        (9981 * esCur.length + 3090 * nCur + 15 * optDepthMN esCur.length nCur + 128)
        (Set.Ico (env.selBuf + accIds.length) (env.selBuf + es.length))
        fun r t => r = nxt ∧ t = s₂ := by
      dsimp only [prog, pr02LoopBodyProg]
      refine (hb3.call_eq (Set.Ico_subset_Ico_right (by omega)) (by
        rw [ite_eq_left hcont]
        exact hafter.frame_mono (Set.empty_subset _))).mono (by omega) fun _ _ h => h
    have hcost := memoryCost_eq_totalCost w prog s ▸ hT.cost_le
    have hmem₂ : ∀ a < s₁.frontier, s₂.mem a = s₁.mem a := fun a ha => hmod_af.2 a ha (by simp)
    have hmul_nxt_r0 := Nat.mul_le_mul_right env.r0 hnxt_2m_prev
    refine ⟨⟨h16, hfit.of_le (by omega), hsafe_b3, hfit_mul, fun _ => hsafe_af⟩,
      hT.mono (by omega) fun r t ⟨hr, ht⟩ => ?_⟩
    subst r t
    simp only [ite_eq_left hnxt_cont]
    have hinv1_sum := hinv1.sum_le
    refine ⟨hs1_ge.trans hmod_af.1, by omega, Or.inr hnxt_cont, fun h => by omega,
      fun _ => ⟨by omega, hnxt_8n, hnxt_2m_prev, hnxt_2m, hnxt_n0⟩,
      hnxt_n0, by omega, hnxt_eb, hwf₂, fun a ha => (hmem₂ a (by omega)).trans (hmod_tf_s1 a ha),
      by omega, acc1, esNext, hnext_len, hnext_holds, hnext_simp, hacc1_len.trans hnxt_sel.symm,
      fun j hj => (hmem₂ _ (by omega)).trans (hacc1_mem j hj), hinv_next⟩
  · -- The graph is small or dense: the loop stops after the Borůvka stages.
    have hT : Memory.FramedTriple w s prog
        (20000 * esCur.length + 5000 * nCur + 30 * optDepthMN esCur.length nCur + 110)
        (Set.Ico (env.selBuf + accIds.length) (env.selBuf + es.length)) fun r t =>
        r = ⟨0, b3.numVertices, b3.numEdges, b3.edgeBase, b3.selOff⟩ ∧ t = s₁ := by
      dsimp only [prog, pr02LoopBodyProg]
      refine (hb3.call_eq (Set.Ico_subset_Ico_right (by omega)) (by
        rw [ite_eq_right hcont]
        exact Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩)).mono (by omega) fun _ _ h => h
    have hcost := memoryCost_eq_totalCost w prog s ▸ hT.cost_le
    refine ⟨⟨h16, hfit.of_le (by omega), hsafe_b3, hfit_mul, fun hc => absurd hc hcont⟩,
      hT.mono le_rfl fun r t ⟨hr, ht⟩ => ?_⟩
    subst r t
    simp only [Nat.zero_ne_one, ↓reduceIte, add_zero]
    refine ⟨hs1_ge, by omega, Or.inl trivial, fun _ => by omega, fun h => by simp at h, by omega,
      hm'_le_m, heb'_fr, hwf₁, hmod_tf_s1, hcost, acc1, es', hes'_len, hholds_es', hsimp_es',
      hacc1_len, hacc1_mem, hinv1⟩

private abbrev PR02OuterLoopInv (w nOrig n₀ m₀ r0 selBuf fBudget : ℕ)
    (es : List (WeightedEdge nOrig ℕ)) (s₂ : Memory.State)
    (st : PR02LoopState) (t : Memory.State) : Prop :=
  let fPot := if st.cont = 1 then
    1200 * st.numEdges + 750 * st.numVerts + 2 * st.numEdges * r0 + 100 else 0
  (st.cont = 0 ∨ st.cont = 1) ∧
  (st.cont = 0 → st.numEdges = 0 ∨ st.numVerts ≤ 64 ∨ st.numVerts * r0 ≤ 2 * st.numEdges) ∧
  st.numVerts ≤ n₀ ∧ st.numEdges ≤ m₀ ∧ st.edgeBase + 4 * st.numEdges ≤ t.frontier ∧
  Memory.WellFormed w t ∧ Memory.Modifies (Set.Ico selBuf (selBuf + es.length)) s₂ t ∧
  t.frontier + fPot ≤ fBudget ∧
  ∃ (accIds : List (Fin es.length)) (esCur : List (IndexedEdge st.numVerts)),
    esCur.length = st.numEdges ∧
    HoldsIndexedEdges st.edgeBase esCur t.mem ∧
    (st.cont = 1 → st.numVerts ≤ 2 * esCur.length) ∧
    accIds.length = st.selLen ∧
    (∀ j (hj : j < accIds.length), t.mem (selBuf + j) = accIds[j].val) ∧
    MSFLiftInv es accIds esCur

/-- Framed potential specification for the `boundedWhile` Borůvka–partition loop over
`pr02LoopBodyProg`: halts with `stFin.cont = 0`, establishes the dense/small exit condition, and
runs in `≤ 20000 * es₀.length + 5000 * n₀ + 30 * optDepthMN es₀.length n₀ + 110` memory
operations. -/
theorem pr02OuterLoop_spec {w nOrig n₀ r0 tableBase edgeBase₀ fBudget : ℕ}
    {es : List (WeightedEdge nOrig ℕ)} {es₀ : List (IndexedEdge n₀)} {s₁ : Memory.State}
    (hwf1 : Memory.WellFormed w s₁)
    (hn₀_le_2m : n₀ ≤ 2 * es₀.length) (hm₀_le : es₀.length ≤ es.length)
    (hr0_ge : 24 ≤ r0) (hr0_log : max 1 (Nat.iterLog 3 n₀) ≤ r0)
    (htab1 : HoldsDTTable r0 tableBase s₁.mem)
    (htib1 : DTTableInBounds r0 tableBase s₁.frontier s₁.mem)
    (hes0_holds : HoldsIndexedEdges edgeBase₀ es₀ s₁.mem)
    (hes0_fr : edgeBase₀ + 4 * es₀.length ≤ s₁.frontier)
    (hinv0 : MSFLiftInv es [] es₀)
    (hfBudget_init : s₁.frontier + es.length +
      (1200 * es₀.length + 750 * n₀ + 2 * es₀.length * r0 + 100) ≤ fBudget)
    (hfit_budget : Fits w fBudget) :
    let env : PR02LoopEnv := ⟨r0, tableBase, s₁.frontier⟩
    let s₂ : Memory.State := ⟨s₁.mem, s₁.frontier + es.length⟩
    let st₀ : PR02LoopState := ⟨1, n₀, es₀.length, edgeBase₀, 0⟩
    let guard : PR02LoopEnv → PR02LoopState → Prop := fun _ st => 0 < st.cont
    whileSafe guard pr02LoopBodyProg pr02LoopBodyProgSafe w env (es.length + 1) st₀ s₂ ∧
    Memory.FramedTriple w s₂ (boundedWhile guard pr02LoopBodyProg env (es.length + 1) st₀)
      (20000 * es₀.length + 5000 * n₀ + 30 * optDepthMN es₀.length n₀ + 110) Set.univ
      fun stFin s₃ =>
        (stFin.numEdges = 0 ∨ stFin.numVerts ≤ 64 ∨ stFin.numVerts * r0 ≤ 2 * stFin.numEdges) ∧
        stFin.numVerts ≤ n₀ ∧ stFin.numEdges ≤ es₀.length ∧
        stFin.edgeBase + 4 * stFin.numEdges ≤ s₃.frontier ∧
        Memory.WellFormed w s₃ ∧
        Memory.Modifies (Set.Ico s₁.frontier (s₁.frontier + es.length)) s₂ s₃ ∧
        s₃.frontier ≤ fBudget ∧
        ∃ (accIds : List (Fin es.length)) (esCur : List (IndexedEdge stFin.numVerts)),
          esCur.length = stFin.numEdges ∧
          HoldsIndexedEdges stFin.edgeBase esCur s₃.mem ∧
          accIds.length = stFin.selLen ∧
          (∀ j (hj : j < accIds.length), s₃.mem (s₁.frontier + j) = accIds[j].val) ∧
          MSFLiftInv es accIds esCur := by
  have h16 : Fits w 16 := hfit_budget.of_le (by omega)
  have hfit_alloc : Fits w (s₁.frontier + es.length) := hfit_budget.of_le (by omega)
  let env : PR02LoopEnv := ⟨r0, tableBase, s₁.frontier⟩
  let s₂ : Memory.State := ⟨s₁.mem, s₁.frontier + es.length⟩
  let st₀ : PR02LoopState := ⟨1, n₀, es₀.length, edgeBase₀, 0⟩
  let guard : PR02LoopEnv → PR02LoopState → Prop := fun _ st => 0 < st.cont
  let S := Set.Ico s₁.frontier (s₁.frontier + es.length)
  let pot (st : PR02LoopState) (_ : Memory.State) : ℕ :=
    if st.cont = 1 then
      20000 * st.numEdges + 5000 * st.numVerts + 30 * optDepthMN st.numEdges st.numVerts + 110
    else 0
  let rank (st : PR02LoopState) (_ : Memory.State) : ℕ :=
    if st.cont = 1 then st.numEdges + 1 else 0
  obtain ⟨hsafe_loop, hv_loop, hstop, hinv_fin, -, hcost_loop⟩ :=
    boundedWhile_potential_spec guard pr02LoopBodyProg pr02LoopBodyProgSafe w env 0
      (PR02OuterLoopInv w nOrig n₀ es₀.length r0 s₁.frontier fBudget es s₂) rank pot S
      (fun a t hi hr hg => by
        rcases hi.1 with h | h <;> simp only [rank, guard, h, ↓reduceIte] at hr hg <;> omega)
      (fun a t hi hg => by
        obtain ⟨ha01, _, ha_n, ha_m, ha_eb, hwt, hmt, hfb_t, accIds, esCur, hesc_len, hholds_cur,
          ha_2m, hacc_len, hacc_mem, hinv_cur⟩ := hi
        have ha1 : a.cont = 1 := by
          simp only [guard] at hg
          omega
        simp only [ha1, ↓reduceIte, ← hesc_len] at hfb_t
        have hbelow : ∀ x < s₁.frontier, t.mem x = s₁.mem x := fun x hx =>
          hmt.mem_eq_of_not_mem (by dsimp only [s₂]; omega) (by simp only [Set.mem_Ico]; omega)
        obtain ⟨hsafe_b, hbd⟩ := pr02LoopBodyProg_spec (n₀ := n₀) (r0 := r0)
          (tableFrontier := s₁.frontier) (env := env) (st := a) h16 hwt rfl hr0_ge hr0_log rfl
          hesc_len.symm ha_n (ha_2m ha1) (htab1.congr htib1 hbelow) (htib1.mono le_rfl hbelow)
          (by
            have := hmt.1
            dsimp only [s₂] at this
            omega)
          le_rfl hmt.1 hholds_cur (hesc_len ▸ ha_eb) hacc_len hacc_mem hinv_cur (by fits)
        obtain ⟨hv_b, -, hmod_b, -, hfr_b, ha'01, ha'_exit, ha'_cont, ha'_n, ha'_m, ha'_eb, hwt',
          -, hcost_b, accIds', esNext, hnext_len, hnext_holds, -, hacc'_len, hacc'_mem,
          hinv_next⟩ := framedTriple_iff_realization.mp hbd
        have hmod_S : Memory.Modifies S t _ :=
          hmod_b.mono fun x hx => by
            simp only [env, S, Set.mem_Ico] at hx ⊢
            omega
        rw [hesc_len] at hcost_b
        refine ⟨hsafe_b, hv_b, ?_, hmod_S, ⟨ha'01, ha'_exit, ha'_n, by omega, ha'_eb, hwt',
          hmt.trans hmod_S, by omega, accIds', esNext, hnext_len, hnext_holds,
          fun h1' => by
            have := (ha'_cont h1').2.2.2.1
            omega,
          hacc'_len, hacc'_mem, hinv_next⟩, ?_⟩
        · simp only [pot, ha1, ↓reduceIte, add_zero]
          exact hcost_b
        · simp only [rank, ha1, ↓reduceIte]
          split_ifs with h1'
          · have := (ha'_cont h1').2.2.1
            omega
          · omega)
      (es.length + 1) st₀ s₂
      ⟨Or.inr rfl, fun h => absurd h one_ne_zero, le_rfl, le_rfl,
        by
          dsimp only [st₀, s₂]
          omega,
        ⟨hfit_alloc, hwf1.mem_fits⟩, .refl _ _, by simpa [st₀, s₂] using hfBudget_init,
        [], es₀, rfl, hes0_holds, fun _ => hn₀_le_2m, rfl,
        fun j hj => absurd hj (Nat.not_lt_zero _), hinv0⟩
      (by
        simp only [rank, st₀, ↓reduceIte]
        omega)
  have hst0 : ((Memory.spec 0).clientResult s₂
      (boundedWhile guard pr02LoopBodyProg env (es.length + 1) st₀)).cont = 0 :=
    Nat.eq_zero_of_not_pos hstop
  simp only [pot, st₀, hst0, Nat.zero_ne_one, ↓reduceIte, zero_mul, add_zero] at hcost_loop
  obtain ⟨-, hexit, hn, hm, heb, hwf, hmod, hfb, accIds, esCur, hl, hh, -, ha, hma, hi⟩ := hinv_fin
  simp only [hst0, Nat.zero_ne_one, ↓reduceIte, add_zero] at hfb
  exact ⟨hsafe_loop, framedTriple_iff_realization.mpr
    ⟨hv_loop, hcost_loop,
      ⟨Memory.frontier_le_clientState (w := 0) s₂ _, fun _ _ h => (h trivial).elim⟩,
      hexit hst0, hn, hm, heb, hwf, hmod, hfb, accIds, esCur, hl, hh, ha, hma, hi⟩⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
