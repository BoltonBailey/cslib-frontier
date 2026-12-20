/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Layout
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.Bridges
public import CslibFrontier.Foundations.Data.Nat.IterLog
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Eval
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.Driver
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Compaction
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BaseOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Subperm
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Partition Component Evaluation and Remainder MSF Solver

Word-RAM partition-round decision-tree evaluation and remainder-graph contraction subroutines toward
Section 5 (pp. 23–24) and Section 5.1 (pp. 25–27, Theorem 5.8 p. 27) of
[PettieRamachandran2002] (#8624):

1. Component decision-tree evaluation (`pr02EvalDTLoop`): reads per-round `(numVerts, numEdges,
   edgeBase)` and vertex-lift metadata, evaluates each simple partition component using
   `evalDecisionTreeProg`, lifts the resulting local MSF edges to global indices via
   `liftEdgesProg`, and concatenates them into `fcBase` in `O(m' + optDepthMN m' n + n)` time.
2. Remainder-graph solver (`pr02SolveHRemProg`): retags uncorrupted remainder edges `H_rem`,
   contracts endpoints onto conglomerate labels (`contractEdgesProg`, `compactVerticesProg`), solves
   the dense contracted graph via `denseCaseProg`, and lifts selected original `H_rem` edges via
   `liftHRemProg` in `O(|H_rem| + n')` time.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.EvalDTLoopArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encEvalDTLoopArgs`: argument bundle and encoding
  for `pr02EvalDTLoop`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.SolveHRemArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encSolveHRemArgs`: argument bundle and encoding
  for `pr02SolveHRemProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.SolveHRemResult`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encSolveHRemResult`: result bundle and encoding
  for `pr02SolveHRemProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02EvalDTLoop`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02EvalDTLoopSafe`: partition-round decision-tree
  evaluation loop and its safety domain.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02SolveHRemProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02SolveHRemProgSafe`: remainder-graph MSF
  subroutine returning a `SolveHRemResult` and its safety domain.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_pr02EvalDTLoop`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02EvalDTLoop_spec`: uniform `Realizes .exact`
  (`work = 0`) and `Memory.FramedTriple` specification for `pr02EvalDTLoop`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_pr02SolveHRemProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.pr02SolveHRemProg_spec`: uniform
  `Realizes .exact` (`work = 0`) and `Memory.FramedTriple` specification for `pr02SolveHRemProg`.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002], Section 5 (pp. 23–24) and Section 5.1 (pp. 25–27,
  Theorem 5.8 p. 27).
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase
open Cslib.ForMathlib.List (subperm_map)

/-! ## Public Argument Bundles -/

/-- Input arguments for `pr02EvalDTLoop`: round count, decision-tree lookup table base, component
metadata array base, lift-table metadata array base, and global output buffer base. -/
structure EvalDTLoopArgs where
  /-- Number of partition rounds `rounds.length`. -/
  numRounds : ℕ
  /-- Base address of precomputed decision-tree lookup table. -/
  tableBase : ℕ
  /-- Base address of 3-word `(numVerts, numEdges, edgeBase)` component metadata records. -/
  compMetaBase : ℕ
  /-- Base address of per-round vertex-lift array pointers. -/
  liftMetaBase : ℕ
  /-- Base address of global output stride-4 `IndexedEdge` buffer. -/
  fcBase : ℕ
  deriving DecidableEq

/-- Faithful 5-word encoding of `EvalDTLoopArgs` as
`[numRounds, tableBase, compMetaBase, liftMetaBase, fcBase]`. -/
word_enc_structure encEvalDTLoopArgs : EvalDTLoopArgs where
  numRounds : wordWords,
  tableBase : wordWords,
  compMetaBase : wordWords,
  liftMetaBase : wordWords,
  fcBase : wordWords

/-- Registered `WordEncoding` instance for `EvalDTLoopArgs`. -/
instance : WordEncoding EvalDTLoopArgs := ⟨5, encEvalDTLoopArgs⟩

/-- Input arguments for `pr02SolveHRemProg`: conglomerate count, base and length of remaining
uncorrupted edges `H_rem`, and conglomerate label map base. -/
structure SolveHRemArgs where
  /-- Number of conglomerate vertices `nConglom`. -/
  numConglom : ℕ
  /-- Base address of stride-4 remaining edges `H_rem`. -/
  hRemBase : ℕ
  /-- Number of edges in `H_rem`. -/
  hRemLen : ℕ
  /-- Base address of `n'`-word array mapping each vertex to its conglomerate label. -/
  conglomBase : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `SolveHRemArgs` as
`[numConglom, hRemBase, hRemLen, conglomBase]`. -/
word_enc_structure encSolveHRemArgs : SolveHRemArgs where
  numConglom : wordWords,
  hRemBase : wordWords,
  hRemLen : wordWords,
  conglomBase : wordWords

/-- Registered `WordEncoding` instance for `SolveHRemArgs`. -/
instance : WordEncoding SolveHRemArgs := ⟨4, encSolveHRemArgs⟩

/-- Output of `pr02SolveHRemProg`: base address and edge count of the lifted stride-4 `H_lift`
edge array. -/
structure SolveHRemResult where
  /-- Base address of the freshly allocated stride-4 lifted `H_lift` edge array. -/
  edgeBase : ℕ
  /-- Number of edges in `H_lift`. -/
  numEdges : ℕ
  deriving DecidableEq

/-- Faithful 2-word encoding of `SolveHRemResult` as `[edgeBase, numEdges]`. -/
word_enc_structure encSolveHRemResult : SolveHRemResult where
  edgeBase : wordWords,
  numEdges : wordWords

/-- Registered `WordEncoding` instance for `SolveHRemResult`. -/
instance : WordEncoding SolveHRemResult := ⟨2, encSolveHRemResult⟩

/-! ## Private Helper Records and Combinatorial Lemmas -/

private structure EvalDTLoopState where
  idx : ℕ
  fcLen : ℕ
  deriving DecidableEq

private word_enc_structure encEvalDTLoopState : EvalDTLoopState where
  idx : wordWords,
  fcLen : wordWords

private instance : WordEncoding EvalDTLoopState := ⟨2, encEvalDTLoopState⟩

private structure CompMetaArgs where
  compMetaBase : ℕ
  liftMetaBase : ℕ
  idx : ℕ
  deriving DecidableEq

private word_enc_structure encCompMetaArgs : CompMetaArgs where
  compMetaBase : wordWords,
  liftMetaBase : wordWords,
  idx : wordWords

private instance : WordEncoding CompMetaArgs := ⟨3, encCompMetaArgs⟩

private structure CompMeta where
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  liftBase : ℕ
  deriving DecidableEq

private word_enc_structure encCompMeta : CompMeta where
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  liftBase : wordWords

private instance : WordEncoding CompMeta := ⟨4, encCompMeta⟩

private structure EvalAndLiftArgs where
  tableBase : ℕ
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  liftBase : ℕ
  fcBase : ℕ
  fcLen : ℕ
  deriving DecidableEq

private word_enc_structure encEvalAndLiftArgs : EvalAndLiftArgs where
  tableBase : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  liftBase : wordWords,
  fcBase : wordWords,
  fcLen : wordWords

private instance : WordEncoding EvalAndLiftArgs := ⟨7, encEvalAndLiftArgs⟩

private theorem sum_verts_sub_one_take_le {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hinter : ∀ i : Fin rounds.length,
      (rounds[i.val].verts ∩ PartitionRoundWitness.prevVerts rounds i.val).card ≤ 1)
    {k : ℕ} (hk : k ≤ rounds.length) :
    ((rounds.take k).map fun r => r.verts.card - 1).sum ≤ n := by
  suffices ((rounds.take k).map fun r => r.verts.card - 1).sum ≤
      (PartitionRoundWitness.prevVerts rounds k).card from
    this.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  induction k with
  | zero => simp
  | succ k ih =>
    have hU : PartitionRoundWitness.prevVerts rounds (k + 1) =
        PartitionRoundWitness.prevVerts rounds k ∪ (rounds[k]'hk).verts := by
      ext x
      simp only [Finset.mem_union, PartitionRoundWitness.mem_prevVerts]
      exact ⟨fun ⟨j, hj, hxj⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hj).imp (⟨j, ·, hxj⟩)
          (fun heq => by simp only [heq] at hxj; exact hxj),
        fun h => h.elim (fun ⟨j, hj, hxj⟩ => ⟨j, Nat.lt_succ_of_lt hj, hxj⟩)
          (fun hxk => ⟨⟨k, hk⟩, Nat.lt_succ_self k, hxk⟩)⟩
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hU]
    have hcap := Finset.card_union_add_card_inter
      (PartitionRoundWitness.prevVerts rounds k) (rounds[k]'hk).verts
    have hi1 : ((rounds[k]'hk).verts ∩ PartitionRoundWitness.prevVerts rounds k).card ≤ 1 :=
      hinter ⟨k, hk⟩
    have hcard_pos := Finset.card_le_card (Finset.inter_subset_left
      (s₁ := (rounds[k]'hk).verts) (s₂ := PartitionRoundWitness.prevVerts rounds k))
    rw [Finset.inter_comm] at hcap
    have := ih (Nat.le_of_lt hk)
    omega

/-! ## Private Metadata Read and Decision-Tree Evaluation Helpers -/

private def readCompMeta (a : CompMetaArgs) : Memory.Prog CompMeta := do
  let vi ← Memory.read (a.compMetaBase + 3 * a.idx)
  let mi ← Memory.read (a.compMetaBase + 3 * a.idx + 1)
  let eb ← Memory.read (a.compMetaBase + 3 * a.idx + 2)
  let lb ← Memory.read (a.liftMetaBase + a.idx)
  pure ⟨vi, mi, eb, lb⟩

private def readCompMetaSafe (w : ℕ) (a : CompMetaArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  a.compMetaBase + 3 * a.idx + 2 < s.frontier ∧
  a.liftMetaBase + a.idx < s.frontier

private theorem realizes_readCompMeta : Realizes .exact
    readCompMeta WordEncoding.encode WordEncoding.encode
    readCompMetaSafe (fun _ _ => 0) := by
  unfold readCompMeta
  realize
  all_goals rcases h with ⟨h16, hlt1, hlt2⟩; have := hmem.frontier_fits; fits

private theorem readCompMeta_spec {w : ℕ} (a : CompMetaArgs) {s : Memory.State}
    (h16 : Fits w 16) (hlt1 : a.compMetaBase + 3 * a.idx + 2 < s.frontier)
    (hlt2 : a.liftMetaBase + a.idx < s.frontier) :
    readCompMetaSafe w a s ∧
    Memory.FramedTriple w s (readCompMeta a) 4 ∅ fun res s' =>
      res = ⟨s.mem (a.compMetaBase + 3 * a.idx), s.mem (a.compMetaBase + 3 * a.idx + 1),
        s.mem (a.compMetaBase + 3 * a.idx + 2), s.mem (a.liftMetaBase + a.idx)⟩ ∧
      s' = s := by
  refine ⟨⟨h16, hlt1, hlt2⟩, ?_⟩
  unfold readCompMeta
  framed_triple

private def evalAndLiftNonEmptyRaw (d : EvalAndLiftArgs) : Memory.Prog ℕ := do
  let tmpOut ← Memory.allocDirty (4 * d.numEdges)
  let fLen ← evalDecisionTreeProg ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩
  liftEdgesProg ⟨tmpOut, d.liftBase, d.fcBase, d.fcLen, fLen⟩

private def evalAndLiftNonEmptySafe (w : ℕ) (d : EvalAndLiftArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (s.frontier + 4 * d.numEdges) ∧
  let tmpOut := s.frontier
  let s₁ : Memory.State := ⟨s.mem, s.frontier + 4 * d.numEdges⟩
  evalDecisionTreeProgSafe w ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩ s₁ ∧
  let fLen := (Memory.spec 0).clientResult s₁
    (evalDecisionTreeProg ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (evalDecisionTreeProg ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, tmpOut⟩)
  liftEdgesProgSafe w ⟨tmpOut, d.liftBase, d.fcBase, d.fcLen, fLen⟩ s₂

private theorem realizes_evalAndLiftNonEmptyRaw : Realizes .exact
    evalAndLiftNonEmptyRaw WordEncoding.encode WordEncoding.encode
    evalAndLiftNonEmptySafe (fun _ _ => 0) := by
  unfold evalAndLiftNonEmptyRaw
  realize [realizes_evalDecisionTreeProg, realizes_liftEdgesProg]
  all_goals rcases h with ⟨h16, hf, hdt, hlift⟩; have := hmem.frontier_fits; first
    | exact hdt | exact hlift | fits

private def evalAndLiftDTComp (d : EvalAndLiftArgs) : Memory.Prog ℕ :=
  if d.numEdges = 0 then pure d.fcLen else evalAndLiftNonEmptyRaw d

private def evalAndLiftDTCompSafe (w : ℕ) (d : EvalAndLiftArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ (d.numEdges = 0 → Fits w d.fcLen) ∧
  (0 < d.numEdges → evalAndLiftNonEmptySafe w d s)

private theorem realizes_evalAndLiftDTComp : Realizes .exact
    evalAndLiftDTComp WordEncoding.encode WordEncoding.encode
    evalAndLiftDTCompSafe (fun _ _ => 0) := by
  unfold evalAndLiftDTComp
  realize [realizes_evalAndLiftNonEmptyRaw]
  exact h.2.2 (by omega)

private theorem evalAndLiftDTComp_spec {w r0 tableFrontier n : ℕ}
    {r : PartitionRoundWitness n} {tableBase eb lb fcBase fcLen : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hr_le : r.numVerts ≤ r0)
    (hlift_inj : Function.Injective r.lift)
    (hverts : ∀ e ∈ r.compGlobal, e.u ∈ r.verts ∧ e.v ∈ r.verts)
    (hnoiso : 1 ≤ r.compLocal.length → r.numVerts ≤ 2 * r.compLocal.length)
    (hsimp : IsSimple (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)))
    (heb : HoldsIndexedEdges eb r.compLocal s.mem)
    (heb_fr : eb + 4 * r.compLocal.length ≤ s.frontier)
    (hlb : ∀ k : Fin r.numVerts, s.mem (lb + k.val) = (r.lift k).val)
    (htab : HoldsDTTable r0 tableBase s.mem)
    (htib : DTTableInBounds r0 tableBase tableFrontier s.mem)
    (htf : tableFrontier ≤ s.frontier)
    (hfc_fr : fcBase + 4 * (fcLen + (r.verts.card - 1)) ≤ s.frontier)
    (hlb_fc : lb + r.numVerts ≤ fcBase)
    (hfit : Fits w (s.frontier + (5 * r.compLocal.length + r.compLocal.length * r0))) :
    let d : EvalAndLiftArgs := ⟨tableBase, r.numVerts, r.compLocal.length, eb, lb, fcBase, fcLen⟩
    let optD := optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))
    evalAndLiftDTCompSafe w d s ∧
    Memory.FramedTriple w s (evalAndLiftDTComp d) (25 * r.compLocal.length + 15 * optD + 16)
      (Set.Ico (fcBase + 4 * fcLen) (fcBase + 4 * (fcLen + (r.verts.card - 1))))
      fun fcLen' s' =>
        fcLen ≤ fcLen' ∧
        fcLen' ≤ fcLen + (r.verts.card - 1) ∧
        fcLen' ≤ fcLen + r.compLocal.length ∧
        s.frontier ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + (5 * r.compLocal.length + r.compLocal.length * r0) ∧
        Memory.WellFormed w s' ∧
        (∃ F_i : List (IndexedEdge n),
          F_i.length = fcLen' - fcLen ∧
          F_i.Subperm r.compGlobal ∧
          HoldsIndexedEdges (fcBase + 4 * fcLen) F_i s'.mem ∧
          IsMinSpanningForest (List.map IndexedEdge.toWeighted r.compGlobal)
            (List.map IndexedEdge.toWeighted F_i)) := by
  by_cases hm0 : r.compLocal.length = 0
  · have hglob_nil : r.compGlobal = [] := by
      simp [PartitionRoundWitness.compGlobal, List.eq_nil_of_length_eq_zero hm0]
    refine ⟨⟨h16, fun _ => by dsimp only; fits, fun h => by simp [hm0] at h⟩, ?_⟩
    simp only [evalAndLiftDTComp, hm0, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨le_rfl, by omega, by omega, le_rfl, by omega, hwf,
      [], by simp, by simp [hglob_nil], by simp [HoldsIndexedEdges],
      by simpa [hglob_nil] using ⟨⟨List.Subperm.refl _, isAcyclic_nil, rfl⟩,
        fun _ _ => Nat.zero_le _⟩⟩
  · have hm_pos : 0 < r.compLocal.length := Nat.pos_of_ne_zero hm0
    let s₁ : Memory.State := ⟨s.mem, s.frontier + 4 * r.compLocal.length⟩
    have hfit_alloc : Fits w (s.frontier + 4 * r.compLocal.length) := by fits
    have hchoose : r.numVerts.choose 2 ≤ r.compLocal.length * r0 := by
      rw [Nat.choose_two_right]
      exact Nat.div_le_of_le_mul <|
        (Nat.mul_le_mul (hnoiso hm_pos) (by omega)).trans_eq (Nat.mul_assoc 2 _ _)
    obtain ⟨fLen, s₂, h_fLen, h_s2, hdt, hmod_dt, hsafe_dt, hwf₂, hs2_fr, -,
      F_loc, hFloc_len, hFloc_sub, hFloc_holds, hFloc_msf⟩ :=
      (evalDecisionTreeProg_spec (r0 := r0) (tableFrontier := tableFrontier)
        (d := ⟨tableBase, r.numVerts, r.compLocal.length, eb, s.frontier⟩)
        (C := r.compLocal) (s := s₁) h16 ⟨hfit_alloc, hwf.mem_fits⟩ hr_le rfl hsimp heb
        (by dsimp only [s₁]; omega) (by dsimp only [s₁]; omega) (Or.inl heb_fr) htab htib
        (htf.trans (by dsimp only [s₁]; omega)) (fun x hx _ => by dsimp only at *; omega)
        (by dsimp only [s₁]; fits)).exists_eq
    dsimp only [s₁] at hs2_fr hFloc_holds
    have hs2_ge : s.frontier + 4 * r.compLocal.length ≤ s₂.frontier := hmod_dt.1
    let F_i := F_loc.map fun e => (⟨r.lift e.u, r.lift e.v, e.weight, e.id⟩ : IndexedEdge n)
    have hFi_sub : F_i.Subperm r.compGlobal := subperm_map _ hFloc_sub
    have hFi_msf : IsMinSpanningForest (List.map IndexedEdge.toWeighted r.compGlobal)
        (List.map IndexedEdge.toWeighted F_i) := by
      have hm_eq : List.map IndexedEdge.toWeighted F_i =
          contractEdgeList r.lift (List.map IndexedEdge.toWeighted F_loc) := by
        simp [F_i, contractEdgeList, List.map_map, Function.comp, contractEdge,
          IndexedEdge.toWeighted]
      exact hm_eq ▸ compactVertices_isMinSpanningForest hlift_inj rfl hFloc_msf
    have hFloc_card : F_loc.length ≤ r.verts.card - 1 := by
      simpa [F_i] using isAcyclic_length_le_finset_sub_one r.verts _ hFi_msf.1.2.1 fun e he => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he; exact hverts e' (hFi_sub.subset he')
    have hF_le : F_loc.length ≤ r.compLocal.length := hFloc_sub.length_le
    have hlift := liftEdgesProg_spec (lift := r.lift) (dstBase := fcBase) (dstOff := fcLen)
      (s := s₂) h16 hwf₂ hFloc_holds (by omega)
      (fun k => (hmod_dt.2 _ (by dsimp only [s₁]; omega) (by region_omega)).trans (hlb k))
      (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
    rw [← hFloc_len] at h_fLen hdt
    refine ⟨⟨h16, fun h => by dsimp only at h; omega, fun _ => ?_⟩, ?_⟩
    · unfold evalAndLiftNonEmptySafe liftEdgesProgSafe
      refine ⟨h16, hfit_alloc, hsafe_dt, ?_⟩
      dsimp only
      rw [h_fLen, h_s2]
      exact ⟨h16, by omega, Or.inr (by omega), fun k hk => by
        obtain ⟨hu, hv⟩ := hFloc_holds.endpoints_lt k hk; exact ⟨by omega, by omega⟩, by omega⟩
    obtain ⟨res, s', _, _, hlift, _, hres, hfr, hwf', hholds⟩ := hlift.exists_eq
    simp only [evalAndLiftDTComp, hm0, ↓reduceIte, evalAndLiftNonEmptyRaw]
    apply Memory.FramedTriple.drop_fresh
    framed_triple
    exact ⟨by omega, by omega, by omega, by omega, by omega, hwf',
      F_i, by simp [F_i]; omega, hFi_sub, by simpa [F_i] using hholds, hFi_msf⟩

/-! ## Partition Decision-Tree Evaluation Loop (`pr02EvalDTLoop`) -/

private def pr02EvalDTLoopStep (p : EvalDTLoopArgs × EvalDTLoopState) :
    Memory.Prog EvalDTLoopState := do
  let env := p.1
  let st := p.2
  let cm ← readCompMeta ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩
  let fcLen' ← evalAndLiftDTComp
    ⟨env.tableBase, cm.numVerts, cm.numEdges, cm.edgeBase, cm.liftBase, env.fcBase, st.fcLen⟩
  pure ⟨st.idx + 1, fcLen'⟩

private def pr02EvalDTLoopStepSafe (w : ℕ) (p : EvalDTLoopArgs × EvalDTLoopState)
    (s : Memory.State) : Prop :=
  let env := p.1
  let st := p.2
  Fits w 16 ∧ Fits w (st.idx + 1) ∧
  readCompMetaSafe w ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩ s ∧
  let cm := (Memory.spec 0).clientResult s
    (readCompMeta ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩)
  let s₁ := (Memory.spec 0).clientState s
    (readCompMeta ⟨env.compMetaBase, env.liftMetaBase, st.idx⟩)
  evalAndLiftDTCompSafe w
    ⟨env.tableBase, cm.numVerts, cm.numEdges, cm.edgeBase, cm.liftBase, env.fcBase, st.fcLen⟩ s₁

private abbrev EvalDTLoopInv (w r0 n : ℕ) (rounds : List (PartitionRoundWitness n))
    (fcBase : ℕ) (s₀ : Memory.State) (k : ℕ) (st : EvalDTLoopState) (t : Memory.State) : Prop :=
  st.idx = k ∧
  st.fcLen ≤ ((rounds.take k).map fun r => r.verts.card - 1).sum ∧
  t.frontier ≤ s₀.frontier + 5 * ((rounds.take k).map fun r => r.compLocal.length).sum +
    ((rounds.take k).map fun r => r.compLocal.length).sum * r0 ∧
  Memory.WellFormed w t ∧
  ∃ F_comps : List (List (IndexedEdge n)),
    ∃ (_ : F_comps.length = k),
      F_comps.flatten.length = st.fcLen ∧
      HoldsIndexedEdges fcBase F_comps.flatten t.mem ∧
      ∀ i (hi : i < k) (hir : i < rounds.length),
        (F_comps[i]'(by omega)).Subperm (rounds[i]'hir).compGlobal ∧
        IsMinSpanningForest ((rounds[i]'hir).compGlobal.map IndexedEdge.toWeighted)
          ((F_comps[i]'(by omega)).map IndexedEdge.toWeighted)

private theorem realizes_pr02EvalDTLoopStep : Realizes .exact
    pr02EvalDTLoopStep
    (appendWords (WordEncoding.encode (α := EvalDTLoopArgs))
      (WordEncoding.encode (α := EvalDTLoopState)))
    (WordEncoding.encode (α := EvalDTLoopState))
    pr02EvalDTLoopStepSafe (fun _ _ => 0) := by
  unfold pr02EvalDTLoopStep
  realize [realizes_readCompMeta, realizes_evalAndLiftDTComp]
  all_goals rcases h with ⟨h16, hf, hrc, hev⟩; have := hmem.frontier_fits; first
    | exact hrc | exact hev | fits

/-- Evaluate all `env.numRounds` simple partition components via the precomputed decision-tree
table `env.tableBase`, lift each component MSF through its vertex-lift array, and concatenate the
global MSF edges into `env.fcBase`, returning the total edge count. -/
def pr02EvalDTLoop (env : EvalDTLoopArgs) : Memory.Prog ℕ := do
  let res ← iterate pr02EvalDTLoopStep env env.numRounds ⟨0, 0⟩
  pure res.fcLen

/-- Safety domain for `pr02EvalDTLoop`. -/
def pr02EvalDTLoopSafe (w : ℕ) (env : EvalDTLoopArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  iterationSafe pr02EvalDTLoopStep pr02EvalDTLoopStepSafe w env env.numRounds ⟨0, 0⟩ s

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `pr02EvalDTLoop`. -/
theorem realizes_pr02EvalDTLoop : Realizes .exact
    pr02EvalDTLoop WordEncoding.encode WordEncoding.encode
    pr02EvalDTLoopSafe (fun _ _ => 0) := by
  unfold pr02EvalDTLoop
  realize [realizes_pr02EvalDTLoopStep]
  exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- Framed specification for `pr02EvalDTLoop`: evaluates all partition components via
`evalDecisionTreeProg` and lifts their MSFs into `fcBase`, modifying only
`Set.Ico fcBase (fcBase + 4 * n)`, in at most `25 * m' + 15 * optDepthMN m' n + 20 * n` memory
operations. -/
theorem pr02EvalDTLoop_spec {w r0 tableFrontier n m' : ℕ}
    {rounds : List (PartitionRoundWitness n)} {H_rem : List (IndexedEdge n)}
    {es' : List (IndexedEdge n)}
    {tableBase compMetaBase liftMetaBase fcBase : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hsimp_es' : IsSimple (edgeEnds (es'.map IndexedEdge.toWeighted)))
    (hperm : ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
      (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm es')
    (hes'_len : es'.length ≤ m')
    (hrounds_le : rounds.length ≤ n)
    (htab : HoldsDTTable r0 tableBase s.mem)
    (htib : DTTableInBounds r0 tableBase tableFrontier s.mem)
    (htf_fc : tableFrontier ≤ fcBase)
    (hmeta_fc : compMetaBase + 3 * rounds.length ≤ fcBase)
    (hlift_fc : liftMetaBase + rounds.length ≤ fcBase)
    (hfc_s : fcBase + 4 * n ≤ s.frontier)
    (hrounds_meta : PartitionRoundMeta r0 compMetaBase liftMetaBase rounds s.mem)
    (hrounds_fc : ∀ i : Fin rounds.length,
      let r := rounds[i.val]'i.isLt
      s.mem (compMetaBase + 3 * i.val + 2) + 4 * r.compLocal.length ≤ fcBase ∧
      s.mem (liftMetaBase + i.val) + r.numVerts ≤ fcBase)
    (hfit : Fits w (s.frontier + 5 * m' + m' * r0)) :
    let env : EvalDTLoopArgs := ⟨rounds.length, tableBase, compMetaBase, liftMetaBase, fcBase⟩
    pr02EvalDTLoopSafe w env s ∧
    Memory.FramedTriple w s (pr02EvalDTLoop env)
      (25 * m' + 15 * optDepthMN m' n + 20 * n) (Set.Ico fcBase (fcBase + 4 * n))
      fun fcLen s' =>
        fcLen ≤ n ∧
        s.frontier ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + 5 * m' + m' * r0 ∧
        Memory.WellFormed w s' ∧
        ∃ F_comps : List (List (IndexedEdge n)),
          ∃ (hF_len : F_comps.length = rounds.length),
            F_comps.flatten.length = fcLen ∧
            HoldsIndexedEdges fcBase F_comps.flatten s'.mem ∧
            ∀ i : Fin rounds.length,
              (F_comps[i.val]'(by omega)).Subperm rounds[i.val].compGlobal ∧
              IsMinSpanningForest
                (rounds[i.val].compGlobal.map IndexedEdge.toWeighted)
                ((F_comps[i.val]'(by omega)).map IndexedEdge.toWeighted) := by
  have hsum_edges_le : (rounds.map fun r => r.compLocal.length).sum ≤ m' := by
    have := hperm.length_eq
    simp only [List.length_append, List.length_flatMap, PartitionRoundWitness.compGlobal_length]
      at this
    omega
  have hfit_tot : Fits w (s.frontier + 5 * (rounds.map fun r => r.compLocal.length).sum +
      (rounds.map fun r => r.compLocal.length).sum * r0) := by stride_omega
  have hopt_sum : (rounds.map fun r =>
      optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))).sum ≤ optDepthMN m' n :=
    (partition_optDepth_sum_le hsimp_es'
      ((List.sublist_append_left _ _).subperm.trans
        ((List.sublist_append_left _ _).subperm.trans hperm.subperm))
      fun i => ⟨hrounds_meta.lift_injective i, hrounds_meta.compGlobal_verts i,
        hrounds_meta.inter_prev_card_le_one i⟩).trans (optDepthMN_mono_m hes'_len)
  let S : Set ℕ := Set.Ico fcBase (fcBase + 4 * n)
  let pot (k : ℕ) : ℕ :=
    25 * ((rounds.drop k).map fun r => r.compLocal.length).sum +
      15 * ((rounds.drop k).map fun r =>
        optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))).sum
  obtain ⟨hsafe_it, hit⟩ := Memory.FramedTriple.iterate_potential (w := w)
      (body := pr02EvalDTLoopStep) (safe := pr02EvalDTLoopStepSafe)
      (d := ⟨rounds.length, tableBase, compMetaBase, liftMetaBase, fcBase⟩) (S := S) (B := 20)
      (n := rounds.length) (a₀ := ⟨0, 0⟩) (Q := EvalDTLoopInv w r0 n rounds fcBase s rounds.length)
      pot (EvalDTLoopInv w r0 n rounds fcBase s)
      ⟨rfl, by simp, by simp, hwf, [], rfl, rfl, by simp [HoldsIndexedEdges],
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      (fun k hk st t hinv hmod => by
        obtain ⟨hidx, hfc_le, ht_fr, htwf, F_comps, hF_len, hF_flat, hF_holds, hF_msf⟩ := hinv
        rcases st with ⟨idx, fcLen⟩
        dsimp only at hidx hfc_le hF_flat ⊢
        subst idx
        have hs_t := hmod.1
        have hframe : ∀ a < fcBase, t.mem a = s.mem a := fun a ha =>
          hmod.2 a (by omega) (by region_omega)
        have hmeta_t := hrounds_meta.congr hframe hmeta_fc hlift_fc hrounds_fc
        obtain ⟨heb_fc, hlb_fc⟩ := hrounds_fc ⟨k, hk⟩
        dsimp only at heb_fc hlb_fc
        rw [← hframe (compMetaBase + 3 * k + 2) (by omega)] at heb_fc
        rw [← hframe (liftMetaBase + k) (by omega)] at hlb_fc
        set r := rounds[k]'hk
        set eb := t.mem (compMetaBase + 3 * k + 2)
        set lb := t.mem (liftMetaBase + k)
        have hsum_succ (f : PartitionRoundWitness n → ℕ) :
            ((rounds.take (k + 1)).map f).sum = ((rounds.take k).map f).sum + f r := by
          rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
          simp [r]
        have hsum_take1 := sum_verts_sub_one_take_le rounds hrounds_meta.inter_prev_card_le_one
          (k := k + 1) (by omega)
        have hsum_take1_eq := hsum_succ fun x => x.verts.card - 1
        have hsum_edges1 : ((rounds.take k).map fun x => x.compLocal.length).sum +
            r.compLocal.length ≤ (rounds.map fun x => x.compLocal.length).sum := hsum_succ _ ▸
          List.Sublist.sum_le_sum ((List.take_sublist (k + 1) rounds).map _)
            (fun _ _ => Nat.zero_le _)
        obtain ⟨hsafe_rc, hrc_ft⟩ := readCompMeta_spec (w := w) ⟨compMetaBase, liftMetaBase, k⟩
          (s := t) h16 (by dsimp only; omega) (by dsimp only; omega)
        obtain ⟨_, _, hres_rc, hst_rc, hrc_eq, -, hr_rc, hs_rc⟩ := hrc_ft.exists_eq
        rw [hmeta_t.numVerts_eq ⟨k, hk⟩, hmeta_t.numEdges_eq ⟨k, hk⟩] at hr_rc
        subst hr_rc hs_rc
        obtain ⟨hsafe_ev, hev_ft⟩ := evalAndLiftDTComp_spec (r := r) (eb := eb) (lb := lb)
          (fcBase := fcBase) (fcLen := fcLen) h16 htwf (hmeta_t.numVerts_le ⟨k, hk⟩)
          (hmeta_t.lift_injective ⟨k, hk⟩) (hmeta_t.compGlobal_verts ⟨k, hk⟩)
          (hmeta_t.numVerts_le_two_mul ⟨k, hk⟩) (hmeta_t.isSimple ⟨k, hk⟩)
          (hmeta_t.holdsEdges ⟨k, hk⟩) (by omega) (hmeta_t.lift_eq ⟨k, hk⟩)
          (htab.congr htib fun a ha => hframe a (ha.trans_le htf_fc))
          (htib.mono le_rfl fun a ha => hframe a (ha.trans_le htf_fc))
          (by omega) (by omega) (by omega)
          (by stride_omega [(Nat.add_mul ((rounds.take k).map (·.compLocal.length)).sum
            r.compLocal.length r0)])
        obtain ⟨fcLen', t', _, _, hev_ft, hm, hfcl_le, hfcl_ub, _, _, hs'_fr, hwf', F_k, hFk_len,
          hFk_sub, hFk_holds, hFk_msf⟩ := hev_ft.exists_eq
        refine ⟨⟨h16, by dsimp only; fits, hsafe_rc,
            by dsimp only; rw [hres_rc, hst_rc]; exact hsafe_ev⟩,
          25 * r.compLocal.length +
            15 * optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) + 20,
          by
            dsimp only [pot, r]
            rw [List.drop_eq_getElem_cons hk, List.map_cons, List.map_cons,
              List.sum_cons, List.sum_cons]
            omega, ?_⟩
        framed_triple [pr02EvalDTLoopStep]
        dsimp only [EvalDTLoopInv]
        refine ⟨rfl, by rw [hsum_take1_eq]; omega, by rw [hsum_succ, Nat.add_mul]; omega, hwf',
          F_comps ++ [F_k], by simp [hF_len],
          by
            rw [List.flatten_concat, List.length_append, hF_flat, hFk_len]
            omega,
          by
            rw [List.flatten_concat]
            exact holdsIndexedEdges_append (hF_holds.congr fun a ha ha2 => hm.2 a (by omega)
              (by rw [hF_flat] at ha2; simp only [Set.mem_Ico]; omega)) (hF_flat ▸ hFk_holds),
          fun i hi hir => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · rw [List.getElem_append_left (by omega)]
          exact hF_msf i hik hir
        · rw [List.getElem_append_right (by omega)]
          simpa [hF_len] using ⟨hFk_sub, hFk_msf⟩)
      fun _ _ h _ => h
  have hsum_le : (rounds.map fun r => r.verts.card - 1).sum ≤ n := by
    simpa using sum_verts_sub_one_take_le rounds hrounds_meta.inter_prev_card_le_one le_rfl
  obtain ⟨st, t, _, _, hit, hm, _, hfc_le, hs'_fr, hwf', F_comps, hF_len, hF_flat, hF_holds,
    hF_msf⟩ := hit.exists_eq
  refine ⟨⟨h16, hsafe_it⟩, ?_⟩
  unfold pr02EvalDTLoop
  framed_triple
  · rw [List.take_length] at hfc_le hs'_fr
    exact ⟨hfc_le.trans hsum_le, hm.1, by stride_omega, hwf', F_comps, hF_len, hF_flat, hF_holds,
      fun i => hF_msf i.val i.isLt i.isLt⟩
  · simp only [pot, List.drop_zero]
    omega

/-! ## Remainder-Graph Contraction and MSF Solver (`pr02SolveHRemProg`) -/

private def pr02SolveHRemPrep (d : SolveHRemArgs) : Memory.Prog CompactResult := do
  let retagBase ← retagIndexedProg ⟨d.hRemBase, d.hRemLen⟩
  let conglomEdgeBase ← contractEdgesProg ⟨d.hRemLen, retagBase, d.conglomBase⟩
  compactVerticesProg ⟨d.numConglom, d.hRemLen, conglomEdgeBase⟩

private def pr02SolveHRemPrepSafe (w : ℕ) (d : SolveHRemArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  retagIndexedProgSafe w ⟨d.hRemBase, d.hRemLen⟩ s ∧
  let rb := (Memory.spec 0).clientResult s (retagIndexedProg ⟨d.hRemBase, d.hRemLen⟩)
  let s₁ := (Memory.spec 0).clientState s (retagIndexedProg ⟨d.hRemBase, d.hRemLen⟩)
  Fits w (s₁.frontier + 4 * d.hRemLen) ∧
  (∀ j < d.hRemLen, rb + 4 * j + 3 < s₁.frontier ∧
    d.conglomBase + s₁.mem (rb + 4 * j) < s₁.frontier ∧
    d.conglomBase + s₁.mem (rb + 4 * j + 1) < s₁.frontier) ∧
  let ceb := (Memory.spec 0).clientResult s₁
    (contractEdgesProg ⟨d.hRemLen, rb, d.conglomBase⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (contractEdgesProg ⟨d.hRemLen, rb, d.conglomBase⟩)
  ceb + 4 * d.hRemLen ≤ s₂.frontier ∧
  Fits w (s₂.frontier + (d.numConglom + 4 * d.hRemLen + 1)) ∧
  ∀ j < d.hRemLen,
    s₂.mem (ceb + 4 * j) < d.numConglom ∧ s₂.mem (ceb + 4 * j + 1) < d.numConglom

private theorem realizes_pr02SolveHRemPrep : Realizes .exact
    pr02SolveHRemPrep WordEncoding.encode WordEncoding.encode
    pr02SolveHRemPrepSafe (fun _ _ => 0) := by
  unfold pr02SolveHRemPrep
  realize [realizes_retagIndexedProg, realizes_contractEdgesProg, realizes_compactVerticesProg]
  all_goals rcases h with ⟨_, _, _, _, _, _, _⟩; assumption

private def pr02SolveHRemNonEmpty (d : SolveHRemArgs) : Memory.Prog SolveHRemResult := do
  let compRes ← pr02SolveHRemPrep d
  let denseRes ← denseCaseProg ⟨compRes.numVertices, d.hRemLen, compRes.edgeBase⟩
  let liftBase ← liftHRemProg ⟨d.hRemBase, denseRes.edgeBase, denseRes.numEdges⟩
  pure ⟨liftBase, denseRes.numEdges⟩

private def pr02SolveHRemNonEmptySafe (w : ℕ) (d : SolveHRemArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  pr02SolveHRemPrepSafe w d s ∧
  let cr := (Memory.spec 0).clientResult s (pr02SolveHRemPrep d)
  let s₁ := (Memory.spec 0).clientState s (pr02SolveHRemPrep d)
  Fits w 16 ∧ cr.edgeBase + 4 * d.hRemLen ≤ s₁.frontier ∧
  Fits w (s₁.frontier + (21 * d.hRemLen + 8 * cr.numVertices +
    76 * d.hRemLen * Nat.iterClogBeta ((2 * d.hRemLen) / cr.numVertices) cr.numVertices + 3)) ∧
  (∀ j < d.hRemLen,
    s₁.mem (cr.edgeBase + 4 * j) < cr.numVertices ∧
    s₁.mem (cr.edgeBase + 4 * j + 1) < cr.numVertices) ∧
  let dr := (Memory.spec 0).clientResult s₁
    (denseCaseProg ⟨cr.numVertices, d.hRemLen, cr.edgeBase⟩)
  let s₂ := (Memory.spec 0).clientState s₁
    (denseCaseProg ⟨cr.numVertices, d.hRemLen, cr.edgeBase⟩)
  liftHRemProgSafe w ⟨d.hRemBase, dr.edgeBase, dr.numEdges⟩ s₂

private theorem realizes_pr02SolveHRemNonEmpty : Realizes .exact
    pr02SolveHRemNonEmpty WordEncoding.encode WordEncoding.encode
    pr02SolveHRemNonEmptySafe (fun _ _ => 0) := by
  unfold pr02SolveHRemNonEmpty
  realize [realizes_pr02SolveHRemPrep, realizes_denseCaseProg, realizes_liftHRemProg]
  all_goals rcases h with ⟨_, _, _, _, _, _, _⟩; assumption

/-- Contract remaining uncorrupted edges `H_rem` along the conglomerate map `conglomBase`, solve
the resulting dense contracted graph with `denseCaseProg`, and lift the selected original `H_rem`
edges into a freshly allocated stride-4 edge array returned as a `SolveHRemResult`. -/
def pr02SolveHRemProg (a : SolveHRemArgs) : Memory.Prog SolveHRemResult :=
  if a.hRemLen = 0 then pure ⟨a.hRemBase, 0⟩ else pr02SolveHRemNonEmpty a

/-- Safety domain for `pr02SolveHRemProg`. -/
def pr02SolveHRemProgSafe (w : ℕ) (a : SolveHRemArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ (a.hRemLen = 0 → Fits w a.hRemBase) ∧
  (0 < a.hRemLen → pr02SolveHRemNonEmptySafe w a s)

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `pr02SolveHRemProg`. -/
theorem realizes_pr02SolveHRemProg : Realizes .exact
    pr02SolveHRemProg WordEncoding.encode WordEncoding.encode
    pr02SolveHRemProgSafe (fun _ _ => 0) := by
  unfold pr02SolveHRemProg
  realize [realizes_pr02SolveHRemNonEmpty]
  exact h.2.2 (by omega)

/-- Framed specification for `pr02SolveHRemProg`: contracts `H_rem` onto conglomerate vertices,
computes a contracted MSF via `denseCaseProg`, and emits the lifted `H_lift ⊆ H_rem` into a fresh
stride-4 edge array (`SolveHRemResult`) in at most `3659 * H_rem.length + 17801 * n' + 16` memory
operations while preserving all cells below `s.frontier` (`Modifies ∅`). -/
theorem pr02SolveHRemProg_spec {w n' nConglom n₀ r0 hRemBase conglomBase : ℕ}
    {rounds : List (PartitionRoundWitness n')} {H_rem : List (IndexedEdge n')}
    {conglomFn : Fin n' → Fin nConglom} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hn'_le : n' ≤ n₀) (hnConglom_le : nConglom ≤ n')
    (hr0_log : max 1 (Nat.iterLog 3 n₀) ≤ r0)
    (hrem_holds : HoldsIndexedEdges hRemBase H_rem s.mem)
    (hrem_lt : hRemBase + 4 * H_rem.length ≤ s.frontier)
    (hconglom_mem : ∀ u : Fin n', s.mem (conglomBase + u.val) = (conglomFn u).val)
    (hconglom_lt : conglomBase + n' ≤ s.frontier)
    (hcov : ∀ x : Fin n', ∃ r ∈ rounds, x ∈ r.verts)
    (hconglom_rel : ∀ x y : Fin n', conglomFn x = conglomFn y ↔
      (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true)
    (hstop : ∀ i : Fin rounds.length,
      r0 ≤ (rounds[i.val]'i.isLt).verts.card ∨
      (∃ j : Fin rounds.length, j.val < i.val ∧
        ((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∨
      ((∀ j : Fin rounds.length, j ≠ i →
        ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
        ∀ e ∈ H_rem, e.u ∉ (rounds[i.val]'i.isLt).verts ∧
          e.v ∉ (rounds[i.val]'i.isLt).verts))
    (hfit : Fits w (s.frontier + 341 * H_rem.length + 1529 * n' + 3)) :
    let d : SolveHRemArgs := ⟨nConglom, hRemBase, H_rem.length, conglomBase⟩
    pr02SolveHRemProgSafe w d s ∧
    Memory.FramedTriple w s (pr02SolveHRemProg d)
      (3659 * H_rem.length + 17801 * n' + 16) ∅ fun res s' =>
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        res.numEdges * r0 ≤ n' ∧
        res.numEdges ≤ H_rem.length ∧
        s.frontier ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + 341 * H_rem.length + 1529 * n' + 3 ∧
        Memory.WellFormed w s' ∧
        ∃ H_lift : List (IndexedEdge n'),
          H_lift.length = res.numEdges ∧
          HoldsIndexedEdges res.edgeBase H_lift s'.mem ∧
          H_lift.Subperm H_rem ∧
          IsMinSpanningForest
            (contractEdgeList conglomFn (H_rem.map IndexedEdge.toWeighted))
            (contractEdgeList conglomFn (H_lift.map IndexedEdge.toWeighted)) := by
  let d : SolveHRemArgs := ⟨nConglom, hRemBase, H_rem.length, conglomBase⟩
  by_cases hm0 : H_rem.length = 0
  · obtain rfl : H_rem = [] := List.eq_nil_of_length_eq_zero hm0
    refine ⟨⟨h16, fun _ => by dsimp only; fits, fun h => by simp at h⟩, ?_⟩
    simp only [pr02SolveHRemProg, List.length_nil, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨by simpa using hrem_lt, by simp, Nat.zero_le _, le_rfl,
      by omega, hwf, [], rfl, fun _ hi => by simp at hi, List.Subperm.refl _,
      ⟨⟨List.Subperm.refl _, isAcyclic_nil, rfl⟩, fun _ _ => Nat.zero_le _⟩⟩
  · -- Stage 1: retag, contract onto conglomerate labels, and compact active conglomerates.
    obtain ⟨rb, s₁, h_rb, h_s1, h1, hmod1, hrb_eq, hs1_fr, hwf1, hholds1⟩ :=
      (retagIndexedProg_spec h16 hwf hrem_holds hrem_lt (by fits)).exists_eq
    obtain ⟨ceb, s₂, h_ceb, h_s2, h2, hmod2, hceb_eq, hs2_fr, hwf2, H_conglom, hHcon_len,
      hholds2, hHcon_entries⟩ :=
      (contractEdgesProg_spec (n' := nConglom) (compFn := fun u => (conglomFn u).val) h16 hwf1
        hholds1 (by simp [hrb_eq, hs1_fr])
        (fun u => (hmod1.2 _ (by omega) (Set.notMem_empty _)).trans (hconglom_mem u))
        (by omega) (fun e _ => ⟨(conglomFn e.u).isLt, (conglomFn e.v).isLt⟩)
        (by simp only [hs1_fr, List.length_mapIdx]; fits)).exists_eq
    simp only [List.length_mapIdx] at h_ceb h_s2 h2 hceb_eq hs2_fr hHcon_len hHcon_entries
    have hHc : H_conglom = H_rem.mapIdx fun i e =>
        (⟨conglomFn e.u, conglomFn e.v, e.weight, i⟩ : IndexedEdge nConglom) :=
      List.ext_getElem (by simp [hHcon_len]) fun i hi _ => by
        obtain ⟨hu, hv, hw, hid⟩ := hHcon_entries i (by omega) hi
        simp only [List.getElem_mapIdx] at hu hv hw hid ⊢
        cases hce : H_conglom[i]
        simp only [hce, IndexedEdge.mk.injEq] at hu hv hw hid ⊢
        exact ⟨Fin.ext hu, Fin.ext hv, hw, hid⟩
    obtain ⟨cr, s₃, -, -, h3, hmod3, _, hcr1_eq, hcr2_le, hs3_fr, hwf3, lift_a, H_a, hlift_a_inj,
      hHa_len, hholds3, _, hHa_cov, hHa_lift0⟩ :=
      (compactVerticesProg_spec h16 hwf2 hholds2 (by rw [hceb_eq, hs2_fr, hHcon_len])
        (by rw [hs2_fr, hs1_fr, hHcon_len]; fits)).exists_eq
    rw [hHcon_len] at h3 hs3_fr hHa_len
    have hHa_lift := hHa_lift0.trans hHc
    have hprep_ft : Memory.FramedTriple w s (pr02SolveHRemPrep d)
        (32 * H_rem.length + 3 * nConglom + 4) ∅ fun r t => r = cr ∧ t = s₃ := by
      unfold pr02SolveHRemPrep
      dsimp only [d]
      framed_triple
    obtain ⟨cr', s₃', hres_prep, hst_prep, hprep, -, hcr_eq, hs3_eq⟩ := hprep_ft.exists_eq
    rw [hcr_eq] at hres_prep hprep
    rw [hs3_eq] at hst_prep hprep
    have hmod_prep : Memory.Modifies ∅ s s₃ := hmod1.trans (hmod2.trans hmod3)
    have hcr_end : cr.edgeBase + 4 * H_rem.length ≤ s₃.frontier := by rw [hcr1_eq, hs3_fr]
    have hs3_fr' : s₃.frontier = s.frontier + 12 * H_rem.length + nConglom := by omega
    have hsrc : ∀ e ∈ H_a, ∃ hi : e.id < H_rem.length,
        conglomFn H_rem[e.id].u = lift_a e.u ∧ conglomFn H_rem[e.id].v = lift_a e.v ∧
          H_rem[e.id].weight = e.weight := fun e he => by
      obtain ⟨i, hi, hie⟩ := List.mem_mapIdx.mp (hHa_lift ▸ List.mem_map_of_mem he)
      obtain ⟨hu, hv, hw, rfl⟩ := IndexedEdge.mk.inj hie
      exact ⟨hi, hu, hv, hw⟩
    have hna_mul : cr.numVertices * r0 ≤ n' :=
      partition_conglom_active_verts_le hcov hconglom_rel hstop hlift_a_inj fun y => by
        obtain ⟨e, he, huv⟩ := hHa_cov y
        obtain ⟨hi, hu, hv, -⟩ := hsrc e he
        exact ⟨_, List.getElem_mem hi, huv.imp (by rintro rfl; exact hu) (by rintro rfl; exact hv)⟩
    have hiter_a : H_rem.length * Nat.iterClogBeta ((2 * H_rem.length) / cr.numVertices)
        cr.numVertices ≤ 4 * H_rem.length + 20 * n' := by
      have h1 := Nat.mul_iterClogBeta_div_le_iterLog (by decide : 1 ≤ 3) H_rem.length cr.numVertices
      simp only [Nat.reduceAdd, Nat.reduceMul, Nat.mul_assoc] at h1
      stride_omega [(max_le_max le_rfl
        (Nat.iterLog_mono 3 (hcr2_le.trans (hnConglom_le.trans hn'_le)))).trans hr0_log]
    have hfit4 : Fits w (s₃.frontier + (21 * H_rem.length + 8 * cr.numVertices +
        76 * H_rem.length * Nat.iterClogBeta ((2 * H_rem.length) / cr.numVertices)
          cr.numVertices + 3)) := by
      rw [hs3_fr', Nat.mul_assoc 76]
      fits
    -- Stage 2: solve the dense contracted graph.
    obtain ⟨dr, s₄, h_dr, h_s4, h4, hmod4, -, -, hdr_fr_ed, hs4_fr, hwf4, msf_a, hmsfa_len,
      hmsfa_holds, hmsfa_sub, hmsfa_msf⟩ :=
      (denseCaseProg_spec h16 hwf3 hholds3 (by rw [hHa_len]; exact hcr_end)
        (by rw [hHa_len]; exact hfit4)).exists_eq
    rw [hHa_len] at h_dr h_s4 h4 hs4_fr
    rw [hs3_fr', Nat.mul_assoc 76] at hs4_fr
    have hmod14 := hmod_prep.trans hmod4
    have hmsfa_src : ∀ e ∈ msf_a, e.id < H_rem.length :=
      fun e he => (hsrc e (hmsfa_sub.subset he)).1
    have hdr_le : dr.numEdges ≤ H_rem.length := by
      have := hmsfa_sub.length_le
      omega
    -- Stage 3: lift the selected edges back to `H_rem`.
    obtain ⟨lb, s₅, -, -, h5, -, hlb_eq, hs5_fr, hwf5, hlift_holds⟩ :=
      (liftHRemProg_spec h16 hwf4
        (hrem_holds.congr fun a _ ha => hmod14.2 a (ha.trans_le hrem_lt) (Set.notMem_empty _))
        (hrem_lt.trans hmod14.1) hmsfa_holds (by rw [hmsfa_len]; exact hdr_fr_ed) hmsfa_src
        (by rw [hmsfa_len]; fits)).exists_eq
    rw [hmsfa_len] at h5 hs5_fr
    let H_lift := msf_a.pmap (fun e he => H_rem[e.id]'(hmsfa_src e he)) fun _ he => he
    let byId : IndexedEdge cr.numVertices → IndexedEdge n' :=
      fun e => H_rem.getD e.id (H_rem[0]'(Nat.pos_of_ne_zero hm0))
    have hlift_map : H_lift = msf_a.map byId := List.ext_getElem (by simp [H_lift]) fun i hi _ => by
      simp [H_lift, byId, List.getD_eq_getElem?_getD, hmsfa_src _ (List.getElem_mem _)]
    have hHlift_sub : H_lift.Subperm H_rem := hlift_map ▸
      (List.ext_getElem (by simp [hHa_len]) fun i hi hi' => by
        have h := List.getElem_of_eq hHa_lift (i := i) (by simpa using hi)
        simp only [List.getElem_map, List.getElem_mapIdx, IndexedEdge.mk.injEq] at h
        simp [byId, List.getD_eq_getElem?_getD, h.2.2.2, hi'] : H_a.map byId = H_rem) ▸
      subperm_map byId hmsfa_sub
    have hcon_es_eq : contractEdgeList conglomFn (H_rem.map IndexedEdge.toWeighted) =
        (H_rem.mapIdx fun i e =>
          (⟨conglomFn e.u, conglomFn e.v, e.weight, i⟩ : IndexedEdge nConglom)).map
          IndexedEdge.toWeighted := List.ext_getElem (by simp [contractEdgeList]) fun _ _ _ => by
      simp [contractEdgeList, contractEdge, IndexedEdge.toWeighted]
    have hcon_lift_eq : contractEdgeList conglomFn (H_lift.map IndexedEdge.toWeighted) =
        contractEdgeList lift_a (msf_a.map IndexedEdge.toWeighted) := by
      rw [hlift_map]
      simp only [contractEdgeList, List.map_map]
      refine List.map_congr_left fun e he => ?_
      obtain ⟨hi, hu, hv, hw⟩ := hsrc e (hmsfa_sub.subset he)
      simp [byId, List.getD_eq_getElem?_getD, hi, contractEdge, IndexedEdge.toWeighted, hu, hv, hw]
    have hHlift_msf := hcon_es_eq ▸ hcon_lift_eq ▸
      compactVertices_isMinSpanningForest hlift_a_inj hHa_lift hmsfa_msf
    have hmul_dr : dr.numEdges * r0 ≤ n' :=
      hmsfa_len ▸ (Nat.mul_le_mul_right r0 (by simpa using hmsfa_msf.1.2.1.length_le)).trans hna_mul
    refine ⟨⟨h16, fun h => absurd h hm0, fun _ => ?_⟩, ?_⟩
    · unfold pr02SolveHRemNonEmptySafe pr02SolveHRemPrepSafe retagIndexedProgSafe liftHRemProgSafe
      dsimp only [d]
      rw [hres_prep, hst_prep, h_dr, h_s4, h_rb, h_s1, h_ceb, h_s2]
      refine ⟨h16, ⟨h16, ⟨h16, hrem_lt, by fits⟩, by fits, fun j hj => by
          obtain ⟨hu, hv⟩ := hholds1.endpoints_lt j (by simpa using hj)
          omega,
        by rw [hceb_eq, hs2_fr], by fits, hHcon_len ▸ hholds2.endpoints_lt⟩,
        h16, hcr_end, hfit4, hHa_len ▸ hholds3.endpoints_lt,
        h16, hdr_fr_ed, fun k hk => ?_, by fits⟩
      rw [(hmsfa_holds k (by omega)).2.2.2]
      have := hmod14.1
      have := hmsfa_src msf_a[k] (List.getElem_mem (by omega))
      omega
    clear hprep_ft
    simp only [pr02SolveHRemProg, hm0, ↓reduceIte, pr02SolveHRemNonEmpty]
    framed_triple
    · exact ⟨by dsimp only; omega, hmul_dr, hdr_le, by have := hmod14.1; omega, by omega, hwf5,
        H_lift, by simp [H_lift, hmsfa_len], hlift_holds, hHlift_sub, hHlift_msf⟩
    · rw [Nat.mul_assoc 889]
      omega

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
