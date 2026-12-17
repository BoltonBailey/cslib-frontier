/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.OuterRound
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Outer Loop and Top-Level `Partition` Specification

Steps toward Theorem 5.8 of [PettieRamachandran2002] (#8624), verifying the outer vertex-scan loop
(`partOuterStep` / `partRunOuterLoop`) using a pure `ℕ` amortized potential bound
(`FramedTriple.iterate_state_potential`), the remaining-edge loop (`partRunRemLoop`), and the full
top-level `partitionProg_spec` connecting `partSetup`, `partRunOuterLoop`, `partRunRemLoop`, and
`connectedComponentsProg` to the conglomerate-MSF and decision-tree depth guarantees in
`Partition.Bridges` (§3.1, p. 20; §3.2, pp. 21–22; §5.1, pp. 25–26).

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partitionProg_spec`: full specification of
  `partitionProg` establishing safety, framing below `s.frontier`, `O(m + n)` memory cost
  (`≤ 6000 * (m + n)`), `|M_C| ≤ m / 8`, edge-list partitioning, and the `PartitionRoundWitness`
  and conglomerate invariants consumed by `Partition.Bridges`.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
open PartitionRoundWitness (prevVerts mem_prevVerts)
open PartLayout (deadVerts)

private theorem list_take_sum_add_le {α : Type*} (f : α → ℕ) (xs : List α) (i : ℕ)
    (hi : i < xs.length) :
    ((xs.take i).map f).sum + f (xs[i]'hi) ≤ (xs.map f).sum := by
  have h := congrArg (fun l => (l.map f).sum) (List.take_append_drop (i + 1) xs)
  simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero] at h
  omega

/-- An index into `l ++ [x]` is an index into `l` or the position of `x`. -/
private theorem getElem_append_singleton_cases {α : Type*} {l : List α} {x : α} {i : ℕ}
    (hi : i < (l ++ [x]).length) :
    (∃ h : i < l.length, (l ++ [x])[i] = l[i]) ∨ (i = l.length ∧ (l ++ [x])[i] = x) := by
  rcases Nat.lt_or_ge i l.length with h | h
  · exact .inl ⟨h, List.getElem_append_left h⟩
  · obtain rfl : i = l.length := by
      simp only [List.length_append, List.length_singleton] at hi; omega
    exact .inr ⟨rfl, by simp⟩

/-- Appending a round leaves the vertices before an existing index unchanged. -/
private theorem prevVerts_append_singleton {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    {r : PartitionRoundWitness n} {i : ℕ} (hi : i ≤ rounds.length) :
    prevVerts (rounds ++ [r]) i = prevVerts rounds i := by
  ext x; simp only [mem_prevVerts]
  refine ⟨fun ⟨j, hji, hx⟩ => ⟨⟨j, by omega⟩, hji,
      by rwa [List.getElem_append_left (by omega)] at hx⟩,
    fun ⟨j, hji, hx⟩ => ⟨⟨j, by simp only [List.length_append]; omega⟩, hji,
      by rwa [List.getElem_append_left j.isLt]⟩⟩

private theorem mem_prevVerts_length {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    {x : Fin n} : x ∈ prevVerts rounds rounds.length ↔ ∃ r ∈ rounds, x ∈ r.verts := by
  simp only [mem_prevVerts, List.mem_iff_getElem]
  exact ⟨fun ⟨j, _, hx⟩ => ⟨_, ⟨j, j.isLt, rfl⟩, hx⟩,
    fun ⟨_, ⟨j, hj, h⟩, hx⟩ => ⟨⟨j, hj⟩, hj, h ▸ hx⟩⟩

private abbrev outerModSet {w n : ℕ} (L : PartLayout w n) : Set ℕ :=
  {x | InSHPool 0 0 (2 * L.es.length) (4 * L.es.length) (L.emptySH 0 0) x ∨
    (L.bufBase ≤ x ∧ x < L.bufBase + (14 * n + 14 * L.es.length))}

private abbrev edgeSlice {w n : ℕ} (L : PartLayout w n) (mem : ℕ → ℕ) (v : ℕ) :
    List (IndexedEdge n) :=
  ((List.finRange L.es.length).filter fun i =>
      decide (mem (L.bufBase + 14 * n + i.val) = v)).map fun i => L.es[i.val]'i.isLt

open scoped PartLayout in
/-- Modifications within `outerModSet L` leave all cells below `L.itemBase` unchanged. -/
private theorem outerModSet_agree_below_itemBase {w n : ℕ} {L : PartLayout w n}
    {s₀ s : Memory.State} (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hmod : Memory.Modifies (outerModSet L) s₀ s) :
    ∀ x < L.itemBase, s.mem x = s₀.mem x := fun x _ =>
  hmod.mem_eq_of_not_mem (by grind) (by grind)

/-- Extending the set of edges carrying flag `v` by a disjoint duplicate-free index list appends
those edges up to permutation. -/
private theorem edgeSlice_perm_append {w n : ℕ} {L : PartLayout w n} {m₁ m₂ : ℕ → ℕ} {v : ℕ}
    {added : List (Fin L.es.length)} (hnd : added.Nodup)
    (hdisj : ∀ i ∈ added, m₁ (L.bufBase + 14 * n + i.val) ≠ v)
    (hiff : ∀ i : Fin L.es.length,
      m₂ (L.bufBase + 14 * n + i.val) = v ↔ m₁ (L.bufBase + 14 * n + i.val) = v ∨ i ∈ added) :
    (edgeSlice L m₁ v ++ added.map fun i => L.es[i.val]'i.isLt).Perm (edgeSlice L m₂ v) := by
  rw [edgeSlice, edgeSlice, ← List.map_append]
  refine ((List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _,
    hnd, fun x hx _ hy h => by subst h; simp [hdisj x hy] at hx⟩)
    ((List.nodup_finRange _).filter _)).mpr fun i => by simp [hiff]).map _

private abbrev RoundBorder {n : ℕ} (q : PartitionRoundWitness n) (e : WeightedEdge n ℕ) : Prop :=
  ¬(e.u ∈ q.verts ∧ e.v ∈ q.verts) ∧
  ∀ s_step : Fin q.tree.numSteps,
    (e.u ∈ q.tree.treeVerts s_step.val ↔ e.v ∉ q.tree.treeVerts s_step.val) →
    q.tree.wPop s_step ≤ e.weight

private structure OuterInvData {w n : ℕ} (L : PartLayout w n)
    (t : ℕ) (a : PartOuterState) (s : Memory.State)
    (rounds : List (PartitionRoundWitness n)) (treeIndexedAll : List (IndexedEdge n)) : Prop where
  ha_u : a.u = t
  hrounds_len : rounds.length = a.numComps
  hfr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length)
  hhib : a.sh.itemBase = L.itemBase
  hhnb : a.sh.nodeBase = L.nodeBase
  hhrt : a.sh.rankThreshold = partRankThreshold
  hhnc : a.sh.nodeCount ≤ 2 * a.sh.itemCount
  hsh : SHInv w a.sh.itemCount a.sh.nodeCount (2 * L.es.length) (4 * L.es.length) a.sh
    [] (fun _ => 0) s
  hdead_cov : ∀ x < t, s.mem (L.bufBase + x) ≠ 0
  hdead_iff : ∀ x : Fin n, s.mem (L.bufBase + x.val) ≠ 0 ↔ ∃ r ∈ rounds, x ∈ r.verts
  hincur_le : ∀ x < n, s.mem (L.bufBase + n + x) ≤ a.numComps
  hedge_le : ∀ i : Fin L.es.length, s.mem (L.bufBase + 14 * n + i.val) ≤ 2
  hem_perm : (rounds.flatMap PartitionRoundWitness.compGlobal).Perm (edgeSlice L s.mem 1)
  hcr_perm : (rounds.flatMap PartitionRoundWitness.corrEdges).Perm (edgeSlice L s.mem 2)
  hcEdgeLen : a.cEdgeLen = (rounds.map fun r => r.compLocal.length).sum
  hcLiftLen : a.cLiftLen = (rounds.map PartitionRoundWitness.numVerts).sum
  hcl_dead : a.cLiftLen ≤ (deadVerts L s.mem).card + a.numComps
  hnc_dead : a.numComps ≤ (deadVerts L s.mem).card
  hmcLen : a.mcLen = (rounds.flatMap PartitionRoundWitness.corrEdges).length
  hmc_bound : 16 * a.mcLen ≤ a.sh.itemCount
  hmc_mem : HoldsIndexedEdges (L.bufBase + 14 * n + 6 * L.es.length)
    (rounds.flatMap PartitionRoundWitness.corrEdges) s.mem
  htLen : a.tLen = treeIndexedAll.length
  htLen_dead : a.tLen ≤ (deadVerts L s.mem).card
  htree_w : treeIndexedAll.map IndexedEdge.toWeighted =
    rounds.flatMap (fun r => r.tree.treeEdges)
  htree_mem : HoldsIndexedEdges (L.bufBase + 10 * n) treeIndexedAll s.mem
  hcap_rem : a.sh.itemCount + remDeg n L.offBase s.mem (deadVerts L s.mem) ≤ 2 * L.es.length
  hclaim_card : a.cEdgeLen + a.mcLen ≤
    (Finset.univ.filter (fun i : Fin L.es.length => s.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card
  hmeta : ∀ i : Fin rounds.length, StoredPartitionRound L i.val
    ((rounds.take i.val).map fun q => q.compLocal.length).sum
    ((rounds.take i.val).map PartitionRoundWitness.numVerts).sum
    (prevVerts rounds i.val) (rounds[i.val]'i.isLt) s.mem
  hstop : ∀ i : Fin rounds.length,
    L.maxsize ≤ (rounds[i.val]'i.isLt).verts.card ∨
    ((rounds[i.val]'i.isLt).verts ∩ prevVerts rounds i.val).Nonempty ∨
    ((∀ j : Fin rounds.length, j ≠ i →
      ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
      ∀ eIdx : Fin L.es.length, s.mem (L.bufBase + 14 * n + eIdx.val) = 0 →
        (L.es[eIdx.val]'eIdx.isLt).u ∉ (rounds[i.val]'i.isLt).verts ∧
        (L.es[eIdx.val]'eIdx.isLt).v ∉ (rounds[i.val]'i.isLt).verts)
  huncorr : ∀ q ∈ rounds, ∀ eIdx : Fin L.es.length, s.mem (L.bufBase + 14 * n + eIdx.val) = 0 →
    RoundBorder q (L.es[eIdx.val]'eIdx.isLt).toWeighted
  huncorr_tree : rounds.Pairwise fun q r => ∀ e ∈ r.tree.treeEdges, RoundBorder q e

private def OuterInv {w n : ℕ} (L : PartLayout w n)
    (t : ℕ) (a : PartOuterState) (s : Memory.State) : Prop :=
  ∃ rounds treeIndexedAll, OuterInvData L t a s rounds treeIndexedAll

private def outerPotFn {w n : ℕ} (L : PartLayout w n) (_k : ℕ) (a : PartOuterState)
    (s : Memory.State) : ℕ :=
  2465 * remDeg n L.offBase s.mem (deadVerts L s.mem) +
    295 * (2 * L.es.length - a.sh.itemCount) +
    6 * (2 * n - a.cLiftLen)

private theorem outerInv_take_sum_le {w n : ℕ} {L : PartLayout w n} {t : ℕ}
    {a : PartOuterState} {s : Memory.State} {rounds : List (PartitionRoundWitness n)}
    {treeIndexedAll : List (IndexedEdge n)} (W : OuterInvData L t a s rounds treeIndexedAll)
    (i : Fin rounds.length) :
    ((rounds.take i.val).map fun q => q.compLocal.length).sum +
        (rounds[i.val]'i.isLt).compLocal.length ≤ a.cEdgeLen ∧
      ((rounds.take i.val).map PartitionRoundWitness.numVerts).sum +
        (rounds[i.val]'i.isLt).numVerts ≤ a.cLiftLen :=
  ⟨W.hcEdgeLen ▸ list_take_sum_add_le _ _ i.val i.isLt,
    W.hcLiftLen ▸ list_take_sum_add_le _ _ i.val i.isLt⟩

private abbrev partModBuf (buf n m cl₁ cl₂ nc t₁ t₂ ce₁ ce₂ mc₁ mc₂ x : ℕ) : Prop :=
  (buf ≤ x ∧ x < buf + 4 * n) ∨ (buf + 4 * n + cl₁ ≤ x ∧ x < buf + 4 * n + cl₂) ∨
  (buf + 6 * n + 3 * nc ≤ x ∧ x < buf + 6 * n + 3 * (nc + 1)) ∨ x = buf + 9 * n + nc ∨
  (buf + 10 * n + 4 * t₁ ≤ x ∧ x < buf + 10 * n + 4 * t₂) ∨
  (buf + 14 * n ≤ x ∧ x < buf + 14 * n + 2 * m) ∨
  (buf + 14 * n + 2 * m + 4 * ce₁ ≤ x ∧ x < buf + 14 * n + 2 * m + 4 * ce₂) ∨
  (buf + 14 * n + 6 * m + 4 * mc₁ ≤ x ∧ x < buf + 14 * n + 6 * m + 4 * mc₂)

private abbrev partPrefix (buf n m cl nc t ce mc x : ℕ) : Prop :=
  (buf + 4 * n ≤ x ∧ x < buf + 4 * n + cl) ∨ (buf + 6 * n ≤ x ∧ x < buf + 6 * n + 3 * nc) ∨
  (buf + 9 * n ≤ x ∧ x < buf + 9 * n + nc) ∨ (buf + 10 * n ≤ x ∧ x < buf + 10 * n + 4 * t) ∨
  (buf + 14 * n + 2 * m ≤ x ∧ x < buf + 14 * n + 2 * m + 4 * ce) ∨
  (buf + 14 * n + 6 * m ≤ x ∧ x < buf + 14 * n + 6 * m + 4 * mc)

private theorem three_mul_add_two_lt {i n : ℕ} (h : i < n) : 3 * i + 2 < 3 * n := by omega

private theorem partRound_block_ub {a b c d lim : ℕ} (h1 : b + c ≤ d) (h2 : a + d ≤ lim) :
    a + b + c ≤ lim := by omega

private theorem partRound_mod_in_buf {buf n m cl₁ cl₂ nc t₁ t₂ ce₁ ce₂ mc₁ mc₂ x : ℕ}
    (hcl : cl₂ ≤ 2 * n) (hnc : nc + 1 ≤ n) (ht : t₂ ≤ n) (hm : ce₂ + mc₂ ≤ m)
    (h : partModBuf buf n m cl₁ cl₂ nc t₁ t₂ ce₁ ce₂ mc₁ mc₂ x) :
    buf ≤ x ∧ x < buf + (14 * n + 14 * m) := by omega

private theorem partRound_prefix_disjoint {buf n m cl₁ cl₂ nc t₁ t₂ ce₁ ce₂ mc₁ mc₂ x : ℕ}
    (hcl : cl₂ ≤ 2 * n) (hnc : nc + 1 ≤ n) (ht : t₂ ≤ n) (hm : ce₂ + mc₂ ≤ m)
    (hclm : cl₁ ≤ cl₂) (htm : t₁ ≤ t₂) (hcem : ce₁ ≤ ce₂) (hmcm : mc₁ ≤ mc₂)
    (hpre : partPrefix buf n m cl₁ nc t₁ ce₁ mc₁ x) :
    buf ≤ x ∧ ¬partModBuf buf n m cl₁ cl₂ nc t₁ t₂ ce₁ ce₂ mc₁ mc₂ x := by omega

private theorem outerPot_step_le {n a₁ a₂ b cl cl' cost rnv : ℕ}
    (hcost : cost + a₁ + a₂ ≤ b + 6 * rnv + 19) (hcleq : cl' = cl + rnv) (hcl1 : cl' ≤ 2 * n) :
    cost + 1 + (a₁ + a₂ + 6 * (2 * n - cl')) ≤ b + 6 * (2 * n - cl) + 20 := by omega

private theorem prefix_agree_of_round {w n : ℕ} {L : PartLayout w n}
    {a a' : PartOuterState} {s s' : Memory.State} {u : Fin n}
    (R : PartitionRoundExecution L s (fun x => s.mem (L.bufBase + x))
      (fun x => s.mem (L.bufBase + n + x)) (fun i => s.mem (L.bufBase + 14 * n + i))
      u a a' s') :
    a'.cLiftLen ≤ 2 * n ∧
    (∀ x, s'.mem x ≠ s.mem x → x ∈ outerModSet L) ∧
    (∀ x, partPrefix L.bufBase n L.es.length a.cLiftLen a.numComps a.tLen a.cEdgeLen a.mcLen x →
      s'.mem x = s.mem x) := by
  have hdead_le := (Finset.card_le_univ (L.deadVerts s'.mem)).trans_eq (Finset.card_fin n)
  have hcl_bound : a'.cLiftLen ≤ 2 * n := by
    linarith only [R.liftLen_le, R.numComps_le_dead, hdead_le]
  have hnc_bound : a.numComps + 1 ≤ n := R.numComps_le_dead.trans hdead_le
  have ht_bound : a'.tLen ≤ n := R.treeLen_le_dead.trans hdead_le
  have hm_bound :=
    (R.claimedCount.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_fin L.es.length)
  refine ⟨hcl_bound, fun x hne => (R.modified x hne).imp_right
      (partRound_mod_in_buf hcl_bound hnc_bound ht_bound hm_bound),
    fun x hreg => by_contra fun hne => ?_⟩
  obtain ⟨h0, hnot⟩ := partRound_prefix_disjoint hcl_bound hnc_bound ht_bound hm_bound
    (R.liftLen_eq ▸ Nat.le_add_right _ _) (R.treeLen_eq ▸ Nat.le_add_right _ _)
    R.cEdgeLen_mono R.mcLen_mono hreg
  exact (R.modified x hne).elim
    (fun hp => absurd (L.inSHPool_lt_bufBase rfl rfl hp).2 (Nat.not_lt.mpr h0)) hnot

private theorem partOuterStep_spec {w n : ℕ} (L : PartLayout w n) (t : ℕ) (ht : t < n)
    (a : PartOuterState) (s : Memory.State) {rounds : List (PartitionRoundWitness n)}
    {treeIndexedAll : List (IndexedEdge n)} (W : OuterInvData L t a s rounds treeIndexedAll)
    (hcsr : HoldsUndirCSR L.offBase L.adjBase L.es s.mem)
    (hin : HoldsIndexedEdges L.edgeBase L.es s.mem)
    (hsimp_g : IsSimple (edgeEnds (L.es.map IndexedEdge.toWeighted))) :
    partOuterStepSafe w (L.toEnv, a) s ∧
    ∃ c, FramedTriple w s (partOuterStep (L.toEnv, a)) c (outerModSet L) fun a' s' =>
      OuterInv L (t + 1) a' s' ∧
      c + outerPotFn L (t + 1) a' s' ≤ outerPotFn L t a s + 20 := by
  obtain rfl : a.u = t := W.ha_u
  have hdead_lt : L.bufBase + a.u < s.frontier := by rw [W.hfr]; omega
  have ha1_fit : Fits w (a.u + 1) := by fits [L.hfit_end]
  by_cases hd0 : s.mem (L.bufBase + a.u) ≠ 0
  · refine ⟨by rw [partOuterStepSafe_def]; exact ⟨L.h16, ha1_fit, hdead_lt, (absurd · hd0)⟩, 1, ?_⟩
    rw [partOuterStep_def]; dsimp only [PartLayout.toEnv]
    framed_triple [ite_eq_left hd0]
    exact ⟨⟨rounds, treeIndexedAll, { W with
      ha_u := rfl
      hdead_cov := fun x hx => (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (W.hdead_cov x) (· ▸ hd0) }⟩,
      by dsimp only [outerPotFn]; omega⟩
  have hd0' : s.mem (L.bufBase + a.u) = 0 := not_ne_iff.mp hd0
  have hrun := partRunRound_spec L s (fun x => s.mem (L.bufBase + x))
    (fun x => s.mem (L.bufBase + n + x)) (fun i => s.mem (L.bufBase + 14 * n + i)) a.numComps
    a.cEdgeLen a.cLiftLen a.mcLen a.tLen ⟨a.u, ht⟩ a.sh W.hfr W.hhib W.hhnb W.hhrt W.hhnc W.hsh
    hcsr hin (fun _ _ => rfl) (fun _ _ => rfl) W.hincur_le hd0' (fun _ _ => rfl) hsimp_g
    W.hnc_dead W.htLen_dead W.hcl_dead W.hclaim_card W.hcap_rem
  dsimp only at hrun
  rw [show (⟨a.u, a.numComps, a.cEdgeLen, a.cLiftLen, a.mcLen, a.tLen, a.sh⟩ : PartOuterState) = a
    from rfl] at hrun
  generalize h_a' : (Memory.spec 0).clientResult s (partRunRound (L.toEnv, a)) = a' at hrun
  generalize h_s' : (Memory.spec 0).clientState s (partRunRound (L.toEnv, a)) = s' at hrun
  obtain ⟨R⟩ := hrun
  obtain ⟨hcl_bound, hmod_step, h_s'_agree⟩ := prefix_agree_of_round R
  have hed_eq := R.edgeState_cases W.hedge_le
  have hprev_dead : prevVerts rounds rounds.length = deadVerts L s.mem := by
    ext x; simp [mem_prevVerts_length, deadVerts, W.hdead_iff]
  have hmem_dead {j : ℕ} (hj : j < rounds.length) {x : Fin n} (hx : x ∈ (rounds[j]'hj).verts) :
      x ∈ deadVerts L s.mem :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (W.hdead_iff x).mpr ⟨_, List.getElem_mem hj, hx⟩⟩
  have hdeadSet' : deadVerts L s'.mem = deadVerts L s.mem ∪ R.round.verts := by
    ext x; by_cases hx : x ∈ R.round.verts <;> simp [R.dead_update x, hx, deadVerts]
  have hft_r := FramedTriple.of_realization (S := outerModSet L) R.validHistory
    (h_s' ▸ R.frontier_eq) (fun x hx => hmod_step x (h_s' ▸ hx))
  rw [h_a', h_s'] at hft_r
  refine ⟨by rw [partOuterStepSafe_def]; exact ⟨L.h16, ha1_fit, hdead_lt, fun _ => R.safe⟩,
    memoryCost (partRunRound (L.toEnv, a)) s + 1, ?_⟩
  rw [partOuterStep_def]; dsimp only [PartLayout.toEnv]
  framed_triple [ite_eq_right hd0]
  refine ⟨⟨rounds ++ [R.round], treeIndexedAll ++ R.treeIndexed, ?_⟩, ?_⟩
  · refine
      { ha_u := R.vertex_succ, hrounds_len := by simp [W.hrounds_len, R.numComps_succ]
        hfr := R.frontier_eq.trans W.hfr, hhib := R.itemBase_eq, hhnb := R.nodeBase_eq
        hhrt := R.rankThreshold_eq, hhnc := R.nodeCount_le, hsh := R.heap
        hdead_cov := fun x hx => by
          rw [R.dead_update ⟨x, by omega⟩]; split_ifs with hr
          · exact one_ne_zero
          · exact (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (W.hdead_cov x)
              fun h => absurd ((Fin.ext h.symm : (⟨a.u, ht⟩ : Fin n) = ⟨x, by omega⟩) ▸
                R.vertex_mem) hr
        hdead_iff := fun x => by
          rw [R.dead_update x]; by_cases hx : x ∈ R.round.verts <;> simp [hx, W.hdead_iff]
        hincur_le := fun x hx => by
          by_cases hr : (⟨x, hx⟩ : Fin n) ∈ R.round.verts
          · rw [R.inCur_of_mem ⟨x, hx⟩ hr, R.numComps_succ]
          · rw [R.inCur_of_notMem ⟨x, hx⟩ hr, R.numComps_succ]
            exact (W.hincur_le x hx).trans (Nat.le_succ _)
        hedge_le := fun i => (hed_eq i).2.2.2
        hem_perm := by
          simp only [List.flatMap_append, List.flatMap_singleton, R.compGlobal_eq]
          exact (W.hem_perm.append_right _).trans <| edgeSlice_perm_append R.emitted_nodup
            (fun i hi => by have := ((R.mem_emitted_iff i).mp hi).1; omega) fun i => (hed_eq i).1
        hcr_perm := by
          simp only [List.flatMap_append, List.flatMap_singleton, R.corrEdges_eq]
          exact (W.hcr_perm.append_right _).trans <| edgeSlice_perm_append R.corrupt_nodup
            (fun i hi => by have := R.corrupt_unclaimed i hi; omega) fun i => (hed_eq i).2.1
        hcEdgeLen := by simp [← W.hcEdgeLen, R.compLocal_length, Nat.add_sub_of_le R.cEdgeLen_mono]
        hcLiftLen := by simp [← W.hcLiftLen, R.liftLen_eq]
        hcl_dead := R.numComps_succ ▸ R.liftLen_le, hnc_dead := R.numComps_succ ▸ R.numComps_le_dead
        hmcLen := by
          simp [← W.hmcLen, R.corrEdges_eq, R.corrupt_length, Nat.add_sub_of_le R.mcLen_mono]
        hmc_bound := by
          linarith only [W.hmc_bound, R.corruptCharge, Nat.sub_add_cancel R.mcLen_mono,
            Nat.sub_add_cancel R.itemCount_mono]
        hmc_mem := by
          simp only [List.flatMap_append, List.flatMap_singleton]
          exact holdsIndexedEdges_append (W.hmc_mem.congr fun x hx1 hx2 =>
              h_s'_agree x (.inr (.inr (.inr (.inr (.inr ⟨hx1, W.hmcLen ▸ hx2⟩))))))
            (W.hmcLen ▸ R.corr_mem)
        htLen := by simp [← W.htLen, R.treeLen_eq], htLen_dead := R.treeLen_le_dead
        htree_w := by simp [W.htree_w, R.treeIndexed_map]
        htree_mem := holdsIndexedEdges_append (W.htree_mem.congr fun x hx1 hx2 =>
            h_s'_agree x (.inr (.inr (.inr (.inl ⟨hx1, W.htLen ▸ hx2⟩))))) (W.htLen ▸ R.tree_mem)
        hcap_rem := R.remainingCapacity, hclaim_card := R.claimedCount
        hmeta := fun i => ?_, hstop := fun i => ?_
        huncorr := fun q hq eIdx he1 =>
          let ⟨he0, hne_em, hne_cr⟩ := (hed_eq eIdx).2.2.1 he1
          (List.mem_append.mp hq).elim (W.huncorr q · eIdx he0) fun hq =>
            List.mem_singleton.mp hq ▸
              ⟨fun ⟨hu, hv⟩ => hne_em ((R.mem_emitted_iff eIdx).mpr ⟨he0, hu, hv⟩),
                R.uncorrupted_weight eIdx he0 hne_em hne_cr⟩
        huncorr_tree := List.pairwise_append.mpr ⟨W.huncorr_tree, List.pairwise_singleton _ _,
          fun q hq _ hr' e he =>
            let ⟨eIdx, h1, he0⟩ := R.treeEdge_source (List.mem_singleton.mp hr' ▸ he)
            h1 ▸ W.huncorr q hq eIdx he0⟩ }
    · rcases getElem_append_singleton_cases i.isLt with ⟨hi_old, hget⟩ | ⟨hi_eq, hget⟩
      · have old := W.hmeta ⟨i.val, hi_old⟩
        obtain ⟨hce, hcl⟩ := outerInv_take_sum_le W ⟨i.val, hi_old⟩
        have hi : i.val < a.numComps := W.hrounds_len ▸ hi_old
        have h3i2 := three_mul_add_two_lt hi
        dsimp only at hce hcl old
        rw [hget, List.take_append_of_le_length hi_old.le, prevVerts_append_singleton hi_old.le]
        exact old.congr
          (h_s'_agree _ (.inr (.inl ⟨Nat.le_add_right _ _,
            Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) h3i2) _⟩)))
          (h_s'_agree _ (.inr (.inl ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), by
            rw [Nat.add_assoc]
            exact Nat.add_lt_add_left (Nat.lt_trans (Nat.lt_succ_self _) h3i2) _⟩)))
          (h_s'_agree _ (.inr (.inl ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), by
            rw [Nat.add_assoc]; exact Nat.add_lt_add_left h3i2 _⟩)))
          (h_s'_agree _ (.inr (.inr (.inl ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩))))
          (fun x hx₁ hx₂ => h_s'_agree x (.inr (.inr (.inr (.inr (.inl
            ⟨(Nat.le_add_right _ _).trans hx₁, hx₂.trans_le (partRound_block_ub
              (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 4 hce) le_rfl)⟩))))))
          fun k => h_s'_agree _ (.inl ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), by
            rw [Nat.add_assoc]
            exact Nat.add_lt_add_left ((Nat.add_lt_add_left k.isLt _).trans_le hcl) _⟩)
      · rw [hget, hi_eq, List.take_append_of_le_length le_rfl, List.take_length,
          prevVerts_append_singleton le_rfl, hprev_dead, W.hrounds_len, ← W.hcEdgeLen,
          ← W.hcLiftLen]
        exact R.stored
    · rcases getElem_append_singleton_cases i.isLt with ⟨hi_old, hget⟩ | ⟨hi_eq, hget⟩
      · rcases W.hstop ⟨i.val, hi_old⟩ with h1 | h2 | ⟨hisol, hed⟩
        · exact .inl (by rwa [hget])
        · exact .inr (.inl (by rwa [hget, prevVerts_append_singleton hi_old.le]))
        · refine .inr (.inr ⟨fun j hne => ?_, fun eIdx he1 =>
            hget.symm ▸ hed eIdx ((hed_eq eIdx).2.2.1 he1).1⟩)
          rw [hget]
          rcases getElem_append_singleton_cases j.isLt with ⟨hj_old, hget_j⟩ | ⟨-, hget_j⟩
          · rw [hget_j]; exact hisol ⟨j.val, hj_old⟩ fun h => hne (Fin.ext (Fin.mk.inj_iff.mp h))
          · rw [hget_j]; rintro ⟨x, hx⟩; obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            obtain ⟨hp, hlast⟩ := R.stored.last_of_dead x hx2 (hmem_dead hi_old hx1)
            let k : Fin R.round.tree.numSteps := ⟨_, Nat.sub_lt hp Nat.one_pos⟩
            obtain ⟨eIdx, he_eq, he0⟩ :=
              R.treeEdge_source (List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩)
            obtain ⟨hu, hv⟩ := hed eIdx he0
            rcases R.round.tree.ends_match k with ⟨_, h⟩ | ⟨_, h⟩
            · exact hv ((show x = L.es[eIdx.val].v from
                hlast.trans (h.symm.trans (congrArg WeightedEdge.v he_eq).symm)) ▸ hx1)
            · exact hu ((show x = L.es[eIdx.val].u from
                hlast.trans (h.symm.trans (congrArg WeightedEdge.u he_eq).symm)) ▸ hx1)
      · rw [hget]
        by_cases hnon : (R.round.verts ∩ deadVerts L s.mem).Nonempty
        · exact .inr (.inl (by rwa [hi_eq, prevVerts_append_singleton le_rfl, hprev_dead]))
        rcases R.stop with hsz | hnon2 | hem
        · exact .inl hsz
        · exact absurd hnon2 hnon
        refine .inr (.inr ⟨fun j hne ⟨x, hx⟩ => ?_, fun eIdx he1 => ?_⟩)
        · have hj_lt : j.val < rounds.length :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (by simpa using j.isLt))
              fun h => hne (Fin.ext (h.trans hi_eq.symm))
          rw [Finset.mem_inter, List.getElem_append_left hj_lt] at hx
          exact hnon ⟨x, Finset.mem_inter.mpr ⟨hx.1, hmem_dead hj_lt hx.2⟩⟩
        · obtain ⟨he0, hne_em, -⟩ := (hed_eq eIdx).2.2.1 he1
          have hnot := fun hu hv => hne_em ((R.mem_emitted_iff eIdx).mpr ⟨he0, hu, hv⟩)
          exact ⟨fun hu => hem eIdx he0 (iff_of_true hu (hnot hu)),
            fun hv => hem eIdx he0 (iff_of_false (hnot · hv) (not_not.mpr hv))⟩
  · have hcost_r := R.cost
    dsimp only [outerPotFn, PartLayout.toEnv, deadVerts] at hdeadSet' hcost_r ⊢
    rw [hdeadSet'] at hcost_r ⊢
    exact outerPot_step_le hcost_r R.liftLen_eq hcl_bound

private theorem partRunOuterLoop_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hsh₀ : SHInv w 0 0 (2 * L.es.length) (4 * L.es.length)
      ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ [] (fun _ => 0) s₀)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hz1 : ∀ j < 2 * n, s₀.mem (L.bufBase + j) = 0)
    (hz2 : ∀ j < L.es.length, s₀.mem (L.bufBase + 14 * n + j) = 0)
    (hsimp_g : IsSimple (edgeEnds (L.es.map IndexedEdge.toWeighted))) :
    let d : PartSetupResult := ⟨L.toEnv, ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩⟩
    partRunOuterLoopSafe w d s₀ ∧
    FramedTriple w s₀ (partRunOuterLoop d) (5520 * L.es.length + 32 * n) (outerModSet L)
      (OuterInv L n) := by
  let h₀ : SHHandle := ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩
  let st₀ : PartOuterState := ⟨0, 0, 0, 0, 0, 0, h₀⟩
  have hrem0 : remDeg n L.offBase s₀.mem (deadVerts L s₀.mem) = 2 * L.es.length := by
    have h0 : deadVerts L s₀.mem = ∅ := by ext x; simp [deadVerts, hz1 x.val (by omega)]
    rw [h0]; exact remDeg_empty hcsr₀
  have hW₀ : OuterInv L 0 st₀ s₀ := ⟨[], [],
    { ha_u := rfl, hrounds_len := rfl, hfr := hfr₀, hhib := rfl, hhnb := rfl, hhrt := rfl
      hhnc := le_rfl, hsh := hsh₀, hdead_cov := fun _ hx => absurd hx (Nat.not_lt_zero _)
      hdead_iff := fun x => by simp [hz1 x.val (by omega)]
      hincur_le := fun x hx => (show s₀.mem (L.bufBase + n + x) = 0 by
        rw [Nat.add_assoc]; exact hz1 _ (by omega)).le
      hedge_le := fun i => by simp [hz2 i i.isLt]
      hem_perm := by simp [edgeSlice, hz2], hcr_perm := by simp [edgeSlice, hz2]
      hcEdgeLen := rfl, hcLiftLen := rfl, hcl_dead := Nat.zero_le _, hnc_dead := Nat.zero_le _
      hmcLen := rfl, hmc_bound := le_rfl, hmc_mem := fun _ hi => by simp at hi
      htLen := rfl, htLen_dead := Nat.zero_le _, htree_w := rfl
      htree_mem := fun _ hi => by simp at hi
      hcap_rem := by dsimp only [st₀, h₀]; rw [zero_add, hrem0]
      hclaim_card := Nat.zero_le _, hmeta := fun i => i.elim0, hstop := fun i => i.elim0
      huncorr := fun _ h => absurd h List.not_mem_nil, huncorr_tree := List.Pairwise.nil }⟩
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate_state_potential (w := w) (s := s₀)
    (body := partOuterStep) (safe := partOuterStepSafe) (d := L.toEnv) (n := n) (B := 20)
    (a₀ := st₀) (S := outerModSet L) (outerPotFn L) (OuterInv L) hW₀
    (fun k hk a s ⟨_, _, W⟩ hmod =>
      have hcongr := L.congr_below_itemBase (outerModSet_agree_below_itemBase hfr₀ hmod)
      partOuterStep_spec L k hk a s W (hcongr.2 hcsr₀) (hcongr.1 hin₀) hsimp_g)
    fun _ _ h _ => h
  have hprog : partRunOuterLoop ⟨L.toEnv, h₀⟩ = iterate partOuterStep L.toEnv n st₀ :=
    partRunOuterLoop_def _
  rw [← hprog] at hft
  exact ⟨by rw [partRunOuterLoopSafe_def]; exact ⟨L.h16, hsafe⟩,
    hft.mono (by dsimp only [outerPotFn, st₀, h₀]; rw [hrem0]; omega) fun _ _ => id⟩

private theorem partRunRemLoop_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem) :
    let m := L.es.length
    let d : PartEdgeBufEnv := ⟨L.edgeBase, L.bufBase, n, m⟩
    partRunRemLoopSafe w d s₀ ∧
    FramedTriple w s₀ (partRunRemLoop d) (10 * m)
      (Set.Ico (L.bufBase + 14 * n + 10 * m) (L.bufBase + 14 * n + 14 * m))
      fun res s' =>
        res.count = (edgeSlice L s₀.mem 0).length ∧ s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges (L.bufBase + 14 * n + 10 * m) (edgeSlice L s₀.mem 0) s'.mem := by
  have h16 := L.h16; have hn_pos := L.hn_pos
  let m := L.es.length
  let slice (k : ℕ) : List (IndexedEdge n) :=
    (((List.finRange m).take k).filter fun i =>
      decide (s₀.mem (L.bufBase + 14 * n + i.val) = 0)).map fun i => L.es[i.val]'i.isLt
  dsimp only
  rw [partRunRemLoopSafe_def, partRunRemLoop_def]
  exact (Memory.FramedTriple.iterate (w := w) (s := s₀) (body := partEmitRemStep)
    (safe := partEmitRemStepSafe) (d := ⟨L.edgeBase, L.bufBase, n, m⟩) (n := m) (a₀ := ⟨0, 0⟩)
    (c := 10) (S := Set.Ico (L.bufBase + 14 * n + 10 * m) (L.bufBase + 14 * n + 14 * m))
    (fun k a t => a.idx = k ∧ a.count = (slice k).length ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ HoldsIndexedEdges (L.bufBase + 14 * n + 10 * m) (slice k) t.mem)
    ⟨rfl, rfl, rfl, hwf₀, fun _ hi => by simp [slice] at hi⟩
    (fun k hk a t ⟨ha1, hlen, hfr, hwf, hhold⟩ ⟨_, hframe⟩ => by
      subst ha1
      have hcnt_le : a.count ≤ a.idx := by
        rw [hlen, List.length_map]
        exact (List.length_filter_le _ _).trans (List.length_take_le a.idx _)
      have hst := hframe (L.bufBase + 14 * n + a.idx) (by omega) (by region_omega)
      have := L.edge_lt_bufBase
      have hft_cp := partCopyIndexedEdge_framed L (t := t) (e := ⟨a.idx, hk⟩)
        (dst := L.bufBase + 14 * n + 10 * m) (c := a.count)
        (hin₀.congr fun x _ _ => hframe x (by omega) (by region_omega))
        (fun x _ => hwf.mem_fits x) (by rw [hfr, hfr₀]; omega) (by rw [hfr, hfr₀]; omega)
      obtain ⟨_, t', -, h_t', hft_cp_eq, hm_cp, hfr_cp, hhold_cp⟩ := hft_cp.exists_eq
      refine ⟨by
        rw [partEmitRemStepSafe_def]
        dsimp only [m]
        exact ⟨h16, by fits [L.hfit_end], by fits [L.hfit_end], by fits [L.hfit_end],
          by omega, fun _ => by
            rw [partCopyIndexedEdgeSafe_def]
            dsimp only
            exact ⟨h16, by rw [hfr, hfr₀]; omega, by rw [hfr, hfr₀]; omega⟩⟩, ?_⟩
      rw [partEmitRemStep_def]
      framed_triple
      · rename_i hed0
        rw [hst] at hed0
        have hsucc : slice (a.idx + 1) = slice a.idx ++ [L.es[a.idx]'hk] := by
          simp [slice, List.take_add_one, hk, hed0]
        refine ⟨rfl, by rw [hsucc]; simp [hlen], hfr_cp.trans hfr,
          h_t' ▸ wellFormed_clientState hwf (framedTriple_iff_realization.mp hft_cp).1, ?_⟩
        rw [hsucc]
        refine holdsIndexedEdges_append (hhold.congr fun x hx1 hx2 =>
            hm_cp.mem_eq_of_not_mem (by rw [hfr, hfr₀]; omega)
              (by simp only [Set.mem_Ico]; omega))
          (by rwa [← hlen])
      · rename_i hed0
        rw [hst] at hed0
        have hsucc : slice (a.idx + 1) = slice a.idx := by simp [slice, List.take_add_one, hk, hed0]
        exact ⟨rfl, by rw [hsucc, hlen], hfr, hwf, hsucc.symm ▸ hhold⟩)
    fun _ _ ⟨_, hlen, hfr, hwf, hhold⟩ _ => by
      have hm_eq : slice m = edgeSlice L s₀.mem 0 := by
        simp [slice, edgeSlice, m, List.take_of_length_le]
      exact ⟨hm_eq ▸ hlen, hfr, hwf, hm_eq ▸ hhold⟩).imp_left (⟨h16, ·⟩)

private theorem part_final_bounds {w n tl nc ic rd mc hrem ce cl ccBase fr : ℕ}
    (L : PartLayout w n) (hinit : L.initFrontier = fr)
    (hbb : L.bufBase = fr + (2 * n + 4 * L.es.length + 1) +
      (3 * (2 * L.es.length + 1) + 12 * (4 * L.es.length + 1)))
    (htl : tl ≤ n) (hnc : nc ≤ n) (hmc_ic : 16 * mc ≤ ic) (hcap : ic + rd ≤ 2 * L.es.length)
    (hhrem : hrem ≤ L.es.length) (hce : ce + mc ≤ L.es.length) (hcl : cl ≤ 2 * n)
    (hcc1 : ccBase = L.bufBase + (14 * n + 14 * L.es.length) + (2 * n + 4 * tl + 1)) :
    let m := L.es.length
    let buf := L.bufBase
    let fr' := buf + (14 * n + 14 * m) + (4 * n + 4 * tl + 1)
    let b10 := buf + 14 * n + 10 * m
    fr ≤ fr' ∧ fr' ≤ fr + 72 * (m + n + 1) ∧ nc ≤ n ∧ mc ≤ m / 8 ∧
    ccBase + n ≤ fr' ∧ b10 ≤ buf + (14 * n + 14 * m) ∧ buf + (14 * n + 14 * m) ≤ fr' ∧
    (fr ≤ buf + 6 * n ∧ fr ≤ buf + 9 * n ∧ fr ≤ buf + 14 * n + 6 * m ∧
      fr ≤ b10 ∧ fr ≤ ccBase) ∧
    buf + 14 * n + 6 * m + 4 * mc ≤ b10 ∧
    buf + 14 * n + 10 * m + 4 * hrem ≤ buf + (14 * n + 14 * m) ∧
    buf + 6 * n + 3 * nc ≤ b10 ∧ buf + 9 * n + nc ≤ b10 ∧
    buf + 14 * n + 2 * m + 4 * ce ≤ b10 ∧ buf + 4 * n + cl ≤ b10 ∧
    fr ≤ L.itemBase ∧ fr ≤ buf + 14 * n + 2 * m ∧ fr ≤ buf + 4 * n := by
  have := L.hoff_ge; have := L.hoff_adj; have := L.hadj_it; omega

private theorem OuterInvData.edge_perm_all {w n t : ℕ} {L : PartLayout w n} {a : PartOuterState}
    {s : Memory.State} {rounds : List (PartitionRoundWitness n)}
    {treeIndexedAll : List (IndexedEdge n)} (W : OuterInvData L t a s rounds treeIndexedAll) :
    ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ edgeSlice L s.mem 0 ++
      (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm L.es := by
  have hperm_fin := List.flatMap_filter_key_perm (keys := [1, 0, 2])
    (xs := List.finRange L.es.length) (fun i => s.mem (L.bufBase + 14 * n + i.val))
    (by decide) fun i _ => by have := W.hedge_le i; simp; omega
  exact ((W.hem_perm.append_right (edgeSlice L s.mem 0)).append W.hcr_perm).trans <| by
    simpa [edgeSlice, ← List.map_append, List.append_assoc, ← List.ofFn_eq_map,
      List.ofFn_getElem] using hperm_fin.map fun i => L.es[i.val]'i.isLt

private theorem OuterInvData.stop_to_exists {w n t : ℕ} {L : PartLayout w n} {a : PartOuterState}
    {s : Memory.State} {rounds : List (PartitionRoundWitness n)}
    {treeIndexedAll : List (IndexedEdge n)} (W : OuterInvData L t a s rounds treeIndexedAll)
    (i : Fin rounds.length) :
    L.maxsize ≤ (rounds[i.val]'i.isLt).verts.card ∨
    (∃ j : Fin rounds.length, j.val < i.val ∧
      ((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∨
    ((∀ j : Fin rounds.length, j ≠ i →
      ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
      ∀ e ∈ edgeSlice L s.mem 0, e.u ∉ (rounds[i.val]'i.isLt).verts ∧
        e.v ∉ (rounds[i.val]'i.isLt).verts) := by
  rcases W.hstop i with h1 | ⟨x, hx⟩ | ⟨h3a, h3b⟩
  · exact .inl h1
  · rw [Finset.mem_inter, mem_prevVerts] at hx
    obtain ⟨hxi, j, hji, hxj⟩ := hx
    exact .inr (.inl ⟨j, hji, x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩)
  · refine .inr (.inr ⟨h3a, fun e he => ?_⟩)
    obtain ⟨eIdx, he0, rfl⟩ : ∃ eIdx : Fin L.es.length,
        s.mem (L.bufBase + 14 * n + eIdx.val) = 0 ∧ L.es[eIdx.val]'eIdx.isLt = e := by
      simpa [edgeSlice] using he
    exact h3b eIdx he0

private theorem partitionProg_zero_spec {w edgeBase maxsize : ℕ} {es : List (IndexedEdge 0)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s) :
    let prog := partitionProg ⟨0, es.length, edgeBase, maxsize⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    partitionProgSafe w ⟨0, es.length, edgeBase, maxsize⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w s' ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    s.frontier ≤ s'.frontier ∧
    s'.frontier ≤ s.frontier + 72 * (es.length + 0 + 1) ∧
    memoryCost prog s ≤ 6000 * (es.length + 0) ∧
    res.numComps ≤ 0 ∧ res.mcLen ≤ es.length / 8 ∧ res.hRemLen ≤ es.length ∧ res.nConglom ≤ 0 ∧
    res.compMetaBase + 3 * res.numComps ≤ s'.frontier ∧
    res.liftMetaBase + res.numComps ≤ s'.frontier ∧
    res.mcBase + 4 * res.mcLen ≤ s'.frontier ∧
    res.hRemBase + 4 * res.hRemLen ≤ s'.frontier ∧
    res.conglomBase + 0 ≤ s'.frontier ∧
    ((0 : ℕ) ≠ 0 → s.frontier ≤ res.compMetaBase ∧ s.frontier ≤ res.liftMetaBase ∧
      s.frontier ≤ res.mcBase ∧ s.frontier ≤ res.hRemBase ∧ s.frontier ≤ res.conglomBase) ∧
    ∃ (rounds : List (PartitionRoundWitness 0)) (H_rem : List (IndexedEdge 0))
        (conglomFn : Fin 0 → Fin res.nConglom),
      rounds.length = res.numComps ∧ H_rem.length = res.hRemLen ∧ H_rem.Subperm es ∧
      ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
        (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm es ∧
      (rounds.flatMap PartitionRoundWitness.corrEdges).length = res.mcLen ∧
      HoldsIndexedEdges res.mcBase (rounds.flatMap PartitionRoundWitness.corrEdges) s'.mem ∧
      HoldsIndexedEdges res.hRemBase H_rem s'.mem ∧
      (∀ u : Fin 0, s'.mem (res.conglomBase + u.val) = (conglomFn u).val) ∧
      Function.Surjective conglomFn ∧
      (∀ x y : Fin 0, conglomFn x = conglomFn y ↔
        (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true) ∧
      (∀ x : Fin 0, ∃ r ∈ rounds, x ∈ r.verts) ∧
      PartitionRoundMeta maxsize res.compMetaBase res.liftMetaBase rounds s'.mem ∧
      (∀ i : Fin rounds.length,
        let r := rounds[i.val]'i.isLt
        let cEdgeBase := s'.mem (res.compMetaBase + 3 * i.val + 2)
        let cLiftBase := s'.mem (res.liftMetaBase + i.val)
        cEdgeBase + 4 * r.compLocal.length ≤ s'.frontier ∧
        cLiftBase + r.numVerts ≤ s'.frontier ∧
        (s.frontier ≤ cEdgeBase ∧ s.frontier ≤ cLiftBase) ∧
        r.verts.card = r.numVerts ∧ 1 ≤ r.numVerts ∧
        r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted)) ∧
      (∀ i : Fin rounds.length,
        maxsize ≤ (rounds[i.val]'i.isLt).verts.card ∨
        (∃ j : Fin rounds.length, j.val < i.val ∧
          ((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∨
        ((∀ j : Fin rounds.length, j ≠ i →
          ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
          ∀ e ∈ H_rem, e.u ∉ (rounds[i.val]'i.isLt).verts ∧
            e.v ∉ (rounds[i.val]'i.isLt).verts)) ∧
      (∀ i : Fin rounds.length, ∀ e ∈ H_rem,
        ¬(e.u ∈ (rounds[i.val]'i.isLt).verts ∧ e.v ∈ (rounds[i.val]'i.isLt).verts) ∧
        ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
          (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
            e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
          (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight) ∧
      (∀ i : Fin rounds.length, ∀ x ∈ (rounds[i.val]'i.isLt).verts,
        x ∈ (Finset.univ.filter fun j : Fin rounds.length =>
          j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts) →
        ∃ hpos : 0 < (rounds[i.val]'i.isLt).tree.numSteps,
          x = (rounds[i.val]'i.isLt).tree.vOut
            ⟨(rounds[i.val]'i.isLt).tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩) ∧
      (∀ i j : Fin rounds.length, i.val < j.val →
        ∀ e ∈ (rounds[j.val]'j.isLt).tree.treeEdges,
          ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
            (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
              e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
            (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight) := by
  obtain rfl : es = [] := List.eq_nil_iff_forall_not_mem.mpr fun e _ => Fin.elim0 e.u
  have hprog : partitionProg ⟨0, 0, edgeBase, maxsize⟩ = pure ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
    rw [partitionProg_def]; simp only [↓reduceIte]
  dsimp only; simp only [List.length_nil]
  rw [hprog, StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure,
    memoryCost_pure, partitionProgSafe_def]
  exact ⟨⟨h16, fun h => absurd rfl h⟩, validHistory_pure w s _, hwf, fun _ _ => rfl, le_rfl,
    Nat.le_add_right _ _, Nat.zero_le _, le_rfl, le_rfl, le_rfl, le_rfl, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun h => absurd rfl h,
    [], [], Fin.elim0, rfl, rfl, List.Subperm.refl _, List.Perm.refl _, rfl,
    fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun u => u.elim0, fun b => b.elim0, fun x => x.elim0, fun x => x.elim0,
    by constructor <;> exact fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Full specification of `partitionProg` (step toward Theorem 5.8 of [PettieRamachandran2002]
#8624), specializing [PettieRamachandran2002] §3.2 (Fig. 2, p. 21) `Partition(G, t, ε)` with
target component size `t = maxsize` and fixed `ε = 1 / 16` (`partRankThreshold = 8`, yielding
at most `m / 8 = 2 * ε * m` corrupted edges), plus materialization of remaining edges and
conglomerate labels via `connectedComponentsProg`. Proves native safety (`partitionProgSafe`),
`ValidHistory`, `Memory.WellFormed`, frame preservation below `s.frontier`, `O(m + n)` cost
(`≤ 6000 * (m + n)`), `|M_C| ≤ m / 8`, `H_rem.Subperm es`, edge partition
`((rounds.flatMap compGlobal) ++ H_rem ++ (rounds.flatMap corrEdges)).Perm es`, conglomerate
labeling matching the DJP tree forest, and per-round structural invariants. -/
theorem partitionProg_spec {w n edgeBase maxsize : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s) (hmax_pos : 1 ≤ maxsize)
    (hin : HoldsIndexedEdges edgeBase es s.mem) (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 1100 * (es.length + n + 1)))
    (hsimp : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted))) :
    let prog := partitionProg ⟨n, es.length, edgeBase, maxsize⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    partitionProgSafe w ⟨n, es.length, edgeBase, maxsize⟩ s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w s' ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    s.frontier ≤ s'.frontier ∧
    s'.frontier ≤ s.frontier + 72 * (es.length + n + 1) ∧
    memoryCost prog s ≤ 6000 * (es.length + n) ∧
    res.numComps ≤ n ∧
    res.mcLen ≤ es.length / 8 ∧
    res.hRemLen ≤ es.length ∧
    res.nConglom ≤ n ∧
    res.compMetaBase + 3 * res.numComps ≤ s'.frontier ∧
    res.liftMetaBase + res.numComps ≤ s'.frontier ∧
    res.mcBase + 4 * res.mcLen ≤ s'.frontier ∧
    res.hRemBase + 4 * res.hRemLen ≤ s'.frontier ∧
    res.conglomBase + n ≤ s'.frontier ∧
    (n ≠ 0 → s.frontier ≤ res.compMetaBase ∧ s.frontier ≤ res.liftMetaBase ∧
      s.frontier ≤ res.mcBase ∧ s.frontier ≤ res.hRemBase ∧ s.frontier ≤ res.conglomBase) ∧
    ∃ (rounds : List (PartitionRoundWitness n)) (H_rem : List (IndexedEdge n))
        (conglomFn : Fin n → Fin res.nConglom),
      rounds.length = res.numComps ∧
      H_rem.length = res.hRemLen ∧
      H_rem.Subperm es ∧
      ((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
        (rounds.flatMap PartitionRoundWitness.corrEdges)).Perm es ∧
      (rounds.flatMap PartitionRoundWitness.corrEdges).length = res.mcLen ∧
      HoldsIndexedEdges res.mcBase (rounds.flatMap PartitionRoundWitness.corrEdges) s'.mem ∧
      HoldsIndexedEdges res.hRemBase H_rem s'.mem ∧
      (∀ u : Fin n, s'.mem (res.conglomBase + u.val) = (conglomFn u).val) ∧
      Function.Surjective conglomFn ∧
      (∀ x y : Fin n, conglomFn x = conglomFn y ↔
        (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true) ∧
      (∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) ∧
      PartitionRoundMeta maxsize res.compMetaBase res.liftMetaBase rounds s'.mem ∧
      (∀ i : Fin rounds.length,
        let r := rounds[i.val]'i.isLt
        let cEdgeBase := s'.mem (res.compMetaBase + 3 * i.val + 2)
        let cLiftBase := s'.mem (res.liftMetaBase + i.val)
        cEdgeBase + 4 * r.compLocal.length ≤ s'.frontier ∧
        cLiftBase + r.numVerts ≤ s'.frontier ∧
        (s.frontier ≤ cEdgeBase ∧ s.frontier ≤ cLiftBase) ∧
        r.verts.card = r.numVerts ∧ 1 ≤ r.numVerts ∧
        r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted)) ∧
      (∀ i : Fin rounds.length,
        maxsize ≤ (rounds[i.val]'i.isLt).verts.card ∨
        (∃ j : Fin rounds.length, j.val < i.val ∧
          ((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∨
        ((∀ j : Fin rounds.length, j ≠ i →
          ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
          ∀ e ∈ H_rem, e.u ∉ (rounds[i.val]'i.isLt).verts ∧
            e.v ∉ (rounds[i.val]'i.isLt).verts)) ∧
      (∀ i : Fin rounds.length, ∀ e ∈ H_rem,
        ¬(e.u ∈ (rounds[i.val]'i.isLt).verts ∧ e.v ∈ (rounds[i.val]'i.isLt).verts) ∧
        ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
          (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
            e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
          (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight) ∧
      (∀ i : Fin rounds.length, ∀ x ∈ (rounds[i.val]'i.isLt).verts,
        x ∈ (Finset.univ.filter fun j : Fin rounds.length =>
          j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts) →
        ∃ hpos : 0 < (rounds[i.val]'i.isLt).tree.numSteps,
          x = (rounds[i.val]'i.isLt).tree.vOut
            ⟨(rounds[i.val]'i.isLt).tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩) ∧
      (∀ i j : Fin rounds.length, i.val < j.val →
        ∀ e ∈ (rounds[j.val]'j.isLt).tree.treeEdges,
          ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
            (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
              e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
            (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact partitionProg_zero_spec h16 hwf
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hsetup := partSetup_spec h16 hwf hn_pos hmax_pos hin hin_lt hfit
  dsimp only at hsetup
  generalize h_setup : (Memory.spec 0).clientResult s (partSetup _) = setup at hsetup
  generalize h_s1 : (Memory.spec 0).clientState s (partSetup _) = s₁ at hsetup
  obtain ⟨env, sh⟩ := setup
  dsimp only at hsetup
  obtain ⟨hsafe1, hvh1, hcost1, -, -, -, -, hs_bb, hs_h, hs1_fr, -, hfr1_mem, hin1, hcsr1,
    hsh1, hz1, hz2, L, hL_env, rfl, rfl, rfl, -, -, hL_it, hL_nd, -, hL_init⟩ := hsetup
  subst hL_env
  obtain rfl : sh = ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ := by
    rw [hs_h, hL_it, hL_nd]
  dsimp only [PartLayout.toEnv] at hs_bb hs1_fr
  have hft1 := FramedTriple.univ_of_realization hvh1 hcost1 h_setup h_s1
  obtain ⟨hsafe2, houter⟩ := partRunOuterLoop_spec L s₁ hs1_fr hsh1 hcsr1 hin1 hz1 hz2 hsimp
  obtain ⟨res, s₂, h_res, h_s2, hft2, hmod2, rounds, treeIndexedAll, W⟩ := houter.exists_eq
  have hs2_agree := outerModSet_agree_below_itemBase hs1_fr hmod2
  obtain ⟨hsafe3, hrem⟩ :=
    partRunRemLoop_spec L s₂ W.hsh.wf W.hfr ((L.congr_below_itemBase hs2_agree).1 hin1)
  obtain ⟨hRem, s₃, h_hRem, h_s3, hft3, hmod3, hhRem_len, hs3_fr, hwf3, hhold_rem⟩ := hrem.exists_eq
  have hdead_le_n := (Finset.card_le_univ (deadVerts L s₂.mem)).trans_eq (Finset.card_fin n)
  have htl := W.htLen; have hs3_fr' := hs3_fr.trans W.hfr
  have htl_le_n : res.tLen ≤ n := W.htLen_dead.trans hdead_le_n
  have hs3_agree_pre : ∀ a < L.bufBase + 14 * n + 10 * L.es.length, s₃.mem a = s₂.mem a :=
    fun a ha => hmod3.mem_eq_of_not_mem (by omega) (by region_omega)
  have htree_s3 : HoldsIndexedEdges (L.bufBase + 10 * n) treeIndexedAll s₃.mem :=
    W.htree_mem.congr fun x _ _ => hs3_agree_pre x (by omega)
  have hcc := connectedComponentsProg_spec h16 hwf3 htree_s3 (by omega) (by fits [L.hfit_end])
  rw [← W.htLen] at hcc
  obtain ⟨cc, s₄, h_cc, h_s4, hft4, hmod4,
    hcc1, hcc2, hs4_fr, hwf4, hcc_lt, hcc_surj, hcc_rel, -⟩ := hcc.exists_eq
  have hrun : FramedTriple w s (partitionProg ⟨n, L.es.length, L.edgeBase, L.maxsize⟩)
      (6000 * (L.es.length + n)) Set.univ fun r t =>
        r = ⟨res.numComps, L.bufBase + 6 * n, L.bufBase + 9 * n,
          L.bufBase + 14 * n + 6 * L.es.length, res.mcLen, L.bufBase + 14 * n + 10 * L.es.length,
          hRem.count, cc.compBase, cc.numComps⟩ ∧ t = s₄ := by
    rw [partitionProg_def, ite_eq_right hn0]; dsimp only [PartLayout.toEnv] at hft2 ⊢; framed_triple
  obtain ⟨hvh, hcost, -, hres_eq, hst_eq⟩ := framedTriple_iff_realization.mp hrun
  have hsafe : partitionProgSafe w ⟨n, L.es.length, L.edgeBase, L.maxsize⟩ s := by
    rw [partitionProgSafe_def]; refine ⟨h16, fun _ => ?_⟩
    dsimp only; rw [h_setup, h_s1, h_res, h_s2]; dsimp only [PartLayout.toEnv]; rw [h_s3]
    exact ⟨by fits [L.hfit_end], hsafe1, hsafe2, hsafe3, by omega, by fits [L.hfit_end],
      fun j hj => htree_s3.endpoints_lt j (W.htLen ▸ hj)⟩
  let conglomFn : Fin n → Fin cc.numComps := fun u => ⟨s₄.mem (cc.compBase + u.val), hcc_lt u⟩
  have hhRem_le : hRem.count ≤ L.es.length := by
    rw [hhRem_len, edgeSlice, List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  obtain ⟨hb1, hb2, hb3, hb4, hb9, hb10_14, h14_fr, hb10, hmc_ub, hrem_ub,
      hmeta_ub, hlm_ub, hce_ub, hcl_ub, hs_le_it, hce_ge, hcl_ge⟩ :=
    part_final_bounds L hL_init hs_bb htl_le_n (W.hnc_dead.trans hdead_le_n) W.hmc_bound
      W.hcap_rem hhRem_le
      ((W.hclaim_card.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_fin _))
      (W.hcl_dead.trans ((Nat.add_le_add hdead_le_n (W.hnc_dead.trans hdead_le_n)).trans_eq
        (Nat.two_mul n).symm))
      (hcc1.trans (congrArg (· + _) hs3_fr'))
  have hb10_fr := hb10_14.trans h14_fr
  have hs4_agree_buf : ∀ a < L.bufBase + (14 * n + 14 * L.es.length), s₄.mem a = s₃.mem a :=
    fun a ha => hmod4.mem_eq_of_not_mem (by omega) (Set.notMem_empty a)
  have hs42 : ∀ a < L.bufBase + 14 * n + 10 * L.es.length, s₄.mem a = s₂.mem a :=
    fun a ha => (hs4_agree_buf a (ha.trans_le hb10_14)).trans (hs3_agree_pre a ha)
  have hframe_s4 : ∀ a < s.frontier, s₄.mem a = s.mem a := fun a ha =>
    (hs42 a (ha.trans_le hb10.2.2.2.1)).trans
      ((hs2_agree a (ha.trans_le hs_le_it)).trans (hfr1_mem a ha))
  let H_rem : List (IndexedEdge n) := edgeSlice L s₂.mem 0
  have hperm_es := W.edge_perm_all
  have hmeta_out : PartitionRoundMeta L.maxsize (L.bufBase + 6 * n) (L.bufBase + 9 * n)
      rounds s₄.mem :=
    (⟨fun i => (W.hmeta i).meta_numVerts, fun i => (W.hmeta i).meta_numEdges,
      fun i => (W.hmeta i).meta_edgeBase ▸ (W.hmeta i).comp_mem,
      fun i => (W.hmeta i).meta_liftBase ▸ (W.hmeta i).lift_mem,
      fun i => (W.hmeta i).numVerts_le, fun i => (W.hmeta i).numVerts_le_two_mul,
      fun i => (W.hmeta i).lift_injective, fun i => (W.hmeta i).isSimple,
      fun i => (W.hmeta i).compGlobal_verts, fun i => (W.hmeta i).inter_dead_card_le_one⟩ :
        PartitionRoundMeta L.maxsize (L.bufBase + 6 * n) (L.bufBase + 9 * n) rounds s₂.mem).congr
      hs42 (W.hrounds_len ▸ hmeta_ub) (W.hrounds_len ▸ hlm_ub) fun i => by
        obtain ⟨hce, hcl'⟩ := outerInv_take_sum_le W i
        rw [(W.hmeta i).meta_edgeBase, (W.hmeta i).meta_liftBase]
        exact ⟨partRound_block_ub (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 4 hce) hce_ub,
          partRound_block_ub hcl' hcl_ub⟩
  have hrounds_out : ∀ i : Fin rounds.length,
      let r := rounds[i.val]'i.isLt
      let cEdgeBase := s₄.mem (L.bufBase + 6 * n + 3 * i.val + 2)
      let cLiftBase := s₄.mem (L.bufBase + 9 * n + i.val)
      cEdgeBase + 4 * r.compLocal.length ≤
        L.bufBase + (14 * n + 14 * L.es.length) + (4 * n + 4 * res.tLen + 1) ∧
      cLiftBase + r.numVerts ≤
        L.bufBase + (14 * n + 14 * L.es.length) + (4 * n + 4 * res.tLen + 1) ∧
      (s.frontier ≤ cEdgeBase ∧ s.frontier ≤ cLiftBase) ∧
      r.verts.card = r.numVerts ∧ 1 ≤ r.numVerts ∧
      r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted) := fun i => by
    obtain ⟨hce, hcl'⟩ := outerInv_take_sum_le W i
    have hi_nc : i.val < res.numComps := W.hrounds_len ▸ i.isLt
    rw [hs42 _ (by
          rw [Nat.add_assoc]
          exact (Nat.add_lt_add_left (three_mul_add_two_lt hi_nc) _).trans_le hmeta_ub),
      hs42 _ ((Nat.add_lt_add_left hi_nc _).trans_le hlm_ub),
      (W.hmeta i).meta_edgeBase, (W.hmeta i).meta_liftBase]
    exact ⟨(partRound_block_ub (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 4 hce)
          hce_ub).trans hb10_fr,
      (partRound_block_ub hcl' hcl_ub).trans hb10_fr,
      ⟨hce_ge.trans (Nat.le_add_right _ _), hcl_ge.trans (Nat.le_add_right _ _)⟩,
      (W.hmeta i).card_verts, (W.hmeta i).numVerts_pos, (W.hmeta i).tree_subperm⟩
  dsimp only; rw [hres_eq, hst_eq, hs4_fr, hs3_fr']; dsimp only
  exact ⟨hsafe, hvh, hwf4, hframe_s4, hb1, hb2, hcost, hb3, hb4, hhRem_le,
    hcc2, hmeta_ub.trans hb10_fr, hlm_ub.trans hb10_fr, hmc_ub.trans hb10_fr,
    hrem_ub.trans h14_fr, hb9, fun _ => hb10,
    rounds, H_rem, conglomFn, W.hrounds_len, hhRem_len.symm,
    hperm_es.subperm_left.mp (List.infix_append _ _ _).sublist.subperm, hperm_es, W.hmcLen.symm,
    W.hmc_mem.congr fun x _ hx2 => hs42 x ((W.hmcLen ▸ hx2).trans_le hmc_ub),
    hhold_rem.congr fun x _ hx2 => hs4_agree_buf x ((hhRem_len ▸ hx2).trans_le hrem_ub),
    fun _ => rfl, fun c => (hcc_surj c).imp fun _ hu => Fin.ext hu,
    fun x y => by simpa [conglomFn, Fin.ext_iff, W.htree_w] using hcc_rel x y,
    fun x => (W.hdead_iff x).mp (W.hdead_cov x.val x.isLt), hmeta_out, hrounds_out,
    W.stop_to_exists,
    fun i e he => by
      obtain ⟨eIdx, he0, rfl⟩ : ∃ eIdx : Fin L.es.length,
          s₂.mem (L.bufBase + 14 * n + eIdx.val) = 0 ∧ L.es[eIdx.val]'eIdx.isLt = e := by
        simpa [H_rem, edgeSlice] using he
      exact W.huncorr _ (List.getElem_mem _) eIdx he0,
    fun i => (W.hmeta i).last_of_dead,
    fun i j hij e he =>
      (List.pairwise_iff_getElem.mp W.huncorr_tree i j i.isLt j.isLt hij e he).2⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
