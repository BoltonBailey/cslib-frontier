/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.OuterEmit
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.Bridges
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpLoop
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith

/-!
# Round Finalization and Full-Round Specifications for `Partition`

Steps toward Theorem 5.8 of [PettieRamachandran2002] (#8624), verifying post-DJP round
finalization (`partRoundFinish_spec`) and full-round dynamic-DJP execution (`partRunRound_spec`)
with explicit `PartitionRoundWitness` guarantees and amortized potential bounds (§3.1, p. 20;
§3.2, pp. 21–22; §5.1, pp. 25–26).

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partRoundFinish_spec`: verifies
  `partRoundFinish` across normal termination (`hitPrev = 0`) and prior-component overlap
  (`hitPrev ≠ 0`), resetting the Soft-Heap handle for the next round.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partRunRound_spec`: full-round specification for
  `partRunRound` constructing a `PartitionRoundWitness` and proving the round amortized bound
  `2465 * remDeg + 295 * (2 * m - itemCount) + 6 * r.numVerts + 19`.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
open scoped PartLayout

private theorem shInv_next_round {w ic₀ nc₀ m : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ (2 * m) (4 * m) h roots created s)
    (hnc_le : nc₀ ≤ 2 * ic₀) :
    h.nodeCount ≤ 2 * h.itemCount ∧
    SHInv w h.itemCount h.nodeCount (2 * m) (4 * m)
      ⟨h.itemBase, h.nodeBase, 0, h.itemCount, h.nodeCount, h.rankThreshold⟩
      [] (fun _ => 0) s := by
  have := hinv.nc_roots_le; have := hinv.ic_le; have := hinv.ic_max
  exact ⟨by omega, shInit_inv hinv.fits16 hinv.wf hinv.ic_max (by omega) hinv.item_pool_lt
    hinv.node_pool_lt hinv.pools_disj hinv.fits_fuel⟩

/-- `remDeg` reads only CSR offsets, which lie below the Soft-Heap pool and workspace buffer. -/
private theorem remDeg_eq_of_mod {w n ic nc : ℕ} (L : PartLayout w n) {m₁ m₂ : ℕ → ℕ}
    (h : ∀ x, m₂ x ≠ m₁ x →
      InSHPool ic nc (2 * L.es.length) (4 * L.es.length) (L.emptySH ic nc) x ∨ L.bufBase ≤ x)
    (S : Finset (Fin n)) : remDeg n L.offBase m₂ S = remDeg n L.offBase m₁ S :=
  remDeg_congr S fun _ _ => by grind

private theorem djp_treeEdges_nodup {n : ℕ} (D : DynamicDJPTree n) : D.treeEdges.Nodup := by
  have hne : ∀ i j : Fin D.numSteps, i.val < j.val → D.edge i ≠ D.edge j := fun i j hlt hij => by
    have h1 := D.mem_treeVerts_of_edge i
    rcases D.ends_match j with ⟨_, hv⟩ | ⟨_, hu⟩
    · exact D.vOut_not_mem j (hv ▸ hij ▸ mem_djpVerts_mono D.root D.vOut (by omega) h1.2)
    · exact D.vOut_not_mem j (hu ▸ hij ▸ mem_djpVerts_mono D.root D.vOut (by omega) h1.1)
  refine (List.nodup_finRange D.numSteps).map_on fun i _ j _ hij => ?_
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact absurd hij (hne i j h)
  · exact Fin.ext h
  · exact absurd hij.symm (hne j i h)

/-- Name the realization result and final state of a sub-program together with a framed triple
fixing them, for composing sequential stages without repeating the sub-program expression. -/
private theorem stage_triple {α : Type} {w : ℕ} {s : Memory.State} {p : Memory.Prog α}
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) :
    ∃ r t, (Memory.spec 0).clientResult s p = r ∧ (Memory.spec 0).clientState s p = t ∧
      FramedTriple w s p (memoryCost p s) Set.univ fun r' t' => r' = r ∧ t' = t :=
  ⟨_, _, rfl, rfl, FramedTriple.univ_of_realization hv le_rfl rfl rfl⟩

/-! ## Public Round Finalization and Full-Round Specifications -/

/-- Specification of `partRoundFinish`: emits component edges `C_i`, collects/emits newly
corrupted edges `M_i`, records `lift_i` and dead vertices, writes round metadata, resets
`firstRoot := 0`, and bounds total emission/collection cost by
`6 * size + 15 * remDegDrop + 20 * (h₀.itemCount - ic0) + 4`. -/
theorem partRoundFinish_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (numComps cEdgeLen0 cLiftLen0 mcLen0 tLenOuter : ℕ) (shOuter h₀ : SHHandle)
    (hitPrev size tLen' : ℕ) (s : Memory.State)
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 (numComps + 1) ic0 nc0 tLen0 u
      ⟨0, hitPrev, size, tLen', h₀⟩ s)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ numComps + 1)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (hnc : numComps < n) (hnc_le : nc0 ≤ 2 * ic0) (hcl_le : cLiftLen0 + size ≤ 2 * n)
    (hclaimed : cEdgeLen0 + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState0 i.val ≠ 0)).card) :
    let m := L.es.length
    let d : PartRoundFinishArgs :=
      ⟨L.toEnv, ⟨u.val, numComps, cEdgeLen0, cLiftLen0, mcLen0, tLenOuter, shOuter⟩, nc0,
        ⟨0, hitPrev, size, tLen', h₀⟩⟩
    let prog := partRoundFinish d
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    let hNext : SHHandle :=
      ⟨L.itemBase, L.nodeBase, 0, h₀.itemCount, h₀.nodeCount, partRankThreshold⟩
    let V_i := W.D.treeVerts W.D.numSteps
    let deadSet := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
    let lift : Fin size → Fin n := fun k =>
      (djpVertsList W.D)[k.val]'(by rw [djpVertsList_length, ← W.hsize]; exact k.isLt)
    partRoundFinishSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    res.u = u.val + 1 ∧ res.numComps = numComps + 1 ∧
    cEdgeLen0 ≤ res.cEdgeLen ∧ res.cLiftLen = cLiftLen0 + size ∧
    mcLen0 ≤ res.mcLen ∧ res.tLen = tLen' ∧ res.sh = hNext ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    (∀ x, s'.mem x ≠ s₀.mem x →
      InSHPool ic0 nc0 (2 * m) (4 * m)
        ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x ∨
      (L.bufBase ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + (cLiftLen0 + size)) ∨
      (L.bufBase + 6 * n + 3 * numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (numComps + 1)) ∨
      x = L.bufBase + 9 * n + numComps ∨
      (L.bufBase + 10 * n + 4 * tLen0 ≤ x ∧ x < L.bufBase + 10 * n + 4 * tLen') ∨
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + 2 * m) ∨
      (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 2 * m + 4 * res.cEdgeLen) ∨
      (L.bufBase + 14 * n + 6 * m + 4 * mcLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 6 * m + 4 * res.mcLen)) ∧
    hNext.nodeCount ≤ 2 * hNext.itemCount ∧
    SHInv w hNext.itemCount hNext.nodeCount (2 * m) (4 * m) hNext [] (fun _ => 0) s' ∧
    memoryCost prog s ≤ 6 * size + 15 *
      (remDeg n L.offBase s.mem deadSet - remDeg n L.offBase s.mem (deadSet ∪ V_i)) +
      20 * (h₀.itemCount - ic0) + 4 ∧
    16 * (res.mcLen - mcLen0) ≤ h₀.itemCount - ic0 ∧
    (∀ x : Fin n, s'.mem (L.bufBase + x.val) = if x ∈ V_i then 1 else dead0 x.val) ∧
    (∀ k : Fin size, s'.mem (L.bufBase + 4 * n + cLiftLen0 + k.val) = (lift k).val) ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps) = size ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps + 1) = res.cEdgeLen - cEdgeLen0 ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps + 2) = L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0 ∧
    s'.mem (L.bufBase + 9 * n + numComps) = L.bufBase + 4 * n + cLiftLen0 ∧
    HoldsIndexedEdges (L.bufBase + 10 * n + 4 * tLen0) W.treeIndexed s'.mem ∧
    ∃ (emittedIdx corrEmitted : List (Fin m)) (compLocal : List (IndexedEdge size)),
      emittedIdx.Nodup ∧ corrEmitted.Nodup ∧
      (∀ eIdx : Fin m, eIdx ∈ emittedIdx → eIdx ∉ corrEmitted) ∧
      compLocal.length = res.cEdgeLen - cEdgeLen0 ∧
      corrEmitted.length = res.mcLen - mcLen0 ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0) compLocal s'.mem ∧
      compLocal.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) =
        emittedIdx.map (fun eIdx => L.es[eIdx.val]'eIdx.isLt) ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 6 * m + 4 * mcLen0)
        (corrEmitted.map fun eIdx => L.es[eIdx.val]'eIdx.isLt) s'.mem ∧
      (∀ eIdx : Fin m, eIdx ∈ emittedIdx ↔
        edgeState0 eIdx.val = 0 ∧ (L.es[eIdx.val]'eIdx.isLt).u ∈ V_i ∧
          (L.es[eIdx.val]'eIdx.isLt).v ∈ V_i) ∧
      (∀ i < m, s'.mem (L.bufBase + 14 * n + i) =
        if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ emittedIdx then 1
        else if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ corrEmitted then 2
        else edgeState0 i) ∧
      res.cEdgeLen + res.mcLen ≤
        (Finset.univ.filter (fun i : Fin m => s'.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card ∧
      (∀ x : Fin n, s'.mem (L.bufBase + n + x.val) = s.mem (L.bufBase + n + x.val)) ∧
      (hitPrev = 0 → size < L.maxsize → ∀ eIdx : Fin m, edgeState0 eIdx.val = 0 →
        ¬((L.es[eIdx.val]'eIdx.isLt).u ∈ V_i ↔ (L.es[eIdx.val]'eIdx.isLt).v ∉ V_i)) ∧
      (∀ eIdx ∈ corrEmitted, edgeState0 eIdx.val = 0) ∧
      (∀ eIdx : Fin m, edgeState0 eIdx.val = 0 → eIdx ∉ emittedIdx → eIdx ∉ corrEmitted →
        ∀ s_step : Fin W.D.numSteps,
          ((L.es[eIdx.val]'eIdx.isLt).u ∈ W.D.treeVerts s_step.val ↔
            (L.es[eIdx.val]'eIdx.isLt).v ∉ W.D.treeVerts s_step.val) →
          W.D.wPop s_step ≤ (L.es[eIdx.val]'eIdx.isLt).weight) := by
  intro m d prog res s' hNext V_i deadSet lift
  have := L.hn_pos
  have := u.isLt
  have hsz_le : size ≤ n := le_of_eq_of_le W.hsize (djp_numSteps_add_one_le W.D)
  -- Stage 1: `partEmitComp` emits the component edges `C_i`.
  have hemit := partEmitComp_spec L s₀ dead0 inCur0 edgeState0 (numComps + 1) ic0 nc0 tLen0 u
    h₀ hitPrev size tLen' s W hcsr₀ hin₀ hedge₀ hincur₀_ne hsimp cEdgeLen0 mcLen0 hclaimed
  obtain ⟨cRes, s₁, h_cRes, h_s1, hft1⟩ := stage_triple hemit.2.1
  obtain ⟨hsafe1, -, hfr1, hwf1, hmod1, hce1, hcost1, emittedIdx, compLocal,
    hnd_emit, hlen_comp, hhold_comp, hmap_comp, hemit_iff, hest1, hclaim1⟩ :=
    by simpa only [h_cRes, h_s1] using hemit
  have hs1_agree_0 := fun x => not_ne_iff.mp ∘ mt (hmod1 x)
  have hsh_s1 := partCongrSh_of_mod_ge L W.hib W.hnb W.hsh hwf1 hfr1 fun x hx =>
    by_contra fun h => hx (hs1_agree_0 x (by omega))
  have hin_s1 := (partCongrEdges_of_agree_buf L fun x hx => hs1_agree_0 x (by omega)).1
    (djpWitness_edges W hin₀)
  -- Stages 2–3: collect the newly corrupted edges `M_i` and emit them.
  have hcorr := partRoundFinish_corr_spec L ic0 nc0 mcLen0 cRes.count h₀ W.roots W.created _ s₁
    hsh_s1 (hfr1.trans W.hfr) W.hib W.hnb W.hrt hin_s1 hest1
    (fun p hp => let h := W.hent_prop p hp; ⟨h.choose, h.choose_spec.1⟩)
    (hclaim1.trans_eq (congrArg Finset.card (Finset.filter_congr fun i _ => by
      rw [hest1 i.val i.isLt])))
  obtain ⟨numCorr, s₂, h_numCorr, h_s2, hft2⟩ := stage_triple hcorr.2.1
  obtain ⟨mRes, s₃, h_mRes, h_s3, hft3⟩ :=
    stage_triple (by simpa only [h_numCorr, h_s2] using hcorr.2.2.2.1)
  obtain ⟨hsafe2, -, hsafe3, -, hfr3, hwf3, hsh_s3, hmc_ge, hmc_diff, hcost23,
    hmod23, _, corrEmitted, hnd_corr, hlen_corr, hhold_corr, _, hest3, hclaim3,
    hcorr_es0, hcorr_uncorr⟩ := by simpa only [h_numCorr, h_s2, h_mRes, h_s3] using hcorr
  have hs3_agree_1 := fun x => not_ne_iff.mp ∘ mt (hmod23 x)
  have hagree_30 : ∀ x < L.bufBase + 14 * n, s₃.mem x = s.mem x := fun x hx =>
    (hs3_agree_1 x (by omega)).trans (hs1_agree_0 x (by omega))
  -- Stage 4: `partMarkDeadLoop` records `lift_i` and marks `V_i` dead.
  have hmark := partMarkDeadLoop_spec L size cLiftLen0 lift dead0 s₃ hwf3
    (hfr3.trans (hfr1.trans W.hfr)) hsz_le hcl_le
    (fun k => (hagree_30 _ (by omega)).trans (W.hverts_mem k.val k.isLt))
    (fun x hx => (hagree_30 _ (by omega)).trans (djpWitness_dead W hdead₀ x hx))
  obtain ⟨lRes, s₄, h_lRes, h_s4, hft4⟩ := stage_triple hmark.2.1
  obtain ⟨hsafe4, -, hfr4, hwf4, hmod4, hl_eq, hcost4, hlifts, hdead4⟩ :=
    by simpa only [h_lRes, h_s4] using hmark
  rw [hl_eq] at hmod4
  have hce_le_m : cRes.count ≤ m :=
    (Nat.le_add_right _ _).trans
      ((hclaim1.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_fin _))
  -- Stage 5: `partWriteRoundMeta` writes the round's metadata.
  have hmeta := partWriteRoundMeta_spec L numComps size (cRes.count - cEdgeLen0)
    (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0) (L.bufBase + 4 * n + cLiftLen0) s₄ hwf4
    (hfr4.trans (hfr3.trans (hfr1.trans W.hfr))) hnc
    (by fits [L.hfit_end]) (by fits [L.hfit_end]) (by fits [L.hfit_end]) (by fits [L.hfit_end])
  obtain ⟨⟨⟩, s₅, -, h_s5, hft5⟩ := stage_triple hmeta.2.1
  obtain ⟨hsafe5, -, hfr5, hwf5, hmod5, hcost5, hm0, hm1, hm2, hm3⟩ :=
    by simpa only [h_s5] using hmeta
  -- The five stages compose into `partRoundFinish`.
  have hnext_eq : hNext =
      ⟨h₀.itemBase, h₀.nodeBase, 0, h₀.itemCount, h₀.nodeCount, h₀.rankThreshold⟩ :=
    by rw [W.hib, W.hnb, W.hrt]
  obtain ⟨hvh, hcost, -, hres_eq, hst_eq⟩ := framedTriple_iff_realization.mp (show
      FramedTriple w s (partRoundFinish d) _ Set.univ fun r t =>
        r = (⟨u.val + 1, numComps + 1, cRes.count, lRes.count, mRes.count, tLen', hNext⟩ :
          PartOuterState) ∧ t = s₅ from by
    rw [partRoundFinish_def]
    framed_triple
    exact ⟨by rw [← hnext_eq], rfl⟩)
  have hs5_agree_4 := fun x => not_ne_iff.mp ∘ mt (hmod5 x)
  have hs4_agree_3 := fun x => not_ne_iff.mp ∘ mt (hmod4 x)
  have hagree_53 : ∀ x, x < L.bufBase ∨ (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∨
      L.bufBase + 10 * n ≤ x → s₅.mem x = s₃.mem x := fun x hx =>
    (hs5_agree_4 x (by omega)).trans (hs4_agree_3 x (by omega))
  have hcorr_clean : ∀ eIdx ∈ corrEmitted, eIdx ∉ emittedIdx ∧ edgeState0 eIdx.val = 0 :=
    fun eIdx hc => by
      have h1 := hcorr_es0 eIdx hc
      split_ifs at h1 with hm
      exact ⟨fun he => hm ⟨eIdx.isLt, he⟩, h1⟩
  have hsh_next := hnext_eq ▸ shInv_next_round (partCongrSh_of_mod_ge L W.hib W.hnb hsh_s3 hwf5
    (hfr5.trans hfr4) fun x hx => by_contra fun hlt => hx (hagree_53 x (by omega))) hnc_le
  rw [show res = _ from hres_eq, show s' = s₅ from hst_eq]
  refine ⟨by
      simp only [partRoundFinishSafe_def, d, PartLayout.toEnv,
        h_cRes, h_s1, h_numCorr, h_s2, h_s3, h_s4]
      refine ⟨L.h16, ?_, ?_, ?_, hce1, ?_, ?_, ?_, hsafe1, hsafe2, hsafe3, hsafe4, hsafe5⟩
      all_goals fits [L.hfit_end],
    hvh, rfl, rfl, hce1, hl_eq, hmc_ge, rfl, rfl,
    hfr5.trans (hfr4.trans (hfr3.trans hfr1)), hwf5,
    fun x hx => by
      by_contra hno
      obtain ⟨hp, h1', h2', h3', h4', h5', h6', h7', h8'⟩ := by simpa only [not_or] using hno
      exact hx <| (hs5_agree_4 x fun h => h.elim h3' h4').trans <|
        (hs4_agree_3 x fun h => h.elim (fun h' => h1' ⟨h'.1, by omega⟩) h2').trans <|
        (hs3_agree_1 x fun h => h.elim h6' h8').trans <|
        (hs1_agree_0 x fun h => h.elim (fun h' => h6' ⟨h'.1, by omega⟩) h7').trans <|
        W.agree_outside_mod hp (fun h => h1' ⟨by omega, h.2⟩) h5',
    hsh_next.1, hsh_next.2, hcost.trans (by
      dsimp only [deadSet, V_i, PartLayout.toEnv]
      split_ifs at hcost1 <;> omega),
    hmc_diff, fun x => by
      rw [hs5_agree_4 _ (by omega), hdead4 x]
      simp [lift, V_i, ← mem_djpVertsList_iff, List.mem_iff_getElem, Fin.exists_iff,
        show size = W.D.numSteps + 1 from W.hsize],
    fun k => (hs5_agree_4 _ (by omega)).trans (hlifts k), hm0, hm1, hm2, hm3,
    W.htree_mem.congr fun x _ hx => (hagree_53 x (by omega)).trans (hagree_30 x (by
      rw [W.htree_len] at hx; have := W.htlen; have := W.htlen_le; omega)),
    emittedIdx, corrEmitted, compLocal, hnd_emit, hnd_corr,
    fun eIdx he hc => (hcorr_clean eIdx hc).1 he, hlen_comp, hlen_corr,
    hhold_comp.congr fun x _ hx => (hagree_53 x (by omega)).trans
      (hs3_agree_1 x (by rw [hlen_comp] at hx; omega)),
    hmap_comp, hhold_corr.congr fun x _ _ => hagree_53 x (by omega),
    hemit_iff, fun i hi => by
      rw [hagree_53 _ (by omega), hest3 i hi]
      by_cases h1 : (⟨i, hi⟩ : Fin m) ∈ emittedIdx
      · simp [m, hi, h1,
          show (⟨i, hi⟩ : Fin m) ∉ corrEmitted from fun hc => (hcorr_clean _ hc).1 h1]
      · simp [m, hi, h1],
    hclaim3.trans_eq (congrArg Finset.card (Finset.filter_congr fun i _ =>
      by rw [hagree_53 _ (by have := i.isLt; omega)])),
    fun x => (hagree_53 _ (by omega)).trans (hagree_30 _ (by omega)),
    W.hempty_stop rfl, fun eIdx hc => (hcorr_clean eIdx hc).2,
    fun eIdx he0 hne_em hne_corr s_step hcross => by
      obtain ⟨p, hp, hpe⟩ := W.hcut_cov eIdx he0
        (fun h => hne_em ((hemit_iff eIdx).mpr ⟨he0, h⟩)) ⟨s_step, hcross⟩
      obtain ⟨e', he', hw', _⟩ := W.hent_prop p hp
      have hle := hcorr_uncorr eIdx (by simp [hne_em, he0]) hne_corr p hp hpe
      have hkw := W.hwpop_fut s_step p hp ⟨hpe ▸ eIdx.isLt, by simpa only [hpe] using hcross⟩
      rw [hw', show e' = eIdx from Fin.ext (he'.symm.trans hpe)] at hle
      omega⟩

/-- Vertices marked dead in the workspace `dead` array of `mem`. -/
abbrev PartLayout.deadVerts {w n : ℕ} (L : PartLayout w n) (mem : ℕ → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => mem (L.bufBase + x.val) ≠ 0

/-- The component of a partition round, its two metadata entries, the stored edge and lift
blocks, and its relation to the vertices marked before the round. The offsets count edges
and vertices already written, respectively. -/
structure StoredPartitionRound {w n : ℕ} (L : PartLayout w n) (i edgeOffset liftOffset : ℕ)
    (previous : Finset (Fin n)) (round : PartitionRoundWitness n) (mem : ℕ → ℕ) : Prop where
  /-- The first metadata word stores the number of local vertices. -/
  meta_numVerts : mem (L.bufBase + 6 * n + 3 * i) = round.numVerts
  /-- The second metadata word stores the number of local edges. -/
  meta_numEdges : mem (L.bufBase + 6 * n + 3 * i + 1) = round.compLocal.length
  /-- The third metadata word locates the new edge block. -/
  meta_edgeBase : mem (L.bufBase + 6 * n + 3 * i + 2) =
    L.bufBase + 14 * n + 2 * L.es.length + 4 * edgeOffset
  /-- The lift metadata word locates the new lift table. -/
  meta_liftBase : mem (L.bufBase + 9 * n + i) = L.bufBase + 4 * n + liftOffset
  /-- The local edges occupy the appended component edge block. -/
  comp_mem : HoldsIndexedEdges (L.bufBase + 14 * n + 2 * L.es.length + 4 * edgeOffset)
    round.compLocal mem
  /-- The appended lift table stores the local-to-global vertex map. -/
  lift_mem : ∀ k : Fin round.numVerts,
    mem (L.bufBase + 4 * n + liftOffset + k.val) = (round.lift k).val
  /-- The component size counts its distinct vertices. -/
  card_verts : round.verts.card = round.numVerts
  /-- The new component contains at least one vertex. -/
  numVerts_pos : 1 ≤ round.numVerts
  /-- The component respects the configured size bound. -/
  numVerts_le : round.numVerts ≤ L.maxsize
  /-- A component with edges has at most twice as many vertices as edges. -/
  numVerts_le_two_mul : 1 ≤ round.compLocal.length → round.numVerts ≤ 2 * round.compLocal.length
  /-- Distinct local vertices lift to distinct global vertices. -/
  lift_injective : Function.Injective round.lift
  /-- The local edge multigraph is simple. -/
  isSimple : IsSimple (edgeEnds (round.compLocal.map IndexedEdge.toWeighted))
  /-- Both ends of every lifted edge belong to the component. -/
  compGlobal_verts : ∀ e ∈ round.compGlobal, e.u ∈ round.verts ∧ e.v ∈ round.verts
  /-- The emitted edges include the tree edges with multiplicity. -/
  tree_subperm : round.tree.treeEdges.Subperm (round.compGlobal.map IndexedEdge.toWeighted)
  /-- At most one vertex was already dead before the round. -/
  inter_dead_card_le_one : (round.verts ∩ previous).card ≤ 1
  /-- A previously dead component vertex is the final vertex popped. -/
  last_of_dead : ∀ x ∈ round.verts, x ∈ previous →
    ∃ hpos : 0 < round.tree.numSteps,
      x = round.tree.vOut ⟨round.tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩

/-- Postconditions of `partRunRound` at the scanned vertex `u`. The witness identifies the
component and its edge lists, describes the resulting workspace and heap, and records why the
round stopped and how much it cost. The theorem supplies it at the actual result and memory. -/
structure PartitionRoundExecution {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (u : Fin n) (st0 res : PartOuterState)
    (s' : Memory.State) where
  /-- The component and DJP tree constructed by this execution. -/
  round : PartitionRoundWitness n
  /-- Input indices emitted as component edges, in order. -/
  emitted : List (Fin L.es.length)
  /-- Input indices newly marked corrupt, in order. -/
  corrupt : List (Fin L.es.length)
  /-- Indexed edges selected by the DJP tree. -/
  treeIndexed : List (IndexedEdge n)
  /-- Every primitive operation in the round is safe. -/
  safe : partRunRoundSafe w (L.toEnv, st0) s₀
  /-- The execution history realizes the memory specification. -/
  validHistory : (Memory.spec w).ValidHistory s₀
    ((Memory.spec w).clientHistory s₀ (partRunRound (L.toEnv, st0)))
  /-- The vertex scan advances once. -/
  vertex_succ : res.u = u.val + 1
  /-- The round adds one component. -/
  numComps_succ : res.numComps = st0.numComps + 1
  /-- The component edge prefix grows monotonically. -/
  cEdgeLen_mono : st0.cEdgeLen ≤ res.cEdgeLen
  /-- The corrupt-edge prefix grows monotonically. -/
  mcLen_mono : st0.mcLen ≤ res.mcLen
  /-- The round preserves the allocation frontier. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- The final memory is well formed. -/
  wellFormed : Memory.WellFormed w s'
  /-- Cells whose values changed lie in the heap pools, scratch space or appended output blocks. -/
  modified : ∀ x, s'.mem x ≠ s₀.mem x →
      InSHPool 0 0 (2 * L.es.length) (4 * L.es.length)
        ⟨L.itemBase, L.nodeBase, 0, 0, 0, partRankThreshold⟩ x ∨
      (L.bufBase ≤ x ∧ x < L.bufBase + 4 * n) ∨
      (L.bufBase + 4 * n + st0.cLiftLen ≤ x ∧ x < L.bufBase + 4 * n + res.cLiftLen) ∨
      (L.bufBase + 6 * n + 3 * st0.numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (st0.numComps + 1)) ∨
      x = L.bufBase + 9 * n + st0.numComps ∨
      (L.bufBase + 10 * n + 4 * st0.tLen ≤ x ∧ x < L.bufBase + 10 * n + 4 * res.tLen) ∨
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + 2 * L.es.length) ∨
      (L.bufBase + 14 * n + 2 * L.es.length + 4 * st0.cEdgeLen ≤ x ∧
        x < L.bufBase + 14 * n + 2 * L.es.length + 4 * res.cEdgeLen) ∨
      (L.bufBase + 14 * n + 6 * L.es.length + 4 * st0.mcLen ≤ x ∧
        x < L.bufBase + 14 * n + 6 * L.es.length + 4 * res.mcLen)
  /-- The item pool retains its base address. -/
  itemBase_eq : res.sh.itemBase = L.itemBase
  /-- The node pool retains its base address. -/
  nodeBase_eq : res.sh.nodeBase = L.nodeBase
  /-- The root list is empty at the next round. -/
  firstRoot_eq_zero : res.sh.firstRoot = 0
  /-- The heap retains the partition rank threshold. -/
  rankThreshold_eq : res.sh.rankThreshold = partRankThreshold
  /-- The number of allocated items grows monotonically. -/
  itemCount_mono : st0.sh.itemCount ≤ res.sh.itemCount
  /-- At most two nodes have been allocated per item. -/
  nodeCount_le : res.sh.nodeCount ≤ 2 * res.sh.itemCount
  /-- The resulting empty heap satisfies the heap invariant. -/
  heap : SHInv w res.sh.itemCount res.sh.nodeCount (2 * L.es.length) (4 * L.es.length)
    res.sh [] (fun _ => 0) s'
  /-- Each new corrupt edge is paid for by sixteen allocated items. -/
  corruptCharge : 16 * (res.mcLen - st0.mcLen) ≤ res.sh.itemCount - st0.sh.itemCount
  /-- The two stored edge prefixes are bounded by the number of flagged inputs. -/
  claimedCount : res.cEdgeLen + res.mcLen ≤
      (Finset.univ.filter (fun i : Fin L.es.length => s'.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card
  /-- The lift prefix advances by the component size. -/
  liftLen_eq : res.cLiftLen = st0.cLiftLen + round.numVerts
  /-- The tree edge prefix advances by the number of stored tree edges. -/
  treeLen_eq : res.tLen = st0.tLen + treeIndexed.length
  /-- One tree edge is stored per DJP step. -/
  treeIndexed_length : treeIndexed.length = round.tree.numSteps
  /-- Forgetting indices recovers the DJP tree edges. -/
  treeIndexed_map : treeIndexed.map IndexedEdge.toWeighted = round.tree.treeEdges
  /-- Every tree edge comes from a previously unclaimed input edge. -/
  treeIndexed_source : ∀ e ∈ treeIndexed,
    ∃ eIdx : Fin L.es.length, e = L.es[eIdx.val] ∧ edgeState0 eIdx.val = 0
  /-- The new tree edges occupy the suffix of the tree edge array. -/
  tree_mem : HoldsIndexedEdges (L.bufBase + 10 * n + 4 * st0.tLen) treeIndexed s'.mem
  /-- The emitted input indices have no duplicates. -/
  emitted_nodup : emitted.Nodup
  /-- The newly corrupt input indices have no duplicates. -/
  corrupt_nodup : corrupt.Nodup
  /-- The emitted and corrupt index lists are disjoint. -/
  emitted_not_corrupt : ∀ eIdx : Fin L.es.length, eIdx ∈ emitted → eIdx ∉ corrupt
  /-- The local edge count is the growth of the component edge prefix. -/
  compLocal_length : round.compLocal.length = res.cEdgeLen - st0.cEdgeLen
  /-- The newly corrupt edge count is the growth of the corrupt edge prefix. -/
  corrupt_length : corrupt.length = res.mcLen - st0.mcLen
  /-- The corrupt indices select precisely the recorded corrupt edges. -/
  corrEdges_eq : round.corrEdges = corrupt.map (fun eIdx => L.es[eIdx.val]'eIdx.isLt)
  /-- Lifting the local edges recovers the emitted indexed edges. -/
  compGlobal_eq : round.compGlobal = emitted.map (fun eIdx => L.es[eIdx.val]'eIdx.isLt)
  /-- The newly corrupt edges occupy the appended corrupt edge block. -/
  corr_mem : HoldsIndexedEdges (L.bufBase + 14 * n + 6 * L.es.length + 4 * st0.mcLen)
    round.corrEdges s'.mem
  /-- The DJP tree starts at the scanned vertex. -/
  root_eq : round.tree.root = u
  /-- The scanned vertex belongs to the component. -/
  vertex_mem : u ∈ round.verts
  /-- The round marks its vertices dead and preserves other dead flags. -/
  dead_update : ∀ x : Fin n, s'.mem (L.bufBase + x.val) = if x ∈ round.verts then 1 else dead0 x.val
  /-- A component vertex receives the new component identifier. -/
  inCur_of_mem : ∀ x : Fin n, x ∈ round.verts → s'.mem (L.bufBase + n + x.val) = st0.numComps + 1
  /-- Other vertices keep their previous identifiers. -/
  inCur_of_notMem : ∀ x : Fin n, x ∉ round.verts → s'.mem (L.bufBase + n + x.val) = inCur0 x.val
  /-- Emission and corruption set their respective edge flags. -/
  edgeState_update : ∀ i : Fin L.es.length, s'.mem (L.bufBase + 14 * n + i.val) =
    if i ∈ emitted then 1 else if i ∈ corrupt then 2 else edgeState0 i.val
  /-- An input edge is emitted exactly when unclaimed with both ends in the component. -/
  mem_emitted_iff : ∀ eIdx : Fin L.es.length, eIdx ∈ emitted ↔
        edgeState0 eIdx.val = 0 ∧ (L.es[eIdx.val]'eIdx.isLt).u ∈ round.verts ∧
          (L.es[eIdx.val]'eIdx.isLt).v ∈ round.verts
  /-- Each newly corrupt input edge was previously unclaimed. -/
  corrupt_unclaimed : ∀ eIdx ∈ corrupt, edgeState0 eIdx.val = 0
  /-- The tree edge count is bounded by the final number of dead vertices. -/
  treeLen_le_dead : res.tLen ≤ (L.deadVerts s'.mem).card
  /-- The lift count is bounded by the dead vertex and component counts. -/
  liftLen_le : res.cLiftLen ≤ (L.deadVerts s'.mem).card + (st0.numComps + 1)
  /-- The resulting components are bounded by the final number of dead vertices. -/
  numComps_le_dead : st0.numComps + 1 ≤ (L.deadVerts s'.mem).card
  /-- Allocated items and remaining degree together fit in the item pool. -/
  remainingCapacity :
    res.sh.itemCount + remDeg n L.offBase s'.mem (L.deadVerts s'.mem) ≤ 2 * L.es.length
  /-- The round writes its component at the old cursor positions. -/
  stored : StoredPartitionRound L st0.numComps st0.cEdgeLen st0.cLiftLen
    (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0) round s'.mem
  /-- The tree stopped at the size bound, an earlier component or exhaustion of crossing edges. -/
  stop : L.maxsize ≤ round.verts.card ∨
    (round.verts ∩ (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0)).Nonempty ∨
      ∀ eIdx : Fin L.es.length, edgeState0 eIdx.val = 0 →
        ¬((L.es[eIdx.val]'eIdx.isLt).u ∈ round.verts ↔ (L.es[eIdx.val]'eIdx.isLt).v ∉ round.verts)
  /-- An unclaimed, un-emitted and uncorrupted crossing edge bounds the pop weight. -/
  uncorrupted_weight : ∀ eIdx : Fin L.es.length,
    edgeState0 eIdx.val = 0 → eIdx ∉ emitted → eIdx ∉ corrupt → ∀ s_step : Fin round.tree.numSteps,
      ((L.es[eIdx.val]'eIdx.isLt).u ∈ round.tree.treeVerts s_step.val ↔
        (L.es[eIdx.val]'eIdx.isLt).v ∉ round.tree.treeVerts s_step.val) →
      round.tree.wPop s_step ≤ (L.es[eIdx.val]'eIdx.isLt).weight
  /-- The round satisfies the amortized memory-cost bound. -/
  cost : memoryCost (partRunRound (L.toEnv, st0)) s₀ +
      2465 * remDeg n L.offBase s'.mem (L.deadVerts s'.mem) +
      295 * (2 * L.es.length - res.sh.itemCount) ≤
    2465 * remDeg n L.offBase s₀.mem (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0) +
      295 * (2 * L.es.length - st0.sh.itemCount) + 6 * round.numVerts + 19

/-- Transfers `StoredPartitionRound` across memory updates that preserve its metadata words,
component edge slice, and lift table. -/
theorem StoredPartitionRound.congr {w n : ℕ} {L : PartLayout w n} {i edgeOffset liftOffset : ℕ}
    {previous : Finset (Fin n)} {round : PartitionRoundWitness n} {m₁ m₂ : ℕ → ℕ}
    (h : StoredPartitionRound L i edgeOffset liftOffset previous round m₁)
    (hm0 : m₂ (L.bufBase + 6 * n + 3 * i) = m₁ (L.bufBase + 6 * n + 3 * i))
    (hm1 : m₂ (L.bufBase + 6 * n + 3 * i + 1) = m₁ (L.bufBase + 6 * n + 3 * i + 1))
    (hm2 : m₂ (L.bufBase + 6 * n + 3 * i + 2) = m₁ (L.bufBase + 6 * n + 3 * i + 2))
    (hml : m₂ (L.bufBase + 9 * n + i) = m₁ (L.bufBase + 9 * n + i))
    (hcomp : ∀ x, L.bufBase + 14 * n + 2 * L.es.length + 4 * edgeOffset ≤ x →
      x < L.bufBase + 14 * n + 2 * L.es.length + 4 * edgeOffset + 4 * round.compLocal.length →
      m₂ x = m₁ x)
    (hlift : ∀ k : Fin round.numVerts,
      m₂ (L.bufBase + 4 * n + liftOffset + k.val) =
        m₁ (L.bufBase + 4 * n + liftOffset + k.val)) :
    StoredPartitionRound L i edgeOffset liftOffset previous round m₂ :=
  { h with
    meta_numVerts := hm0.trans h.meta_numVerts
    meta_numEdges := hm1.trans h.meta_numEdges
    meta_edgeBase := hm2.trans h.meta_edgeBase
    meta_liftBase := hml.trans h.meta_liftBase
    comp_mem := h.comp_mem.congr hcomp
    lift_mem := fun k => (hlift k).trans (h.lift_mem k) }

/-- Case analysis on a single input edge's flag update across a `PartitionRoundExecution`. -/
theorem PartitionRoundExecution.edgeState_cases {w n : ℕ} {L : PartLayout w n}
    {s₀ s' : Memory.State} {dead0 inCur0 : ℕ → ℕ} {u : Fin n} {st0 res : PartOuterState}
    (R : PartitionRoundExecution L s₀ dead0 inCur0 (fun i => s₀.mem (L.bufBase + 14 * n + i))
      u st0 res s')
    (hle : ∀ i : Fin L.es.length, s₀.mem (L.bufBase + 14 * n + i.val) ≤ 2)
    (i : Fin L.es.length) :
    (s'.mem (L.bufBase + 14 * n + i.val) = 1 ↔
      s₀.mem (L.bufBase + 14 * n + i.val) = 1 ∨ i ∈ R.emitted) ∧
    (s'.mem (L.bufBase + 14 * n + i.val) = 2 ↔
      s₀.mem (L.bufBase + 14 * n + i.val) = 2 ∨ i ∈ R.corrupt) ∧
    (s'.mem (L.bufBase + 14 * n + i.val) = 0 →
      s₀.mem (L.bufBase + 14 * n + i.val) = 0 ∧ i ∉ R.emitted ∧ i ∉ R.corrupt) ∧
    s'.mem (L.bufBase + 14 * n + i.val) ≤ 2 := by
  rw [R.edgeState_update i]
  split_ifs with h1 h2
  · grind [(R.mem_emitted_iff i).mp h1, R.emitted_not_corrupt i h1]
  · grind [R.corrupt_unclaimed i h2]
  · grind [hle i]

/-- Each DJP tree edge comes from an input edge that was unclaimed when the round started. -/
theorem PartitionRoundExecution.treeEdge_source {w n : ℕ} {L : PartLayout w n}
    {s₀ s' : Memory.State} {dead0 inCur0 edgeState0 : ℕ → ℕ} {u : Fin n} {st0 res : PartOuterState}
    (R : PartitionRoundExecution L s₀ dead0 inCur0 edgeState0 u st0 res s')
    {e : WeightedEdge n ℕ} (he : e ∈ R.round.tree.treeEdges) :
    ∃ i : Fin L.es.length, (L.es[i.val]).toWeighted = e ∧ edgeState0 i.val = 0 := by
  rw [← R.treeIndexed_map, List.mem_map] at he
  obtain ⟨ei, hei, rfl⟩ := he
  obtain ⟨i, rfl, hi⟩ := R.treeIndexed_source ei hei
  exact ⟨i, rfl, hi⟩

private theorem DjpWitness.round_counts
    {w n cid ic0 nc0 tLen0 hitPrev size tLen' numComps cLiftLen0 : ℕ}
    {L : PartLayout w n} {s₀ s : Memory.State} {dead0 inCur0 edgeState0 : ℕ → ℕ}
    {u : Fin n} {h₀ : SHHandle}
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨0, hitPrev, size, tLen', h₀⟩ s)
    (hu_alive : dead0 u.val = 0)
    (hnc_dead : numComps ≤ (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0).card)
    (hcl_dead : cLiftLen0 ≤
      (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0).card + numComps) :
    let deadSet := Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0
    let V_i := W.D.treeVerts W.D.numSteps
    (V_i ∩ deadSet).card ≤ 1 ∧ cLiftLen0 + size ≤ 2 * n ∧ tLen' ≤ (deadSet ∪ V_i).card ∧
    cLiftLen0 + size ≤ (deadSet ∪ V_i).card + (numComps + 1) ∧
    numComps + 1 ≤ (deadSet ∪ V_i).card := by
  intro deadSet V_i
  have hcard_Vi : V_i.card = size := (djpVerts_card W.D W.D.numSteps le_rfl).trans W.hsize.symm
  have hu_in_Vi : u ∈ V_i := mem_djpVerts_mono W.D.root W.D.vOut (Nat.zero_le _)
    (Finset.mem_singleton.mpr W.hroot.symm)
  have hinter_le : (V_i ∩ deadSet).card ≤ 1 := by rw [W.card_inter_dead]; split_ifs <;> omega
  have hu_nd : u ∉ deadSet := by simp [deadSet, hu_alive]
  have hunion_le : (deadSet ∪ V_i).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hdead_lt : deadSet.card < (deadSet ∪ V_i).card := by finset_card
  have hunion_eq : (deadSet ∪ V_i).card + (V_i ∩ deadSet).card = deadSet.card + V_i.card := by
    finset_card
  have := W.hsize
  have := W.htlen_dead
  dsimp only [deadSet] at *
  exact ⟨hinter_le, by omega, by omega, by omega, by omega⟩

private theorem DjpWitness.treeEdges_subperm_emitted {w n cid ic0 nc0 tLen0 hitPrev size tLen' : ℕ}
    {L : PartLayout w n} {s₀ s : Memory.State} {dead0 inCur0 edgeState0 : ℕ → ℕ}
    {u : Fin n} {h₀ : SHHandle}
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨0, hitPrev, size, tLen', h₀⟩ s)
    {emittedIdx : List (Fin L.es.length)}
    (hemit_iff : ∀ eIdx : Fin L.es.length, eIdx ∈ emittedIdx ↔
      edgeState0 eIdx.val = 0 ∧ (L.es[eIdx.val]'eIdx.isLt).u ∈ W.D.treeVerts W.D.numSteps ∧
        (L.es[eIdx.val]'eIdx.isLt).v ∈ W.D.treeVerts W.D.numSteps) :
    W.D.treeEdges.Subperm
      ((emittedIdx.map fun eIdx => L.es[eIdx.val]'eIdx.isLt).map IndexedEdge.toWeighted) := by
  refine (djp_treeEdges_nodup W.D).subperm fun ew hew => ?_
  obtain ⟨s_step, -, rfl⟩ := List.mem_map.mp hew
  obtain ⟨ei, hei, hei_w⟩ := List.mem_map.mp (W.htree_w ▸ hew)
  obtain ⟨eIdx, rfl, he0⟩ := W.htree_src ei hei
  have huv := hei_w ▸ W.D.mem_treeVerts_of_edge s_step
  exact hei_w ▸ List.mem_map_of_mem (List.mem_map_of_mem <| (hemit_iff eIdx).mpr
    ⟨he0, mem_djpVerts_mono _ _ s_step.isLt huv.1, mem_djpVerts_mono _ _ s_step.isLt huv.2⟩)

private theorem PartitionRoundWitness.isSimple_of_emitted {n : ℕ} {es : List (IndexedEdge n)}
    (r : PartitionRoundWitness n) {emittedIdx : List (Fin es.length)}
    (hsimp_g : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted)))
    (hnd_em : emittedIdx.Nodup)
    (hglobal : r.compGlobal = emittedIdx.map fun eIdx => es[eIdx.val]'eIdx.isLt) :
    IsSimple (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) := by
  refine compactVertices_isSimple (lift := r.lift) hglobal ?_
  rw [isSimple_iff] at hsimp_g ⊢
  refine ⟨fun i => ?_, fun i₁ i₂ hij => ?_⟩
  · simpa [edgeEnds, IndexedEdge.toWeighted] using
      hsimp_g.1 ⟨(emittedIdx[i.val]'(by simpa using i.isLt)).val, by simp⟩
  · have h := hsimp_g.2 (a₁ := ⟨(emittedIdx[i₁.val]'(by simpa using i₁.isLt)).val, by simp⟩)
      (a₂ := ⟨(emittedIdx[i₂.val]'(by simpa using i₂.isLt)).val, by simp⟩)
      (by simpa [edgeEnds, IndexedEdge.toWeighted] using hij)
    exact Fin.ext (hnd_em.getElem_inj_iff.mp (Fin.ext (by simpa using congrArg Fin.val h)))

private theorem partRunRound_cost_bound
    {w n cid ic0 nc0 tLen0 hitPrev size tLen' cInit cLoop cFin cTot : ℕ}
    {L : PartLayout w n} {s₀ s₁ s₂ : Memory.State} {dead0 inCur0 edgeState0 : ℕ → ℕ}
    {u : Fin n} {h₁ h_end : SHHandle}
    (W₀ : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨if L.maxsize ≤ 1 then 0 else 1, 0, 1, tLen0, h₁⟩ s₁)
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨0, hitPrev, size, tLen', h_end⟩ s₂)
    (hic_max : ic0 ≤ 2 * L.es.length)
    (hrem₂ : remDeg n L.offBase s₂.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps) =
      remDeg n L.offBase s₀.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps))
    (hrem₂d : remDeg n L.offBase s₂.mem (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0) =
      remDeg n L.offBase s₀.mem (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0))
    (hcost : cTot ≤ cInit + (cLoop + cFin))
    (hpot_in : (cInit : ℚ) + djpPot W₀ ≤
      2450 * (remDeg n L.offBase s₀.mem (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0) : ℚ) +
      275 * (2 * L.es.length - ic0 : ℕ) + 15)
    (hpot_lp : (cLoop : ℚ) + djpPot W ≤ djpPot W₀)
    (hcost_fn : cFin ≤ 6 * size + 15 *
      (remDeg n L.offBase s₂.mem (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0) -
        remDeg n L.offBase s₂.mem
          (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps)) +
      20 * (h_end.itemCount - ic0) + 4) :
    cTot + 2465 * remDeg n L.offBase s₀.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps) +
      295 * (2 * L.es.length - h_end.itemCount) ≤
    2465 * remDeg n L.offBase s₀.mem (Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0) +
      295 * (2 * L.es.length - ic0) + 6 * size + 19 := by
  have hR := remDeg_anti (n := n) (offBase := L.offBase) (mem := s₀.mem)
    (Finset.subset_union_left (s₁ := Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0)
      (s₂ := W.D.treeVerts W.D.numSteps))
  dsimp only [djpPot] at hpot_in hpot_lp
  simp only [hrem₂, hrem₂d, ↓reduceIte, add_zero] at hpot_lp hcost_fn
  rw [← Nat.cast_le (α := ℚ)] at hcost hcost_fn ⊢
  push_cast [hR, W.hic_ge, W.hic_le, hic_max] at hcost hcost_fn hpot_in hpot_lp ⊢
  linarith only [hcost, hcost_fn, hpot_in, hpot_lp, totalPhi_nonneg partRankThreshold W.roots,
    (Nat.cast_nonneg _ : (0 : ℚ) ≤ (forestItems W.roots).length)]

/-- Full specification of `partRunRound`: initializes DJP from live vertex `u`, runs `partDjpLoop`,
and finalizes emission via `partRoundFinish`, producing a valid `PartitionRoundWitness` and proving
`memoryCost prog s₀ + 2465 * remDeg' + 295 * (2 * m - ic') ≤ 2465 * remDeg + 295 * (2 * m - ic₀) +
6 * r.numVerts + 19`. -/
theorem partRunRound_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (numComps cEdgeLen0 cLiftLen0 mcLen0 tLen0 : ℕ)
    (u : Fin n) (h₀ : SHHandle)
    (hfr₀ : s₀.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hrt₀ : h₀.rankThreshold = partRankThreshold)
    (hnc_le : h₀.nodeCount ≤ 2 * h₀.itemCount)
    (hsh₀ : SHInv w h₀.itemCount h₀.nodeCount (2 * L.es.length) (4 * L.es.length) h₀
      [] (fun _ => 0) s₀)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x)
    (hincur₀ : ∀ x < n, s₀.mem (L.bufBase + n + x) = inCur0 x)
    (hincur₀_le : ∀ x < n, inCur0 x ≤ numComps)
    (hu_alive : dead0 u.val = 0)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hsimp_g : IsSimple (edgeEnds (L.es.map IndexedEdge.toWeighted)))
    (hnc_dead : numComps ≤ (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card)
    (htLen_dead : tLen0 ≤ (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card)
    (hcl_dead : cLiftLen0 ≤
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card + numComps)
    (hclaimed : cEdgeLen0 + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState0 i.val ≠ 0)).card)
    (hcap_rem₀ : h₀.itemCount + remDeg n L.offBase s₀.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)) ≤ 2 * L.es.length) :
    let st0 : PartOuterState := ⟨u.val, numComps, cEdgeLen0, cLiftLen0, mcLen0, tLen0, h₀⟩
    let prog := partRunRound (L.toEnv, st0)
    let res := (Memory.spec 0).clientResult s₀ prog
    let s' := (Memory.spec 0).clientState s₀ prog
    Nonempty (PartitionRoundExecution L s₀ dead0 inCur0 edgeState0 u st0 res s') := by
  intro st0 prog res s'
  let m := L.es.length
  let deadSet := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
  have := L.hn_pos
  have hnc : numComps < n := hnc_dead.trans_lt
    (by simpa using Finset.card_lt_univ_of_notMem (by simp [deadSet, hu_alive] : u ∉ deadSet))
  have hincur_ne : ∀ x < n, inCur0 x ≠ numComps + 1 := fun x hx h =>
    absurd (hincur₀_le x hx) (by omega)
  have hsimp_e : ∀ e : Fin m, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v := fun e => by
    simpa [edgeEnds, IndexedEdge.toWeighted, Sym2.mk_isDiag_iff] using
      ((isSimple_iff _).mp hsimp_g).1 ⟨e.val, by simp [m]⟩
  have hinit := partRoundInit_spec L dead0 inCur0 edgeState0 (numComps + 1) h₀.itemCount
    h₀.nodeCount tLen0 u h₀ s₀ hfr₀ hib₀ hnb₀ hrt₀ rfl hsh₀ hcsr₀ hin₀ hincur₀
    hincur_ne (by fits [L.hfit_end]) hu_alive hedge₀ hsimp_e htLen_dead hcap_rem₀
  obtain ⟨h₁, s₁, h_h1, h_s1, hft_in⟩ := stage_triple hinit.2.1
  dsimp only at hinit
  rw [h_h1, h_s1] at hinit
  obtain ⟨hsafe_in, -, -, -, W₀, hpot_in⟩ := hinit
  have hloop := partDjpLoop_spec L s₀ dead0 inCur0 edgeState0 (numComps + 1) h₀.itemCount
    h₀.nodeCount tLen0 u hcsr₀ hin₀ hdead₀ hedge₀ hincur_ne (by fits [L.hfit_end]) hsimp_e h₁ s₁ W₀
  obtain ⟨⟨cont, hitPrev, size, tLen', h_end⟩, s₂, h_st1, h_s2, hft_lp⟩ := stage_triple hloop.2.1
  dsimp only at hloop
  rw [h_st1, h_s2] at hloop
  obtain ⟨hsafe_lp, -, hcont, -, -, W, hpot_lp⟩ := hloop
  dsimp only at hcont
  subst hcont
  let V_i := W.D.treeVerts W.D.numSteps
  have hcard_Vi : V_i.card = size := (djpVerts_card W.D W.D.numSteps le_rfl).trans W.hsize.symm
  obtain ⟨hinter_le, hcl_2n, htl_u, hcl_u, hnc_u⟩ := W.round_counts hu_alive hnc_dead hcl_dead
  have hfin := partRoundFinish_spec L s₀ dead0 inCur0 edgeState0 h₀.itemCount h₀.nodeCount tLen0 u
    numComps cEdgeLen0 cLiftLen0 mcLen0 tLen0 h₀ h_end hitPrev size tLen' s₂ W hcsr₀ hin₀ hdead₀
    hedge₀ hincur_ne hsimp_e hnc hnc_le hcl_2n hclaimed
  obtain ⟨res', s₃, h_res, h_s3, hft_fn⟩ := stage_triple hfin.2.1
  dsimp only at hfin
  rw [h_res, h_s3] at hfin
  obtain ⟨hsafe_fn, -, hres1, hres21, hce_le, hl_eq, hmc_ge, htl_res, hhn_res,
    hfr_fn, hwf_fn, hmod_fn, hnc_next, hsh_next, hcost_fn, hmc_diff, hdead_fn, hlifts_fn,
    hm0, hm1, hm2, hm3, htree_fn, emittedIdx, corrEmitted, compLocal, hnd_em, hnd_cr, hdisj_ec,
    hlen_cp, hlen_cr, hhold_cp, hmap_cp, hhold_cr, hemit_iff, hest_fn, hclaim_fn,
    hincur_fn, hempty_fn, hcorr_es0, huncorr_fn⟩ := hfin
  obtain ⟨hvh, hcost, -, hres_eq, hst_eq⟩ := framedTriple_iff_realization.mp <|
    (partRunRound_def (L.toEnv, st0)).symm ▸
      hft_in.call_eq subset_rfl <| hft_lp.call_eq subset_rfl hft_fn
  have hrem₂ := remDeg_eq_of_mod L fun x hx => (W.hmod x hx).imp_right fun h => by omega
  have hrem₃ := remDeg_eq_of_mod (ic := h₀.itemCount) (nc := h₀.nodeCount) L fun x hx =>
    (hmod_fn x hx).imp_right fun h => by omega
  have hdeadSet' : Finset.univ.filter (fun x : Fin n => s₃.mem (L.bufBase + x.val) ≠ 0) =
      deadSet ∪ V_i := by
    ext x
    by_cases hx : x ∈ V_i <;> simp [hdead_fn x, hx, V_i, deadSet]
  let r : PartitionRoundWitness n :=
    { tree := W.D, numVerts := size,
      lift := fun k =>
        (djpVertsList W.D)[k.val]'(by rw [djpVertsList_length, ← W.hsize]; exact k.isLt)
      compLocal := compLocal, corrEdges := corrEmitted.map fun eIdx => L.es[eIdx.val]'eIdx.isLt }
  rw [show res = res' from hres_eq, show s' = s₃ from hst_eq]
  obtain ⟨vertex, comps, edges, lifts, corrupt, treeLen, sh⟩ := res'
  dsimp only at hhn_res hl_eq htl_res
  subst sh lifts treeLen
  refine ⟨?_⟩
  apply PartitionRoundExecution.mk (round := r) (emitted := emittedIdx)
    (corrupt := corrEmitted) (treeIndexed := W.treeIndexed)
    (frontier_eq := hfr_fn.trans (W.hfr.trans hfr₀.symm)) (itemCount_mono := W.hic_ge)
    (treeLen_eq := W.htree_len ▸ W.htlen) (treeIndexed_length := W.htree_len)
    (treeIndexed_map := W.htree_w) (treeIndexed_source := W.htree_src)
    (root_eq := W.hroot) (vertex_mem := W.hroot ▸ r.root_mem_verts)
    (inCur_of_mem := fun x hx => (hincur_fn x).trans (W.hincur_in x hx).1)
    (inCur_of_notMem := fun x hx => (hincur_fn x).trans (W.hincur_out x hx))
    (edgeState_update := fun i => by simpa [i.isLt] using hest_fn i i.isLt)
    (stored := by
      have htree_sub := W.treeEdges_subperm_emitted hemit_iff
      have hlen_tree : W.D.numSteps ≤ compLocal.length := by
        simpa [DynamicDJPTree.treeEdges, ← hmap_cp] using htree_sub.length_le
      have hglobal : r.compGlobal = emittedIdx.map fun eIdx => L.es[eIdx.val]'eIdx.isLt := hmap_cp
      exact ⟨hm0, hm1.trans hlen_cp.symm, hm2, hm3, hhold_cp, hlifts_fn, hcard_Vi,
        le_of_le_of_eq (Nat.succ_pos _) W.hsize.symm, W.hsize_le,
        fun h => by dsimp only [r] at h ⊢; have : size = W.D.numSteps + 1 := W.hsize; omega,
        fun a b hab => Fin.ext ((djpVertsList_nodup W.D).getElem_inj_iff.mp hab),
        PartitionRoundWitness.isSimple_of_emitted r hsimp_g hnd_em hglobal,
        fun e he => let ⟨eIdx, he_in, h⟩ := List.mem_map.mp (hglobal ▸ he);
          h ▸ ((hemit_iff eIdx).mp he_in).2,
        hglobal ▸ htree_sub, hinter_le, fun x hx hx_dead =>
          let hsd := W.hstop_dead x hx (Finset.mem_filter.mp hx_dead).2
          ⟨hsd.2.2.1, hsd.2.2.2 hsd.2.2.1⟩⟩)
  all_goals try first | assumption | rfl
  case safe =>
    rw [partRunRoundSafe_def]
    dsimp only [st0]
    rw [h_h1, h_s1, h_st1, h_s2]
    exact ⟨L.h16, by fits [L.hfit_end], hsafe_in, hsafe_lp, hsafe_fn⟩
  case modified =>
    exact fun x hx => (hmod_fn x hx).imp_left fun hp => by
      simp only [InSHPool] at hp ⊢
      omega
  case treeLen_le_dead => simpa only [PartLayout.deadVerts, hdeadSet'] using htl_u
  case liftLen_le => simpa only [PartLayout.deadVerts, hdeadSet'] using hcl_u
  case numComps_le_dead => simpa only [PartLayout.deadVerts, hdeadSet'] using hnc_u
  case remainingCapacity =>
    rw [PartLayout.deadVerts, hdeadSet', hrem₃, ← hrem₂]
    exact W.hcap_rem
  case stop =>
    rcases le_or_gt L.maxsize size with hmax | hmax
    · exact .inl (hcard_Vi ▸ hmax)
    · exact (em (hitPrev = 0)).elim (fun hp => .inr (.inr (hempty_fn hp hmax))) fun hp =>
        .inr (.inl (Finset.card_pos.mp (by
          dsimp only [r, PartitionRoundWitness.verts, deadSet]; rw [W.card_inter_dead]; simp [hp])))
  case cost =>
    rw [PartLayout.deadVerts, hdeadSet', hrem₃]
    exact partRunRound_cost_bound W₀ W hsh₀.ic_max (hrem₂ _) (hrem₂ _) hcost hpot_in hpot_lp
      hcost_fn

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
