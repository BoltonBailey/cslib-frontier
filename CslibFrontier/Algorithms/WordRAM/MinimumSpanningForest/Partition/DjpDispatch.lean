/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpWitness
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.LinarithCast

/-!
# Dynamic Soft-Heap DJP Popped-Edge Dispatch Specifications

Verifies internal-edge discarding (`partDjpPopped_internal`), cross-edge vertex addition
(`partDjpPopped_addVert_spec`), and popped-edge dispatch (`partDjpPopped_spec`) for the
`ε = 1 / 16` (`partRankThreshold = 8`) dynamic DJP loop, keeping the step-dispatch proof mass
decoupled from `Partition.DjpLoop` and `Partition.OuterEmit`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partDjpPopped_spec`: dispatches an extracted
  Soft-Heap edge to either internal discard or `partDjpAddVert`, preserving `DjpWitness`,
  decreasing `djpRank`, and discharging the amortized potential inequality.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

section WitnessVars

variable {w n : ℕ} {L : PartLayout w n} {s₀ : Memory.State}
  {dead0 inCur0 edgeState0 : ℕ → ℕ} {cid ic0 nc0 tLen0 : ℕ} {u : Fin n}
  {a : PartDjpState} {s : Memory.State}

/-! ## Internal Popped-Edge Dispatch and Witness Extension -/

private theorem partDjpPopped_internal
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ cid) (hcont : a.cont ≠ 0)
    (hpop_h : SHHandle) (it₀ : SHItem) (roots₁ : List SHTree) (s₁ : Memory.State)
    (hpop_props : hpop_h.itemBase = a.sh.itemBase ∧ hpop_h.nodeBase = a.sh.nodeBase ∧
      hpop_h.rankThreshold = partRankThreshold ∧ hpop_h.itemCount = a.sh.itemCount)
    (hs1_fr : s₁.frontier = s.frontier)
    (hs1_mod : ∀ x, s₁.mem x ≠ s.mem x →
      InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) a.sh x)
    (hsh1 : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) hpop_h roots₁ W.created s₁)
    (hperm1 : (it₀ :: forestItems roots₁).Perm (forestItems W.roots))
    (hent1 : ∀ p ∈ forestEntries roots₁, ∃ c₀, (p.1, c₀) ∈ forestEntries W.roots ∧ c₀ ≤ p.2)
    (eIdx : Fin L.es.length) (he_id : it₀.val = eIdx.val)
    (hcu_cid : s₁.mem (L.bufBase + n + (L.es[eIdx.val]'eIdx.isLt).u.val) = cid)
    (hcv_cid : s₁.mem (L.bufBase + n + (L.es[eIdx.val]'eIdx.isLt).v.val) = cid) :
    ∃ W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
        ⟨1, a.hitPrev, a.size, a.tLen, hpop_h⟩ s₁,
      djpPot W' + 4 + 251 ≤ djpPot W + (totalPhi partRankThreshold roots₁ -
        totalPhi partRankThreshold W.roots) ∧ djpRank W' < djpRank W := by
  have hagree_s1 := L.agree_outside_inSHPool W.hib W.hnb hs1_mod
  have hu_D := djpWitness_mem_of_inCur_cid W hincur₀_ne _
    ((hagree_s1.2 _ (by omega)).symm.trans hcu_cid)
  have hv_D := djpWitness_mem_of_inCur_cid W hincur₀_ne _
    ((hagree_s1.2 _ (by omega)).symm.trans hcv_cid)
  have hkeep_s1 : ∀ (e' : Fin L.es.length), ∀ p₀ ∈ forestEntries W.roots, p₀.1.val = e'.val →
      ¬((L.es[e'.val]'e'.isLt).u ∈ W.D.treeVerts W.D.numSteps ∧
        (L.es[e'.val]'e'.isLt).v ∈ W.D.treeVerts W.D.numSteps) →
      ∃ p ∈ forestEntries roots₁, p.1.val = e'.val := fun e' p₀ hp₀ hp₀_id hnot_in =>
    forest_mem_of_pop_ne hperm1 (fun _ hi => hi) he_id hp₀ hp₀_id
      (fun h => hnot_in ⟨h ▸ hu_D, h ▸ hv_D⟩)
  have hrem_eq := remDeg_eq_of_agree_below L hagree_s1.1
    (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps)
  have ⟨hin_in', hin_out'⟩ := djp_inCur_transport
    (W.hsize.le.trans (djp_numSteps_add_one_le W.D))
    (fun x hx _ => hagree_s1.2 x hx) W.hincur_in W.hincur_out
  let W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨1, a.hitPrev, a.size, a.tLen, hpop_h⟩ s₁ :=
    { W with
      roots := roots₁, hfr := hs1_fr.trans W.hfr,
      hmod := inSHPool_mod_trans W.hib W.hnb W.hmod hs1_mod,
      hib := hpop_props.1.trans W.hib, hnb := hpop_props.2.1.trans W.hnb,
      hrt := hpop_props.2.2.1, hic_ge := hpop_props.2.2.2 ▸ W.hic_ge,
      hic_le := hpop_props.2.2.2 ▸ W.hic_le, hsh := hsh1,
      htree_mem := W.htree_mem.congr fun x _ _ => hagree_s1.2 x (by omega),
      hverts_mem := fun k hk => (hagree_s1.2 _ (by omega)).trans (W.hverts_mem k hk),
      hincur_in := hin_in', hincur_out := hin_out',
      hstop_dead := fun x hx hdx => absurd (W.hstop_dead x hx hdx).2.1 hcont,
      hhit_prev := fun hne => absurd (W.hhit_prev hne).2.1 hcont,
      hcap_rem := hpop_props.2.2.2.symm ▸ hrem_eq.symm ▸ W.hcap_rem,
      hnd_edge := forestItems_nodup_of_perm hperm1 W.hnd_edge,
      hent_prop := hent_prop_lift W hsh1 hent1 (W.D.treeVerts W.D.numSteps) (fun _ h => h),
      hcont_cov := fun _ e' he' hcross =>
        let ⟨p₀, hp₀, hp₀_id⟩ := W.hcont_cov hcont e' he' hcross
        hkeep_s1 e' p₀ hp₀ hp₀_id fun ⟨hu, hv⟩ => (hcross.mp hu) hv,
      hcut_cov := fun e' he' hnot_in hst =>
        let ⟨p₀, hp₀, hp₀_id⟩ := W.hcut_cov e' he' hnot_in hst
        hkeep_s1 e' p₀ hp₀ hp₀_id hnot_in,
      hwpop_fut := fun s_step p hp hcross =>
        let ⟨c₀, hc₀, hle⟩ := hent1 p hp
        (W.hwpop_fut s_step (p.1, c₀) hc₀ hcross).trans hle,
      hempty_stop := fun h0 => absurd h0 Nat.one_ne_zero,
      hcont_size := fun _ => W.hcont_size hcont }
  have hl := hperm1.length_eq
  rw [List.length_cons] at hl
  have h := djpPot_rank_step W W' hcont (roots₁ := roots₁) (cost := 0) (deg := 0)
    (show (0 : ℚ) + totalPhi partRankThreshold roots₁ ≤ _ by cast_linarith)
    hrem_eq.le (by
      rw [hpop_props.2.2.2]
      exact (Nat.add_assoc _ _ _).trans (congrArg _ hl))
  exact ⟨W', by linarith [h.1], h.2⟩

private structure PoppedAddArgs {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (a : PartDjpState) (s : Memory.State)
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) where
  hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem
  hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem
  hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x
  hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i
  hincur₀_ne : ∀ x < n, inCur0 x ≠ cid
  hcid_fit : Fits w cid
  hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v
  hcont : a.cont ≠ 0
  hhit0 : a.hitPrev = 0
  hpop_h : SHHandle
  it₀ : SHItem
  popKey : ℕ
  roots₁ : List SHTree
  s₁ : Memory.State
  hpop_props : hpop_h.itemBase = a.sh.itemBase ∧ hpop_h.nodeBase = a.sh.nodeBase ∧
    hpop_h.rankThreshold = partRankThreshold ∧ hpop_h.itemCount = a.sh.itemCount
  hs1_fr : s₁.frontier = s.frontier
  hs1_mod : ∀ x, s₁.mem x ≠ s.mem x →
    InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) a.sh x
  hit0_mem : (it₀, popKey) ∈ forestEntries W.roots
  hit0_min : ∀ p ∈ forestEntries W.roots, popKey ≤ p.2
  hsh1 : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) hpop_h roots₁ W.created s₁
  hperm1 : (it₀ :: forestItems roots₁).Perm (forestItems W.roots)
  hent1 : ∀ p ∈ forestEntries roots₁, ∃ c₀, (p.1, c₀) ∈ forestEntries W.roots ∧ c₀ ≤ p.2
  eIdx : Fin L.es.length
  he_id : it₀.val = eIdx.val
  he_st0 : edgeState0 eIdx.val = 0
  vIn : Fin n
  vOut : Fin n
  hvIn_mem : vIn ∈ W.D.treeVerts W.D.numSteps
  hvOut_not : vOut ∉ W.D.treeVerts W.D.numSteps
  hm_ends : ((L.es[eIdx.val]'eIdx.isLt).u = vIn ∧ (L.es[eIdx.val]'eIdx.isLt).v = vOut) ∨
    ((L.es[eIdx.val]'eIdx.isLt).v = vIn ∧ (L.es[eIdx.val]'eIdx.isLt).u = vOut)
  hew : (L.es[eIdx.val]'eIdx.isLt).weight ≤ popKey
  hfut : ∀ s_step : Fin W.D.numSteps, ((L.es[eIdx.val]'eIdx.isLt).u ∈ W.D.treeVerts s_step.val ↔
    (L.es[eIdx.val]'eIdx.isLt).v ∉ W.D.treeVerts s_step.val) → W.D.wPop s_step ≤ popKey

private abbrev PoppedAddArgs.D'
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) :
    DynamicDJPTree n :=
  extendDJP W.D (L.es[C.eIdx.val]'C.eIdx.isLt) C.popKey C.vIn C.vOut C.hew C.hm_ends
    C.hvIn_mem C.hvOut_not C.hfut

private abbrev PoppedAddArgs.s2
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) : Memory.State :=
  (Memory.spec 0).clientState C.s₁
    (partCopyIndexedEdge ⟨L.edgeBase, L.bufBase + 10 * n, C.it₀.val, a.tLen⟩)

private abbrev PoppedAddArgs.s3
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) : Memory.State :=
  ⟨write3Mem L.bufBase n a.size cid C.vOut.val C.s2.mem, C.s2.frontier⟩

private theorem PoppedAddArgs.D'_treeVerts
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) :
    C.D'.treeVerts C.D'.numSteps = insert C.vOut (W.D.treeVerts W.D.numSteps) :=
  extendDJP_treeVerts_succ _ _ _ _ _ _ _ _ _ _

/-- An edge with an entry in the Soft Heap before the pop that is not internal to the extended
tree is not the popped edge, so it keeps an entry in any forest that keeps the remaining items. -/
private theorem PoppedAddArgs.keep_of_old
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W)
    {roots' : List SHTree} (hkeep : ∀ it ∈ forestItems C.roots₁, it ∈ forestItems roots')
    (e' : Fin L.es.length)
    (hnot_in : ¬((L.es[e'.val]'e'.isLt).u ∈ insert C.vOut (W.D.treeVerts W.D.numSteps) ∧
      (L.es[e'.val]'e'.isLt).v ∈ insert C.vOut (W.D.treeVerts W.D.numSteps)))
    {p₀ : SHItem × ℕ} (hp₀ : p₀ ∈ forestEntries W.roots) (hid : p₀.1.val = e'.val) :
    ∃ p ∈ forestEntries roots', p.1.val = e'.val :=
  forest_mem_of_pop_ne C.hperm1 hkeep C.he_id hp₀ hid fun heeq => by
    subst heeq
    rcases C.hm_ends with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact hnot_in ⟨hu ▸ Finset.mem_insert_of_mem C.hvIn_mem, hv ▸ Finset.mem_insert_self _ _⟩
    · exact hnot_in ⟨hu ▸ Finset.mem_insert_self _ _, hv ▸ Finset.mem_insert_of_mem C.hvIn_mem⟩

private theorem extendDJP_wpop_fut
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W)
    (roots' : List SHTree) (hent_r' : ∀ p ∈ forestEntries roots',
      (∃ c₀, (p.1, c₀) ∈ forestEntries C.roots₁ ∧ c₀ ≤ p.2) ∨ ∃ e' : Fin L.es.length,
        p.1.val = e'.val ∧ (((L.es[e'.val]'e'.isLt).u = C.vOut ∧
          (L.es[e'.val]'e'.isLt).v ∉ W.D.treeVerts W.D.numSteps) ∨ ((L.es[e'.val]'e'.isLt).v =
          C.vOut ∧ (L.es[e'.val]'e'.isLt).u ∉ W.D.treeVerts W.D.numSteps))) :
    ∀ s_step : Fin C.D'.numSteps, ∀ p ∈ forestEntries roots',
      (∃ hlt : p.1.val < L.es.length, ((L.es[p.1.val]'hlt).u ∈ C.D'.treeVerts s_step.val ↔
        (L.es[p.1.val]'hlt).v ∉ C.D'.treeVerts s_step.val)) → C.D'.wPop s_step ≤ p.2 := by
  intro s_step p hp ⟨hlt, hcross⟩
  have hs_le : s_step.val ≤ W.D.numSteps := Nat.lt_succ_iff.mp s_step.isLt
  have htv_s : C.D'.treeVerts s_step.val = W.D.treeVerts s_step.val :=
    extendDJP_treeVerts_le _ _ _ _ _ _ _ _ _ _ s_step.val hs_le
  rcases hent_r' p hp with ⟨c₁, hc₁, hle₁⟩ | ⟨e', he'_id, he'_inc⟩
  · rcases C.hent1 (p.1, c₁) hc₁ with ⟨c₀, hc₀, hle₀⟩
    simp only [PoppedAddArgs.D', extendDJP_wPop]
    split_ifs with hs
    · exact (W.hwpop_fut ⟨s_step.val, hs⟩ (p.1, c₀) hc₀ ⟨hlt, htv_s ▸ hcross⟩).trans
        (hle₀.trans hle₁)
    · exact (C.hit0_min (p.1, c₀) hc₀).trans (hle₀.trans hle₁)
  · exfalso
    have he'_eq : L.es[p.1.val]'hlt = (L.es[e'.val]'e'.isLt) := by simp only [he'_id]
    have hmono_s : C.D'.treeVerts s_step.val ⊆ W.D.treeVerts W.D.numSteps := fun _ hx =>
      mem_djpVerts_mono W.D.root W.D.vOut hs_le (htv_s ▸ hx : _ ∈ W.D.treeVerts s_step.val)
    rcases he'_inc with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> rw [← he'_eq] at hu hv
    · exact C.hvOut_not (hu ▸ hmono_s (hcross.mpr fun h => hv (hmono_s h)))
    · exact hu (hmono_s (hcross.mpr fun h => C.hvOut_not (hv ▸ hmono_s h)))

private theorem extendDJP_cut_cov
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W)
    (roots' : List SHTree) (hkeep : ∀ it ∈ forestItems C.roots₁, it ∈ forestItems roots') :
    ∀ e' : Fin L.es.length, edgeState0 e'.val = 0 →
      ¬((L.es[e'.val]'e'.isLt).u ∈ C.D'.treeVerts C.D'.numSteps ∧
        (L.es[e'.val]'e'.isLt).v ∈ C.D'.treeVerts C.D'.numSteps) →
      (∃ s_step : Fin C.D'.numSteps, (L.es[e'.val]'e'.isLt).u ∈ C.D'.treeVerts s_step.val ↔
        (L.es[e'.val]'e'.isLt).v ∉ C.D'.treeVerts s_step.val) →
      ∃ p ∈ forestEntries roots', p.1.val = e'.val := by
  intro e' he' hnot_in ⟨s_step, hcross_s⟩
  have htv_eq := C.D'_treeVerts
  have hnot_old : ¬((L.es[e'.val]'e'.isLt).u ∈ W.D.treeVerts W.D.numSteps ∧
      (L.es[e'.val]'e'.isLt).v ∈ W.D.treeVerts W.D.numSteps) := fun ⟨hu, hv⟩ =>
    hnot_in ⟨htv_eq ▸ Finset.mem_insert_of_mem hu, htv_eq ▸ Finset.mem_insert_of_mem hv⟩
  have htv_s : C.D'.treeVerts s_step.val = W.D.treeVerts s_step.val :=
    extendDJP_treeVerts_le _ _ _ _ _ _ _ _ _ _ s_step.val (Nat.lt_succ_iff.mp s_step.isLt)
  by_cases hs : s_step.val < W.D.numSteps
  · rcases W.hcut_cov e' he' hnot_old ⟨⟨s_step.val, hs⟩, htv_s ▸ hcross_s⟩ with ⟨p₀, hp₀, hp₀_id⟩
    exact C.keep_of_old hkeep e' (htv_eq ▸ hnot_in) hp₀ hp₀_id
  · have hs_eq : s_step.val = W.D.numSteps :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp s_step.isLt) (Nat.not_lt.mp hs)
    rcases W.hcont_cov C.hcont e' he' (hs_eq ▸ htv_s ▸ hcross_s) with ⟨p₀, hp₀, hp₀_id⟩
    exact C.keep_of_old hkeep e' (htv_eq ▸ hnot_in) hp₀ hp₀_id

private structure DjpS3State
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) where
  sz1_le_n : a.size + 1 ≤ n
  tlen_lt_n : a.tLen < n
  copy_safe : partCopyIndexedEdgeSafe w ⟨L.edgeBase, L.bufBase + 10 * n, C.it₀.val, a.tLen⟩ C.s₁
  copy_vh : (Memory.spec w).ValidHistory C.s₁ ((Memory.spec w).clientHistory C.s₁
    (partCopyIndexedEdge ⟨L.edgeBase, L.bufBase + 10 * n, C.it₀.val, a.tLen⟩))
  copy_cost : memoryCost
    (partCopyIndexedEdge ⟨L.edgeBase, L.bufBase + 10 * n, C.it₀.val, a.tLen⟩) C.s₁ ≤ 8
  s2_fr : C.s2.frontier = L.bufBase + (14 * n + 14 * L.es.length)
  dout_eq : C.s2.mem (L.bufBase + C.vOut.val) = dead0 C.vOut.val
  s2_mod : ∀ x, ¬(L.bufBase + 10 * n + 4 * a.tLen ≤ x ∧
    x < L.bufBase + 10 * n + 4 * a.tLen + 4) → C.s2.mem x = C.s₁.mem x
  s3_fr : C.s3.frontier = L.bufBase + (14 * n + 14 * L.es.length)
  s3_sh : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) C.hpop_h C.roots₁ W.created C.s3
  hin3 : HoldsIndexedEdges L.edgeBase L.es C.s3.mem
  hcsr3 : HoldsUndirCSR L.offBase L.adjBase L.es C.s3.mem
  s3_edgeState : ∀ i < L.es.length, C.s3.mem (L.bufBase + 14 * n + i) = edgeState0 i
  s3_mod_s0 : ∀ x, C.s3.mem x ≠ s₀.mem x → DjpModRange L ic0 nc0 tLen0 (a.tLen + 1) x
  s3_tree : HoldsIndexedEdges (L.bufBase + 10 * n + 4 * tLen0)
    (W.treeIndexed ++ [L.es[C.eIdx.val]'C.eIdx.isLt]) C.s3.mem
  s3_verts : ∀ k (hk : k < a.size + 1), C.s3.mem (L.bufBase + 3 * n + k) =
    ((djpVertsList C.D')[k]'(by
      rw [djpVertsList_length]
      change k < W.D.numSteps + 1 + 1
      have := W.hsize
      omega)).val
  s3_incur_in : ∀ x : Fin n, x ∈ C.D'.treeVerts C.D'.numSteps →
    C.s3.mem (L.bufBase + n + x.val) = cid ∧ ∃ k < a.size + 1,
      C.s3.mem (L.bufBase + 3 * n + k) = x.val ∧ C.s3.mem (L.bufBase + 2 * n + x.val) = k
  s3_incur_out : ∀ x : Fin n, x ∉ C.D'.treeVerts C.D'.numSteps →
    C.s3.mem (L.bufBase + n + x.val) = inCur0 x.val
  s3_rem_eq : remDeg n L.offBase C.s3.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps) =
    remDeg n L.offBase s.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps)
  s3_rem_anti : remDeg n L.offBase C.s3.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ C.D'.treeVerts C.D'.numSteps) ≤
    remDeg n L.offBase s.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps)

private theorem partDjpAddVert_s3_state
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) : DjpS3State C := by
  let m := L.es.length
  let deadSet : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
  have htv_eq := C.D'_treeVerts
  have hagree_s1 := L.agree_outside_inSHPool W.hib W.hnb C.hs1_mod
  have hin1 := (L.congr_below_itemBase hagree_s1.1).1 (djpWitness_edges W C.hin₀)
  have hcsr1 := (L.congr_below_itemBase hagree_s1.1).2 (djpWitness_csr W C.hcsr₀)
  obtain ⟨ha_sz1_le_n, htlen_lt_n⟩ := W.size_add_one_le_and_tlen_lt C.hhit0 C.hvOut_not
  have hfr1 : C.s₁.frontier = L.bufBase + (14 * n + 14 * m) := C.hs1_fr.trans W.hfr
  have hed_buf := L.edge_lt_bufBase
  rcases partCopyIndexedEdge_spec L.h16 C.hsh1.wf (srcBase := L.edgeBase)
      (dstBase := L.bufBase + 10 * n) (srcIdx := C.it₀.val) (dstIdx := a.tLen)
      (by rw [C.he_id]; omega) (by omega) with
    ⟨hcopy_safe, hcopy_vh, hcopy_cost, hs2_fr, hwf2, hs2_mod, hc0, hc1, hc2, hc3⟩
  have hfr2 : C.s2.frontier = L.bufBase + (14 * n + 14 * m) := hs2_fr.trans hfr1
  have hdout_eq : C.s2.mem (L.bufBase + C.vOut.val) = dead0 C.vOut.val :=
    (hs2_mod _ (by omega)).trans <| (hagree_s1.2 _ (by omega)).trans
      (djpWitness_dead W C.hdead₀ _ C.vOut.isLt)
  obtain ⟨hs3_below, hs3_sh⟩ := write3Mem_frame (sz := a.size) C.hsh1 (C.hpop_props.1.trans W.hib)
    (C.hpop_props.2.1.trans W.hnb) hwf2 C.vOut.isLt (by omega) C.hcid_fit hs2_fr
    fun x hx => hs2_mod x (by omega)
  have hs3_tree : HoldsIndexedEdges (L.bufBase + 10 * n + 4 * tLen0)
      (W.treeIndexed ++ [L.es[C.eIdx.val]'C.eIdx.isLt]) C.s3.mem := by
    have := W.htlen
    have := W.htree_len
    refine holdsIndexedEdges_append (W.htree_mem.congr fun x _ _ =>
      (write3Mem_agree_outside (by omega) (by omega) (by omega)).trans
        ((hs2_mod x (by omega)).trans (hagree_s1.2 x (by omega)))) fun i hi => ?_
    obtain rfl := Nat.lt_one_iff.mp hi
    have hbase : L.bufBase + 10 * n + 4 * tLen0 + 4 * W.treeIndexed.length =
        L.bufBase + 10 * n + 4 * a.tLen := by omega
    have hc : ∀ j < 4, C.s3.mem (L.bufBase + 10 * n + 4 * a.tLen + j) =
        C.s2.mem (L.bufBase + 10 * n + 4 * a.tLen + j) :=
      fun j hj => write3Mem_agree_outside (by omega) (by omega) (by omega)
    dsimp only [PoppedAddArgs.s3] at hc
    simp only [hbase, List.getElem_singleton, Nat.mul_zero, Nat.add_zero]
    rw [show write3Mem L.bufBase n a.size cid C.vOut.val C.s2.mem
          (L.bufBase + 10 * n + 4 * a.tLen) =
          C.s2.mem (L.bufBase + 10 * n + 4 * a.tLen) from by simpa using hc 0 (by omega),
      hc 1 (by omega), hc 2 (by omega), hc 3 (by omega), hc0, hc1, hc2, hc3, C.he_id]
    exact hin1 C.eIdx.val C.eIdx.isLt
  have hs2_incur := djp_inCur_transport (by omega)
    (fun x hx1 hx2 => (hs2_mod x (by omega)).trans (hagree_s1.2 x hx1)) W.hincur_in W.hincur_out
  have ⟨hs3_in, hs3_out⟩ := write3Mem_incur (mem := C.s2.mem) C.hvOut_not (by omega)
    hs2_incur.1 hs2_incur.2
  have hs3_rem_eq := (remDeg_eq_of_agree_below L hs3_below (deadSet ∪ W.D.treeVerts
    W.D.numSteps)).trans (remDeg_eq_of_agree_below L hagree_s1.1 _)
  exact {
    sz1_le_n := ha_sz1_le_n, tlen_lt_n := htlen_lt_n, copy_safe := hcopy_safe,
    copy_vh := hcopy_vh, copy_cost := hcopy_cost, s2_fr := hfr2, dout_eq := hdout_eq,
    s2_mod := hs2_mod, s3_fr := hfr2, s3_sh := hs3_sh,
    hin3 := (L.congr_below_itemBase hs3_below).1 hin1,
    hcsr3 := (L.congr_below_itemBase hs3_below).2 hcsr1,
    s3_edgeState := fun i hi => (write3Mem_agree_outside (by omega) (by omega) (by omega)).trans
      ((hs2_mod _ (by omega)).trans ((hagree_s1.2 _ (by omega)).trans
        (djpWitness_edgeState W C.hedge₀ i hi))),
    s3_mod_s0 := fun x hne => by_contra fun hx => hne <| by
      have := W.htlen
      have h1 : C.s₁.mem x = s.mem x := not_ne_iff.mp fun h =>
        hx (.inl ((L.inSHPool_emptySH W.hib W.hnb).mp (C.hs1_mod x h)))
      have h0 : s.mem x = s₀.mem x := not_ne_iff.mp fun h => hx <| by
        rcases W.hmod x h with h | h | ⟨h1, h2⟩
        exacts [.inl h, .inr (.inl h), .inr (.inr ⟨h1, by omega⟩)]
      exact (write3Mem_agree_outside (by omega) (by omega) (by omega)).trans <|
        (hs2_mod x fun ⟨_, _⟩ => hx (.inr (.inr ⟨by omega, by omega⟩))).trans (h1.trans h0),
    s3_tree := hs3_tree,
    s3_verts := fun k hk => by
      have := W.hsize
      have := C.vOut.isLt
      dsimp only [PoppedAddArgs.s3]
      rw [write3Mem_apply, djpVertsList_extend_getElem (hk := by omega)]
      split_ifs <;> try omega
      exact (hs2_mod _ (by omega)).trans <| (hagree_s1.2 _ (by omega)).trans
        (W.hverts_mem k (by omega)),
    s3_incur_in := fun x hx => hs3_in x (htv_eq ▸ hx),
    s3_incur_out := fun x hx => hs3_out x (htv_eq ▸ hx), s3_rem_eq := hs3_rem_eq,
    s3_rem_anti := hs3_rem_eq ▸ remDeg_anti fun x hx => (Finset.mem_union.mp hx).elim
      (Finset.mem_union_left _) fun h => Finset.mem_union_right _
        (htv_eq ▸ Finset.mem_insert_of_mem h) }

private theorem partDjpPopped_addVert_finish
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) (S3 : DjpS3State C)
    (cont' hit' : ℕ) (h' : SHHandle) (roots' : List SHTree) (created' : ℕ → ℕ) (s' : Memory.State)
    {cme deg : ℕ}
    (hme_safe : partDjpMaybeExpandSafe w ⟨L.toEnv, cid, C.hpop_h, C.vOut.val, dead0 C.vOut.val,
      a.size + 1, a.tLen + 1⟩ C.s3)
    (hme : FramedTriple w C.s3 (partDjpMaybeExpand ⟨L.toEnv, cid, C.hpop_h, C.vOut.val,
        dead0 C.vOut.val, a.size + 1, a.tLen + 1⟩) cme Set.univ
      fun r t => r = ⟨cont', hit', a.size + 1, a.tLen + 1, h'⟩ ∧ t = s')
    (hs'_fr : s'.frontier = C.s3.frontier)
    (hs'_mod_s3 : ∀ x, s'.mem x ≠ C.s3.mem x →
      InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) C.hpop_h x)
    (hh' : h'.itemBase = C.hpop_h.itemBase ∧ h'.nodeBase = C.hpop_h.nodeBase ∧
      h'.rankThreshold = partRankThreshold)
    (hsh' : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h' roots' created' s')
    (hstop_cond : (cont' = 0 ∧ hit' = 1 ∧ dead0 C.vOut.val ≠ 0) ∨
      (cont' = 0 ∧ hit' = 0 ∧ dead0 C.vOut.val = 0 ∧ L.maxsize ≤ a.size + 1) ∨
      (cont' = 1 ∧ hit' = 0 ∧ dead0 C.vOut.val = 0 ∧ a.size + 1 < L.maxsize))
    (hic' : C.hpop_h.itemCount ≤ h'.itemCount ∧ h'.itemCount ≤ C.hpop_h.itemCount + deg)
    (hlen' : (forestItems roots').length =
      (forestItems C.roots₁).length + (h'.itemCount - C.hpop_h.itemCount))
    (hnd' : ((forestItems roots').map SHItem.val).Nodup)
    (hkeep' : ∀ it ∈ forestItems C.roots₁, it ∈ forestItems roots')
    (hent_r' : ∀ p ∈ forestEntries roots', (∃ c₀, (p.1, c₀) ∈ forestEntries C.roots₁ ∧ c₀ ≤ p.2) ∨
      ∃ e' : Fin L.es.length, p.1.val = e'.val ∧
        (((L.es[e'.val]'e'.isLt).u = C.vOut ∧
          (L.es[e'.val]'e'.isLt).v ∉ W.D.treeVerts W.D.numSteps) ∨ ((L.es[e'.val]'e'.isLt).v =
          C.vOut ∧ (L.es[e'.val]'e'.isLt).u ∉ W.D.treeVerts W.D.numSteps)))
    (hent_prop' : ∀ p ∈ forestEntries roots', ∃ e' : Fin L.es.length, p.1.val = e'.val ∧
      p.1.origKey = (L.es[e'.val]'e'.isLt).weight ∧ p.1.origKey ≤ p.2 ∧ edgeState0 e'.val = 0 ∧
      ((L.es[e'.val]'e'.isLt).u ∈ C.D'.treeVerts C.D'.numSteps ∨
       (L.es[e'.val]'e'.isLt).v ∈ C.D'.treeVerts C.D'.numSteps))
    (hcont_cov' : cont' ≠ 0 → ∀ e' : Fin L.es.length, edgeState0 e'.val = 0 →
      ((L.es[e'.val]'e'.isLt).u ∈ C.D'.treeVerts C.D'.numSteps ↔
        (L.es[e'.val]'e'.isLt).v ∉ C.D'.treeVerts C.D'.numSteps) →
      ∃ p ∈ forestEntries roots', p.1.val = e'.val)
    (hc : (cme : ℚ) + totalPhi partRankThreshold roots' ≤
      totalPhi partRankThreshold C.roots₁ + 2 + 2450 * deg)
    (hrem3 : remDeg n L.offBase C.s3.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ C.D'.treeVerts C.D'.numSteps) +
        deg ≤ remDeg n L.offBase s.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps)) :
    let d : PartDjpAddVertArgs := ⟨L.toEnv, cid, C.hpop_h, C.it₀.val, C.vOut.val, a.size, a.tLen⟩
    DjpStepPost W (partDjpAddVert d) partDjpAddVertSafe d C.s₁ (4 + 251) C.roots₁ := by
  let d : PartDjpAddVertArgs := ⟨L.toEnv, cid, C.hpop_h, C.it₀.val, C.vOut.val, a.size, a.tLen⟩
  have hfr2 := S3.s2_fr
  have hsz1 := S3.sz1_le_n
  have hv_lt := C.vOut.isLt
  have hft : FramedTriple w C.s₁ (partDjpAddVert d) (8 + (cme + 1 + 1 + 1 + 1)) Set.univ
      fun r t => r = ⟨cont', hit', a.size + 1, a.tLen + 1, h'⟩ ∧ t = s' := by
    have hcopy := FramedTriple.univ_of_realization S3.copy_vh S3.copy_cost rfl (rfl : _ = C.s2)
    have hfit_e := L.hfit_end
    have hcid := C.hcid_fit
    rw [partDjpAddVert_def]
    dsimp only [d, PartLayout.toEnv]
    framed_triple [S3.dout_eq]
  obtain ⟨hvh, hcost, -, hres_eq, hs_eq⟩ := framedTriple_iff_realization.mp hft
  have hagree_exp := L.agree_outside_inSHPool (C.hpop_props.1.trans W.hib)
    (C.hpop_props.2.1.trans W.hnb) hs'_mod_s3
  have ⟨hin_in', hin_out'⟩ := djp_inCur_transport hsz1
    (fun x hx _ => hagree_exp.2 x hx) S3.s3_incur_in S3.s3_incur_out
  have htv_eq := C.D'_treeVerts
  have hl := C.hperm1.length_eq
  rw [List.length_cons] at hl
  have hic_max := hsh'.ic_max
  have hcap := W.hcap_rem
  have hic := C.hpop_props.2.2.2
  have hrem_exp := remDeg_eq_of_agree_below L hagree_exp.1
    (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ C.D'.treeVerts C.D'.numSteps)
  let W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨cont', hit', a.size + 1, a.tLen + 1, h'⟩ s' :=
    { roots := roots', created := created', D := C.D',
      treeIndexed := W.treeIndexed ++ [L.es[C.eIdx.val]'C.eIdx.isLt],
      hfr := hs'_fr.trans S3.s3_fr,
      hmod := inSHPool_mod_trans (C.hpop_props.1.trans W.hib) (C.hpop_props.2.1.trans W.hnb)
        S3.s3_mod_s0 hs'_mod_s3,
      hib := hh'.1.trans (C.hpop_props.1.trans W.hib),
      hnb := hh'.2.1.trans (C.hpop_props.2.1.trans W.hnb), hrt := hh'.2.2,
      hic_ge := W.hic_ge.trans (hic ▸ hic'.1), hic_le := hic_max, hsh := hsh', hroot := W.hroot,
      hsize := congrArg (· + 1) W.hsize, hsize_le := W.hcont_size C.hcont,
      htlen := congrArg (· + 1) W.htlen, htlen_le := S3.tlen_lt_n,
      htlen_dead := Nat.add_le_add_right W.htlen_dead 1,
      htree_len := by simp [PoppedAddArgs.D', W.htree_len],
      htree_w := by simp [PoppedAddArgs.D', W.htree_w],
      htree_src := fun e he => (List.mem_append.mp he).elim (W.htree_src e) fun h2 =>
        ⟨C.eIdx, List.mem_singleton.mp h2, C.he_st0⟩,
      htree_mem := S3.s3_tree.congr fun x _ _ => hagree_exp.2 x (by omega),
      hverts_mem := fun k hk => (hagree_exp.2 _ (by omega)).trans (S3.s3_verts k hk),
      hincur_in := hin_in', hincur_out := hin_out',
      hstop_dead := fun x hx hdx => by
        rcases Finset.mem_insert.mp (htv_eq ▸ hx) with rfl | hx_old
        · rcases hstop_cond with ⟨rfl, rfl, _⟩ | ⟨_, _, hd0', _⟩ | ⟨_, _, hd0', _⟩
          · exact ⟨rfl, rfl, Nat.succ_pos _, fun _ => by simp [PoppedAddArgs.D']⟩
          all_goals exact absurd hd0' hdx
        · exact absurd (W.hno_hit C.hhit0 x hx_old) hdx,
      hhit_prev := fun hne => by
        rcases hstop_cond with ⟨rfl, rfl, hd_ne⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact ⟨rfl, rfl, Nat.succ_pos _, fun _ => by simp [PoppedAddArgs.D', hd_ne]⟩
        all_goals exact absurd rfl hne,
      hno_hit := fun h0 x hx => by
        rcases Finset.mem_insert.mp (htv_eq ▸ hx) with rfl | hx_old
        · rcases hstop_cond with ⟨_, rfl, _⟩ | ⟨_, _, hd0', _⟩ | ⟨_, _, hd0', _⟩ <;>
            first | exact absurd h0 Nat.one_ne_zero | exact hd0'
        · exact W.hno_hit C.hhit0 x hx_old,
      hcap_rem := hrem_exp.symm ▸ (by omega : h'.itemCount + remDeg n L.offBase C.s3.mem _ ≤ _),
      hnd_edge := hnd', hent_prop := hent_prop',
      hcont_cov := hcont_cov', hcut_cov := extendDJP_cut_cov C roots' hkeep',
      hwpop_fut := extendDJP_wpop_fut C roots' hent_r',
      hempty_stop := fun h0 h1 h2 =>
        hstop_cond.elim (fun ⟨_, h, _⟩ => absurd (h.symm.trans h1) Nat.one_ne_zero)
          (fun h => h.elim (fun ⟨_, _, _, hmax⟩ => absurd h2 (Nat.not_lt.mpr hmax))
            fun ⟨h, _⟩ => absurd (h.symm.trans h0) Nat.one_ne_zero),
      hcont_size := fun hne =>
        hstop_cond.elim (fun ⟨h, _⟩ => absurd h hne)
          (fun h => h.elim (fun ⟨h, _⟩ => absurd h hne) fun ⟨_, _, _, hlt⟩ => hlt) }
  have hfr1 : C.s₁.frontier = L.bufBase + (14 * n + 14 * L.es.length) := C.hs1_fr.trans W.hfr
  have htlen_lt_n := S3.tlen_lt_n
  refine ⟨by
      rw [partDjpAddVertSafe_def]
      dsimp only [d, PartLayout.toEnv]
      exact ⟨L.h16, by fits [L.hfit_end], by fits [L.hfit_end], by fits [L.hfit_end],
        S3.copy_safe, by omega, by omega, by omega, by omega, S3.dout_eq.symm ▸ hme_safe⟩,
    hvh, hs_eq.symm ▸ hs'_fr.trans (S3.s3_fr.trans W.hfr.symm), fun x hx => hs_eq.symm ▸ by
      by_cases hdiff : s'.mem x = C.s3.mem x
      · rw [hdiff]
        exact (write3Mem_agree_outside (by omega) (by omega) (by omega)).trans
          (S3.s2_mod x fun ⟨_, _⟩ => hx (.inr (.inr ⟨by omega, by omega⟩)))
      · exact absurd (.inl ((L.inSHPool_emptySH (C.hpop_props.1.trans W.hib)
          (C.hpop_props.2.1.trans W.hnb)).mp (hs'_mod_s3 x hdiff))) hx, ?_⟩
  rw [hres_eq, hs_eq]
  exact ⟨W', djpPot_rank_step W W' C.hcont (deg := deg)
    (show (memoryCost (partDjpAddVert d) C.s₁ : ℚ) + totalPhi partRankThreshold roots' ≤ _ by
      cast_linarith)
    (hrem_exp.symm ▸ hrem3)
    (show 2 * L.es.length - h'.itemCount + (forestItems roots').length + 1 = _ by omega)⟩

private theorem partDjpPopped_addVert_spec
    {W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s}
    (C : PoppedAddArgs L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s W) :
    let d : PartDjpAddVertArgs := ⟨L.toEnv, cid, C.hpop_h, C.it₀.val, C.vOut.val, a.size, a.tLen⟩
    DjpStepPost W (partDjpAddVert d) partDjpAddVertSafe d C.s₁ (4 + 251) C.roots₁ := by
  let d : PartDjpAddVertArgs := ⟨L.toEnv, cid, C.hpop_h, C.it₀.val, C.vOut.val, a.size, a.tLen⟩
  have htv_eq := C.D'_treeVerts
  have S3 := partDjpAddVert_s3_state C
  have hnd1 := forestItems_nodup_of_perm C.hperm1 W.hnd_edge
  have hent_prop1 := hent_prop_lift W C.hsh1 C.hent1 (C.D'.treeVerts C.D'.numSteps) fun _ hx =>
    htv_eq ▸ Finset.mem_insert_of_mem hx
  -- `vOut` is dead or fills the tree: the step stops without expanding `vOut`.
  have hstop_post : ∀ hit', ((0 = 0 ∧ hit' = 1 ∧ dead0 C.vOut.val ≠ 0) ∨
        (0 = 0 ∧ hit' = 0 ∧ dead0 C.vOut.val = 0 ∧ L.maxsize ≤ a.size + 1) ∨
        (0 = 1 ∧ hit' = 0 ∧ dead0 C.vOut.val = 0 ∧ a.size + 1 < L.maxsize)) →
      partDjpMaybeExpand ⟨L.toEnv, cid, C.hpop_h, C.vOut.val, dead0 C.vOut.val, a.size + 1,
        a.tLen + 1⟩ = pure ⟨0, hit', a.size + 1, a.tLen + 1, C.hpop_h⟩ →
      DjpStepPost W (partDjpAddVert d) partDjpAddVertSafe d C.s₁ (4 + 251) C.roots₁ :=
    fun hit' hcond hprog =>
    partDjpPopped_addVert_finish C S3 0 hit' C.hpop_h C.roots₁ W.created C.s3 (cme := 0) (deg := 0)
      ((partDjpMaybeExpandSafe_def w _ C.s3).mpr ⟨L.h16, fun hd hmax => by
        dsimp only [PartLayout.toEnv] at hd hmax
        rcases hcond with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h, _⟩ <;> omega⟩)
      (hprog.symm ▸ .pure ⟨rfl, rfl⟩) rfl (fun _ h => absurd rfl h)
      ⟨rfl, rfl, C.hpop_props.2.2.1⟩ S3.s3_sh hcond ⟨le_rfl, le_rfl⟩ (by simp) hnd1
      (fun _ hi => hi) (fun p hp => .inl ⟨p.2, hp, le_rfl⟩) hent_prop1 (fun h0 => absurd rfl h0)
      (by cast_linarith) S3.s3_rem_anti
  by_cases hd0 : dead0 C.vOut.val ≠ 0
  · exact hstop_post 1 (.inl ⟨rfl, rfl, hd0⟩) (by rw [partDjpMaybeExpand_def, ite_eq_left hd0])
  have hd0' : dead0 C.vOut.val = 0 := not_not.mp hd0
  by_cases hmax : L.maxsize ≤ a.size + 1
  · exact hstop_post 0 (.inr (.inl ⟨rfl, rfl, hd0', hmax⟩)) (by
      rw [partDjpMaybeExpand_def, ite_eq_right hd0, ite_eq_left (by exact hmax)])
  -- Otherwise the step expands `vOut`, pushing its edges that leave the extended tree.
  have hcid3 : ∀ x ∈ W.D.treeVerts W.D.numSteps, C.s3.mem (L.bufBase + n + x.val) = cid :=
    fun x hx => (S3.s3_incur_in x (htv_eq ▸ Finset.mem_insert_of_mem hx)).1
  have hrem_ins := remDeg_insert (n := n) (offBase := L.offBase) (mem := C.s3.mem)
    (S := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps)
    (x := C.vOut) (by simp [hd0', C.hvOut_not])
  rw [← Finset.union_insert, ← htv_eq, S3.s3_rem_eq] at hrem_ins
  have hcap := W.hcap_rem
  have hic := C.hpop_props.2.2.2
  obtain ⟨hexp_safe, hexp_vh, hexp_fr, -, hexp_mod, hexp_ib, hexp_nb, hexp_rt, hexp_ic1, hexp_ic2,
      roots', created', hexp_sh, hexp_cost, hexp_len, hexp_nd, hexp_keep, hexp_ent, hexp_cov⟩ :=
    partExpandVertex_spec L cid ic0 nc0 C.vOut C.hpop_h C.roots₁ W.created C.s3
      edgeState0 S3.s3_fr (C.hpop_props.1.trans W.hib) (C.hpop_props.2.1.trans W.hnb)
      C.hpop_props.2.2.1 S3.s3_sh S3.hcsr3 S3.hin3 S3.s3_edgeState
      C.hsimp hnd1 (fun p hp => by
        obtain ⟨c₀, hc₀, -⟩ := C.hent1 p hp
        obtain ⟨e', he', -, -, -, hold⟩ := W.hent_prop _ hc₀
        refine ⟨e', he', fun hinc => ?_⟩
        rcases hinc with h | h
        · exact ⟨_, .inl ⟨h, rfl⟩, hcid3 _ (hold.resolve_left (h ▸ C.hvOut_not))⟩
        · exact ⟨_, .inr ⟨h, rfl⟩, hcid3 _ (hold.resolve_right (h ▸ C.hvOut_not))⟩)
      (by omega)
  refine partDjpPopped_addVert_finish C S3 1 0 _ roots' created' _
    ((partDjpMaybeExpandSafe_def w _ C.s3).mpr ⟨L.h16, fun _ _ => hexp_safe⟩)
    (by
      rw [partDjpMaybeExpand_def, ite_eq_right hd0, ite_eq_right (by exact hmax)]
      exact FramedTriple.call_eq (FramedTriple.univ_of_realization hexp_vh le_rfl rfl rfl)
        subset_rfl (FramedTriple.pure (c := 0) ⟨rfl, rfl⟩))
    hexp_fr hexp_mod ⟨hexp_ib, hexp_nb, hexp_rt⟩ hexp_sh (.inr (.inr ⟨rfl, rfl, hd0', by omega⟩))
    ⟨hexp_ic1, hexp_ic2⟩ hexp_len hexp_nd hexp_keep
    (fun p hp => (hexp_ent p hp).imp_right fun ⟨e', h1, _, _, _, hinc⟩ => ⟨e', h1, hinc.imp
      (fun ⟨hu, hv⟩ => ⟨hu, fun hm => hv (hcid3 _ hm)⟩)
      (fun ⟨hv, hu⟩ => ⟨hv, fun hm => hu (hcid3 _ hm)⟩)⟩)
    (fun p hp => by
      rcases hexp_ent p hp with ⟨c₁, hc₁, _⟩ | ⟨e', h1, h2, h3, h4, ⟨hu, _⟩ | ⟨hv, _⟩⟩
      · exact hent_prop1 (p.1, c₁) hc₁ |>.imp fun e' ⟨a1, a2, _, a4, a5⟩ =>
          ⟨a1, a2, hexp_sh.origKey_le_ckey p hp, a4, a5⟩
      · exact ⟨e', h1, h2, h3, h4, .inl (htv_eq ▸ hu ▸ Finset.mem_insert_self _ _)⟩
      · exact ⟨e', h1, h2, h3, h4, .inr (htv_eq ▸ hv ▸ Finset.mem_insert_self _ _)⟩)
    (fun _ e' he' hcross => by
      rw [htv_eq] at hcross
      by_cases hold : ((L.es[e'.val]'e'.isLt).u ∈ W.D.treeVerts W.D.numSteps ↔
          (L.es[e'.val]'e'.isLt).v ∉ W.D.treeVerts W.D.numSteps)
      · obtain ⟨p₀, hp₀, hid⟩ := W.hcont_cov C.hcont e' he' hold
        exact C.keep_of_old hexp_keep e' (fun ⟨hu, hv⟩ => hcross.mp hu hv) hp₀ hid
      have hnot : (L.es[e'.val]'e'.isLt).u ∉ W.D.treeVerts W.D.numSteps ∧
          (L.es[e'.val]'e'.isLt).v ∉ W.D.treeVerts W.D.numSteps := by
        simp only [Finset.mem_insert] at hcross
        tauto
      obtain ⟨p, hp, hid, -⟩ := hexp_cov e' he' (edge_cross_insert_imp
        (inCur := fun x => C.s3.mem (L.bufBase + n + x))
        (fun x hx => S3.s3_incur_out x (htv_eq ▸ hx)) C.hincur₀_ne hnot.1 hnot.2 hcross)
      exact ⟨p, hp, hid⟩)
    (by cast_linarith) hrem_ins.le

/-- Specification of `partDjpDispatch`: discards popped internal edges or adds the newly reached
endpoint via `partDjpAddVert`, preserving `DjpWitness` and lowering `djpRank`. -/
theorem partDjpPopped_spec
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ cid) (hcid_fit : Fits w cid)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (hcont : a.cont ≠ 0) (hpop_h : SHHandle) (it₀ : SHItem) (popKey : ℕ) (roots₁ : List SHTree)
    (s₁ : Memory.State) (hpop_props : hpop_h.itemBase = a.sh.itemBase ∧
      hpop_h.nodeBase = a.sh.nodeBase ∧ hpop_h.rankThreshold = partRankThreshold ∧
      hpop_h.itemCount = a.sh.itemCount) (hs1_fr : s₁.frontier = s.frontier)
    (hs1_mod : ∀ x, s₁.mem x ≠ s.mem x →
      InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) a.sh x)
    (hit0_mem : (it₀, popKey) ∈ forestEntries W.roots)
    (hit0_min : ∀ p ∈ forestEntries W.roots, popKey ≤ p.2)
    (hsh1 : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) hpop_h roots₁ W.created s₁)
    (hperm1 : (it₀ :: forestItems roots₁).Perm (forestItems W.roots))
    (hent1 : ∀ p ∈ forestEntries roots₁, ∃ c₀, (p.1, c₀) ∈ forestEntries W.roots ∧ c₀ ≤ p.2) :
    let d : PartDjpDispatchArgs := ⟨L.toEnv, cid, hpop_h, it₀.val, a.hitPrev, a.size, a.tLen⟩
    DjpStepPost W (partDjpDispatch d) partDjpDispatchSafe d s₁ 251 roots₁ := by
  let d : PartDjpDispatchArgs := ⟨L.toEnv, cid, hpop_h, it₀.val, a.hitPrev, a.size, a.tLen⟩
  have hhit0 : a.hitPrev = 0 := by_contra fun hne => hcont (W.hhit_prev hne).2.1
  have hagree_s1 := L.agree_outside_inSHPool W.hib W.hnb hs1_mod
  have hin1 := (L.congr_below_itemBase hagree_s1.1).1 (djpWitness_edges W hin₀)
  rcases W.hent_prop (it₀, popKey) hit0_mem with ⟨eIdx, he_id, he_ok, he_le, he_st0, he_inc⟩
  have hfr1 : s₁.frontier = L.bufBase + (14 * n + 14 * L.es.length) := hs1_fr.trans W.hfr
  have he_lt_fr : L.edgeBase + 4 * it₀.val + 1 < s₁.frontier := by
    have := L.edge_lt_bufBase
    rw [he_id]
    omega
  have hu_eq : s₁.mem (L.edgeBase + 4 * it₀.val) = (L.es[eIdx.val]'eIdx.isLt).u.val :=
    he_id.symm ▸ (hin1 eIdx.val eIdx.isLt).1
  have hv_eq : s₁.mem (L.edgeBase + 4 * it₀.val + 1) = (L.es[eIdx.val]'eIdx.isLt).v.val :=
    he_id.symm ▸ (hin1 eIdx.val eIdx.isLt).2.1
  have hu_fr : L.bufBase + n + s₁.mem (L.edgeBase + 4 * it₀.val) < s₁.frontier := by omega
  have hv_fr : L.bufBase + n + s₁.mem (L.edgeBase + 4 * it₀.val + 1) < s₁.frontier := by omega
  let cu := s₁.mem (L.bufBase + n + (L.es[eIdx.val]'eIdx.isLt).u.val)
  let cv := s₁.mem (L.bufBase + n + (L.es[eIdx.val]'eIdx.isLt).v.val)
  have hsafe : (¬(cu = cid ∧ cv = cid) → partDjpAddVertSafe w ⟨L.toEnv, cid, hpop_h, it₀.val,
      if cu = cid then (L.es[eIdx.val]'eIdx.isLt).v.val else (L.es[eIdx.val]'eIdx.isLt).u.val,
      a.size, a.tLen⟩ s₁) → partDjpDispatchSafe w d s₁ := fun h => by
    rw [partDjpDispatchSafe_def]
    dsimp only [d, PartLayout.toEnv]
    exact ⟨L.h16, he_lt_fr, hu_fr, hv_fr, by simpa only [hu_eq, hv_eq, PartLayout.toEnv] using h⟩
  by_cases hboth : cu = cid ∧ cv = cid
  · obtain ⟨W', hpot', hrank'⟩ := partDjpPopped_internal W hincur₀_ne hcont hpop_h it₀ roots₁ s₁
      hpop_props hs1_fr hs1_mod hsh1 hperm1 hent1 eIdx he_id hboth.1 hboth.2
    have hft : FramedTriple w s₁ (partDjpDispatch d) 4 Set.univ
        fun r t => r = ⟨1, a.hitPrev, a.size, a.tLen, hpop_h⟩ ∧ t = s₁ := by
      rw [partDjpDispatch_def]
      dsimp only [d, PartLayout.toEnv]
      framed_triple [hu_eq, hv_eq, ite_eq_left hboth]
    obtain ⟨hvh, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
    refine ⟨hsafe (absurd hboth), hvh, hst.symm ▸ hs1_fr, fun _ _ => hst.symm ▸ rfl, ?_⟩
    rw [hres, hst]
    exact ⟨W', by cast_linarith, hrank'⟩
  · have hstep_vout : ∀ (vIn vOut : Fin n) (hvIn_mem : vIn ∈ W.D.treeVerts W.D.numSteps)
        (hvOut_not : vOut ∉ W.D.treeVerts W.D.numSteps)
        (hm_ends : ((L.es[eIdx.val]'eIdx.isLt).u = vIn ∧ (L.es[eIdx.val]'eIdx.isLt).v = vOut) ∨
          ((L.es[eIdx.val]'eIdx.isLt).v = vIn ∧ (L.es[eIdx.val]'eIdx.isLt).u = vOut))
        (hv_if : (if cu = cid then (L.es[eIdx.val]'eIdx.isLt).v.val
          else (L.es[eIdx.val]'eIdx.isLt).u.val) = vOut.val),
        DjpStepPost W (partDjpDispatch d) partDjpDispatchSafe d s₁ 251 roots₁ := by
      intro vIn vOut hvIn_mem hvOut_not hm_ends hv_if
      let progAdd := partDjpAddVert ⟨L.toEnv, cid, hpop_h, it₀.val, vOut.val, a.size, a.tLen⟩
      rcases partDjpPopped_addVert_spec ⟨hcsr₀, hin₀, hdead₀, hedge₀, hincur₀_ne, hcid_fit, hsimp,
          hcont, hhit0, hpop_h, it₀, popKey, roots₁, s₁, hpop_props, hs1_fr, hs1_mod, hit0_mem,
          hit0_min, hsh1, hperm1, hent1, eIdx, he_id, he_st0, vIn, vOut, hvIn_mem, hvOut_not,
          hm_ends, he_ok ▸ he_le, fun s_step hcross => W.hwpop_fut s_step (it₀, popKey) hit0_mem
            ⟨he_id ▸ eIdx.isLt, (show L.es[it₀.val]'(he_id ▸ eIdx.isLt) = L.es[eIdx.val]'eIdx.isLt
              from getElem_congr_idx he_id) ▸ hcross⟩⟩ with
        ⟨hadd_safe, hadd_vh, hadd_fr, hadd_mod, W', hpot', hrank'⟩
      have hadd_ft := FramedTriple.univ_of_realization hadd_vh le_rfl rfl rfl
      have hft : FramedTriple w s₁ (partDjpDispatch d) (memoryCost progAdd s₁ + 4) Set.univ
          fun r t => r = (Memory.spec 0).clientResult s₁ progAdd ∧
            t = (Memory.spec 0).clientState s₁ progAdd := by
        rw [partDjpDispatch_def]
        dsimp only at hadd_ft
        dsimp only [d, progAdd, PartLayout.toEnv, cu, cv] at hadd_ft hboth hv_if ⊢
        framed_triple [hu_eq, hv_eq, hboth, hv_if]
      obtain ⟨hvh, hcost, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
      refine ⟨hsafe fun _ => hv_if ▸ hadd_safe,
        hvh, hst.symm ▸ hadd_fr, fun x hx => hst.symm ▸ hadd_mod x hx, ?_⟩
      rw [hres, hst]
      exact ⟨W', by cast_linarith, hrank'⟩
    by_cases hcu : cu = cid
    · have hcv_ne : cv ≠ cid := fun h => hboth ⟨hcu, h⟩
      exact hstep_vout (L.es[eIdx.val]'eIdx.isLt).u (L.es[eIdx.val]'eIdx.isLt).v
        (djpWitness_mem_of_inCur_cid W hincur₀_ne _
          ((hagree_s1.2 _ (by omega)).symm.trans hcu))
        (fun hin => hcv_ne ((hagree_s1.2 _ (by omega)).trans (W.hincur_in _ hin).1))
        (.inl ⟨rfl, rfl⟩) (by simp [hcu])
    · have hu_not : (L.es[eIdx.val]'eIdx.isLt).u ∉ W.D.treeVerts W.D.numSteps := fun hin =>
        hcu ((hagree_s1.2 _ (by omega)).trans (W.hincur_in _ hin).1)
      exact hstep_vout (L.es[eIdx.val]'eIdx.isLt).v (L.es[eIdx.val]'eIdx.isLt).u
        (he_inc.elim (fun hu => absurd hu hu_not) id) hu_not (.inr ⟨rfl, rfl⟩) (by simp [hcu])

end WitnessVars

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
