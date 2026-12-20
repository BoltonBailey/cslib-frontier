/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaUnpermProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Deamortized Virtual Append and PopBack (`PageArenaProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations. It completes the concurrent two-sided `PageUnpermState`
arena Word-RAM realization atop `PageArenaTickProg`, certifying deamortized virtual append and
pop-back with `RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and
`Memory.FramedTriple`. The top-level program definitions (`pageAppendBoundedProg`,
`pagePopBackBoundedProg`) are kept opaque outside this module. Downstream `SlotIoProg`, `query`, and
the top-level dictionary state live in subsequent modules.

1. **Deamortized virtual append (`pageAppendBoundedProg`, cost `≤ 1328`)** refining
   `PageUnpermState.appendSlot` and writing `(q, v)` to the allocated slot.
2. **Deamortized virtual pop-back (`pagePopBackBoundedProg`, cost `≤ 1370`)** refining
   `PageUnpermState.popBackSlot`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageAppendBoundedProg`,
  `pagePopBackBoundedProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageAppendBounded`,
  `rwConfined_pageAppendBoundedProg`, `pageAppendBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pagePopBackBounded`,
  `rwConfined_pagePopBackBoundedProg`, `pagePopBackBoundedProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

private theorem rwConfined_readHdr_bind {L : PageArenaLayout} {i : ℕ} {R W : Set ℕ}
    {s : Memory.State} {α : Type} {k : ℕ → Memory.Prog α} (hR : L.ownedSet ⊆ R)
    (hi : i < 14) (hk : Memory.RWConfined R W s (k (s.mem (L.hdrBase + i)))) :
    Memory.RWConfined R W s (Memory.read (L.hdrBase + i) >>= k) :=
  Memory.RWConfined.read_bind (hdr_mem_of_meta_sub (Set.subset_union_left.trans hR) hi) hk

private theorem extractPageUnperm_writeTailCount {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) (rv : ℕ) :
    extractPageUnperm L (Function.update mem (L.hdrBase + if side then 6 else 5) rv) =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailCount := Function.update (extractPagePair L mem).tailCount side rv } } := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hout {A : Set ℕ} (hA : Disjoint L.hdrSet A) {a : ℕ} (ha : a ∈ A) :
      Function.update mem (L.hdrBase + if side then 6 else 5) rv a = mem a :=
    Function.update_of_ne (fun (heq : a = _) => Set.disjoint_right.mp hA ha
      (heq ▸ ⟨Nat.le_add_right _ _, by
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩)) _ _
  refine extractPageUnperm_of_sideMeta
    (fun k _ hk => Function.update_of_ne
      (by cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) _ _)
    (fun _ hd => readPacked_congr hw (fun _ ha => hout hvL.hdisjHdrDir ha) hd)
    (fun _ ht => readPacked_congr hw (fun _ ha => hout hvL.hdisjHdrTail ha) ht) ?_ ?_ ?_ <;>
    · ext s
      cases side <;> cases s <;> simp [extractPagePair, Function.update]

private def pageRebalanceSyncCleanProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, ph) => do
    pageMaybeStartJobProg L
    pageRunTicksBatchProg (L, 16)
    if ph = 0 then
      pageWriteCleanProg L.hdrBase 0 0 0
    else do
      let jk' ← Memory.read (L.hdrBase + 9)
      let q1' ← Memory.read (L.hdrBase + 4)
      let cvp ← Memory.read (L.hdrBase + 1)
      pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1) (min cvp q1') 0

private theorem rwConfined_pageRebalanceSyncCleanProg {L : PageArenaLayout} {ph : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRebalanceSyncCleanProg (L, ph)) :=
  have hhW : L.hdrSet ⊆ W := fun _ ha => hW (Or.inl (Or.inl (Or.inl ha)))
  Memory.RWConfined.bind_same (rwConfined_pageMaybeStartJobProg hw
    (fun _ ha => hR (Or.inl (Or.inl ha))) hhW)
    (Memory.RWConfined.bind_same (rwConfined_pageRunTicksBatchProg hw hR hW)
      (Memory.RWConfined.ite (fun _ => rwConfined_pageWriteCleanProg hhW) fun _ =>
        rwConfined_readHdr_bind hR (by decide)
          (rwConfined_readHdr_bind hR (by decide)
            (rwConfined_readHdr_bind hR (by decide)
              (rwConfined_pageWriteCleanProg hhW)))))

private theorem realizesBounded_pageRebalanceSyncClean :
    RealizesBounded .exact pageRebalanceSyncCleanProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageMaybeStartJob, realizesBounded_pageRunTicksBatch,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, ph⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hfr.1
    have := hmem.frontier_fits
    have hw := hv.hwEq ▸ hv.hw_pos
    have hfr1 : ((Memory.spec 0).clientState s (pageMaybeStartJobProg L)).frontier = s.frontier :=
      (rwConfined_pageMaybeStartJobProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
    have hfr2 : ∀ s', ((Memory.spec 0).clientState s' (pageRunTicksBatchProg (L, 16))).frontier =
        s'.frontier := fun _ =>
      (rwConfined_pageRunTicksBatchProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
    simp only [Fits, hfr2, hfr1] at *
    first | exact hfr | omega

private theorem pageRebalanceSyncCleanProg_framed {L : PageArenaLayout} {s : Memory.State}
    {slack : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem).maybeStartJob slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (ph : ℕ) :
    let u := extractPageUnperm L s.mem
    let wbRes := iterSwaps PagePairState.tick 16 u.st.maybeStartJob
    let u' := if ph = 0 then ⟨wbRes.1, 0, 0, 0⟩
      else ⟨wbRes.1, if wbRes.1.job = .idle then 2 else 1,
        min u.cleanVp (wbRes.1.fullPages true), 0⟩
    Memory.FramedTriple L.w s (pageRebalanceSyncCleanProg (L, ph)) 1300 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = u' ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps wbRes.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hms := PagePairState.maybeStartJob_meta u.st
  have htp := totalPages_add_two_le hvL hps hti
  have hsub : L.hdrSet ⊆ L.ownedSet := fun _ ha => Or.inl (Or.inl (Or.inl ha))
  unfold pageRebalanceSyncCleanProg
  refine ((pageMaybeStartJobProg_framedTriple hwf hvL hfr
    (fun side => hms.2.2.1 ▸ (hps ▸ hms.1.symm ▸ hd.valid.tailCount_lt side))
    hps (by omega)).call (c₂ := 1286) hsub
    fun _ t₁ ⟨_, hwft1, hfrt1, hut1⟩ hm1 => ?_).mono (by decide) fun _ _ h => h
  have hst1 : extractPagePair L t₁.mem = u.st.maybeStartJob := congrArg PageUnpermState.st hut1
  have hart1 : ∀ d < L.nCap, arenaPairAt L t₁.mem d = arenaPairAt L s.mem d := fun d hd_lt =>
    arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) hfr hvL.disjoint_item_meta.symm
      (hm1.mono fun _ ha => Or.inl (Or.inl ha)) hd_lt
  refine (pageRunTicksBatchProg_framedTriple hwft1 hvL (hfrt1 ▸ hfr) (hst1 ▸ hd)
    (hst1 ▸ hms.1.trans hps) (hst1 ▸ (hms.2.2.2.2.2 ▸ hti)) 16).call (c₂ := 6) Set.Subset.rfl
    fun _ t₂ ⟨_, hwft2, hfrt2, hut2, hart2⟩ _ => ?_
  set wb := (iterSwaps PagePairState.tick 16 u.st.maybeStartJob).1
  have hwbe : extractPagePair L t₂.mem = wb :=
    (congrArg PageUnpermState.st hut2).trans
      ((show (extractPageUnperm L t₁.mem).st = _ from hst1) ▸ rfl)
  have hart2' : ∀ d < L.nCap, arenaPairAt L t₂.mem d =
      applySwaps (iterSwaps PagePairState.tick 16 u.st.maybeStartJob).2 (arenaPairAt L s.mem) d :=
    fun d hd_lt => (hart2 d hd_lt).trans ((show (extractPageUnperm L t₁.mem).st = _ from hst1) ▸
      applySwaps_eqOn hart1 (fun sw h =>
        let hsw := (PagePairState.iterTicks_driftInv.{0} 16 hd).2.2.2.2.2.1 sw h
        ⟨hsw.1.trans_le (hms.2.2.2.2.2 ▸ hti), hsw.2.trans_le (hms.2.2.2.2.2 ▸ hti)⟩) hd_lt)
  by_cases hp0 : ph = 0
  · rw [ite_eq_left hp0, ite_eq_left hp0]
    exact (pageWriteClean_owned_framed hsub (c := 6) (by decide) hwft2 hvL
      (hfrt2 ▸ hfrt1 ▸ hfr) (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mono
      le_rfl fun _ _ ⟨hr3, hwft3, hft3, hut3, har3⟩ => ⟨hr3, hwft3, hft3.trans (hfrt2.trans hfrt1),
        hut3.trans (congrArg (fun st => (⟨st, 0, 0, 0⟩ : PageUnpermState)) hwbe),
        fun d hd_lt => (har3 d hd_lt).trans (hart2' d hd_lt)⟩
  · rw [ite_eq_right hp0, ite_eq_right hp0]
    have hhdr2 : L.hdrBase + 14 ≤ t₂.frontier := hfrt2 ▸ hfrt1 ▸ hfr.1
    have hph_w : Fits L.w
        (if t₂.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ t₂.mem (L.hdrBase + 9) then 2 else 1) :=
      ((by split_ifs <;> decide : _ < 32).trans_le
        (hvL.hpgB.trans (Nat.le_mul_of_pos_left _ (by decide)))).trans hvL.tailBounds.2.1
    refine (?_ : Memory.FramedTriple L.w t₂ _ (1 + (1 + (1 + 3))) L.ownedSet _).mono
      (by decide) fun _ _ h => h
    iterate 3 framed_triple_step
    refine (pageWriteClean_owned_framed hsub le_rfl hwft2 hvL (hfrt2 ▸ hfrt1 ▸ hfr) hph_w
      (lt_of_le_of_lt (min_le_left _ _) (hwft2.mem_fits _)) (Nat.two_pow_pos _)).mono le_rfl
      fun _ _ ⟨hr3, hwft3, hft3, hut3, har3⟩ =>
        ⟨hr3, hwft3, hft3.trans (hfrt2.trans hfrt1), ?_,
          fun d hd_lt => (har3 d hd_lt).trans (hart2' d hd_lt)⟩
    have hj_iff := (show decodePageJob (t₂.mem (L.hdrBase + 9)) (t₂.mem (L.hdrBase + 10))
      (t₂.mem (L.hdrBase + 11)) = wb.job from hwbe ▸ rfl) ▸ (decodePageJob_eq_idle_iff _ _ _).symm
    have hcvp2 : t₂.mem (L.hdrBase + 1) = u.cleanVp := by
      change (extractPageUnperm L t₂.mem).cleanVp = _
      rw [hut2, hut1]
    rw [hut3, show t₂.mem (L.hdrBase + 4) = wb.fullPages true from
        congrArg (fun x => x.fullPages true) hwbe, hcvp2, hwbe]
    simp [hj_iff]

private theorem pageRebalanceSyncClean_after_raw {L : PageArenaLayout} {s t₁ : Memory.State}
    {slack : ℕ} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hwft1 : Memory.WellFormed L.w t₁)
    (hfrt1 : t₁.frontier = s.frontier) {st₁ : PagePairState} {sws₁ : List PhysSwap}
    {f₀ : ℕ → ℕ × ℕ} {u : PageUnpermState}
    (hut1 : extractPageUnperm L t₁.mem = ⟨st₁, u.cleanPhase, u.cleanVp, u.cleanOff⟩)
    (hat1 : ∀ d < L.nCap, arenaPairAt L t₁.mem d = applySwaps sws₁ f₀ d)
    (hd_ms : PagePairState.DriftInv st₁.maybeStartJob slack)
    (hps1 : st₁.pageSize = L.pgB) (hti1 : st₁.totalItems ≤ L.nCap)
    {res : PageUnpermState × List PhysSwap}
    (hres : res = (let wb := iterSwaps PagePairState.tick 16 st₁.maybeStartJob
      (if u.cleanPhase = 0 then ⟨wb.1, 0, 0, 0⟩
        else ⟨wb.1, if wb.1.job = .idle then 2 else 1, min u.cleanVp (wb.1.fullPages true), 0⟩,
        sws₁ ++ wb.2))) :
    Memory.FramedTriple L.w t₁ (pageRebalanceSyncCleanProg (L, u.cleanPhase)) 1300 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 f₀ d := by
  have hst1 : extractPagePair L t₁.mem = st₁ := congrArg PageUnpermState.st hut1
  have hst1' : (extractPageUnperm L t₁.mem).st = st₁ := hst1
  exact (pageRebalanceSyncCleanProg_framed hwft1 hvL (hfrt1 ▸ hfr) (hst1 ▸ hd_ms) (hst1 ▸ hps1)
    (hst1 ▸ hti1) u.cleanPhase).mono le_rfl fun _ _ ⟨hr2, hwft2, hft2, hut2, hat2⟩ =>
      ⟨hr2, hwft2, hft2.trans hfrt1, by
        rw [hut2, hst1', congrArg PageUnpermState.cleanVp hut1, hres],
      fun d hd_lt => by
        rw [hat2 d hd_lt, hst1', hres, applySwaps_append]
        have hms_ti : st₁.maybeStartJob.totalItems ≤ L.nCap :=
          (PagePairState.maybeStartJob_meta _).2.2.2.2.2.symm ▸ hti1
        exact applySwaps_eqOn hat1 (fun sw hsw =>
          let hsw' := (PagePairState.iterTicks_driftInv.{0} 16 hd_ms).2.2.2.2.2.1 sw hsw
          ⟨hsw'.1.trans_le hms_ti, hsw'.2.trans_le hms_ti⟩) hd_lt⟩

private def pageRawAppendBodyProg :
    PageArenaLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) → Memory.Prog Unit
  | (L, (sb, (tot, (rs, (ths, (q, v)))))) =>
    if tot < L.nCap ∧ rs < 4 * L.pgB - 1 ∧ ths < 4 * L.pgB then do
      writePairGenProg ((L.pairCfg, tot), (q, v))
      let kNew := (ths + rs) % (4 * L.pgB)
      let resNew := tot % (8 * L.pgB)
      pageWriteTailResProg ((L, (sb, kNew)), resNew)
      pageWriteTailOwnerProg ((L, resNew), (sb, kNew))
      Memory.write (L.hdrBase + if sb = 0 then 5 else 6) (rs + 1)
    else pure ()

private theorem rwConfined_pageRawAppendBodyProg {L : PageArenaLayout} {sb tot rs ths q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawAppendBodyProg (L, (sb, (tot, (rs, (ths, (q, v))))))) :=
  have htR : L.tailSet ⊆ R := fun _ ha => hR (Or.inl (Or.inr ha))
  have htW : L.tailSet ⊆ W := fun _ ha => hW (Or.inl (Or.inr ha))
  Memory.RWConfined.ite (fun ⟨h1, _⟩ =>
    Memory.RWConfined.bind_same (rwConfined_writePairGen hw h1 (Set.subset_union_right.trans hR)
      (Set.subset_union_right.trans hW))
      (Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw htR htW)
        (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw htR htW)
          (Memory.RWConfined.write (hdr_mem_of_meta_sub (Set.subset_union_left.trans hW)
            (by split_ifs <;> decide))))))
    fun _ => Memory.RWConfined.pure _

private theorem realizesBounded_pageRawAppendBody :
    RealizesBounded .exact pageRawAppendBodyProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePairGen, realizesBounded_pageWriteTailRes,
    realizesBounded_pageWriteTailOwner] cases ⟨L, sb, tot, rs, ths, q, v⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have hw := hv.hwEq ▸ hv.hw_pos
    have htr_fr (k val s') := (rwConfined_pageWriteTailResProg (L := L) (sb := sb) (k := k)
      (val := val) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, htr_fr, clientState_writePairGenProg] at *
    first
      | exact hfr
      | omega
      | (have := Nat.mod_lt (ths + rs) (by omega : 0 < 4 * L.pgB)
         omega)
      | (have hlt := ResizableSuccinct.wOffV_add_one_lt_packedWords (n := L.nCap)
           (q_bits := L.qBits) (v_bits := L.vBits) hv.hw_pos (by assumption)
         have hitem := hv.hwEq ▸ hfr.2.2.2
         refine ⟨hv.hw_pos, hv.hwEq, hv.hqBits, hv.hvBits, ?_⟩
         dsimp [PageArenaLayout.pairCfg]
         omega)

private def pageRawAppendProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (sb, (q, v))) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let rs := if sb = 0 then rc.1 else rc.2
    let ths := if sb = 0 then th.1 else th.2
    if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 then
      let pageTot := (fp.1 + fp.2) * L.pgB
      if rc.1 ≤ L.nCap - pageTot ∧ rc.2 ≤ L.nCap - pageTot - rc.1 then
        pageRawAppendBodyProg (L, (sb, (pageTot + rc.1 + rc.2, (rs, (ths, (q, v))))))
      else pure ()
    else pure ()

private theorem rwConfined_pageRawAppendProg {L : PageArenaLayout} {sb q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawAppendProg (L, (sb, (q, v)))) :=
  have hmR := Set.subset_union_left.trans hR
  rwConfined_readHdrPair_bind hmR (by decide) (by decide)
    (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
      (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
        (Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
          (fun _ => rwConfined_pageRawAppendBodyProg hw hR hW) fun _ => Memory.RWConfined.pure _)
          fun _ => Memory.RWConfined.pure _)))

private theorem realizesBounded_pageRawAppend :
    RealizesBounded .exact pageRawAppendProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageRawAppendBody]
    cases ⟨L, sb, ⟨q, v⟩⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have := (Nat.div_le_self L.nCap L.pgB).trans_lt hv.hnCapFit
    simp only [Fits, clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg] at *
    first
      | exact hfr
      | omega
      | (have := (Nat.mul_le_mul_right L.pgB
           (by omega : s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ L.nCap / L.pgB)).trans
           (Nat.div_mul_le_self L.nCap L.pgB)
         omega)

private theorem pageRawAppendBodyProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hr_lt : (extractPagePair L s.mem).tailCount side + 1 < 4 * L.pgB)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    let sb := if side then 1 else 0
    Memory.FramedTriple L.w s
      (pageRawAppendBodyProg (L, (sb, (u.st.totalItems, (u.st.tailCount side,
        (u.st.tailHead side, (q, v))))))) 17 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        (∀ d < L.nCap, arenaPairAt L t.mem d =
          if d = u.st.totalItems then (q, v) else arenaPairAt L s.mem d) := by
  dsimp only
  set u := extractPageUnperm L s.mem
  set st := u.st
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hk_lt := Nat.mod_lt (st.tailHead side + st.tailCount side) (by omega : 0 < 4 * L.pgB)
  have hr_mod := Nat.mod_lt st.totalItems (by omega : 0 < 8 * L.pgB)
  have hwp := writePairGenProg_framedTriple (cfg := L.pairCfg) (n := L.nCap) (d := st.totalItems)
    (q := q) (v := v) hwf hvL.hqBits hvL.hvBits hcap (by
      have := ResizableSuccinct.wOffV_add_one_lt_packedWords (n := L.nCap) (q_bits := L.qBits)
        (v_bits := L.vBits) hw hcap
      have := hfr.2.2.2
      dsimp only [PageArenaLayout.pairCfg, st, u, extractPageUnperm] at *
      omega)
  dsimp only [PageArenaLayout.pairCfg] at hwp
  dsimp only [pageRawAppendBodyProg]
  rw [ite_eq_left ⟨hcap, Nat.lt_sub_of_add_lt hr_lt, hps ▸ hv.tailHead_lt side⟩]
  refine (hwp.wellFormed hwf).call (c₂ := 9) Set.subset_union_right
    fun _ t₁ ⟨⟨_, ht1⟩, hwft1⟩ _ => ?_
  have ht1_fr : t₁.frontier = s.frontier := ht1 ▸ rfl
  have hu1 : extractPageUnperm L t₁.mem = u :=
    ht1 ▸ extractPageUnperm_congr hw fun a ha =>
      writePair_outside hw hcap s.mem fun hm => Set.disjoint_left.mp hvL.disjoint_item_meta hm ha
  have ha1 : ∀ d < L.nCap, arenaPairAt L t₁.mem d =
      if d = st.totalItems then (q, v) else arenaPairAt L s.mem d := fun d _ => by
    by_cases heq : d = st.totalItems <;> simp [ht1, arenaPairAt, heq, pairQuotAt_writePair_self hw
      s.mem hq, pairValAt_writePair_self s.mem hv_lt, pairQuotAt_writePair_of_ne hw s.mem,
      pairValAt_writePair_of_ne hw s.mem]
  refine ((?_ : Memory.FramedTriple L.w t₁ _ 9 L.metaSet fun _ t => t.frontier = t₁.frontier ∧
      extractPageUnperm L t.mem = ⟨st.rawAppend side, u.cleanPhase, u.cleanVp,
        u.cleanOff⟩).wellFormed hwft1).weaken Set.subset_union_left
    fun _ _ ⟨⟨hft4, hu4⟩, hwft4⟩ hm24 => ⟨rfl, hwft4, hft4.trans ht1_fr, hu4, fun d hd =>
      (arenaPairAt_of_modifies_disjoint hw (ht1_fr ▸ hfr) hvL.disjoint_item_meta.symm hm24
        hd).trans (ha1 d hd)⟩
  refine (pageWriteTailResProg_framedTriple hwft1 hvL (ht1_fr ▸ hfr) hk_lt
    (fun _ ha => Or.inr ha)).call_eq (c₂ := 5) Set.Subset.rfl
    ((pageWriteTailOwnerProg_framedTriple (wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwft1)
      hvL (ht1_fr ▸ hfr) hr_mod (fun _ ha => Or.inr ha)).call_eq (c₂ := 1) Set.Subset.rfl ?_)
  simp only [show (if (if side then 1 else 0) = 0 then (0 : ℕ) else 1) = if side then 1 else 0 by
      cases side <;> rfl,
    show L.hdrBase + (if (if side then 1 else 0) = 0 then 5 else 6) =
      L.hdrBase + if side then 6 else 5 from by cases side <;> rfl]
  have hfr1 := (ht1_fr ▸ hfr).1
  refine Memory.FramedTriple.write (by cases side <;> dsimp <;> omega)
    ((hr_lt.trans (Nat.mul_lt_mul_of_pos_right (by decide) hvL.pgB_pos)).trans hvL.tailBounds.2.1)
    (Or.inl (Or.inl ⟨by cases side <;> dsimp <;> omega, by cases side <;> dsimp <;> omega⟩))
    ⟨rfl, ?_⟩
  have hst_eq {m} : extractPagePair L m = (extractPageUnperm L m).st := rfl
  rw [extractPageUnperm_writeTailCount hvL _ side (st.tailCount side + 1), hst_eq,
    extractPageUnperm_writeTailOwner hvL _ side (res := st.totalItems % (8 * L.pgB)) hr_mod
      (hk_lt.trans (Nat.mul_lt_mul_of_pos_right (by decide) hvL.pgB_pos)), hst_eq,
    show (if side then (1 : ℕ) else 0) = Bool.rec 0 1 side by cases side <;> rfl,
    extractPageUnperm_writeTailRes hvL t₁.mem side hk_lt
      ((hr_mod.trans (Nat.mul_lt_mul_of_pos_right (by decide) hvL.pgB_pos)).trans hvL.hpgTail),
    hst_eq, hu1, PagePairState.rawAppend_eq, PagePairState.ringSlot]
  dsimp only
  rw [show st.pageSize = L.pgB from hps]

private theorem pageRawAppendProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hr_lt : (extractPagePair L s.mem).tailCount side + 1 < 4 * L.pgB)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageRawAppendProg (L, (if side then 1 else 0, (q, v)))) 23
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.rawAppend side, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        (∀ d < L.nCap, arenaPairAt L t.mem d =
          if d = u.st.totalItems then (q, v) else arenaPairAt L s.mem d) := by
  dsimp only
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  refine ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
    (by omega)).call_eq (c₂ := 21) (Set.empty_subset _)
    ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
      (by omega)).call_eq (c₂ := 19) (Set.empty_subset _)
      ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
        (by omega)).call_eq (c₂ := 17) (Set.empty_subset _) ?_))).mono (by decide) fun _ _ h => h
  obtain ⟨htot_eq, hfp_le, hrc_le⟩ := hdr_nCap_guards hvL.pgB_pos hps (Nat.le_of_lt hcap)
  rw [ite_eq_left hfp_le, ite_eq_left hrc_le, htot_eq,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5) else s.mem (L.hdrBase + 6)) =
      (extractPagePair L s.mem).tailCount side by cases side <;> rfl,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 7) else s.mem (L.hdrBase + 8)) =
      (extractPagePair L s.mem).tailHead side by cases side <;> rfl]
  exact pageRawAppendBodyProg_framed hwf hvL hfr hv hps hcap side hr_lt hq hv_lt

private def pageRawPopBackProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, sb) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let rs := if sb = 0 then rc.1 else rc.2
    if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 then
      let pageTot := (fp.1 + fp.2) * L.pgB
      if rc.1 ≤ L.nCap - pageTot ∧ rc.2 ≤ L.nCap - pageTot - rc.1 then
        let tot := pageTot + rc.1 + rc.2
        if 0 < rs ∧ 0 < tot ∧ tot ≤ L.nCap then do
          let p₁ ← pageTailPhysBoundedProg (L, (sb, rs - 1))
          pageSwapTailSlotsProg (L, (p₁, tot - 1))
          Memory.write (L.hdrBase + if sb = 0 then 5 else 6) (rs - 1)
        else pure ()
      else pure ()
    else pure ()

private theorem rwConfined_pageRawPopBackProg {L : PageArenaLayout} {sb : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRawPopBackProg (L, sb)) :=
  have hti {S} (hS : L.ownedSet ⊆ S) : L.tailSet ∪ L.itemSet ⊆ S :=
    Set.union_subset (fun _ h => hS (Or.inl (Or.inr h))) (Set.subset_union_right.trans hS)
  have hmR := Set.subset_union_left.trans hR
  rwConfined_readHdrPair_bind hmR (by decide) (by decide)
    (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
      (Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
        (fun _ => Memory.RWConfined.bind_same
          ((rwConfined_pageTailPhysBoundedProg hw (Set.subset_union_left.trans hR)).mono
            Set.Subset.rfl (Set.empty_subset _))
          (Memory.RWConfined.bind_same (rwConfined_pageSwapTailSlotsProg hw (hti hR) (hti hW))
            (Memory.RWConfined.write (hdr_mem_of_meta_sub (Set.subset_union_left.trans hW)
              (by split_ifs <;> decide)))))
        fun _ => Memory.RWConfined.pure _) fun _ => Memory.RWConfined.pure _)
        fun _ => Memory.RWConfined.pure _))

private theorem realizesBounded_pageRawPopBack :
    RealizesBounded .exact pageRawPopBackProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTailPhys,
    realizesBounded_pageSwapTailSlots] cases ⟨L, sb⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have := (Nat.div_le_self L.nCap L.pgB).trans_lt hv.hnCapFit
    have htp_fr (t) := (rwConfined_pageTailPhysBoundedProg (L := L) (sb := sb) (t := t) (s := s)
      (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg,
      htp_fr] at *
    first
      | exact hfr
      | omega
      | ((try split_ifs at *) <;> omega)
      | (have := (Nat.mul_le_mul_right L.pgB
           (by omega : s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ L.nCap / L.pgB)).trans
           (Nat.div_mul_le_self L.nCap L.pgB)
         omega)

private theorem pageRawPopBackProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool) (hr_pos : 0 < (extractPagePair L s.mem).tailCount side) :
    let u := extractPageUnperm L s.mem
    let res := u.st.rawPopBack side
    Memory.FramedTriple L.w s (pageRawPopBackProg (L, if side then 1 else 0)) 56 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  set st := u.st
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hps' : st.pageSize = L.pgB := hps
  have hp1_hi := hv.tail_lt side (st.tailCount side - 1) (Nat.sub_lt hr_pos Nat.one_pos)
  have htot_pos : 0 < st.totalItems := lt_of_le_of_lt (Nat.zero_le _) hp1_hi
  have hp2_lo : st.totalPages * st.pageSize ≤ st.totalItems - 1 := by
    have : 0 < st.tailCount side := hr_pos
    have := st.totalItems_eq
    cases side <;> omega
  refine ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
    (by omega)).call_eq (c₂ := 54) (Set.empty_subset _)
    ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
      (by omega)).call_eq (c₂ := 52) (Set.empty_subset _) ?_)).mono (by decide) fun _ _ h => h
  obtain ⟨htot_eq, hfp_le, hrc_le⟩ := hdr_nCap_guards hvL.pgB_pos hps hti
  rw [ite_eq_left hfp_le, ite_eq_left hrc_le,
    show (if (if side then 1 else 0) = 0 then s.mem (L.hdrBase + 5) else s.mem (L.hdrBase + 6)) =
      st.tailCount side by cases side <;> rfl,
    htot_eq, ite_eq_left ⟨hr_pos, htot_pos, hti⟩]
  refine (pageTailPhysBoundedProg_framedTriple hvL hfr hv hps hti side
    (Nat.sub_lt hr_pos Nat.one_pos)).call_eq (c₂ := 45) (Set.empty_subset _)
    ((pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps
      (hp1_hi.trans_le hti) ((Nat.sub_lt htot_pos Nat.one_pos).trans_le hti)
      (hps' ▸ (hv.tail_owner _ (denseOfCirc_ge _ _ _) hp1_hi).1)
      (hps' ▸ (hv.tail_owner _ hp2_lo (Nat.sub_lt htot_pos Nat.one_pos)).1)).call (c₂ := 1)
      (fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr)
      fun _ t₁ ⟨_, hwft1, hfrt1, hut1, har1⟩ _ => ?_)
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hhdr
  rw [show L.hdrBase + (if (if side then 1 else 0) = 0 then 5 else 6) =
      L.hdrBase + if side then 6 else 5 by cases side <;> rfl]
  refine ((Memory.FramedTriple.write (S := L.hdrSet)
    (Q := fun _ t => t = ⟨Function.update t₁.mem (L.hdrBase + if side then 6 else 5)
      (st.tailCount side - 1), t₁.frontier⟩)
    (by cases side <;> dsimp <;> omega) (lt_of_le_of_lt (Nat.sub_le _ _)
      (by cases side <;> exact hwf.mem_fits _ : Fits L.w (st.tailCount side)))
    ⟨by cases side <;> dsimp <;> omega, by cases side <;> dsimp <;> omega⟩ rfl).wellFormed
    hwft1).weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha))) fun _ _ ⟨ht2, hwft2⟩ hm2 =>
      ⟨rfl, hwft2, by rw [ht2, hfrt1], by
        have ht1_st : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hut1
        rw [ht2, extractPageUnperm_writeTailCount hvL t₁.mem side (st.tailCount side - 1),
          hut1, ht1_st, PagePairState.rawPopBack_eq]
        rfl,
      fun d hd_lt => by
        rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) (hfrt1 ▸ hfr)
          hvL.hdisjHdrItem hm2 hd_lt, PagePairState.rawPopBack_eq]
        exact har1 d hd_lt⟩

/-- Deamortized virtual append refining `PageUnpermState.appendSlot` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1328` memory operations). -/
def pageAppendBoundedProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (sb, qv)) => do
    pageRawAppendProg (L, (sb, qv))
    let ph ← Memory.read (L.hdrBase + 0)
    let coff ← Memory.read (L.hdrBase + 12)
    if ph = 0 ∨ ph = 1 ∨ (ph = 2 ∧ coff = 0) then
      pageRebalanceSyncCleanProg (L, ph)
    else
      pure ()

/-- Read/write confinement of `pageAppendBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pageAppendBoundedProg {L : PageArenaLayout} {sb q v : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageAppendBoundedProg (L, (sb, (q, v)))) :=
  Memory.RWConfined.bind_same (rwConfined_pageRawAppendProg hw hR hW)
    (rwConfined_readHdr_bind hR (by decide)
      (rwConfined_readHdr_bind hR (by decide)
        (Memory.RWConfined.ite (fun _ => rwConfined_pageRebalanceSyncCleanProg hw hR hW)
          fun _ => Memory.RWConfined.pure _)))

/-- Exact width-oblivious Word-RAM realization of `pageAppendBoundedProg`. -/
theorem realizesBounded_pageAppendBounded :
    RealizesBounded .exact pageAppendBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageRawAppend, realizesBounded_pageRebalanceSyncClean]
    cases ⟨L, sb, ⟨q, v⟩⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hfr.1
    have := hmem.frontier_fits
    have h1 := (rwConfined_pageRawAppendProg (L := L) (sb := sb) (q := q) (v := v)
      (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0) (s := s)
    simp only [Fits, h1] at *
    first | exact hfr | omega

private theorem appendSlot_wbRes (u : PageUnpermState) (side : Bool)
    (hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)) :
    let wb := u.st.stepAppend side
    u.appendSlot side = (if u.cleanPhase = 0 then ⟨wb.1, 0, 0, 0⟩ else
      ⟨wb.1, if wb.1.job = .idle then 2 else 1,
        min u.cleanVp (wb.1.fullPages true), 0⟩, wb.2) := by
  rw [PageUnpermState.appendSlot_def]
  rcases hbr with h0 | h1 | ⟨h2, hc0⟩ <;> simp [*]

private theorem popBackSlot_wbRes (u : PageUnpermState) (side : Bool)
    (hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)) :
    let wb := u.st.stepPopBack side
    u.popBackSlot side = (if u.cleanPhase = 0 then ⟨wb.1, 0, 0, 0⟩ else
      ⟨wb.1, if wb.1.job = .idle then 2 else 1,
        min u.cleanVp (wb.1.fullPages true), 0⟩, wb.2) := by
  rw [PageUnpermState.popBackSlot_def]
  rcases hbr with h0 | h1 | ⟨h2, hc0⟩ <;> simp [*]

/-- `Memory.FramedTriple` specification for `pageAppendBoundedProg` (`cost ≤ 1328` memory
operations, modifies at most `L.ownedSet`). -/
theorem pageAppendBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hcap : (extractPagePair L s.mem).totalItems + 1 ≤ L.nCap)
    (side : Bool) (hph_lt : (extractPageUnperm L s.mem).cleanPhase < 4)
    {q v : ℕ} (hq : q < 2 ^ L.qBits) (hv_lt : v < 2 ^ L.vBits) :
    let u := extractPageUnperm L s.mem
    let res := u.appendSlot side
    Memory.FramedTriple L.w s (pageAppendBoundedProg (L, (if side then 1 else 0, (q, v)))) 1328
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d =
          applySwaps res.2 (fun p => if p = u.st.totalItems then (q, v)
            else arenaPairAt L s.mem p) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hr_lt := hps ▸ hi.tailCount_succ_lt hph_lt side
  refine ((pageRawAppendProg_framed hwf hvL hfr hi.valid hps hcap side hr_lt hq hv_lt).call
    (c₂ := 1302) Set.Subset.rfl fun _ t₁ ⟨_, hwft1, hfrt1, hut1, hat1⟩ _ => ?_).mono (by decide)
    fun _ _ h => h
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hfr.1
  refine (?_ : Memory.FramedTriple L.w t₁ _ (1 + (1 + 1300)) L.ownedSet _).mono (by decide)
    fun _ _ h => h
  iterate 2 framed_triple_step
  have hph1 : t₁.mem (L.hdrBase + 0) = u.cleanPhase := congrArg PageUnpermState.cleanPhase hut1
  have hco1 : t₁.mem (L.hdrBase + 12) = u.cleanOff := congrArg PageUnpermState.cleanOff hut1
  rw [hph1, hco1]
  by_cases hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
  · obtain ⟨hd_ms, _, _, hti_r⟩ := PagePairState.rawAppend_driftInv (hi.wb_boundary (by omega)) side
    rw [ite_eq_left (by omega)]
    exact pageRebalanceSyncClean_after_raw hvL hfr hwft1 hfrt1 (sws₁ := []) hut1
      (fun d hd => (hat1 d hd).trans rfl) hd_ms
      ((PagePairState.rawAppend_valid_spec hi.valid (hps ▸ hr_lt)).2.2.1.trans hps)
      (hti_r.symm ▸ hcap) (by
        rw [appendSlot_wbRes u side hbr, PagePairState.stepAppend_eq]
        dsimp only
        rw [List.nil_append])
  · rw [ite_eq_right (by omega)]
    refine (Memory.FramedTriple.pure ⟨rfl, hwft1, hfrt1, ?_, fun d hd_lt => ?_⟩).mono
      (Nat.zero_le _) fun _ _ h => h
    · rw [hut1, PageUnpermState.appendSlot_def]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [PageUnpermState.appendSlot_def]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), applySwaps_nil, hat1 d hd_lt]

/-- Deamortized virtual popBack refining `PageUnpermState.popBackSlot` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1370` memory operations). -/
def pagePopBackBoundedProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, sb) => do
    pageRawPopBackProg (L, sb)
    let ph ← Memory.read (L.hdrBase + 0)
    let co ← pageReadScalarPairProg (L.hdrBase + 1, L.hdrBase + 12)
    if ph = 0 ∨ ph = 1 ∨ (ph = 2 ∧ co.2 = 0) then
      pageRebalanceSyncCleanProg (L, ph)
    else if ph = 2 then
      pure ()
    else do
      let r1New ← Memory.read (L.hdrBase + 6)
      pageWriteCleanProg L.hdrBase ph (min co.1 r1New) 0

/-- Read/write confinement of `pagePopBackBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pagePopBackBoundedProg {L : PageArenaLayout} {sb : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pagePopBackBoundedProg (L, sb)) :=
  Memory.RWConfined.bind_same (rwConfined_pageRawPopBackProg hw hR hW)
    (rwConfined_readHdr_bind hR (by decide)
      (rwConfined_readHdrPair_bind (Set.subset_union_left.trans hR) (by decide) (by decide)
        (Memory.RWConfined.ite (fun _ => rwConfined_pageRebalanceSyncCleanProg hw hR hW) fun _ =>
          Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
            rwConfined_readHdr_bind hR (by decide)
              (rwConfined_pageWriteCleanProg fun _ ha => hW (Or.inl (Or.inl (Or.inl ha)))))))

/-- Exact width-oblivious Word-RAM realization of `pagePopBackBoundedProg`. -/
theorem realizesBounded_pagePopBackBounded :
    RealizesBounded .exact pagePopBackBoundedProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageRawPopBack, realizesBounded_pageReadScalarPair,
    realizesBounded_pageRebalanceSyncClean, realizesBounded_pageWriteScalarTriple] cases ⟨L, sb⟩
  all_goals
    obtain ⟨hvL, hfr⟩ := h
    have := hvL.dirBounds
    have := hfr.1
    have := hmem.frontier_fits
    have h1 := (rwConfined_pageRawPopBackProg (L := L) (sb := sb) (hvL.hwEq ▸ hvL.hw_pos)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0) (s := s)
    simp only [Fits, clientState_pageReadScalarPairProg, h1] at *
    first | exact hfr | omega

/-- `Memory.FramedTriple` specification for `pagePopBackBoundedProg` (`cost ≤ 1370` memory
operations, modifies at most `L.ownedSet`). -/
theorem pagePopBackBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (side : Bool)
    (hph_lt : (extractPageUnperm L s.mem).cleanPhase < 4)
    (hpos : 0 < (extractPagePair L s.mem).virtLen side) :
    let u := extractPageUnperm L s.mem
    let res := u.popBackSlot side
    Memory.FramedTriple L.w s (pagePopBackBoundedProg (L, if side then 1 else 0)) 1370 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  refine ((pageRawPopBackProg_framed hwf hvL hfr hi.valid hps hti side
    (hi.tailCount_pos_of_virtLen hph_lt hpos)).call (c₂ := 1303) Set.Subset.rfl
    fun _ t₁ ⟨_, hwft1, hfrt1, hut1, hat1⟩ _ => ?_).mono (by decide) fun _ _ h => h
  have hhdr1 : L.hdrBase + 14 ≤ t₁.frontier := hfrt1 ▸ hfr.1
  have hst1 : extractPagePair L t₁.mem = (u.st.rawPopBack side).1 :=
    congrArg PageUnpermState.st hut1
  refine (Memory.FramedTriple.read_bind (c := 1302) (by omega)
    ((pageReadScalarPairProg_framedTriple (w := L.w) (s := t₁) (by omega) (by omega)).call_eq
      (c₂ := 1300) (Set.empty_subset _) ?_)).mono (by decide) fun _ _ h => h
  rw [show t₁.mem (L.hdrBase + 0) = u.cleanPhase from congrArg PageUnpermState.cleanPhase hut1,
    show (t₁.mem (L.hdrBase + 1), t₁.mem (L.hdrBase + 12)) = (u.cleanVp, u.cleanOff) from
      Prod.ext (congrArg PageUnpermState.cleanVp hut1) (congrArg PageUnpermState.cleanOff hut1)]
  by_cases hbr : u.cleanPhase = 0 ∨ u.cleanPhase = 1 ∨ (u.cleanPhase = 2 ∧ u.cleanOff = 0)
  · obtain ⟨hd_ms, hps1, _, _, hti_r, _⟩ :=
      PagePairState.rawPopBack_driftInv.{0} (hi.wb_boundary (by omega)) hpos
    rw [ite_eq_left hbr]
    exact pageRebalanceSyncClean_after_raw hvL hfr hwft1 hfrt1 hut1 hat1 hd_ms (hps1.trans hps)
      (hti_r ▸ (Nat.sub_le _ _).trans hti)
      (by rw [popBackSlot_wbRes u side hbr, PagePairState.stepPopBack_eq])
  · rw [ite_eq_right hbr]
    have hp0 : u.cleanPhase ≠ 0 := fun h => hbr (Or.inl h)
    have hp1 : u.cleanPhase ≠ 1 := fun h => hbr (Or.inr (Or.inl h))
    simp only [PageUnpermState.popBackSlot_def, hp0, hp1, false_or, ite_false]
    by_cases hp2 : u.cleanPhase = 2
    · rw [ite_eq_left hp2]
      have hco_ne : u.cleanOff ≠ 0 := fun h => hbr (Or.inr (Or.inr ⟨hp2, h⟩))
      exact Memory.FramedTriple.pure ⟨trivial, hwft1, hfrt1,
        by simp [u, hut1, hp2, hco_ne], fun d hd_lt => by simp [u, hp2, hco_ne, hat1 d hd_lt]⟩
    · rw [ite_eq_right hp2]
      simp only [hp2, false_and, ite_false]
      refine (Memory.FramedTriple.read_bind (c := 3) (by omega)
        ((pageWriteClean_owned_framed (fun _ ha => Or.inl (Or.inl (Or.inl ha))) le_rfl hwft1 hvL
          (hfrt1 ▸ hfr) (show Fits L.w u.cleanPhase from hwf.mem_fits _)
          (lt_of_le_of_lt (min_le_right _ _) (hwft1.mem_fits _)) (Nat.two_pow_pos _)).mono le_rfl
          fun _ _ ⟨_, hwft2, hft2, hut2, har2⟩ => ⟨trivial, hwft2, hft2.trans hfrt1, by
            rw [hut2, hst1, show t₁.mem (L.hdrBase + 6) = (u.st.rawPopBack side).1.tailCount true
              from congrArg (fun x => x.st.tailCount true) hut1],
          fun d hd_lt => (har2 d hd_lt).trans (hat1 d hd_lt)⟩)).mono (by decide) fun _ _ h => h

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
