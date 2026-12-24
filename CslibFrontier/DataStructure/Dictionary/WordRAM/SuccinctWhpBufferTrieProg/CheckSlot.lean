/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Rt
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.RWConfined
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Tables

/-!
# In-Place `bufCheckSlotRtProg` and `bufCheckSlotGenProg` Subroutines

Certified `O_c(1)` `bufCheckSlot` verification reading `itemBucket id`, `itemLoc id`, and
`nodeActive leaf` for a log entry `id` without mutating memory.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufCheckSlotRtProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufCheckSlotGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bufCheckSlot_eq_of_memRep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizesBounded_bufCheckSlotRt`,
  `bufCheckSlotRtProg_spec`, `bufCheckSlotRtProg_framedTriple`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bufCheckSlotGen`,
  `bufCheckSlotGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- Two buffer tries represented in the same memory with zeroed `nodeLeafItem` tails at and above
`nodeAlloc` agree on `bufCheckSlot` at every item-log index. -/
theorem bufCheckSlot_eq_of_memRep {rt : BufRt} {tr₁ tr₂ : BufTrie} {m : ℕ → ℕ}
    (h1 : rt.MemRep tr₁ m) (h2 : rt.MemRep tr₂ m)
    (hz1 : ∀ u, tr₁.nodeAlloc ≤ u → tr₁.nodeLeafItem u = 0)
    (hz2 : ∀ u, tr₂.nodeAlloc ≤ u → tr₂.nodeLeafItem u = 0) (id : ℕ) :
    bufCheckSlot tr₁ id = bufCheckSlot tr₂ id := by
  obtain ⟨-, -, hna1, hia1, -, -, hmeta1, hitems1⟩ := h1
  obtain ⟨-, -, hna2, hia2, -, -, hmeta2, hitems2⟩ := h2
  have hna : tr₁.nodeAlloc = tr₂.nodeAlloc := hna1.symm.trans hna2
  have hia : tr₁.itemAlloc = tr₂.itemAlloc := hia1.symm.trans hia2
  unfold bufCheckSlot
  by_cases hid : id < tr₁.itemAlloc
  · have hid2 : id < tr₂.itemAlloc := hia ▸ hid
    obtain ⟨hl1, hb1, hloc1⟩ := hitems1 id hid
    obtain ⟨hl2, hb2, hloc2⟩ := hitems2 id hid2
    simp only [hid, hid2, ↓reduceIte, ← hl1.symm.trans hl2, ← hb1.symm.trans hb2,
      ← hloc1.symm.trans hloc2]
    by_cases hnd : tr₁.itemLeaf id < tr₁.nodeAlloc
    · obtain ⟨hli1, ha1⟩ := hmeta1 _ hnd
      obtain ⟨hli2, ha2⟩ := hmeta2 _ (hna ▸ hnd)
      have hli := hli1.symm.trans hli2
      by_cases hnz : tr₁.nodeLeafItem (tr₁.itemLeaf id) = id + 1
      · simp only [hli, (ha1 (by omega)).symm.trans (ha2 (by omega))]
      · have h1f : ¬(tr₁.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
            tr₁.nodeActive (tr₁.itemLeaf id) ≠ 0) := fun h => hnz h.1
        have h2f : ¬(tr₂.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
            tr₂.nodeActive (tr₁.itemLeaf id) ≠ 0) := fun h => hnz (hli.trans h.1)
        simp only [h1f, h2f, ↓reduceIte]
    · have h1f : ¬(tr₁.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
          tr₁.nodeActive (tr₁.itemLeaf id) ≠ 0) :=
        fun h => Nat.succ_ne_zero id (h.1.symm.trans (hz1 _ (Nat.not_lt.mp hnd)))
      have h2f : ¬(tr₂.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
          tr₂.nodeActive (tr₁.itemLeaf id) ≠ 0) :=
        fun h => Nat.succ_ne_zero id (h.1.symm.trans (hz2 _ (hna ▸ Nat.not_lt.mp hnd)))
      simp only [h1f, h2f, ↓reduceIte]
  · have hid2 : ¬id < tr₂.itemAlloc := hia ▸ hid
    simp only [hid, hid2, ↓reduceIte]

/-- Leaf check helper for `bufCheckSlot` (`d = ((rt, id), leaf)` with `id < qEp`,
`leaf < maxNodes`). -/
@[irreducible] private def bufCheckSlotLeafRtProg
    (d : (BufRt × ℕ) × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1.1
  let id ← pure d.1.2
  let leaf ← pure d.2
  let idxLI ← pure (4 * leaf + 2)
  let li ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxLI)
  let id1 ← pure (id + 1)
  if li = id1 then
    let idxAct ← pure (4 * leaf + 3)
    let act ← readPackedGenProg (((rt.base, rt.offMeta), (rt.gBits, rt.w)), idxAct)
    if act = 0 then
      pure (0, (0, 0))
    else
      bufReadItemPairRtProg (rt, id)
  else
    pure (0, (0, 0))

private theorem realizesBounded_bufCheckSlotLeafRt :
    RealizesBounded .exact bufCheckSlotLeafRtProg
      (WordEncoding.encode (α := (BufRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => d.1.1.Valid w ∧ d.1.2 < d.1.1.qEp ∧ d.2 < d.1.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufCheckSlotLeafRtProg
  have hcs : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  realize [realizesBounded_readPackedGen, realizesBounded_bufReadItemPairRt]
  all_goals
    rcases d with ⟨⟨rt, id⟩, leaf⟩
    obtain ⟨hv, hid, hleaf⟩ := h
    simp only [hcs] at *
    first
    | exact (rt_meta_slot_safe hv (by omega)).1
    | exact (rt_meta_slot_safe hv (by omega)).2
    | exact (rt_items_slot_safe hv (by omega)).1
    | exact hv
    | exact hid

private theorem rwConfined_bufCheckSlotLeafRt {w id leaf : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hid : id < rt.qEp) (hleaf : leaf < rt.maxNodes) :
    Memory.RWConfined (rt.metaSet ∪ rt.itemsSet) ∅ s (bufCheckSlotLeafRtProg ((rt, id), leaf)) := by
  unfold bufCheckSlotLeafRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen hv.hw_pos (show 4 * leaf + 2 < 6 * rt.maxNodes by omega)
      Set.subset_union_left) ?_
  rw [clientState_readPackedGen]
  refine Memory.RWConfined.ite (fun _ => ?_) (fun _ => Memory.RWConfined.pure _)
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen hv.hw_pos (show 4 * leaf + 3 < 6 * rt.maxNodes by omega)
      Set.subset_union_left) ?_
  rw [clientState_readPackedGen]
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) (fun _ => ?_)
  exact (rwConfined_bufReadItemPairRt hv hid).mono Set.subset_union_right Set.Subset.rfl

/-- In-bounds helper for `bufCheckSlot` (`d = (rt, id)` with `id < qEp`). -/
@[irreducible] private def bufCheckSlotInBoundsRtProg
    (d : BufRt × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1
  let id ← pure d.2
  let leaf ← readPackedGenProg (((rt.base, rt.offItems), (rt.gBits, rt.w)), id)
  let addrNA ← pure (rt.base + rt.hdrNA)
  let na ← Memory.read addrNA
  if leaf < na then
    bufCheckSlotLeafRtProg ((rt, id), leaf)
  else
    pure (0, (0, 0))

private theorem realizesBounded_bufCheckSlotInBoundsRt :
    RealizesBounded .exact bufCheckSlotInBoundsRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d s => d.1.Valid w ∧ d.2 < d.1.qEp ∧ s.mem (d.1.base + d.1.hdrNA) ≤ d.1.maxNodes)
      (fun _ _ => 0) := by
  unfold bufCheckSlotInBoundsRtProg
  have hcs_p : ∀ x s', (Memory.spec 0).clientState s' (readPackedGenProg x) = s' := fun _ _ => rfl
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize [realizesBounded_readPackedGen, realizesBounded_bufCheckSlotLeafRt]
  all_goals
    rcases d with ⟨rt, id⟩
    obtain ⟨hv, hid, hna_le⟩ := h
    simp only [hcs_p, hcs_r, hcr_r] at *
    first
    | exact hv.fits_hdrNA
    | exact (rt_items_slot_safe hv (by omega)).2
    | exact hv
    | exact hid
    | omega

private theorem rwConfined_bufCheckSlotInBoundsRt {w id : ℕ} {rt : BufRt} {s : Memory.State}
    (hv : rt.Valid w) (hid : id < rt.qEp) (hna_le : s.mem (rt.base + rt.hdrNA) ≤ rt.maxNodes) :
    Memory.RWConfined (rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s
      (bufCheckSlotInBoundsRtProg (rt, id)) := by
  unfold bufCheckSlotInBoundsRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  refine Memory.RWConfined.bind_same
    (rwConfined_readPackedGen hv.hw_pos (show id < 6 * rt.qEp + 6 by omega) Set.subset_union_right)
    ?_
  rw [clientState_readPackedGen]
  refine Memory.RWConfined.read_bind (Or.inl (Or.inl (Or.inl rfl)))
    (Memory.RWConfined.ite (fun hlt => ?_) (fun _ => Memory.RWConfined.pure _))
  exact (rwConfined_bufCheckSlotLeafRt hv hid (hlt.trans_le hna_le)).mono
    (fun _ (ha : _ ∈ rt.metaSet ∪ rt.itemsSet) => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    Set.Subset.rfl

/-- In-place `bufCheckSlot` (`d = (rt, id)`), returning `(0, (0, 0))` on `none` and `(1, (b, loc))`
on `some (b, loc)`. -/
@[irreducible] def bufCheckSlotRtProg (d : BufRt × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt := d.1
  let addrIA ← pure (rt.base + rt.hdrIA)
  let ia ← Memory.read addrIA
  if d.2 < ia then
    bufCheckSlotInBoundsRtProg (rt, d.2)
  else
    pure (0, (0, 0))

theorem realizesBounded_bufCheckSlotRt :
    RealizesBounded .exact bufCheckSlotRtProg
      (WordEncoding.encode (α := BufRt × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufRtCheckSlotPre
      (fun _ _ => 0) := by
  unfold bufCheckSlotRtProg
  have hcs_r : ∀ a s', (Memory.spec 0).clientState s' (Memory.read a) = s' := fun _ _ => rfl
  have hcr_r : ∀ a s', (Memory.spec 0).clientResult s' (Memory.read a) = s'.mem a := fun _ _ => rfl
  realize [realizesBounded_bufCheckSlotInBoundsRt]
  all_goals
    rcases d with ⟨rt, id⟩
    obtain ⟨hv, hna_le, hia_le⟩ := h
    simp only [hcs_r, hcr_r] at *
    first
    | exact hv.fits_hdrIA
    | exact hv
    | exact hna_le
    | omega

theorem bufCheckSlotRtProg_spec {w id : ℕ} {rt : BufRt} {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hrep : rt.MemRep tr s.mem)
    (hzero : ∀ u, tr.nodeAlloc ≤ u → tr.nodeLeafItem u = 0) :
    let prog := bufCheckSlotRtProg (rt, id)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match bufCheckSlot tr id with
       | none => (0, (0, 0))
       | some (b, loc) => (1, (b, loc))) ∧
    memoryCost prog s ≤ 12 ∧
    ValidProg w rt.endAddr s prog ∧
    Memory.RWConfined (rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s prog := by
  have hrw : Memory.RWConfined (rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet) ∅ s
      (bufCheckSlotRtProg (rt, id)) := by
    have haIA : rt.base + rt.hdrIA ∈ rt.hdrSet ∪ rt.metaSet ∪ rt.itemsSet :=
      Or.inl (Or.inl (Or.inr rfl))
    unfold bufCheckSlotRtProg
    simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
    refine Memory.RWConfined.read_bind haIA (Memory.RWConfined.ite (fun hid => ?_)
      (fun _ => Memory.RWConfined.pure _))
    rw [hrep.2.2.2.1] at hid
    exact rwConfined_bufCheckSlotInBoundsRt hv (hid.trans_le hrep.2.1) (hrep.2.2.1.symm ▸ hrep.1)
  obtain rfl := hv.hwEq
  have hw := hv.hw_pos
  have hm_seg := hv.meta_seg_le_end
  have hi_seg := rt.items_seg_le_end
  obtain ⟨hna_max, hia_le, hmem_na, hmem_ia, -, -, hrep_meta, hrep_items⟩ := hrep
  have hia := CostBoundedStep.memRead (w := rt.w) (F := rt.endAddr) hv.hdrIA_lt_end hmem_ia
  suffices hspec :
      (Memory.spec 0).clientState s (bufCheckSlotRtProg (rt, id)) = s ∧
      (Memory.spec 0).clientResult s (bufCheckSlotRtProg (rt, id)) =
        (match bufCheckSlot tr id with
         | none => (0, (0, 0))
         | some (b, loc) => (1, (b, loc))) ∧
      memoryCost (bufCheckSlotRtProg (rt, id)) s ≤ 12 ∧
      ValidProg rt.w rt.endAddr s (bufCheckSlotRtProg (rt, id)) from
    ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hrw⟩
  unfold bufCheckSlotRtProg bufCheckSlotInBoundsRtProg bufCheckSlotLeafRtProg
  simp only [pure_bind]
  by_cases hid : id < tr.itemAlloc
  · obtain ⟨hlf_r, hb_r, hloc_r⟩ := hrep_items id hid
    have hi_lf : id < 6 * rt.qEp + 6 := by omega
    have hlf := CostBoundedStep.readPackedGen hw hi_lf hi_seg hlf_r
    have hna := CostBoundedStep.memRead (w := rt.w) (F := rt.endAddr) hv.hdrNA_lt_end hmem_na
    by_cases hleaf : tr.itemLeaf id < tr.nodeAlloc
    · obtain ⟨hli, hact⟩ := hrep_meta _ hleaf
      have hm_li : 4 * tr.itemLeaf id + 2 < 6 * rt.maxNodes := by omega
      have hm_act : 4 * tr.itemLeaf id + 3 < 6 * rt.maxNodes := by omega
      have hrli := CostBoundedStep.readPackedGen hw hm_li hm_seg hli
      by_cases hli1 : tr.nodeLeafItem (tr.itemLeaf id) = id + 1
      · have hact_r := CostBoundedStep.readPackedGen hw hm_act hm_seg (hact (by omega))
        refine (hia.bind (.if_pos hid (hlf.bind (hna.bind (.if_pos hleaf (hrli.bind (.if_pos hli1
          (hact_r.bind (.ite (.mono (.pure s _))
            (bufReadItemPairRtProg_step hv (hid.trans_le hia_le) hb_r hloc_r)))))))))).toSpec ?_
        by_cases ha : tr.nodeActive (tr.itemLeaf id) = 0 <;>
          simp [bufCheckSlot, hid, hli1, ha]
      · refine (hia.bind (.if_pos hid (hlf.bind (hna.bind (.if_pos hleaf
          (hrli.bind (.if_neg hli1 (.pure s _)))))))).toSpec ?_
        simp [bufCheckSlot, hid, hli1]
    · exact (hia.bind (.if_pos hid (hlf.bind (hna.bind (.if_neg hleaf (.pure s _)))))).toSpec
        (by simp [bufCheckSlot, hid, hzero _ (Nat.not_lt.mp hleaf)])
  · exact (hia.bind (.if_neg hid (.pure s _))).toSpec (by simp [bufCheckSlot, hid])

theorem bufCheckSlotRtProg_framedTriple {w id : ℕ} {rt : BufRt}
    {tr : BufTrie} {s : Memory.State}
    (hv : rt.Valid w) (hfr : rt.inFrontier s.frontier) (hrep : rt.MemRep tr s.mem)
    (hzero : ∀ u, tr.nodeAlloc ≤ u → tr.nodeLeafItem u = 0) :
    Memory.FramedTriple w s (bufCheckSlotRtProg (rt, id)) 12 ∅ fun r t =>
      t = s ∧ r = (match bufCheckSlot tr id with
        | none => (0, (0, 0)) | some (b, loc) => (1, (b, loc))) := by
  obtain ⟨hst, hres, hmc, _, hrw⟩ := bufCheckSlotRtProg_spec hv hrep hzero (id := id)
  rw [framedTriple_iff_realization]
  exact ⟨rwConfined_readOnly_validHistory hrw fun a ha => lt_of_lt_of_le (hv.owned_lt_end a
      (ha.elim (fun h => Or.inl (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)) Or.inr)) hfr,
     hmc, hrw.modifies, hst, hres⟩

/-- Parameter-free `bufCheckSlot` (`d = (((cp, base), ep), id)`), returning `(0, (0, 0))` on
`none` and `(1, (b, loc))` on `some (b, loc)`. -/
@[irreducible] def bufCheckSlotGenProg (d : ((WhpCoreParams × ℕ) × ℕ) × ℕ) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let rt ← mkBufRtGenProg d.1
  bufCheckSlotRtProg (rt, d.2)

private theorem realizesBounded_bufCheckSlotGen :
    RealizesBounded .exact bufCheckSlotGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufReadGenPre
      (fun _ _ => 0) := by
  unfold bufCheckSlotGenProg
  exact realizesBounded_bufBindMkRt_of realizesBounded_bufCheckSlotRt
    fun _ _ _ _ _ _ ⟨c, U, V, _, n_max, tr, _, henv, hcp, hep, hrep, _⟩ => by
      obtain rfl := henv.2.2.1
      have hrep' := mkBufRt_memRep_iff.mp hrep
      exact ⟨c, U, V, n_max, henv, hcp, mkBufRt_valid henv hep,
        hrep'.2.2.1.symm ▸ hrep'.1, hrep'.2.2.2.1.symm ▸ hrep'.2.1⟩

theorem realizes_bufCheckSlotGen :
    Realizes .exact bufCheckSlotGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      BufReadGenPre
      (fun _ _ => 0) :=
  realizesBounded_bufCheckSlotGen.toRealizes

theorem bufCheckSlotGenProg_spec {c U V w n_max base ep id : ℕ}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hrep : BufTrieMemRep base c U V w n_max ep tr s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) tr mapFn) :
    let prog := bufCheckSlotGenProg (((mkWhpCoreParams c U V w n_max, base), ep), id)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (match bufCheckSlot tr id with
       | none => (0, (0, 0))
       | some (b, loc) => (1, (b, loc))) ∧
    memoryCost prog s ≤ 12 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  obtain ⟨hst, hres, hmc, hvp, -⟩ :=
    bufCheckSlotRtProg_spec (mkBufRt_valid henv hep) (mkBufRt_memRep_iff.mp hrep) hv.bounds.2.1
      (id := id)
  unfold bufCheckSlotGenProg
  exact bufBindMkRt_spec henv hep hst hres hmc hvp

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
