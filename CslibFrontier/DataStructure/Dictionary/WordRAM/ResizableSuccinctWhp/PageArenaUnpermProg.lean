/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaTickProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# In-Place Page-Arena Unpermutation (`PageArenaUnpermProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations. It implements the 4-stage in-place `PageUnpermState`
unpermutation operations atop `PageArenaTickProg`, certifying all programs with
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`. The
program definitions (`pageBeginUnpermBoundedProg`, `pageUnpermStepBoundedProg`,
`pageRunUnpermBatchProg`) are kept opaque outside this module. Concurrent `appendSlot` and
`popBackSlot` operations, `SlotIoProg`, `query`, and the top-level dictionary state live downstream.

1. `pageBeginUnpermBoundedProg` (cost `≤ 10` memory operations): refines
   `PageUnpermState.beginUnperm`.
2. `pageUnpermStepBoundedProg` (cost `≤ 100` memory operations): refines
   `PageUnpermState.unpermStep`.
3. `pageRunUnpermBatchProg` (cost `≤ 100 * fuel` memory operations): refines
   `iterSwaps PageUnpermState.unpermStep fuel`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageBeginUnpermBoundedProg`,
  `pageUnpermStepBoundedProg`, `pageRunUnpermBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageBeginUnperm`,
  `rwConfined_pageBeginUnpermBoundedProg`, `pageBeginUnpermBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageUnpermStep`,
  `rwConfined_pageUnpermStepBoundedProg`, `pageUnpermStepBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageRunUnpermBatch`,
  `rwConfined_pageRunUnpermBatchProg`, `pageRunUnpermBatchProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory

private theorem hdr_sub_owned {L : PageArenaLayout} : L.hdrSet ⊆ L.ownedSet :=
  fun _ ha => Or.inl (Or.inl (Or.inl ha))

private theorem fits_of_lt_32 {L : PageArenaLayout} (hv : L.Valid L.w) {k : ℕ}
    (hk : k < 32) : Fits L.w k :=
  (hk.trans_le (hv.hpgB.trans (Nat.le_mul_of_pos_left _ (by decide)))).trans hv.tailBounds.2.1

private theorem fits_of_lt_tail {L : PageArenaLayout} (hv : L.Valid L.w) {k : ℕ}
    (hk : k < 16 * L.pgB) : Fits L.w k :=
  hk.trans hv.tailBounds.2.1

/-- Write the 3-word clean-progress header tuple `(cleanPhase, cleanVp, cleanOff)` at
`hb + 0`, `hb + 1`, and `hb + 12`. -/
@[expose] def pageWriteCleanProg (hb ph cvp coff : ℕ) : Memory.Prog Unit :=
  pageWriteScalarTripleProg ((hb + 0, (hb + 1, hb + 12)), (ph, (cvp, coff)))

/-- Confine writes of `pageWriteCleanProg` to any set containing `L.hdrSet`. -/
theorem rwConfined_pageWriteCleanProg {L : PageArenaLayout} {ph cvp coff : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteCleanProg L.hdrBase ph cvp coff) :=
  have hh {k} (hk : k < 14) : L.hdrBase + k ∈ W := hW ⟨Nat.le_add_right _ _, by omega⟩
  rwConfined_pageWriteScalarTripleProg (hh (by decide)) (hh (by decide)) (hh (by decide))

private theorem extractPageUnperm_writeClean {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (ph cvp coff : ℕ) :
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + 0) ph) (L.hdrBase + 1) cvp) (L.hdrBase + 12) coff
    extractPageUnperm L m' = ⟨extractPagePair L mem, ph, cvp, coff⟩ := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hout {A : Set ℕ} (hA : Disjoint L.hdrSet A) {a : ℕ} (ha : a ∈ A) :
      Function.update (Function.update (Function.update mem (L.hdrBase + 0) ph)
        (L.hdrBase + 1) cvp) (L.hdrBase + 12) coff a = mem a := by
    have hno (k : ℕ) (hk : k < 14) : a ≠ L.hdrBase + k := fun heq =>
      Set.disjoint_right.mp hA ha (heq ▸ ⟨Nat.le_add_right _ _, by omega⟩)
    rw [Function.update_of_ne (hno 12 (by decide)), Function.update_of_ne (hno 1 (by decide)),
      Function.update_of_ne (hno 0 (by decide))]
  dsimp only
  rw [extractPageUnperm_of_clean hw
    (fun k hk1 hk2 => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)])
    (fun _ ha => hout hvL.hdisjHdrDir ha) (fun _ ha => hout hvL.hdisjHdrTail ha)]
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
    Function.update_of_ne (by omega), Function.update_self, Function.update_self]

/-- Framed postcondition over `S ⊇ L.hdrSet` for `pageWriteCleanProg`, preserving `arenaPairAt`. -/
theorem pageWriteClean_owned_framed {L : PageArenaLayout} {s : Memory.State}
    {S : Set ℕ} (hsub : L.hdrSet ⊆ S) {ph cvp coff c : ℕ} (hc : 3 ≤ c)
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hph : Fits L.w ph) (hcvp : Fits L.w cvp) (hcoff : Fits L.w coff) :
    let st := extractPagePair L s.mem
    Memory.FramedTriple L.w s (pageWriteCleanProg L.hdrBase ph cvp coff) c S
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨st, ph, cvp, coff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d :=
  have hh {k} (hk : k < 14) : L.hdrBase + k < s.frontier :=
    lt_of_lt_of_le (Nat.add_lt_add_left hk _) hfr.1
  have hm {k} (hk : k < 14) : L.hdrBase + k ∈ L.hdrSet := ⟨Nat.le_add_right _ _, by omega⟩
  (((pageWriteScalarTripleProg_framedTriple (hh (by decide)) (hh (by decide)) (hh (by decide))
    hph hcvp hcoff (hm (by decide)) (hm (by decide)) (hm (by decide))).wellFormed hwf).weaken hsub
    fun _ _ ⟨⟨hr, ht⟩, hwft⟩ hm => by
      subst ht
      exact ⟨hr, hwft, rfl, extractPageUnperm_writeClean hvL s.mem ph cvp coff, fun d hd =>
        arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) hfr hvL.hdisjHdrItem hm hd⟩).mono
    hc fun _ _ h => h

/-! ## In-Place Unpermutation (`beginUnperm`, `unpermStep`, `runUnpermBatch`) -/

/-- Begin in-place unpermutation once `cleanPhase = 0` and `virtLen false = 0`, refining
`PageUnpermState.beginUnperm` (`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 10` memory
operations). -/
def pageBeginUnpermBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let ph ← Memory.read (L.hdrBase + 0)
    let fp0 ← Memory.read (L.hdrBase + 3)
    let rc0 ← Memory.read (L.hdrBase + 5)
    let jk ← Memory.read (L.hdrBase + 9)
    if ph = 0 ∧ fp0 = 0 ∧ rc0 = 0 then
      pageWriteCleanProg L.hdrBase (if jk = 0 ∨ 4 ≤ jk then 2 else 1) 0 0
    else
      pure ()

theorem rwConfined_pageBeginUnpermBoundedProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hR : L.hdrSet ⊆ R) (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageBeginUnpermBoundedProg L) :=
  have hhR {k} (hk : k < 14) : L.hdrBase + k ∈ R := hR ⟨Nat.le_add_right _ _, by omega⟩
  Memory.RWConfined.read_bind (hhR (by decide)) (Memory.RWConfined.read_bind (hhR (by decide))
    (Memory.RWConfined.read_bind (hhR (by decide)) (Memory.RWConfined.read_bind (hhR (by decide))
      (Memory.RWConfined.ite (fun _ => rwConfined_pageWriteCleanProg hW)
        fun _ => Memory.RWConfined.pure _))))

theorem realizesBounded_pageBeginUnperm :
    RealizesBounded .exact pageBeginUnpermBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageWriteScalarTriple]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hfr.1
    have := hmem.frontier_fits
    dsimp only [Fits] at *
    omega

theorem pageBeginUnpermBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hps : 0 < (extractPagePair L s.mem).pageSize) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageBeginUnpermBoundedProg L) 10 L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = u.beginUnperm ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = arenaPairAt L s.mem d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hvl0 : s.mem (L.hdrBase + 3) = 0 ∧ s.mem (L.hdrBase + 5) = 0 ↔
      u.st.virtLen false = 0 := by
    change _ ↔ s.mem (L.hdrBase + 3) * u.st.pageSize + s.mem (L.hdrBase + 5) = 0
    exact ⟨fun ⟨h1, h2⟩ => by simp [h1, h2], fun hsum =>
      ⟨(Nat.mul_eq_zero.mp (by omega : s.mem (L.hdrBase + 3) * u.st.pageSize = 0)).resolve_right
        hps.ne', by omega⟩⟩
  unfold pageBeginUnpermBoundedProg
  rw [PageUnpermState.beginUnperm_def]
  dsimp only
  by_cases hc : s.mem (L.hdrBase + 0) = 0 ∧ s.mem (L.hdrBase + 3) = 0 ∧
      s.mem (L.hdrBase + 5) = 0
  · have hc' : u.cleanPhase = 0 ∧ u.st.virtLen false = 0 := ⟨hc.1, hvl0.mp hc.2⟩
    have hj_iff : (s.mem (L.hdrBase + 9) = 0 ∨ 4 ≤ s.mem (L.hdrBase + 9)) ↔ u.st.job = .idle :=
      (decodePageJob_eq_idle_iff _ _ _).symm
    rw [ite_eq_left hc']
    refine (?_ : Memory.FramedTriple L.w s _ (1 + (1 + (1 + (1 + 3)))) L.hdrSet _).mono
      (by decide) fun _ _ h => h
    iterate 4 framed_triple_step
    rw [ite_eq_left hc]
    exact (pageWriteClean_owned_framed Set.Subset.rfl le_rfl hwf hvL hfr
      (fits_of_lt_32 hvL (by split_ifs <;> decide))
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mono le_rfl
      fun _ _ ⟨hr, hwft, hft, hut, har⟩ => ⟨hr, hwft, hft, by
        rw [hut]
        simp [u, extractPageUnperm, hj_iff], har⟩
  · rw [ite_eq_right (fun ⟨h1, h2⟩ => hc ⟨h1, hvl0.mpr h2⟩)]
    framed_walk [ite_eq_right hc]
    exact ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩

private def pageUnpermPhase1Prog : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, cvp) => do
    let jk ← Memory.read (L.hdrBase + 9)
    if jk = 0 ∨ 4 ≤ jk then do
      let q1 ← Memory.read (L.hdrBase + 4)
      pageWriteCleanProg L.hdrBase 2 (min cvp q1) 0
    else do
      pageTickBoundedProg L
      let q1 ← Memory.read (L.hdrBase + 4)
      pageWriteCleanProg L.hdrBase 1 (min cvp q1) 0

private theorem rwConfined_pageUnpermPhase1Prog {L : PageArenaLayout} {cvp : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermPhase1Prog (L, cvp)) :=
  have hcW {ph v s'} := rwConfined_pageWriteCleanProg (L := L) (ph := ph) (cvp := v) (coff := 0)
    (R := R) (s := s') (hdr_sub_owned.trans hW)
  have hmR := Set.subset_union_left.trans hR
  Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide))
    (Memory.RWConfined.ite
      (fun _ => Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide)) hcW)
      fun _ => Memory.RWConfined.bind_same (rwConfined_pageTickBoundedProg hw hR hW)
        (Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide)) hcW))

private theorem realizesBounded_pageUnpermPhase1 :
    RealizesBounded .exact pageUnpermPhase1Prog
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageTick, realizesBounded_pageWriteScalarTriple] cases ⟨L, cvp⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hfr.1
    have := hmem.frontier_fits
    have hf1 := (rwConfined_pageTickBoundedProg (L := L) (hv.hwEq ▸ hv.hw_pos)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0) (s := s)
    simp only [Fits, hf1] at *
    omega

private theorem pageUnpermPhase1Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp1 : (extractPageUnperm L s.mem).cleanPhase = 1) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase1Prog (L, u.cleanVp)) 85 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hmin_w (q : ℕ) : Fits L.w (min u.cleanVp q) :=
    lt_of_le_of_lt (min_le_left _ _) (hwf.mem_fits _)
  unfold pageUnpermPhase1Prog
  rw [PageUnpermState.unpermStep_def, ite_eq_left hp1]
  refine (Memory.FramedTriple.read_bind (c := 84) (by omega) ?_).mono (by decide) fun _ _ h => h
  by_cases hid : u.st.job = .idle
  · rw [ite_eq_left ((decodePageJob_eq_idle_iff _ _ _).mp hid), ite_eq_left hid]
    refine (?_ : Memory.FramedTriple L.w s _ (1 + 83) L.ownedSet _).mono (by decide) fun _ _ h => h
    framed_triple_step
    exact pageWriteClean_owned_framed hdr_sub_owned (by decide) hwf hvL hfr
      (fits_of_lt_32 hvL (by decide)) (hmin_w _) (Nat.two_pow_pos _)
  · rw [ite_eq_right (mt (decodePageJob_eq_idle_iff _ _ _).mpr hid), ite_eq_right hid]
    have hwb := hi.wb_boundary (Or.inl (by omega))
    refine (pageTickBoundedProg_framedTriple hwf hvL hfr hwb.valid hwb.jobValid hps hti).call
      (c₂ := 4) Set.Subset.rfl fun _ t₁ ⟨_, hwft1, hfrt1, hut1, har1⟩ _ => ?_
    refine Memory.FramedTriple.read_bind (c := 3) (hfrt1 ▸ (by omega : L.hdrBase + 4 < s.frontier))
      ((pageWriteClean_owned_framed hdr_sub_owned le_rfl hwft1 hvL (hfrt1 ▸ hfr)
        (fits_of_lt_32 hvL (by decide)) (hmin_w _) (Nat.two_pow_pos _)).mono le_rfl
        fun _ _ ⟨hr2, hwft2, hft2, hut2, har2⟩ => ⟨hr2, hwft2, hft2.trans hfrt1, by
          have ht1_st : extractPagePair L t₁.mem = u.st.tick.1 := congrArg PageUnpermState.st hut1
          rw [hut2, ht1_st, show t₁.mem (L.hdrBase + 4) = u.st.tick.1.fullPages true from
            congrArg (fun x => x.st.fullPages true) hut1],
          fun d hd => (har2 d hd).trans (har1 d hd)⟩)

private def pageUnpermPhase2WorkProg : PageArenaLayout × (ℕ × ℕ × ℕ) → Memory.Prog Unit
  | (L, (cvp, coff, pCur)) =>
    if pCur < L.maxPages ∧ pCur < L.nCap / L.pgB then
      if coff < L.pgB then do
        pageSwapPhysProg (L, (pCur * L.pgB + coff, cvp * L.pgB + coff))
        pageWriteCleanProg L.hdrBase 2 cvp (coff + 1)
      else do
        pageSwapPhysPagesDirProg (L, (pCur, cvp))
        pageMaybeStartJobProg L
        let jk' ← Memory.read (L.hdrBase + 9)
        let q1' ← Memory.read (L.hdrBase + 4)
        pageWriteCleanProg L.hdrBase (if jk' = 0 ∨ 4 ≤ jk' then 2 else 1) (min (cvp + 1) q1') 0
    else
      pure ()

private theorem rwConfined_pageUnpermPhase2WorkProg {L : PageArenaLayout} {cvp coff pCur : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermPhase2WorkProg (L, (cvp, coff, pCur))) :=
  have hmR := Set.subset_union_left.trans hR
  have hcW {v₁ v₂ v₃ st} := rwConfined_pageWriteCleanProg (L := L) (ph := v₁) (cvp := v₂)
    (coff := v₃) (R := R) (s := st) (hdr_sub_owned.trans hW)
  Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
    (fun _ => Memory.RWConfined.bind_same
      (rwConfined_pageSwapPhysProg hw (Set.subset_union_right.trans hR)
        (Set.subset_union_right.trans hW)) hcW)
    (fun _ => Memory.RWConfined.bind_same
      (rwConfined_pageSwapPhysPagesDirProg hw (fun _ ha => hR (Or.inl (Or.inl (Or.inr ha))))
        (fun _ ha => hW (Or.inl (Or.inl (Or.inr ha)))))
      (Memory.RWConfined.bind_same
        (rwConfined_pageMaybeStartJobProg hw (fun _ ha => hR (Or.inl (Or.inl ha)))
          (hdr_sub_owned.trans hW))
        (Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide))
          (Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide)) hcW)))))
    fun _ => Memory.RWConfined.pure _

private theorem realizesBounded_pageUnpermPhase2Work :
    RealizesBounded .exact pageUnpermPhase2WorkProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, cvp, _, _) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ cvp < L.maxPages ∧ cvp < L.nCap / L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageSwapPhys, realizesBounded_pageSwapPhysPagesDir,
    realizesBounded_pageMaybeStartJob, realizesBounded_pageWriteScalarTriple]
    cases ⟨L, cvp, coff, pCur⟩
  all_goals
    obtain ⟨hv, hfr, hcvp_mp, hcvp_div⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have := (Nat.div_le_self L.nCap L.pgB).trans_lt hv.hnCapFit
    have hw := hv.hwEq ▸ hv.hw_pos
    have hms_fr (s') := (rwConfined_pageMaybeStartJobProg (L := L) (s := s') hw
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hspd_fr (s') := (rwConfined_pageSwapPhysPagesDirProg (L := L) (p₁ := pCur) (p₂ := cvp)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hsp_fr (p₁ p₂ s') := (rwConfined_pageSwapPhysProg (L := L) (p₁ := p₁) (p₂ := p₂)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, hms_fr, hspd_fr, hsp_fr] at *
    first
      | exact hfr
      | omega
      | stride_omega

private def pageUnpermPhase2Prog : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (cvp, coff)) => do
    let q1 ← Memory.read (L.hdrBase + 4)
    if coff = 0 ∧ q1 ≤ cvp then
      pageWriteCleanProg L.hdrBase 3 0 0
    else if cvp < L.maxPages ∧ cvp < L.nCap / L.pgB then do
      let pCur ← pageReadPageOfProg (L, (1, cvp))
      if coff = 0 ∧ pCur = cvp then
        pageWriteCleanProg L.hdrBase 2 (cvp + 1) 0
      else
        pageUnpermPhase2WorkProg (L, (cvp, coff, pCur))
    else
      pure ()

private theorem rwConfined_pageUnpermPhase2Prog {L : PageArenaLayout} {cvp coff : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermPhase2Prog (L, (cvp, coff))) :=
  have hcW {v₁ v₂ v₃ st} := rwConfined_pageWriteCleanProg (L := L) (ph := v₁) (cvp := v₂)
    (coff := v₃) (R := R) (s := st) (hdr_sub_owned.trans hW)
  Memory.RWConfined.read_bind (hdr_mem_of_meta_sub (Set.subset_union_left.trans hR) (by decide))
    (Memory.RWConfined.ite (fun _ => hcW) fun _ =>
      Memory.RWConfined.ite (fun _ =>
        Memory.RWConfined.bind_same
          ((rwConfined_pageReadPageOfProg hw (fun _ ha => hR (Or.inl (Or.inl (Or.inr ha))))).mono
            Set.Subset.rfl (Set.empty_subset _))
          ((clientState_pageReadPageOfProg ..).symm ▸
            Memory.RWConfined.ite (fun _ => hcW) fun _ =>
              rwConfined_pageUnpermPhase2WorkProg hw hR hW))
        fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageUnpermPhase2 :
    RealizesBounded .exact pageUnpermPhase2Prog
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadPageOf, realizesBounded_pageWriteScalarTriple,
    realizesBounded_pageUnpermPhase2Work]
  all_goals
    rcases d with ⟨L, cvp, coff⟩
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have := (Nat.div_le_self L.nCap L.pgB).trans_lt hv.hnCapFit
    dsimp only [Fits] at *
    try rw [clientState_pageReadPageOfProg] at *
    first | exact hv | exact hfr | assumption | omega

private theorem pageUnpermPhase2_slotBounds {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hvL : L.Valid L.w) (hv : (extractPagePair L mem).Valid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {cvp off : ℕ} (hcvp : cvp < (extractPagePair L mem).fullPages true) (hoff : off < L.pgB) :
    let st := extractPagePair L mem
    cvp < L.maxPages ∧ st.pageOf true cvp < L.maxPages ∧
    st.pageOf true cvp * L.pgB + off < L.nCap ∧ cvp * L.pgB + off < L.nCap ∧
    cvp < L.nCap / L.pgB ∧ st.pageOf true cvp < L.nCap / L.pgB := by
  set st := extractPagePair L mem
  have hB := hvL.pgB_pos
  have htp2 : st.totalPages + 2 ≤ L.maxPages := totalPages_add_two_le hvL hps hti
  have htp_eq : st.totalPages = st.fullPages false + st.fullPages true := rfl
  have hpcur := hv.page_lt true cvp hcvp
  have hti_eq := hps ▸ st.totalItems_eq
  have h1 : (st.pageOf true cvp + 1) * L.pgB ≤ st.totalPages * L.pgB := by stride_omega
  have h2 : (cvp + 1) * L.pgB ≤ st.totalPages * L.pgB := by stride_omega
  exact ⟨by omega, by omega, by stride_omega, by stride_omega,
    (Nat.le_div_iff_mul_le hB).mpr (by stride_omega),
    (Nat.le_div_iff_mul_le hB).mpr (by stride_omega)⟩

private theorem pageUnpermPhase2_swap_clean_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {p1 p2 coff' : ℕ} (hp1_lt : p1 < L.nCap) (hp2_lt : p2 < L.nCap)
    (hcvp_w : Fits L.w (extractPageUnperm L s.mem).cleanVp) (hcoff_w : Fits L.w coff') :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (do
      pageSwapPhysProg (L, (p1, p2))
      pageWriteCleanProg L.hdrBase 2 u.cleanVp coff') 27 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st, 2, u.cleanVp, coff'⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d =
          applySwaps [⟨p1, p2⟩] (arenaPairAt L s.mem) d := by
  set u := extractPageUnperm L s.mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  refine ((pageSwapPhysProg_framedTriple hwf hvL hfr Set.subset_union_right).call (c₂ := 3)
    Set.Subset.rfl fun _ t₁ ⟨_, hwft1, ht1⟩ _ => ?_).mono (by decide) fun _ _ h => h
  have hfrt1 : t₁.frontier = s.frontier := ht1 ▸
    (rwConfined_pageSwapPhysProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
  exact (pageWriteClean_owned_framed hdr_sub_owned le_rfl hwft1 hvL (hfrt1 ▸ hfr)
    (fits_of_lt_32 hvL (by decide)) hcvp_w hcoff_w).mono le_rfl
    fun _ _ ⟨hr2, hwft2, hft2, hut2, har2⟩ => ⟨hr2, hwft2, hft2.trans hfrt1,
      hut2.trans (congrArg (fun st => (⟨st, 2, u.cleanVp, coff'⟩ : PageUnpermState))
        (ht1 ▸ congrArg PageUnpermState.st (extractPageUnperm_of_modifies_disjoint hw hfr
          hvL.disjoint_item_meta
          (rwConfined_pageSwapPhysProg hw Set.Subset.rfl Set.Subset.rfl).modifies))),
      fun d hd => by
        rw [har2 d hd, ht1, arenaPairAt_pageSwapPhysProg hw _ hp1_lt hp2_lt, applySwaps_cons,
          applySwaps_nil]⟩

private theorem ownerVp_lt_maxPages {L : PageArenaLayout} {st : PagePairState} {p : ℕ}
    (hv : st.Valid) (hp : p < st.totalPages) (htp : st.totalPages ≤ L.maxPages) :
    st.ownerVp p < L.maxPages := by
  have hpo := (hv.pageOf_owner _ hp).1
  have htot : st.totalPages = st.fullPages false + st.fullPages true := rfl
  cases hs : st.ownerSide p <;> rw [hs] at hpo <;> omega

private theorem pageUnpermPhase2WorkProg_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp2 : (extractPageUnperm L s.mem).cleanPhase = 2)
    (hvp_lt : (extractPageUnperm L s.mem).cleanVp < (extractPagePair L s.mem).fullPages true)
    (hne : (extractPageUnperm L s.mem).cleanOff = 0 →
      (extractPagePair L s.mem).pageOf true (extractPageUnperm L s.mem).cleanVp ≠
        (extractPageUnperm L s.mem).cleanVp) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s
      (pageUnpermPhase2WorkProg (L, (u.cleanVp, u.cleanOff, u.st.pageOf true u.cleanVp)))
      54 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hB := hvL.pgB_pos
  have hps' : u.st.pageSize = L.pgB := hps
  have hvp_lt' : u.cleanVp < u.st.fullPages true := hvp_lt
  have hne' : u.cleanOff = 0 → u.st.pageOf true u.cleanVp ≠ u.cleanVp := hne
  obtain ⟨hcvp_lt, hpcur_lt, _, _, _, hpcur_div⟩ :=
    pageUnpermPhase2_slotBounds hvL hi.valid hps hti hvp_lt (off := 0) hB
  dsimp only [pageUnpermPhase2WorkProg]
  rw [ite_eq_left ⟨hpcur_lt, hpcur_div⟩, PageUnpermState.unpermStep_def]
  dsimp only
  rw [ite_eq_right (by omega : u.cleanPhase ≠ 1), ite_eq_left hp2]
  by_cases hlt : u.cleanOff < L.pgB
  · obtain ⟨_, _, hp1_lt, hp2_lt, _, _⟩ :=
      pageUnpermPhase2_slotBounds hvL hi.valid hps hti hvp_lt hlt
    have hsw := (pageUnpermPhase2_swap_clean_framed (coff' := u.cleanOff + 1) hwf hvL hfr hp1_lt
      hp2_lt (hvL.hwEq ▸ (hcvp_lt.trans_le (by omega)).trans hvL.dirBounds.2.1)
      (fits_of_lt_tail hvL (by omega))).mono (c' := 54) (by decide) fun _ _ h => h
    by_cases hco : u.cleanOff = 0
    · rw [ite_eq_left hlt, ite_eq_left hco, ite_eq_right (Nat.not_le_of_gt hvp_lt'),
        ite_eq_right (hne' hco), hps', hco]
      rwa [hco] at hsw
    · rw [ite_eq_left hlt, ite_eq_right hco, ite_eq_left (hps' ▸ hlt), hps']
      exact hsw
  · have htp2 := totalPages_add_two_le hvL hps hti
    set st_ms := (u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp).maybeStartJob
    rw [ite_eq_right hlt, ite_eq_right (by omega : u.cleanOff ≠ 0), ite_eq_right (hps' ▸ hlt)]
    refine ((pageSwapPhysPagesDirProg_framedTriple hwf hvL hfr hpcur_lt hcvp_lt
      (ownerVp_lt_maxPages (L := L) hi.valid (hi.valid.page_lt true u.cleanVp hvp_lt) (by omega))
      (ownerVp_lt_maxPages (L := L) hi.valid (lt_of_lt_of_le hvp_lt (Nat.le_add_left _ _))
        (by omega))).call (c₂ := 19) (fun _ ha => Or.inl (Or.inl (Or.inr ha)))
      fun _ t₁ ⟨_, hwft1, hfrt1, hut1⟩ hm1 => ?_).mono (by decide) fun _ _ h => h
    have hst1 : extractPagePair L t₁.mem =
        u.st.swapPhysPages (u.st.pageOf true u.cleanVp) u.cleanVp :=
      congrArg PageUnpermState.st hut1
    refine ((pageMaybeStartJobProg_framedTriple hwft1 hvL (hfrt1 ▸ hfr)
      (fun side => hst1 ▸ hps ▸ hi.valid.tailCount_lt side) (hst1 ▸ hps)
      (hst1 ▸ (show (extractPagePair L s.mem).totalPages < L.maxPages by omega))).call (c₂ := 5)
      hdr_sub_owned fun _ t₂ ⟨_, hwft2, hfrt2, hut2⟩ hm2 => ?_).mono (by decide) fun _ _ h => h
    have hhdr2 := (hfrt2 ▸ hfrt1 ▸ hfr).1
    have hst2 : extractPagePair L t₂.mem = st_ms :=
      (congrArg PageUnpermState.st hut2).trans (congrArg PagePairState.maybeStartJob hst1)
    have hj_iff := (show decodePageJob (t₂.mem (L.hdrBase + 9)) (t₂.mem (L.hdrBase + 10))
      (t₂.mem (L.hdrBase + 11)) = st_ms.job from hst2 ▸ rfl) ▸
      (decodePageJob_eq_idle_iff _ _ _).symm
    refine (?_ : Memory.FramedTriple L.w t₂ _ (1 + (1 + 3)) L.ownedSet _).mono (by decide)
      fun _ _ h => h
    iterate 2 framed_triple_step
    exact (pageWriteClean_owned_framed hdr_sub_owned le_rfl hwft2 hvL (hfrt2 ▸ hfrt1 ▸ hfr)
      (fits_of_lt_32 hvL (by split_ifs <;> decide))
      (hvL.hwEq ▸ (min_le_left _ _).trans_lt
        ((by omega : u.cleanVp + 1 < 4 * L.maxPages).trans hvL.dirBounds.2.1))
      (Nat.two_pow_pos _)).mono le_rfl fun _ _ ⟨hr3, hwft3, hft3, hut3, har3⟩ =>
      ⟨hr3, hwft3, hft3.trans (hfrt2.trans hfrt1), by
        rw [hut3, hst2, show t₂.mem (L.hdrBase + 4) = st_ms.fullPages true from
          congrArg (fun x => x.fullPages true) hst2]
        simp [hj_iff],
        fun d hd => by
          rw [har3 d hd, arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.hdisjHdrItem
            hm2 hd, arenaPairAt_of_modifies_disjoint hw hfr hvL.disjoint_item_meta.symm
            (hm1.mono fun _ ha => Or.inl (Or.inr ha)) hd]
          rfl⟩

private theorem pageUnpermPhase2Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp2 : (extractPageUnperm L s.mem).cleanPhase = 2) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase2Prog (L, (u.cleanVp, u.cleanOff))) 57 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  unfold pageUnpermPhase2Prog
  refine (Memory.FramedTriple.read_bind (c := 56) (by omega) ?_).mono (by decide) fun _ _ h => h
  change Memory.FramedTriple L.w s
    (if u.cleanOff = 0 ∧ u.st.fullPages true ≤ u.cleanVp then _ else _) 56 L.ownedSet _
  by_cases hdone : u.cleanOff = 0 ∧ u.st.fullPages true ≤ u.cleanVp
  · rw [ite_eq_left hdone, PageUnpermState.unpermStep_def]
    dsimp only
    rw [ite_eq_right (by omega : u.cleanPhase ≠ 1), ite_eq_left hp2, ite_eq_left hdone.1,
      ite_eq_left hdone.2]
    exact pageWriteClean_owned_framed hdr_sub_owned (by decide) hwf hvL hfr
      (fits_of_lt_32 hvL (by decide)) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  · have hvp_lt : u.cleanVp < u.st.fullPages true :=
      if hco : u.cleanOff = 0 then Nat.lt_of_not_ge fun h => hdone ⟨hco, h⟩
      else (hi.phase2_pos hp2 (Nat.pos_of_ne_zero hco)).1
    obtain ⟨hcvp_lt, _, _, _, hcvp_div, _⟩ :=
      pageUnpermPhase2_slotBounds hvL hi.valid hps hti hvp_lt (off := 0) hvL.pgB_pos
    rw [ite_eq_right hdone, ite_eq_left ⟨hcvp_lt, hcvp_div⟩]
    refine ((pageReadPageOfProg_framedTriple hvL hfr true (vp := u.cleanVp)).call_eq (c₂ := 54)
      (Set.empty_subset _) ?_).mono (by decide) fun _ _ h => h
    change Memory.FramedTriple L.w s (if u.cleanOff = 0 ∧ u.st.pageOf true u.cleanVp = u.cleanVp
      then _ else _) 54 L.ownedSet _
    by_cases hpeq : u.cleanOff = 0 ∧ u.st.pageOf true u.cleanVp = u.cleanVp
    · rw [ite_eq_left hpeq, PageUnpermState.unpermStep_def]
      dsimp only
      rw [ite_eq_right (by omega : u.cleanPhase ≠ 1), ite_eq_left hp2, ite_eq_left hpeq.1,
        ite_eq_right (Nat.not_le_of_gt hvp_lt), ite_eq_left hpeq.2]
      exact pageWriteClean_owned_framed hdr_sub_owned (by decide) hwf hvL hfr
        (fits_of_lt_32 hvL (by decide))
        (hvL.hwEq ▸ (by omega : u.cleanVp + 1 ≤ 4 * L.maxPages).trans_lt hvL.dirBounds.2.1)
        (Nat.two_pow_pos _)
    · rw [ite_eq_right hpeq]
      exact pageUnpermPhase2WorkProg_framed hwf hvL hfr hi hps hti hp2 hvp_lt
        fun h0 h1 => hpeq ⟨h0, h1⟩

private def pageUnpermPhase3Prog : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, cvp) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let r1 ← Memory.read (L.hdrBase + 6)
    if r1 ≤ cvp then
      pageWriteCleanProg L.hdrBase 4 cvp 0
    else if fp.1 ≤ L.nCap / L.pgB ∧ fp.2 ≤ L.nCap / L.pgB - fp.1 ∧
        cvp ≤ L.nCap - (fp.1 + fp.2) * L.pgB then do
      let p₁ ← pageTailPhysBoundedProg (L, (1, cvp))
      let p₂ := (fp.1 + fp.2) * L.pgB + cvp
      if p₁ < L.nCap ∧ p₂ < L.nCap then do
        pageSwapTailSlotsProg (L, (p₁, p₂))
        pageWriteCleanProg L.hdrBase 3 (cvp + 1) 0
      else
        pure ()
    else
      pure ()

private theorem rwConfined_pageUnpermPhase3Prog {L : PageArenaLayout} {cvp : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermPhase3Prog (L, cvp)) :=
  have hcW {v₁ v₂ st} := rwConfined_pageWriteCleanProg (L := L) (ph := v₁) (cvp := v₂) (coff := 0)
    (R := R) (s := st) (hdr_sub_owned.trans hW)
  have hti {S} (hS : L.ownedSet ⊆ S) : L.tailSet ∪ L.itemSet ⊆ S :=
    Set.union_subset (fun _ h => hS (Or.inl (Or.inr h))) (Set.subset_union_right.trans hS)
  have htp := rwConfined_pageTailPhysBoundedProg (L := L) (sb := 1) (t := cvp) (s := s) hw
    (Set.subset_union_left.trans hR)
  have hmR := Set.subset_union_left.trans hR
  rwConfined_readHdrPair_bind hmR (by decide) (by decide)
    (Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide))
      (Memory.RWConfined.ite (fun _ => hcW) fun _ => Memory.RWConfined.ite (fun _ =>
        Memory.RWConfined.bind_same (htp.mono Set.Subset.rfl (Set.empty_subset _))
          (htp.clientState_eq_of_empty.symm ▸ Memory.RWConfined.ite
            (fun _ => Memory.RWConfined.bind_same
              (rwConfined_pageSwapTailSlotsProg hw (hti hR) (hti hW)) hcW)
            fun _ => Memory.RWConfined.pure _)) fun _ => Memory.RWConfined.pure _))

private theorem realizesBounded_pageUnpermPhase3 :
    RealizesBounded .exact pageUnpermPhase3Prog
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTailPhys,
    realizesBounded_pageSwapTailSlots, realizesBounded_pageWriteScalarTriple] cases ⟨L, cvp⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have := (Nat.div_le_self L.nCap L.pgB).trans_lt hv.hnCapFit
    have hw := hv.hwEq ▸ hv.hw_pos
    have hsw_fr (p₁ p₂ s') := (rwConfined_pageSwapTailSlotsProg (L := L) (p₁ := p₁) (p₂ := p₂)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have htp_fr := (rwConfined_pageTailPhysBoundedProg (L := L) (sb := 1) (t := cvp) (s := s) hw
      Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, clientState_pageReadScalarPairProg, clientResult_pageReadScalarPairProg,
      hsw_fr, htp_fr] at *
    first
      | exact hfr
      | omega
      | (have : (s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap := by stride_omega
         omega)

/-- Derive the header-level `nCap` partition guards from `pageSize` and `totalItems ≤ L.nCap`. -/
theorem hdr_nCap_guards {L : PageArenaLayout} {mem : ℕ → ℕ}
    (hB : 0 < L.pgB) (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap) :
    (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB + mem (L.hdrBase + 5) +
      mem (L.hdrBase + 6) = (extractPagePair L mem).totalItems ∧
    (mem (L.hdrBase + 3) ≤ L.nCap / L.pgB ∧
      mem (L.hdrBase + 4) ≤ L.nCap / L.pgB - mem (L.hdrBase + 3)) ∧
    (mem (L.hdrBase + 5) ≤ L.nCap - (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB ∧
      mem (L.hdrBase + 6) ≤ L.nCap - (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB -
        mem (L.hdrBase + 5)) := by
  have htot : (extractPagePair L mem).totalItems =
      (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB + mem (L.hdrBase + 5) +
        mem (L.hdrBase + 6) := hps ▸ (extractPagePair L mem).totalItems_eq
  have hle := (Nat.le_div_iff_mul_le hB).mpr (by omega :
    (mem (L.hdrBase + 3) + mem (L.hdrBase + 4)) * L.pgB ≤ L.nCap)
  exact ⟨htot.symm, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem pageUnpermPhase3Prog_framed {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    (hp3 : (extractPageUnperm L s.mem).cleanPhase = 3) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermPhase3Prog (L, u.cleanVp)) 57 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hB := hvL.pgB_pos
  unfold pageUnpermPhase3Prog
  rw [PageUnpermState.unpermStep_def, ite_eq_right (by omega : u.cleanPhase ≠ 1),
    ite_eq_right (by omega : u.cleanPhase ≠ 2), ite_eq_left hp3]
  refine ((pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega)
    (by omega)).call_eq (c₂ := 55) (Set.empty_subset _) (Memory.FramedTriple.read_bind (c := 54)
      (by omega) ?_)).mono (by decide) fun _ _ h => h
  dsimp only
  change Memory.FramedTriple L.w s
    (if u.st.tailCount true ≤ u.cleanVp then _ else _) 54 L.ownedSet _
  by_cases hdone : u.st.tailCount true ≤ u.cleanVp
  · rw [ite_eq_left hdone, ite_eq_left hdone]
    exact pageWriteClean_owned_framed hdr_sub_owned (by decide) hwf hvL hfr
      (fits_of_lt_32 hvL (by decide)) (hwf.mem_fits (L.hdrBase + 1)) (Nat.two_pow_pos _)
  · obtain ⟨_, hfp_le, _⟩ := hdr_nCap_guards hB hps hti
    obtain ⟨hf0, ht0⟩ := hi.src_empty (by omega)
    have hlt := Nat.lt_of_not_ge hdone
    have hp1_hi := hi.valid.tail_lt true u.cleanVp hlt
    have hps' : u.st.pageSize = L.pgB := hps
    have hti' : u.st.totalItems ≤ L.nCap := hti
    have htot_eq : s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) = u.st.totalPages := rfl
    have hp2_hi : u.st.totalPages * L.pgB + u.cleanVp < u.st.totalItems := by
      have := hps' ▸ u.st.totalItems_eq
      omega
    rw [ite_eq_right hdone, ite_eq_right hdone, ite_eq_left ⟨hfp_le.1, hfp_le.2, by
      rw [htot_eq]
      omega⟩]
    refine ((pageTailPhysBoundedProg_framedTriple hvL hfr hi.valid hps hti true hlt).call_eq
      (c₂ := 47) (Set.empty_subset _) ?_).mono (by decide) fun _ _ h => h
    rw [htot_eq, ite_eq_left ⟨hp1_hi.trans_le hti, hp2_hi.trans_le hti⟩]
    refine ((pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps
      (hp1_hi.trans_le hti) (hp2_hi.trans_le hti)
      (hps' ▸ (hi.valid.tail_owner _ (denseOfCirc_ge _ _ _) hp1_hi).1)
      (hps' ▸ (hi.valid.tail_owner _ (hps'.symm ▸ Nat.le_add_right _ _) hp2_hi).1)).call
      (c₂ := 3) (fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr)
      fun _ t₁ ⟨_, hwft1, hfrt1, hut1, har1⟩ _ => ?_).mono (by decide) fun _ _ h => h
    have hp2_eq : u.st.totalPages * L.pgB + u.cleanVp =
        u.st.fullPages true * u.st.pageSize + u.cleanVp :=
      show (u.st.fullPages false + u.st.fullPages true) * L.pgB + u.cleanVp = _ by
        rw [hf0, Nat.zero_add, hps']
    exact (pageWriteClean_owned_framed hdr_sub_owned le_rfl hwft1 hvL (hfrt1 ▸ hfr)
      (fits_of_lt_32 hvL (by decide)) (fits_of_lt_tail hvL
        ((Nat.succ_le_of_lt hlt).trans_lt ((hps' ▸ hi.valid.tailCount_lt true).trans (by omega))))
      (Nat.two_pow_pos _)).mono le_rfl fun _ _ ⟨hr2, hwft2, hft2, hut2, har2⟩ =>
      ⟨hr2, hwft2, hft2.trans hfrt1, by
        have ht1_st : extractPagePair L t₁.mem = _ := congrArg PageUnpermState.st hut1
        rw [hut2, ht1_st, hp2_eq],
        fun d hd => by rw [har2 d hd, har1 d hd, hp2_eq]⟩

/-- Single elementary in-place unpermutation step refining `PageUnpermState.unpermStep`
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 100`). -/
def pageUnpermStepBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let ph ← Memory.read (L.hdrBase + 0)
    let cvp ← Memory.read (L.hdrBase + 1)
    let coff ← Memory.read (L.hdrBase + 12)
    if ph = 1 then
      pageUnpermPhase1Prog (L, cvp)
    else if ph = 2 then
      pageUnpermPhase2Prog (L, (cvp, coff))
    else if ph = 3 then
      pageUnpermPhase3Prog (L, cvp)
    else
      pure ()

theorem rwConfined_pageUnpermStepBoundedProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageUnpermStepBoundedProg L) :=
  have hmR := Set.subset_union_left.trans hR
  Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide))
    (Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide))
      (Memory.RWConfined.read_bind (hdr_mem_of_meta_sub hmR (by decide))
        (Memory.RWConfined.ite (fun _ => rwConfined_pageUnpermPhase1Prog hw hR hW) fun _ =>
          Memory.RWConfined.ite (fun _ => rwConfined_pageUnpermPhase2Prog hw hR hW) fun _ =>
            Memory.RWConfined.ite (fun _ => rwConfined_pageUnpermPhase3Prog hw hR hW)
              fun _ => Memory.RWConfined.pure _)))

theorem realizesBounded_pageUnpermStep :
    RealizesBounded .exact pageUnpermStepBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageUnpermPhase1, realizesBounded_pageUnpermPhase2,
    realizesBounded_pageUnpermPhase3]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hfr.1
    have := hmem.frontier_fits
    dsimp only [Fits] at *
    first | exact hv | exact hfr | omega

theorem pageUnpermStepBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    {slack : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    let res := u.unpermStep
    Memory.FramedTriple L.w s (pageUnpermStepBoundedProg L) 100 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  unfold pageUnpermStepBoundedProg
  refine Memory.FramedTriple.mono ?_ (by decide : 1 + (1 + (1 + 85)) ≤ 100) fun _ _ => id
  iterate 3 framed_triple_step
  change Memory.FramedTriple L.w s (if u.cleanPhase = 1 then _ else if u.cleanPhase = 2 then _
    else if u.cleanPhase = 3 then _ else _) 85 L.ownedSet _
  split_ifs with hp1 hp2 hp3
  · exact pageUnpermPhase1Prog_framed hwf hvL hfr hi hps hti hp1
  · exact (pageUnpermPhase2Prog_framed hwf hvL hfr hi hps hti hp2).mono (by decide) fun _ _ h => h
  · exact (pageUnpermPhase3Prog_framed hwf hvL hfr hi hps hti hp3).mono (by decide) fun _ _ h => h
  · rw [PageUnpermState.unpermStep_def, ite_eq_right hp1, ite_eq_right hp2, ite_eq_right hp3]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩

private def pageUnpermIterStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, _) => do
    pageUnpermStepBoundedProg L
    pure 0

private theorem memoryCost_pageUnpermIterStepProg_pos
    (x : PageArenaLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageUnpermIterStepProg x) s := by
  rcases x with ⟨L, _⟩
  dsimp only [pageUnpermIterStepProg, pageUnpermStepBoundedProg]
  prog_cost

/-- Batched in-place unpermutation refining `iterSwaps PageUnpermState.unpermStep fuel`
(`RealizesBounded .exact`, `¬ReadsWidth`, cost `≤ 100 * fuel` memory operations). -/
def pageRunUnpermBatchProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, fuel) => do
    let _ ← iterate pageUnpermIterStepProg L fuel 0
    pure ()

theorem rwConfined_pageRunUnpermBatchProg {L : PageArenaLayout} {fuel : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRunUnpermBatchProg (L, fuel)) :=
  Memory.RWConfined.bind_same (Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    fun _ _ _ _ _ => ⟨Memory.RWConfined.bind_same
      (rwConfined_pageUnpermStepBoundedProg hw hR hW) (Memory.RWConfined.pure _), trivial⟩)
    (Memory.RWConfined.pure _)

theorem realizesBounded_pageRunUnpermBatch :
    RealizesBounded .exact pageRunUnpermBatchProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hstep : RealizesBounded .exact pageUnpermIterStepProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
    realize [realizesBounded_pageUnpermStep] cases ⟨L, _⟩
  realize [hstep, memoryCost_pageUnpermIterStepProg_pos] using
    fun _ _ s' => d.1.Valid w ∧ d.1.inFrontier s'.frontier
  · exact h
  · rintro _ _ _ s' ⟨hv', hfr'⟩
    refine ⟨⟨hv', hfr'⟩, hv', ?_⟩
    rw [pageUnpermIterStepProg, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure,
      (rwConfined_pageUnpermStepBoundedProg (hv'.hwEq ▸ hv'.hw_pos)
        Set.Subset.rfl Set.Subset.rfl).frontier_eq]
    exact hfr'

theorem pageRunUnpermBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hi : (extractPageUnperm L s.mem).InvWithSlack slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (fuel : ℕ) :
    let u := extractPageUnperm L s.mem
    let res := iterSwaps PageUnpermState.unpermStep fuel u
    Memory.FramedTriple L.w s (pageRunUnpermBatchProg (L, fuel)) (100 * fuel) L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = res.1 ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  refine ((Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (c := 100)
    (fun k _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = (iterSwaps PageUnpermState.unpermStep k u).1 ∧
      (∀ d < L.nCap, arenaPairAt L t.mem d =
        applySwaps (iterSwaps PageUnpermState.unpermStep k u).2 (arenaPairAt L s.mem) d) ∧
      (extractPageUnperm L t.mem).InvWithSlack slack ∧
      (extractPagePair L t.mem).pageSize = L.pgB ∧
      (extractPagePair L t.mem).totalItems ≤ L.nCap)
    ⟨hwf, rfl, rfl, fun _ _ => rfl, hi, hps, hti⟩
    (fun k _ _ t ⟨hwft, hfrt, hut, hart, hit, hpst, htit⟩ _ => ?_)
    fun _ _ h _ => h).2.call Set.Subset.rfl
    fun _ _ ⟨hwft, hfrt, hut, hart, _⟩ _ =>
      Memory.FramedTriple.pure (c := 0) ⟨rfl, hwft, hfrt, hut, hart⟩).mono (by omega) fun _ _ h => h
  refine ⟨trivial, ((pageUnpermStepBoundedProg_framedTriple hwft hvL (hfrt ▸ hfr) hit hpst
    htit).call Set.Subset.rfl fun _ t' ⟨_, hwft', hfrt', hut', hart'⟩ _ =>
      Memory.FramedTriple.pure (a := (0 : ℕ)) ?_).mono (by decide : 100 + 0 ≤ 100) fun _ _ h => h⟩
  obtain ⟨hit', _, hpst', _, htit', _, hsw', _⟩ := PageUnpermState.unpermStep_spec.{0} hit
  rw [iterSwaps_add (k₁ := k) (k₂ := 1)]
  rcases h_it : iterSwaps PageUnpermState.unpermStep k u with ⟨u₁, sws₁⟩
  simp only [iterSwaps, List.append_nil]
  rw [h_it] at hut hart
  have hst' : extractPagePair L t'.mem = (extractPageUnperm L t.mem).unpermStep.1.st :=
    congrArg PageUnpermState.st hut'
  refine ⟨hwft', hfrt'.trans hfrt, by rw [hut', hut], fun d hd_lt => ?_, hut'.symm ▸ hit',
    hst'.symm ▸ hpst'.trans hpst, hst'.symm ▸ htit'.trans_le htit⟩
  rw [hart' d hd_lt, hut, applySwaps_append]
  exact applySwaps_eqOn hart (fun sw hsw =>
    ⟨((hut ▸ hsw') sw hsw).1.trans_le (hut ▸ htit),
      ((hut ▸ hsw') sw hsw).2.trans_le (hut ▸ htit)⟩) hd_lt


end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
