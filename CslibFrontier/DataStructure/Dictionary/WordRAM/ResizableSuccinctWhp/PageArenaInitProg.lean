/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageSnapBand
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.ValidProg

/-!
# Phase-1 Batched Page-Arena Directory and Tail Initializers (`PageArenaInitProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`. In SOSA 2024
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul][BenderFarachColtonKuszmaulKuszmaul2024],
Section 6), incremental resizing is motivated at the bucket and table level; the packed page
arena and all Word-RAM directory and tail initializer programs and proofs in this module are
**original** constructions of this development.

Target consumers:
* `IncrementalRebuild` table allocation and Phase-1 arena initialization (`#3167`, `#5356`)
  consume `pageInitDirBatchProg`, `pageInitTailQbMod`, and `pageInitTailBatchProg` (iterated
  across batches via their prefix- and tail-preserving `Memory.FramedTriple` contracts).

Built atop `PageArenaBaseProg`, both batched `Memory.Prog` initializers carry
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`
memory-operation bounds (`≤ 16 * fuel` memory operations for directory batches and `≤ 12 * fuel`
memory operations for tail batches, yielding native instruction bounds with a
realization-dependent multiplier):

1. **Batched directory initializer (`pageInitDirBatchProg`)**: initializes `pageOf` and reverse
   owner slots across `[cur, min L.maxPages (cur + fuel))`.
2. **Batched tail initializer (`pageInitTailQbMod`, `pageInitTailBatchProg`)**: computes the
   initial ring-buffer residue `q₀ * B mod (8 * B)` aligning the tail metadata table to `n₀`, and
   initializes `tailRes` across `[cur, min (4 * L.pgB) (cur + fuel))` and `tailOwnerSide` /
   `tailOwnerRing` across `[cur, min (8 * L.pgB) (cur + fuel))`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageInitDirBatchProg`,
  `pageInitTailQbMod`, `pageInitTailBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageInitDirBatch`,
  `rwConfined_pageInitDirBatchProg`, `pageInitDirBatchProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageInitTailBatch`,
  `rwConfined_pageInitTailBatchProg`, `pageInitTailBatchProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Batched Phase-1 Directory Initializer (`pageInitDirBatchProg`) -/

private theorem realizesBounded_iterate_inFrontier {δ : Type} [WordEncoding δ]
    (lay : δ → PageArenaLayout) {step : δ × ℕ → Memory.Prog ℕ}
    (hstep : RealizesBounded .exact step (WordEncoding.encode (α := δ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (d, _) s => (lay d).Valid w ∧ (lay d).inFrontier s.frontier) (fun _ _ => 0))
    (hpos : ∀ x s, 1 ≤ memoryCost (step x) s)
    (hfr : ∀ d cur s, 0 < (lay d).w →
      ((Memory.spec 0).clientState s (step (d, cur))).frontier = s.frontier) :
    RealizesBounded .exact (fun ((d, cur), fuel) => iterate step d fuel cur)
      (WordEncoding.encode (α := (δ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((d, _), _) s => (lay d).Valid w ∧ (lay d).inFrontier s.frontier) (fun _ _ => 0) :=
  (RealizesBounded.iterate₀ (WordEncoding.encode (α := δ)) (WordEncoding.encode (α := ℕ))
    hstep hpos).consequence
    (fun w ((d, _), _) _ _ _ h => iterationSafe_of_stepInv step _ w d
      (fun _ _ s' => (lay d).Valid w ∧ (lay d).inFrontier s'.frontier)
      (fun _ cur' s' ⟨hv', hfr'⟩ => ⟨⟨hv', hfr'⟩, hv',
        (hfr d cur' s' (hv'.hwEq ▸ hv'.hw_pos)).symm ▸ hfr'⟩) h)
    fun _ _ => le_rfl

private def pageInitDirStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, cur) =>
    if cur < L.maxPages then do
      pageWritePageOfProg ((L, (0, cur)), cur)
      pageWritePageOfProg ((L, (1, cur)), 0)
      pageWriteOwnerProg ((L, cur), (0, cur))
      pure (cur + 1)
    else do
      let _ ← Memory.read L.hdrBase
      pure cur

private theorem memoryCost_pageInitDirStepProg_pos (x : PageArenaLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageInitDirStepProg x) s := by
  rcases x with ⟨L, cur⟩
  dsimp only [pageInitDirStepProg]
  split_ifs with hc
  · prog_cost [memoryCost_pageWritePageOfProg hc]
  · prog_cost

private theorem rwConfined_pageInitDirStepProg {L : PageArenaLayout} {cur : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageInitDirStepProg (L, cur)) :=
  have hRd : L.dirSet ⊆ R := fun _ ha => hR (Or.inl (Or.inr ha))
  Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hRd hW)
      (Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hRd hW)
        (Memory.RWConfined.bind_same (rwConfined_pageWriteOwnerProg hw hRd hW)
          (Memory.RWConfined.pure _)))) fun _ =>
    Memory.RWConfined.read_bind (hdr_mem_of_meta_sub (k := 0) hR (by decide))
      (Memory.RWConfined.pure _)

private theorem realizesBounded_pageInitDirStep :
    RealizesBounded .exact pageInitDirStepProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageWritePageOf, realizesBounded_pageWriteOwner] cases ⟨L, cur⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hfr.1
    have hfr1 (sb vp val s') := (rwConfined_pageWritePageOfProg (L := L) (sb := sb) (vp := vp)
      (val := val) (s := s') (hv.hwEq ▸ hv.hw_pos)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, hfr1] at *
    first | exact hfr | omega

/-- Batched Phase-1 directory initializer parameterized by `(cur, fuel)` (`¬ReadsWidth`,
bounded by `≤ 16 * fuel` memory operations). -/
def pageInitDirBatchProg : (PageArenaLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((L, cur), fuel) => iterate pageInitDirStepProg L fuel cur

theorem rwConfined_pageInitDirBatchProg {L : PageArenaLayout} {cur fuel : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageInitDirBatchProg ((L, cur), fuel)) :=
  Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    fun _ _ _ _ _ => ⟨rwConfined_pageInitDirStepProg hw hR hW, trivial⟩

theorem realizesBounded_pageInitDirBatch :
    RealizesBounded .exact pageInitDirBatchProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) :=
  realizesBounded_iterate_inFrontier id realizesBounded_pageInitDirStep
    memoryCost_pageInitDirStepProg_pos fun _ _ _ hw =>
      (rwConfined_pageInitDirStepProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq

private theorem pageInitDirStep_framed {L : PageArenaLayout} {s : Memory.State} {cur : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hcur : cur ≤ L.maxPages) :
    Memory.FramedTriple L.w s (pageInitDirStepProg (L, cur)) 16 L.dirSet
      fun r t => r = min L.maxPages (cur + 1) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ vp < L.maxPages, vp ≠ cur →
          (∀ side, (extractPagePair L t.mem).pageOf side vp =
            (extractPagePair L s.mem).pageOf side vp) ∧
          (extractPagePair L t.mem).ownerSide vp = (extractPagePair L s.mem).ownerSide vp ∧
          (extractPagePair L t.mem).ownerVp vp = (extractPagePair L s.mem).ownerVp vp) ∧
        (cur < L.maxPages →
          (extractPagePair L t.mem).pageOf false cur = cur ∧
          (extractPagePair L t.mem).pageOf true cur = 0 ∧
          (extractPagePair L t.mem).ownerSide cur = false ∧
          (extractPagePair L t.mem).ownerVp cur = cur) := by
  dsimp only [pageInitDirStepProg]
  split_ifs with hc
  · have hcur_p : cur < 2 ^ L.ptrB :=
      (hc.trans_le (Nat.le_mul_of_pos_left _ (by decide))).trans hvL.hmaxPagesCap
    have h0_p : 0 < 2 ^ L.ptrB := Nat.two_pow_pos _
    have hwf_wp {s' idx val} := wellFormed_writePacked (base := L.metaBase + L.offDir)
      (idx := idx) (val := val) (s := s') (hvL.hwEq ▸ hvL.hptrB)
    let m1 := writePacked (L.metaBase + L.offDir) L.ptrB L.w s.mem (4 * cur + 0) cur
    let m2 := writePacked (L.metaBase + L.offDir) L.ptrB L.w m1 (4 * cur + 1) 0
    have hw1 := pageWritePageOfProg_framedTriple (sb := 0) (val := cur) hwf hvL hfr hc
      Set.Subset.rfl
    have hw2 := pageWritePageOfProg_framedTriple (s := ⟨m1, s.frontier⟩) (sb := 1) (val := 0)
      (hwf_wp hwf) hvL hfr hc Set.Subset.rfl
    have hw3 := pageWriteOwnerProg_framedTriple (s := ⟨m2, s.frontier⟩) (sb := 0) (vp := cur)
      (hwf_wp (hwf_wp hwf)) hvL hfr hc Set.Subset.rfl
    rw [show (if (0 : ℕ) = 0 then 0 else 1) = 0 from rfl] at hw1
    rw [show (if (1 : ℕ) = 0 then 0 else 1) = 1 from rfl] at hw2
    framed_triple
    obtain ⟨hwo_po, hwo_os, hwo_ov⟩ := extractPagePair_writeOwner hvL.hw_pos m2 hc h0_p hcur_p
    obtain ⟨hwp2_po, hwp2_os, hwp2_ov⟩ := extractPagePair_writePageOf hvL.hw_pos m1 true hc h0_p
    obtain ⟨hwp1_po, hwp1_os, hwp1_ov⟩ :=
      extractPagePair_writePageOf hvL.hw_pos s.mem false hc hcur_p
    refine ⟨by omega, hwf_wp (hwf_wp (hwf_wp (hwf_wp hwf))), rfl, fun vp _ hne => ?_, fun _ => ?_⟩
    · simp only [hwo_po, hwp2_po, hwp1_po, hwo_os, hwp2_os, hwp1_os, hwo_ov, hwp2_ov, hwp1_ov,
        m2, m1]
      exact ⟨fun side => by cases side <;> simp [hne],
        Function.update_of_ne hne .., Function.update_of_ne hne ..⟩
    · simp only [hwo_po, hwp2_po, hwp1_po, hwo_os, hwp2_os, hwp1_os, hwo_ov, hwp2_ov, hwp1_ov,
        m2, m1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Function.update_self]
  · have := hfr.1
    framed_triple
    exact ⟨by omega, hwf, rfl, fun _ _ _ => ⟨fun _ => rfl, rfl, rfl⟩, fun h => absurd h hc⟩

/-- Framing and initialization certificate for `pageInitDirBatchProg` (`≤ 16 * fuel` memory
operations within `L.dirSet`): initializes `[cur, min L.maxPages (cur + fuel))` and preserves
all directory slots outside that interval. -/
theorem pageInitDirBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {cur : ℕ} (hcur : cur ≤ L.maxPages) (fuel : ℕ) :
    Memory.FramedTriple L.w s (pageInitDirBatchProg ((L, cur), fuel)) (16 * fuel) L.dirSet
      fun r t => r = min L.maxPages (cur + fuel) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ vp, cur ≤ vp → vp < min L.maxPages (cur + fuel) →
          (extractPagePair L t.mem).pageOf false vp = vp ∧
          (extractPagePair L t.mem).pageOf true vp = 0 ∧
          (extractPagePair L t.mem).ownerSide vp = false ∧
          (extractPagePair L t.mem).ownerVp vp = vp) ∧
        (∀ vp < L.maxPages, vp < cur ∨ min L.maxPages (cur + fuel) ≤ vp →
          (∀ side, (extractPagePair L t.mem).pageOf side vp =
            (extractPagePair L s.mem).pageOf side vp) ∧
          (extractPagePair L t.mem).ownerSide vp = (extractPagePair L s.mem).ownerSide vp ∧
          (extractPagePair L t.mem).ownerVp vp = (extractPagePair L s.mem).ownerVp vp) := by
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun k c t => c = min L.maxPages (cur + k) ∧ Memory.WellFormed L.w t ∧
      t.frontier = s.frontier ∧
      (∀ vp, cur ≤ vp → vp < min L.maxPages (cur + k) →
        (extractPagePair L t.mem).pageOf false vp = vp ∧
        (extractPagePair L t.mem).pageOf true vp = 0 ∧
        (extractPagePair L t.mem).ownerSide vp = false ∧
        (extractPagePair L t.mem).ownerVp vp = vp) ∧
      (∀ vp < L.maxPages, vp < cur ∨ min L.maxPages (cur + k) ≤ vp →
        (∀ side, (extractPagePair L t.mem).pageOf side vp =
          (extractPagePair L s.mem).pageOf side vp) ∧
        (extractPagePair L t.mem).ownerSide vp = (extractPagePair L s.mem).ownerSide vp ∧
        (extractPagePair L t.mem).ownerVp vp = (extractPagePair L s.mem).ownerVp vp))
    ⟨by omega, hwf, rfl, fun _ _ _ => by omega, fun _ _ _ => ⟨fun _ => rfl, rfl, rfl⟩⟩
    (fun k _ c t ⟨hc, hwf_t, hfr_t, hdone, hpres_prev⟩ _ => ?_)
    fun _ _ h _ => h).2
  subst hc
  refine ⟨trivial, (pageInitDirStep_framed hwf_t hvL (hfr_t ▸ hfr) (by omega)).mono le_rfl
    fun _ _ ⟨hr, hwft', hfrt', hpres, hnew⟩ =>
      ⟨by omega, hwft', hfrt'.trans hfr_t, fun vp hlo hhi => ?_, fun vp hvp hout => ?_⟩⟩
  · by_cases heq : vp = min L.maxPages (cur + k)
    · exact heq ▸ hnew (by omega)
    · obtain ⟨hpo, hos, hov⟩ := hpres vp (by omega) heq
      rw [hpo false, hpo true, hos, hov]
      exact hdone vp hlo (by omega)
  · obtain ⟨hpo, hos, hov⟩ := hpres vp hvp (by omega)
    obtain ⟨hpo0, hos0, hov0⟩ := hpres_prev vp hvp (by omega)
    exact ⟨fun side => (hpo side).trans (hpo0 side), hos.trans hos0, hov.trans hov0⟩

/-! ## Section 2: Batched Phase-1 Tail Initializer (`pageInitTailQbMod`, `pageInitTailBatchProg`) -/

private def pageInitTailResSubProg : (PageArenaLayout × ℕ) × ℕ → Memory.Prog Unit
  | ((L, qbMod), cur) =>
    if cur < 4 * L.pgB then do
      let resV ← pure ((qbMod + cur) % (8 * L.pgB))
      pageWriteTailResProg ((L, (0, cur)), resV)
      pageWriteTailResProg ((L, (1, cur)), resV)
    else
      pure ()

private theorem rwConfined_pageInitTailResSubProg {L : PageArenaLayout} {qbMod cur : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.tailSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageInitTailResSubProg ((L, qbMod), cur)) := by
  dsimp only [pageInitTailResSubProg]
  simp only [pure_bind]
  exact Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw hR hW)
      (rwConfined_pageWriteTailResProg hw hR hW)) fun _ => Memory.RWConfined.pure _

private theorem realizesBounded_pageInitTailResSub :
    RealizesBounded .exact pageInitTailResSubProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, qbm), _) s => L.Valid w ∧ L.inFrontier s.frontier ∧ qbm < 8 * L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageWriteTailRes] cases ⟨⟨L, qbm⟩, cur⟩
  all_goals
    obtain ⟨hv, hfr, hqb⟩ := h
    have := hv.tailBounds
    have := Nat.mod_lt (qbm + cur) (by omega : 0 < 8 * L.pgB)
    have hfr1 (sb k val s') := (rwConfined_pageWriteTailResProg (L := L) (sb := sb) (k := k)
      (val := val) (s := s') (hv.hwEq ▸ hv.hw_pos)
      Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, hfr1] at *
    first | exact hfr | omega

private theorem pageInitTailResSub_framed {L : PageArenaLayout} {s : Memory.State}
    {qbMod cur : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) :
    Memory.FramedTriple L.w s (pageInitTailResSubProg ((L, qbMod), cur)) 8 L.tailSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        (∀ side k, k < 4 * L.pgB → k ≠ cur →
          (extractPagePair L t.mem).tailRes side k = (extractPagePair L s.mem).tailRes side k) ∧
        (cur < 4 * L.pgB → ∀ side,
          (extractPagePair L t.mem).tailRes side cur = (qbMod + cur) % (8 * L.pgB)) ∧
        (∀ res, res < 8 * L.pgB →
          (extractPagePair L t.mem).tailOwnerSide res =
            (extractPagePair L s.mem).tailOwnerSide res ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (extractPagePair L s.mem).tailOwnerRing res) := by
  have hpg_pos := hvL.pgB_pos
  have hres_p : (qbMod + cur) % (8 * L.pgB) < 2 ^ L.ptrB :=
    (Nat.mod_lt (qbMod + cur) (by omega)).trans
      ((by omega : 8 * L.pgB < 16 * L.pgB).trans hvL.hpgTail)
  dsimp only [pageInitTailResSubProg]
  split_ifs with hc
  · rw [pure_bind]
    let resV := (qbMod + cur) % (8 * L.pgB)
    let m1 := writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem (4 * L.pgB * 0 + cur) resV
    have hwf1 : Memory.WellFormed L.w ⟨m1, s.frontier⟩ :=
      wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf
    have hw1 := pageWriteTailResProg_framedTriple (sb := 0) (val := resV) hwf hvL hfr hc
      Set.Subset.rfl
    have hw2 := pageWriteTailResProg_framedTriple (sb := 1) (val := resV) hwf1 hvL hfr hc
      Set.Subset.rfl
    rw [show (if (0 : ℕ) = 0 then 0 else 1) = 0 from rfl] at hw1
    rw [show (if (1 : ℕ) = 0 then 0 else 1) = 1 from rfl] at hw2
    framed_triple
    obtain ⟨hwt2_tr, hwt2_tos, hwt2_tor⟩ :=
      extractPagePair_writeTailRes hvL.hw_pos m1 true hc hres_p
    obtain ⟨hwt1_tr, hwt1_tos, hwt1_tor⟩ :=
      extractPagePair_writeTailRes hvL.hw_pos s.mem false hc hres_p
    refine ⟨rfl, wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf1, rfl,
      fun side k _ hne => by
        simp only [hwt2_tr, hwt1_tr, m1, resV]
        simp [hne],
      fun _ side => by
        simp only [hwt2_tr, hwt1_tr, m1, resV]
        cases side <;> simp,
      fun _ _ => by
        rw [hwt2_tos, hwt1_tos, hwt2_tor, hwt1_tor]
        exact ⟨rfl, rfl⟩⟩
  · exact Memory.FramedTriple.pure
      ⟨rfl, hwf, rfl, fun _ _ _ _ => rfl, fun h => absurd h hc, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Initial ring-buffer residue `snapFullPages L.pgB n₀ * L.pgB mod (8 * L.pgB)` aligning the tail
metadata table to `n₀`. -/
@[expose] def pageInitTailQbMod (L : PageArenaLayout) (n₀ : ℕ) : ℕ :=
  (snapFullPages L.pgB n₀ * L.pgB) % (8 * L.pgB)

private theorem pageInitTailQbMod_lt {L : PageArenaLayout} {w : ℕ} (hv : L.Valid w) (n₀ : ℕ) :
    pageInitTailQbMod L n₀ < 8 * L.pgB :=
  Nat.mod_lt _ (Nat.mul_pos (by decide) hv.pgB_pos)

private def pageInitTailQbModProg (x : PageArenaLayout × ℕ) : Memory.Prog ℕ :=
  pure (pageInitTailQbMod x.1 x.2)

private theorem realizesBounded_pageInitTailQbMod :
    RealizesBounded .exact pageInitTailQbModProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, n₀) _ => L.Valid w ∧ n₀ ≤ L.nCap) (fun _ _ => 0) := by
  realize rewriting [pageInitTailQbModProg, pageInitTailQbMod, snapFullPages] cases ⟨L, n₀⟩
  all_goals
    obtain ⟨hv, hn₀⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := Nat.div_mul_le_self (n₀ - (L.pgB + L.pgB / 2)) L.pgB
    have := pageInitTailQbMod_lt hv n₀
    dsimp only [Fits, pageInitTailQbMod, snapFullPages] at *
    split_ifs at * <;> omega

private def pageInitTailStepProg : (PageArenaLayout × ℕ) × ℕ → Memory.Prog ℕ
  | ((L, n₀), cur) =>
    if n₀ ≤ L.nCap ∧ cur < 8 * L.pgB then do
      let qbMod ← pageInitTailQbModProg (L, n₀)
      pageInitTailResSubProg ((L, qbMod), cur)
      let ringV ← pure ((cur + 8 * L.pgB - qbMod) % (8 * L.pgB))
      pageWriteTailOwnerProg ((L, cur), (0, ringV))
      pure (cur + 1)
    else do
      let _ ← Memory.read L.hdrBase
      pure cur

private theorem memoryCost_pageInitTailStepProg_pos
    (x : (PageArenaLayout × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageInitTailStepProg x) s := by
  rcases x with ⟨⟨L, n₀⟩, cur⟩
  dsimp only [pageInitTailStepProg, pageInitTailQbModProg]
  split_ifs with hcond
  · prog_cost [memoryCost_pageWriteTailOwnerProg hcond.2]
  · prog_cost

private theorem rwConfined_pageInitTailStepProg {L : PageArenaLayout} {n₀ cur : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageInitTailStepProg ((L, n₀), cur)) := by
  have hRt : L.tailSet ⊆ R := fun _ ha => hR (Or.inr ha)
  dsimp only [pageInitTailStepProg, pageInitTailQbModProg]
  simp only [pure_bind]
  exact Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same (rwConfined_pageInitTailResSubProg hw hRt hW)
      (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hW)
        (Memory.RWConfined.pure _))) fun _ =>
    Memory.RWConfined.read_bind (hdr_mem_of_meta_sub (k := 0) hR (by decide))
      (Memory.RWConfined.pure _)

private theorem realizesBounded_pageInitTailStep :
    RealizesBounded .exact pageInitTailStepProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((L, _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageInitTailQbMod, realizesBounded_pageInitTailResSub,
    realizesBounded_pageWriteTailOwner] cases ⟨⟨L, n₀⟩, cur⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hfr.1
    have := pageInitTailQbMod_lt hv n₀
    have := Nat.mod_lt (cur + 8 * L.pgB - pageInitTailQbMod L n₀) (by omega : 0 < 8 * L.pgB)
    have hfr1 (qbm c s') := (rwConfined_pageInitTailResSubProg (L := L) (qbMod := qbm) (cur := c)
      (s := s') (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, pageInitTailQbModProg, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure, hfr1] at *
    first | exact hfr | omega

/-- Batched Phase-1 tail initializer parameterized by `((n₀, cur), fuel)` (`¬ReadsWidth`,
bounded by `≤ 12 * fuel` memory operations). -/
def pageInitTailBatchProg : ((PageArenaLayout × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((L, n₀), cur), fuel) => iterate pageInitTailStepProg (L, n₀) fuel cur

theorem rwConfined_pageInitTailBatchProg {L : PageArenaLayout} {n₀ cur fuel : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.tailSet ⊆ W) :
    Memory.RWConfined R W s (pageInitTailBatchProg (((L, n₀), cur), fuel)) :=
  Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    fun _ _ _ _ _ => ⟨rwConfined_pageInitTailStepProg hw hR hW, trivial⟩

theorem realizesBounded_pageInitTailBatch :
    RealizesBounded .exact pageInitTailBatchProg
      (WordEncoding.encode (α := ((PageArenaLayout × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((L, _), _), _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) :=
  realizesBounded_iterate_inFrontier Prod.fst realizesBounded_pageInitTailStep
    memoryCost_pageInitTailStepProg_pos fun _ _ _ hw =>
      (rwConfined_pageInitTailStepProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq

private theorem pageInitTailStep_framed {L : PageArenaLayout} {s : Memory.State}
    {n₀ cur : ℕ} (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w)
    (hfr : L.inFrontier s.frontier) (hn₀ : n₀ ≤ L.nCap) (hcur : cur ≤ 8 * L.pgB) :
    let qbMod := pageInitTailQbMod L n₀
    Memory.FramedTriple L.w s (pageInitTailStepProg ((L, n₀), cur)) 12 L.tailSet
      fun r t => r = min (8 * L.pgB) (cur + 1) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ side k, k < 4 * L.pgB → k ≠ cur →
          (extractPagePair L t.mem).tailRes side k = (extractPagePair L s.mem).tailRes side k) ∧
        (∀ res, res < 8 * L.pgB → res ≠ cur →
          (extractPagePair L t.mem).tailOwnerSide res =
            (extractPagePair L s.mem).tailOwnerSide res ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (extractPagePair L s.mem).tailOwnerRing res) ∧
        (cur < 4 * L.pgB → ∀ side,
          (extractPagePair L t.mem).tailRes side cur = (qbMod + cur) % (8 * L.pgB)) ∧
        (cur < 8 * L.pgB →
          (extractPagePair L t.mem).tailOwnerSide cur = false ∧
          (extractPagePair L t.mem).tailOwnerRing cur =
            (cur + 8 * L.pgB - qbMod) % (8 * L.pgB)) := by
  have hpg_pos := hvL.pgB_pos
  dsimp only [pageInitTailStepProg, pageInitTailQbModProg]
  simp only [pure_bind]
  split_ifs with hcond
  · have hc := hcond.2
    let qbMod := pageInitTailQbMod L n₀
    let ringV := (cur + 8 * L.pgB - qbMod) % (8 * L.pgB)
    obtain ⟨_, t₁, -, -, hsub_eq, -, _, hwf₁, hfr₁, htr1, htr1c, htr1o⟩ :=
      (pageInitTailResSub_framed (qbMod := qbMod) (cur := cur) hwf hvL hfr).exists_eq
    have hw_to := pageWriteTailOwnerProg_framedTriple (sb := 0) (k := ringV) hwf₁ hvL (hfr₁ ▸ hfr)
      hc Set.Subset.rfl
    framed_triple
    have hring : ringV < 8 * L.pgB := Nat.mod_lt _ (by omega)
    have := hvL.hpgTail
    obtain ⟨hupd_tr, hupd_tos, hupd_tor⟩ := extractPagePair_writeTailOwner hvL.hw_pos t₁.mem false
      (k := ringV) hc (by
        dsimp only
        omega)
    simp only [ite_true, Nat.add_zero] at hupd_tr hupd_tos hupd_tor ⊢
    refine ⟨by omega, wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) hwf₁, hfr₁,
      fun side k hk hne => hupd_tr.symm ▸ htr1 side k hk hne,
      fun res hres hne => by
        simp only [hupd_tos, hupd_tor, Function.update_of_ne hne]
        exact htr1o res hres,
      fun hc4 side => hupd_tr.symm ▸ htr1c hc4 side,
      fun _ => by
        rw [hupd_tos, hupd_tor]
        exact ⟨Function.update_self .., Function.update_self ..⟩⟩
  · have hc : ¬cur < 8 * L.pgB := fun h => hcond ⟨hn₀, h⟩
    have := hfr.1
    framed_triple
    exact ⟨by omega, hwf, rfl, fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
      fun h => absurd (h.trans (by omega)) hc, fun h => absurd h hc⟩

/-- Framing and initialization certificate for `pageInitTailBatchProg` (`≤ 12 * fuel` memory
operations within `L.tailSet`): aligns the tail table via `pageInitTailQbMod L n₀`, writes
`tailRes` on `[cur, min (4 * L.pgB) (cur + fuel))`, initializes `tailOwnerSide`/`tailOwnerRing`
on `[cur, min (8 * L.pgB) (cur + fuel))`, and preserves all entries outside those intervals. -/
theorem pageInitTailBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {n₀ : ℕ} (hn₀ : n₀ ≤ L.nCap) {cur : ℕ} (hcur : cur ≤ 8 * L.pgB) (fuel : ℕ) :
    let qbMod := pageInitTailQbMod L n₀
    Memory.FramedTriple L.w s (pageInitTailBatchProg (((L, n₀), cur), fuel)) (12 * fuel) L.tailSet
      fun r t => r = min (8 * L.pgB) (cur + fuel) ∧ Memory.WellFormed L.w t ∧
        t.frontier = s.frontier ∧
        (∀ k, cur ≤ k → k < min (4 * L.pgB) (cur + fuel) → ∀ side,
          (extractPagePair L t.mem).tailRes side k = (qbMod + k) % (8 * L.pgB)) ∧
        (∀ res, cur ≤ res → res < min (8 * L.pgB) (cur + fuel) →
          (extractPagePair L t.mem).tailOwnerSide res = false ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (res + 8 * L.pgB - qbMod) % (8 * L.pgB)) ∧
        (∀ k < 4 * L.pgB, k < cur ∨ min (4 * L.pgB) (cur + fuel) ≤ k → ∀ side,
          (extractPagePair L t.mem).tailRes side k =
            (extractPagePair L s.mem).tailRes side k) ∧
        (∀ res < 8 * L.pgB, res < cur ∨ min (8 * L.pgB) (cur + fuel) ≤ res →
          (extractPagePair L t.mem).tailOwnerSide res =
            (extractPagePair L s.mem).tailOwnerSide res ∧
          (extractPagePair L t.mem).tailOwnerRing res =
            (extractPagePair L s.mem).tailOwnerRing res) := by
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun m c t => c = min (8 * L.pgB) (cur + m) ∧ Memory.WellFormed L.w t ∧
      t.frontier = s.frontier ∧
      (∀ k, cur ≤ k → k < min (4 * L.pgB) (cur + m) → ∀ side,
        (extractPagePair L t.mem).tailRes side k = (pageInitTailQbMod L n₀ + k) % (8 * L.pgB)) ∧
      (∀ res, cur ≤ res → res < min (8 * L.pgB) (cur + m) →
        (extractPagePair L t.mem).tailOwnerSide res = false ∧
        (extractPagePair L t.mem).tailOwnerRing res =
          (res + 8 * L.pgB - pageInitTailQbMod L n₀) % (8 * L.pgB)) ∧
      (∀ k < 4 * L.pgB, k < cur ∨ min (4 * L.pgB) (cur + m) ≤ k → ∀ side,
        (extractPagePair L t.mem).tailRes side k = (extractPagePair L s.mem).tailRes side k) ∧
      (∀ res < 8 * L.pgB, res < cur ∨ min (8 * L.pgB) (cur + m) ≤ res →
        (extractPagePair L t.mem).tailOwnerSide res =
          (extractPagePair L s.mem).tailOwnerSide res ∧
        (extractPagePair L t.mem).tailOwnerRing res =
          (extractPagePair L s.mem).tailOwnerRing res))
    ⟨by omega, hwf, rfl, fun _ _ _ => by omega, fun _ _ _ => by omega,
      fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    (fun m _ c t ⟨hc, hwf_t, hfr_t, hd1, hd2, hp1, hp2⟩ _ => ?_)
    fun _ _ h _ => h).2
  subst hc
  refine ⟨trivial, (pageInitTailStep_framed hwf_t hvL (hfr_t ▸ hfr) hn₀ (by omega)).mono le_rfl
    fun _ _ ⟨hr, hwft', hfrt', htr, hto, htr_c, hto_c⟩ =>
      ⟨by omega, hwft', hfrt'.trans hfr_t, fun k hk1 hk2 side => ?_, fun res hr1 hr2 => ?_,
        fun k hk1 hk2 side => (htr side k hk1 (by omega)).trans (hp1 k hk1 (by omega) side),
        fun res hr1 hr2 =>
          let ⟨hs, hr'⟩ := hto res hr1 (by omega)
          let ⟨hs0, hr0⟩ := hp2 res hr1 (by omega)
          ⟨hs.trans hs0, hr'.trans hr0⟩⟩⟩
  · by_cases heq : k = min (8 * L.pgB) (cur + m)
    · exact heq ▸ htr_c (by omega) side
    · exact (htr side k (by omega) heq).trans (hd1 k hk1 (by omega) side)
  · by_cases heq : res = min (8 * L.pgB) (cur + m)
    · exact heq ▸ hto_c (by omega)
    · obtain ⟨hs, hr'⟩ := hto res (by omega) heq
      exact ⟨hs.trans (hd2 res hr1 (by omega)).1, hr'.trans (hd2 res hr1 (by omega)).2⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
