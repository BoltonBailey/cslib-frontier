/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SplitPairProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Unified 3-Mode Slot I/O Over Contiguous, Split, and Paged Pair Streams (`SlotIoProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations; it does not yet expose the top-level dictionary state
or query operations. It defines the unified 14-word `SlotIoLayout` descriptor (`slotIoLayoutWords`)
covering direct pair streams (`usePaged = 0, sideBit = 0`), incremental split-pair slides
(`usePaged = 0, sideBit ≠ 0`), and two-sided concurrent `PageArenaLayout` arenas (`usePaged ≠ 0`)
for the SOSA 2024 resizable dictionary ([BenderFarachColtonKuszmaulKuszmaul2024]).

All five operations (`slotIoReadProg`, `slotIoWriteProg`, `slotIoSwapProg`, `slotIoAppendProg`,
`slotIoPopBackProg`) are certified with `RealizesBounded .exact` (`¬ReadsWidth`),
`Memory.RWConfined`, and `Memory.FramedTriple` (`cost ≤ 18` read, `22` write, `80` swap, `1400`
append and pop-back).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SlotIoLayout`,
  `slotIoLayoutWords`, `directSlotIo`, `splitSlotIo`, `pagedSlotIo`,
  `SlotIoLayout.Valid`, `SlotIoLayout.ownedSet`, `SlotIoLayout.inFrontier`,
  `SlotIoLayout.StateInvWithSlack`, `SlotIoLayout.StateInv`, `SlotIoLayout.AppendCap`,
  `slotIoPairAt`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.slotIoReadProg`,
  `slotIoWriteProg`, `slotIoSwapProg`, `slotIoAppendProg`, `slotIoPopBackProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SlotIoLayout.congr_of_outside`,
  `SlotIoLayout.partner_congr_of_outside`, `SlotIoLayout.partner_trans`,
  `SlotIoLayout.partner_trans_add_one`, `SlotIoLayout.partner_trans_sub_one`,
  `SlotIoLayout.slack_eq_of_unperm_eq`, `SlotIoLayout.AppendCap.of_unperm_eq`,
  `SlotIoLayout.StateInvWithSlack.len_le_nCap`,
  `SlotIoLayout.StateInvWithSlack.lt_nCap_of_appendCap`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoRead`,
  `rwConfined_slotIoReadProg`, `slotIoReadProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoWrite`,
  `rwConfined_slotIoWriteProg`, `slotIoWriteProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoSwap`,
  `rwConfined_slotIoSwapProg`, `slotIoSwapProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoAppend`,
  `rwConfined_slotIoAppendProg`, `slotIoAppendProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_slotIoPopBack`,
  `rwConfined_slotIoPopBackProg`, `slotIoPopBackProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Unified `SlotIoLayout`, Constructors, Validity, and Regions -/

/-- Unified 3-mode 14-word slot I/O descriptor:
* `usePaged = 0, sideBit = 0`: direct contiguous `PairStreamCfg` at `pgL.itemBase`;
* `usePaged = 0, sideBit ≠ 0`: split `SplitPairCfg` with low slice `(offDir, qBits, vBits)`,
  high slice `(itemBase, offTail, vBits)`, and split cursor at `metaBase`;
* `usePaged ≠ 0`: side `decide (sideBit ≠ 0)` of concurrent two-sided `pgL`. -/
structure SlotIoLayout where
  /-- `0` for direct or split mode; nonzero for paged mode. -/
  usePaged : ℕ
  /-- Selector (`0` direct vs nonzero split when unpaged; side `false`/`true` when paged). -/
  sideBit : ℕ
  /-- Underlying 12-word `PageArenaLayout`. -/
  pgL : PageArenaLayout
  deriving DecidableEq

/-- Faithful 14-word register encoding of `SlotIoLayout`. -/
word_enc_structure slotIoLayoutWords : SlotIoLayout where
  usePaged : wordWords, sideBit : wordWords, pgL : encPageArenaLayout

instance : WordEncoding SlotIoLayout := ⟨14, slotIoLayoutWords⟩

namespace SlotIoLayout

/-- Boolean side selected by `L.sideBit` when `L.usePaged ≠ 0`. -/
@[expose] def side (L : SlotIoLayout) : Bool :=
  decide (L.sideBit ≠ 0)

private theorem sideBit_ite_eq (L : SlotIoLayout) :
    (if L.sideBit = 0 then 0 else 1) = if L.side then 1 else 0 := by
  unfold side
  by_cases hs : L.sideBit = 0 <;> simp [hs]

/-- Partner view selecting the opposite side `!L.side` of the same `PageArenaLayout`. -/
@[expose] def partner (L : SlotIoLayout) : SlotIoLayout :=
  { L with sideBit := if L.sideBit = 0 then 1 else 0 }

@[simp] theorem partner_usePaged (L : SlotIoLayout) : L.partner.usePaged = L.usePaged := rfl

@[simp] theorem partner_pgL (L : SlotIoLayout) : L.partner.pgL = L.pgL := rfl

@[simp] theorem partner_side (L : SlotIoLayout) : L.partner.side = !L.side := by
  unfold partner side
  by_cases h : L.sideBit = 0 <;> simp [h]

private theorem partner_side_ne (L : SlotIoLayout) : L.partner.side ≠ L.side := by
  rw [partner_side]
  cases L.side <;> decide

/-- `SplitPairCfg` view embedded in `L` when `L.usePaged = 0 ∧ L.sideBit ≠ 0`. -/
@[expose] def splitCfg (L : SlotIoLayout) : SplitPairCfg where
  baseLo := L.pgL.offDir
  qBitsLo := L.pgL.qBits
  vBitsLo := L.pgL.vBits
  baseHi := L.pgL.itemBase
  qBitsHi := L.pgL.offTail
  vBitsHi := L.pgL.vBits
  w := L.pgL.w

/-- Low-slice `PairStreamCfg` used for split slots `< mem L.pgL.metaBase`. -/
private def splitCfgLo (L : SlotIoLayout) : PairStreamCfg where
  itemBase := L.pgL.offDir
  qBits := L.pgL.qBits
  vBits := L.pgL.vBits
  w := L.pgL.w

/-- High-slice `PairStreamCfg` used for split slots `≥ mem L.pgL.metaBase`. -/
private def splitCfgHi (L : SlotIoLayout) : PairStreamCfg where
  itemBase := L.pgL.itemBase
  qBits := L.pgL.offTail
  vBits := L.pgL.vBits
  w := L.pgL.w

/-- Word set owned by `L`. -/
@[expose] def ownedSet (L : SlotIoLayout) : Set ℕ :=
  if L.usePaged = 0 then
    if L.sideBit = 0 then
      L.pgL.itemSet
    else
      {L.pgL.metaBase} ∪
        Set.Ico L.pgL.offDir
          (L.pgL.offDir + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w) ∪
        Set.Ico L.pgL.itemBase
          (L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w)
  else
    L.pgL.ownedSet

/-- Frontier upper-bound predicate for `L`. -/
@[expose] def inFrontier (L : SlotIoLayout) (frontier : ℕ) : Prop :=
  if L.usePaged = 0 then
    if L.sideBit = 0 then
      L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w ≤ frontier
    else
      L.pgL.metaBase < frontier ∧
      L.pgL.offDir + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w ≤ frontier ∧
      L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w ≤ frontier
  else
    L.pgL.inFrontier frontier

/-- Static width and layout validity predicate for `SlotIoLayout`. -/
structure Valid (L : SlotIoLayout) (w : ℕ) : Prop where
  /-- Machine word width is positive. -/
  hw : 0 < w
  /-- Underlying `PageArenaLayout` matches `w`. -/
  hwEq : w = L.pgL.w
  /-- Quotient bit-width fits in `w`. -/
  hqBits : L.pgL.qBits ≤ w
  /-- Value bit-width fits in `w`. -/
  hvBits : L.pgL.vBits ≤ w
  /-- Split-mode bit-width and low/high base separation bounds (`baseLo + 2 ≤ baseHi`). -/
  hsplit : L.usePaged = 0 → L.sideBit ≠ 0 →
    L.pgL.qBits ≤ L.pgL.offTail ∧ L.pgL.offTail ≤ w ∧
    L.pgL.metaBase < L.pgL.offDir ∧
    L.pgL.offDir + 2 ≤ L.pgL.itemBase
  /-- Paged-mode validity delegates to `L.pgL.Valid w`. -/
  hpaged : L.usePaged ≠ 0 → L.pgL.Valid w

theorem inFrontier.mem_owned_lt {L : SlotIoLayout} {fr a : ℕ}
    (hf : L.inFrontier fr) (ha : a ∈ L.ownedSet) : a < fr := by
  unfold inFrontier at hf
  unfold ownedSet at ha
  split_ifs at hf ha
  · simp only [PageArenaLayout.itemSet, Set.mem_Ico] at ha
    omega
  · simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico] at ha
    omega
  · exact hf.mem_owned_lt ha

theorem inFrontier.of_split {L : SlotIoLayout} {w fr : ℕ} (hv : L.Valid w)
    (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0)
    (hhi : L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w ≤ fr) :
    L.inFrontier fr := by
  obtain ⟨hq_ot, _, hmb, hod⟩ := hv.hsplit h0 hs
  have := packedWords_mono (le_refl L.pgL.nCap) (Nat.add_le_add_right hq_ot L.pgL.vBits)
    (w := L.pgL.w)
  simp only [inFrontier, h0, hs, ↓reduceIte]
  exact ⟨by omega, by omega, hhi⟩

/-- Dynamic invariant with `PageUnpermState` drift slack `slack` coupling `L` to `len` live
virtual slots. -/
@[expose] def StateInvWithSlack (L : SlotIoLayout) (mem : ℕ → ℕ) (len slack : ℕ) : Prop :=
  if L.usePaged = 0 then
    len ≤ L.pgL.nCap
  else
    let u := extractPageUnperm L.pgL mem
    u.InvWithSlack slack ∧
    u.st.pageSize = L.pgL.pgB ∧
    u.st.totalItems ≤ L.pgL.nCap ∧
    u.st.virtLen L.side = len ∧
    (0 < u.cleanPhase → L.side = true) ∧
    u.cleanPhase < 4

/-- Resting dynamic invariant (`slack = 0`) coupling `L` to `len` live virtual slots. -/
abbrev StateInv (L : SlotIoLayout) (mem : ℕ → ℕ) (len : ℕ) : Prop :=
  L.StateInvWithSlack mem len 0

theorem StateInvWithSlack.mono {L : SlotIoLayout} {mem : ℕ → ℕ} {len s₁ s₂ : ℕ}
    (h : L.StateInvWithSlack mem len s₁) (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ 24) :
    L.StateInvWithSlack mem len s₂ := by
  unfold StateInvWithSlack at h ⊢
  split_ifs at h ⊢
  · exact h
  · exact ⟨h.1.mono hle hs₂, h.2⟩

/-- Capacity room to append one slot to `L` at virtual length `len`. -/
@[expose] def AppendCap (L : SlotIoLayout) (mem : ℕ → ℕ) (len : ℕ) : Prop :=
  if L.usePaged = 0 then len + 1 ≤ L.pgL.nCap
  else (extractPagePair L.pgL mem).totalItems + 1 ≤ L.pgL.nCap

end SlotIoLayout

/-- Construct a direct contiguous-array `SlotIoLayout`. -/
@[expose] def directSlotIo (w qBits vBits nCap itemBase : ℕ) : SlotIoLayout :=
  ⟨0, 0, ⟨w, qBits, vBits, 0, 0, 0, nCap, 0, 0, 0, 0, itemBase⟩⟩

/-- Construct an incremental split-pair `SlotIoLayout` with low slice `(baseLo, qBits, vBits)`
for slots `< mem splitAddr` and high slice `(baseHi, qBitsHi, vBits)` for slots `≥ mem splitAddr`,
masking high-slice quotient reads down to `qBits ≤ qBitsHi` bits. -/
@[expose] def splitSlotIo (w qBits vBits qBitsHi nCap baseLo baseHi splitAddr : ℕ) :
    SlotIoLayout :=
  ⟨0, 1, ⟨w, qBits, vBits, 0, 0, 0, nCap, splitAddr, 0, baseLo, qBitsHi, baseHi⟩⟩

/-- Construct a two-sided paged `SlotIoLayout` on side `decide (sideBit ≠ 0)` of `pgL`. -/
@[expose] def pagedSlotIo (sideBit : ℕ) (pgL : PageArenaLayout) : SlotIoLayout :=
  ⟨1, sideBit, pgL⟩

/-- Logical `(quotient, value)` pair at virtual index `idx` of `L`. -/
@[expose] def slotIoPairAt (L : SlotIoLayout) (mem : ℕ → ℕ) (idx : ℕ) : ℕ × ℕ :=
  if L.usePaged = 0 then
    if L.sideBit = 0 then
      arenaPairAt L.pgL mem idx
    else
      let p := splitPairRead L.splitCfg (mem L.pgL.metaBase) mem idx
      (p.1 % 2 ^ L.pgL.qBits, p.2)
  else
    (extractPageUnperm L.pgL mem).virtAt (arenaPairAt L.pgL mem) L.side idx

theorem slotIoPairAt_bounds {L : SlotIoLayout} (mem : ℕ → ℕ) (idx : ℕ) :
    (slotIoPairAt L mem idx).1 < 2 ^ L.pgL.qBits ∧
    (slotIoPairAt L mem idx).2 < 2 ^ L.pgL.vBits := by
  unfold slotIoPairAt PageUnpermState.virtAt arenaPairAt
  split_ifs with h0 hs
  · exact ⟨pairQuotAt_lt .., pairValAt_lt ..⟩
  · refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    unfold splitPairRead SlotIoLayout.splitCfg
    split_ifs <;> exact pairValAt_lt ..
  · exact ⟨pairQuotAt_lt .., pairValAt_lt ..⟩

private theorem pairAt_congr_ico {base qB vB w n idx : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hw : 0 < w) (hidx : idx < n)
    (heq : ∀ a ∈ Set.Ico base (base + packedWords n (qB + vB) w), m₂ a = m₁ a) :
    pairQuotAt base qB vB w m₂ idx = pairQuotAt base qB vB w m₁ idx ∧
    pairValAt base qB vB w m₂ idx = pairValAt base qB vB w m₁ idx := by
  have := wOffQ_add_one_lt_packedWords (n := n) (q_bits := qB) (v_bits := vB) hw hidx
  have := wOffV_add_one_lt_packedWords (n := n) (q_bits := qB) (v_bits := vB) hw hidx
  exact ⟨readBitSlice_congr (heq _ ⟨by omega, by omega⟩) (heq _ ⟨by omega, by omega⟩),
    readBitSlice_congr (heq _ ⟨by omega, by omega⟩) (heq _ ⟨by omega, by omega⟩)⟩

/-- Any memory agreeing with `mem₁` on `L.ownedSet` preserves `StateInvWithSlack` and all
virtual pairs `slotIoPairAt L · idx` for `idx < len`. -/
theorem SlotIoLayout.congr_of_outside {L : SlotIoLayout} {len slack : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hw : 0 < L.pgL.w) (hinv : L.StateInvWithSlack mem₁ len slack)
    (heq : ∀ a ∈ L.ownedSet, mem₂ a = mem₁ a) :
    L.StateInvWithSlack mem₂ len slack ∧
    ∀ idx < len, slotIoPairAt L mem₂ idx = slotIoPairAt L mem₁ idx := by
  by_cases h0 : L.usePaged = 0
  · simp only [StateInvWithSlack, ownedSet, h0, ↓reduceIte] at hinv heq ⊢
    refine ⟨hinv, fun idx hidx => ?_⟩
    simp only [slotIoPairAt, h0, ↓reduceIte]
    by_cases hs : L.sideBit = 0
    · simp only [hs, ↓reduceIte] at heq ⊢
      exact arenaPairAt_congr hw heq (hidx.trans_le hinv)
    · simp only [hs, ↓reduceIte, splitPairRead, splitCfg] at heq ⊢
      rw [heq _ (Or.inl (Or.inl rfl))]
      split_ifs
      · obtain ⟨hq, hv⟩ := pairAt_congr_ico hw (hidx.trans_le hinv) fun _ ha =>
          heq _ (Or.inl (Or.inr ha))
        rw [hq, hv]
      · obtain ⟨hq, hv⟩ := pairAt_congr_ico hw (hidx.trans_le hinv) fun _ ha =>
          heq _ (Or.inr ha)
        rw [hq, hv]
  · simp only [StateInvWithSlack, ownedSet, h0, ↓reduceIte] at hinv heq ⊢
    have hu := extractPageUnperm_congr hw fun _ ha => heq _ (Or.inl ha)
    refine ⟨hu.symm ▸ hinv, fun idx hidx => ?_⟩
    simp only [slotIoPairAt, h0, ↓reduceIte, hu]
    exact arenaPairAt_congr hw (fun _ ha => heq _ (Or.inr ha))
      ((hinv.1.toPhys_lt (hinv.2.2.2.1.symm ▸ hidx)).trans_le hinv.2.2.1)

/-- Any active virtual prefix length `len` under `L.StateInvWithSlack mem len slack` satisfies
`len ≤ L.pgL.nCap`. -/
theorem SlotIoLayout.StateInvWithSlack.len_le_nCap {L : SlotIoLayout} {mem : ℕ → ℕ}
    {len slack : ℕ} (h : L.StateInvWithSlack mem len slack) : len ≤ L.pgL.nCap := by
  unfold SlotIoLayout.StateInvWithSlack at h
  split_ifs at h
  · exact h
  · refine le_trans ?_ h.2.2.1
    rw [← h.2.2.2.1]
    cases L.side <;> simp only [PagePairState.totalItems] <;> omega

/-- Any active virtual prefix length `len` with `L.StateInvWithSlack mem len slack` and
`L.AppendCap mem len` satisfies `len < L.pgL.nCap`. -/
theorem SlotIoLayout.StateInvWithSlack.lt_nCap_of_appendCap {L : SlotIoLayout} {mem : ℕ → ℕ}
    {len slack : ℕ} (h : L.StateInvWithSlack mem len slack) (hcap : L.AppendCap mem len) :
    len < L.pgL.nCap := by
  unfold SlotIoLayout.StateInvWithSlack at h
  unfold SlotIoLayout.AppendCap at hcap
  split_ifs at h hcap
  · exact hcap
  · refine lt_of_le_of_lt ?_ hcap
    rw [← h.2.2.2.1]
    cases L.side <;> simp only [PagePairState.totalItems, extractPageUnperm] <;> omega

/-- When `L.usePaged ≠ 0`, preserving `L.ownedSet` leaves `extractPageUnperm L.pgL` and all live
partner pairs `slotIoPairAt L.partner · idx` unchanged. -/
theorem SlotIoLayout.partner_congr_of_outside {L : SlotIoLayout} {len slack : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (hw : 0 < L.pgL.w) (hinv : L.StateInvWithSlack mem₁ len slack)
    (heq : ∀ a ∈ L.ownedSet, mem₂ a = mem₁ a) (hnz : L.usePaged ≠ 0) :
    extractPageUnperm L.pgL mem₂ = extractPageUnperm L.pgL mem₁ ∧
    ∀ idx < (extractPagePair L.pgL mem₁).virtLen L.partner.side,
      slotIoPairAt L.partner mem₂ idx = slotIoPairAt L.partner mem₁ idx := by
  simp only [ownedSet, StateInvWithSlack, hnz, ↓reduceIte] at heq hinv
  have hu := extractPageUnperm_congr hw fun _ ha => heq _ (Or.inl ha)
  refine ⟨hu, fun idx hidx => ?_⟩
  simp only [slotIoPairAt, partner_usePaged, partner_pgL, hnz, ↓reduceIte, hu]
  exact arenaPairAt_congr hw (fun _ ha => heq _ (Or.inr ha))
    ((hinv.1.toPhys_lt hidx).trans_le hinv.2.2.1)

/-- Compose two partner-preservation witnesses along `m₀ → m₁ → m₂` when `L.usePaged ≠ 0`. -/
theorem SlotIoLayout.partner_trans {L : SlotIoLayout} {m₀ m₁ m₂ : ℕ → ℕ}
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : extractPageUnperm L.pgL m₂ = extractPageUnperm L.pgL m₁ ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx) :
    extractPageUnperm L.pgL m₂ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₀ idx :=
  ⟨h2.1.trans h1.1, fun idx hi =>
    (h2.2 idx ((congrArg (fun u => u.st.virtLen L.partner.side) h1.1).symm ▸ hi)).trans
      (h1.2 idx hi)⟩

/-- Any memory transition preserving `extractPageUnperm L.pgL` when `L.usePaged ≠ 0` preserves
the paged clean-phase slack choice (`0` vs `24`). -/
theorem SlotIoLayout.slack_eq_of_unperm_eq {L : SlotIoLayout} {m₀ m₁ : ℕ → ℕ}
    (h : L.usePaged ≠ 0 → extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀) :
    (if L.usePaged = 0 ∨ (extractPageUnperm L.pgL m₁).cleanPhase = 0 then 0 else 24) =
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL m₀).cleanPhase = 0 then 0 else 24 := by
  by_cases h0 : L.usePaged = 0
  · simp only [h0, true_or, ↓reduceIte]
  · simp only [h0, false_or, h h0]

/-- Transfer `SlotIoLayout.AppendCap` across equal virtual lengths and equal page-unpermutation
states. -/
theorem SlotIoLayout.AppendCap.of_unperm_eq {L : SlotIoLayout} {m₀ m₁ : ℕ → ℕ} {len₀ len₁ : ℕ}
    (hcap : L.AppendCap m₀ len₀) (hlen : len₁ = len₀)
    (hpg : L.usePaged ≠ 0 → extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀) :
    L.AppendCap m₁ len₁ := by
  by_cases h0 : L.usePaged = 0
  · simpa only [SlotIoLayout.AppendCap, h0, ↓reduceIte, hlen] using hcap
  · have hst : extractPagePair L.pgL m₁ = extractPagePair L.pgL m₀ :=
      congrArg PageUnpermState.st (hpg h0)
    simpa only [SlotIoLayout.AppendCap, h0, ↓reduceIte, hst] using hcap

private theorem partner_trans_rel {L : SlotIoLayout} {P : ℕ → ℕ → Prop} {m₀ m₁ m₂ m₃ : ℕ → ℕ}
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : (extractPagePair L.pgL m₂).virtLen L.partner.side =
        (extractPagePair L.pgL m₁).virtLen L.partner.side ∧
      P (extractPagePair L.pgL m₂).totalItems (extractPagePair L.pgL m₁).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx)
    (h3 : extractPageUnperm L.pgL m₃ = extractPageUnperm L.pgL m₂ ∧
      ∀ idx < (extractPagePair L.pgL m₂).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₂ idx) :
    (extractPagePair L.pgL m₃).virtLen L.partner.side =
        (extractPagePair L.pgL m₀).virtLen L.partner.side ∧
      P (extractPagePair L.pgL m₃).totalItems (extractPagePair L.pgL m₀).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₀ idx :=
  have hst₁ : extractPagePair L.pgL m₁ = extractPagePair L.pgL m₀ :=
    congrArg PageUnpermState.st h1.1
  have hst₃ : extractPagePair L.pgL m₃ = extractPagePair L.pgL m₂ :=
    congrArg PageUnpermState.st h3.1
  ⟨hst₃ ▸ hst₁ ▸ h2.1, hst₃ ▸ hst₁ ▸ h2.2.1, fun idx hidx =>
    (h3.2 idx (h2.1.symm ▸ hst₁.symm ▸ hidx)).trans
      ((h2.2.2 idx (hst₁.symm ▸ hidx)).trans (h1.2 idx hidx))⟩

/-- Compose a no-op partner step `m₀ → m₁`, a `+1` append partner step `m₁ → m₂`, and a no-op
partner step `m₂ → m₃` when `L.usePaged ≠ 0`. -/
theorem SlotIoLayout.partner_trans_add_one {L : SlotIoLayout} {m₀ m₁ m₂ m₃ : ℕ → ℕ}
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : (extractPagePair L.pgL m₂).virtLen L.partner.side =
        (extractPagePair L.pgL m₁).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₂).totalItems = (extractPagePair L.pgL m₁).totalItems + 1 ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx)
    (h3 : extractPageUnperm L.pgL m₃ = extractPageUnperm L.pgL m₂ ∧
      ∀ idx < (extractPagePair L.pgL m₂).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₂ idx) :
    (extractPagePair L.pgL m₃).virtLen L.partner.side =
        (extractPagePair L.pgL m₀).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₃).totalItems = (extractPagePair L.pgL m₀).totalItems + 1 ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₀ idx :=
  partner_trans_rel (P := fun a b => a = b + 1) h1 h2 h3

/-- Compose a no-op partner step `m₀ → m₁`, a `-1` pop partner step `m₁ → m₂`, and an
outside-`L.ownedSet` step `m₂ → m₃` when `L.usePaged ≠ 0`. -/
theorem SlotIoLayout.partner_trans_sub_one {L : SlotIoLayout} {len slack' : ℕ}
    {m₀ m₁ m₂ m₃ : ℕ → ℕ} (hw : 0 < L.pgL.w) (hio₂ : L.StateInvWithSlack m₂ len slack')
    (hioEq : ∀ a ∈ L.ownedSet, m₃ a = m₂ a) (hnz : L.usePaged ≠ 0)
    (h1 : extractPageUnperm L.pgL m₁ = extractPageUnperm L.pgL m₀ ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₁ idx = slotIoPairAt L.partner m₀ idx)
    (h2 : (extractPagePair L.pgL m₂).virtLen L.partner.side =
        (extractPagePair L.pgL m₁).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₂).totalItems + 1 = (extractPagePair L.pgL m₁).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₁).virtLen L.partner.side,
        slotIoPairAt L.partner m₂ idx = slotIoPairAt L.partner m₁ idx) :
    (extractPagePair L.pgL m₃).virtLen L.partner.side =
        (extractPagePair L.pgL m₀).virtLen L.partner.side ∧
      (extractPagePair L.pgL m₃).totalItems + 1 = (extractPagePair L.pgL m₀).totalItems ∧
      ∀ idx < (extractPagePair L.pgL m₀).virtLen L.partner.side,
        slotIoPairAt L.partner m₃ idx = slotIoPairAt L.partner m₀ idx :=
  partner_trans_rel (P := fun a b => a + 1 = b) h1 h2
    (L.partner_congr_of_outside hw hio₂ hioEq hnz)

private theorem owned_direct {L : SlotIoLayout} (h0 : L.usePaged = 0) (hs : L.sideBit = 0) :
    L.pgL.itemSet ⊆ L.ownedSet := by
  simp only [SlotIoLayout.ownedSet, h0, hs, ↓reduceIte, Set.Subset.rfl]

private theorem owned_split_meta {L : SlotIoLayout} (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) :
    L.pgL.metaBase ∈ L.ownedSet := by
  simp only [SlotIoLayout.ownedSet, h0, hs, ↓reduceIte, Set.mem_union, Set.mem_singleton_iff,
    true_or]

private theorem owned_split_lo {L : SlotIoLayout} (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) :
    Set.Ico L.pgL.offDir
      (L.pgL.offDir + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w) ⊆
      L.ownedSet := fun _ ha => by
  simp only [SlotIoLayout.ownedSet, h0, hs, ↓reduceIte]
  exact Or.inl (Or.inr ha)

private theorem owned_split_hi {L : SlotIoLayout} (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) :
    Set.Ico L.pgL.itemBase
      (L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w) ⊆
      L.ownedSet := fun _ ha => by
  simp only [SlotIoLayout.ownedSet, h0, hs, ↓reduceIte]
  exact Or.inr ha

private theorem owned_paged {L : SlotIoLayout} (h0 : L.usePaged ≠ 0) :
    L.pgL.ownedSet ⊆ L.ownedSet := by
  simp only [SlotIoLayout.ownedSet, h0, ↓reduceIte, Set.Subset.rfl]

private theorem inFrontier_paged {L : SlotIoLayout} {fr : ℕ}
    (hfr : L.inFrontier fr) (h0 : L.usePaged ≠ 0) : L.pgL.inFrontier fr := by
  simpa only [SlotIoLayout.inFrontier, h0, ↓reduceIte] using hfr

/-! ## Section 2: `slotIoReadProg` and `slotIoWriteProg` -/

/-- Read `(q, v)` at virtual index `idx` from `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 18`). -/
def slotIoReadProg : SlotIoLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, idx) =>
    if L.usePaged = 0 then
      if idx < L.pgL.nCap then
        if L.sideBit = 0 then
          readPairGenProg (L.pgL.pairCfg, idx)
        else do
          let sp ← Memory.read L.pgL.metaBase
          if idx < sp then
            readPairGenProg (L.splitCfgLo, idx)
          else do
            let p ← readPairGenProg (L.splitCfgHi, idx)
            if L.pgL.qBits < L.pgL.w then
              let mask ← pure ((1 <<< L.pgL.qBits) - 1)
              pure (p.1 &&& mask, p.2)
            else
              pure p
      else
        pure (0, 0)
    else
      pageReadVirtBoundedProg (L.pgL, (if L.sideBit = 0 then 0 else 1, idx))

theorem rwConfined_slotIoReadProg {L : SlotIoLayout} {idx : ℕ} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) :
    Memory.RWConfined R ∅ s (slotIoReadProg (L, idx)) := by
  unfold slotIoReadProg
  refine Memory.RWConfined.ite (fun h0 => Memory.RWConfined.ite (fun hidx =>
    Memory.RWConfined.ite
      (fun hs => rwConfined_readPairGen hw hidx ((owned_direct h0 hs).trans hR))
      (fun hs => Memory.RWConfined.read_bind (hR (owned_split_meta h0 hs))
        (Memory.RWConfined.ite
          (fun _ => rwConfined_readPairGen hw hidx ((owned_split_lo h0 hs).trans hR))
          (fun _ => Memory.RWConfined.bind_same
            (rwConfined_readPairGen hw hidx ((owned_split_hi h0 hs).trans hR))
            (Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
              (fun _ => Memory.RWConfined.pure _))))))
    (fun _ => Memory.RWConfined.pure _))
    (fun h0 => rwConfined_pageReadVirtBoundedProg hw ((owned_paged h0).trans hR))

private theorem frontier_slotIoReadProg {L : SlotIoLayout} {idx : ℕ} {s : Memory.State}
    (hw : 0 < L.pgL.w) :
    ((Memory.spec 0).clientState s (slotIoReadProg (L, idx))).frontier = s.frontier :=
  (rwConfined_slotIoReadProg hw Set.Subset.rfl).frontier_eq

private theorem readPairPre_split_of_bounds {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (base qB : ℕ) (hv : L.Valid w) (hq_fit : qB ≤ w)
    (hfr_b : base + packedWords L.pgL.nCap (qB + L.pgL.vBits) L.pgL.w ≤ s.frontier)
    (hidx : idx < L.pgL.nCap) :
    ReadPairPre w (⟨base, qB, L.pgL.vBits, L.pgL.w⟩, idx) s := by
  have := wOffV_add_one_lt_packedWords (n := L.pgL.nCap) (q_bits := qB)
    (v_bits := L.pgL.vBits) (hv.hwEq ▸ hv.hw) hidx
  refine ⟨hv.hw, hv.hwEq, hq_fit, hv.hvBits, ?_⟩
  dsimp only
  rw [hv.hwEq]
  omega

private theorem readPairPre_pairCfg {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (h0 : L.usePaged = 0) (hs : L.sideBit = 0)
    (hidx : idx < L.pgL.nCap) : ReadPairPre w (L.pgL.pairCfg, idx) s :=
  readPairPre_split_of_bounds L.pgL.itemBase L.pgL.qBits hv hv.hqBits
    (by simpa only [SlotIoLayout.inFrontier, h0, hs, ↓reduceIte] using hfr) hidx

private theorem inFrontier_split_elim {L : SlotIoLayout} {fr : ℕ}
    (hfr : L.inFrontier fr) (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) :
    L.pgL.metaBase < fr ∧
    L.pgL.offDir + packedWords L.pgL.nCap (L.pgL.qBits + L.pgL.vBits) L.pgL.w ≤ fr ∧
    L.pgL.itemBase + packedWords L.pgL.nCap (L.pgL.offTail + L.pgL.vBits) L.pgL.w ≤ fr := by
  simpa only [SlotIoLayout.inFrontier, h0, hs, ↓reduceIte] using hfr

private theorem readPairPre_splitLo {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0)
    (hidx : idx < L.pgL.nCap) : ReadPairPre w (L.splitCfgLo, idx) s :=
  readPairPre_split_of_bounds L.pgL.offDir L.pgL.qBits hv hv.hqBits
    (inFrontier_split_elim hfr h0 hs).2.1 hidx

private theorem readPairPre_splitHi {L : SlotIoLayout} {w idx : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0)
    (hidx : idx < L.pgL.nCap) : ReadPairPre w (L.splitCfgHi, idx) s :=
  readPairPre_split_of_bounds L.pgL.itemBase L.pgL.offTail hv (hv.hsplit h0 hs).2.1
    (inFrontier_split_elim hfr h0 hs).2.2 hidx

theorem realizesBounded_slotIoRead :
    RealizesBounded .exact slotIoReadProg
      (WordEncoding.encode (α := SlotIoLayout × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_readPairGen, realizesBounded_pageReadVirt] cases ⟨L, idx⟩
  all_goals obtain ⟨hv, hfr⟩ := h
  all_goals first
    | exact readPairPre_pairCfg hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitLo hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitHi hv hfr ‹_› ‹_› ‹_›
    | exact hv.hpaged ‹_›
    | exact inFrontier_paged hfr ‹_›
    | exact Nat.one_lt_two_pow hv.hw.ne'
    | simpa only [Nat.shiftLeft_eq, one_mul] using Nat.one_le_two_pow
    | (have := Nat.pow_lt_pow_right Nat.one_lt_two (hv.hwEq ▸ ‹L.pgL.qBits < L.pgL.w›)
       have : 1 ≤ 2 ^ L.pgL.qBits := Nat.one_le_two_pow
       simp only [Fits, Nat.shiftLeft_eq, one_mul]
       omega)

/-- `Memory.FramedTriple` specification for `slotIoReadProg` (`cost ≤ 18`, read-only `S = ∅`). -/
theorem slotIoReadProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len slack idx : ℕ}
    (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInvWithSlack s.mem len slack) (hidx : idx < len) :
    Memory.FramedTriple L.pgL.w s (slotIoReadProg (L, idx)) 18 ∅ fun r t =>
      r = slotIoPairAt L s.mem idx ∧ t = s := by
  dsimp only [slotIoReadProg]
  by_cases h0 : L.usePaged = 0
  · simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    have hlt : idx < L.pgL.nCap := hidx.trans_le hinv
    rw [ite_eq_left h0, ite_eq_left hlt]
    by_cases hs : L.sideBit = 0
    · rw [ite_eq_left hs]
      exact (readPairGenProg_framedTriple (readPairPre_pairCfg hvL hfr h0 hs hlt).2.2.2.2).mono
        (by decide) fun _ _ ⟨hr, ht⟩ =>
          ⟨hr.trans (by simp only [slotIoPairAt, arenaPairAt, PageArenaLayout.pairCfg, h0, hs,
            ↓reduceIte]), ht⟩
    · rw [ite_eq_right hs]
      refine (Memory.FramedTriple.read_bind (c := 4) (inFrontier_split_elim hfr h0 hs).1 ?_).mono
        (by decide) fun _ _ h => h
      simp only [slotIoPairAt, splitPairRead, SlotIoLayout.splitCfg, h0, hs, ↓reduceIte]
      by_cases hsp : idx < s.mem L.pgL.metaBase
      · rw [ite_eq_left hsp, ite_eq_left hsp]
        exact (readPairGenProg_framedTriple (readPairPre_splitLo hvL hfr h0 hs hlt).2.2.2.2).mono
          le_rfl fun _ _ ⟨hr, ht⟩ =>
            ⟨hr.trans (Prod.ext (Nat.mod_eq_of_lt (pairQuotAt_lt ..)).symm rfl), ht⟩
      · rw [ite_eq_right hsp, ite_eq_right hsp]
        have hr := readPairGenProg_framedTriple (readPairPre_splitHi hvL hfr h0 hs hlt).2.2.2.2
        have hot_w := (hvL.hsplit h0 hs).2.1
        by_cases hqw : L.pgL.qBits < L.pgL.w
        · framed_triple [hqw]
          simp only [SlotIoLayout.splitCfgHi, Nat.shiftLeft_eq, one_mul,
            Nat.and_two_pow_sub_one_eq_mod, and_self]
        · framed_triple [hqw]
          dsimp only [SlotIoLayout.splitCfgHi]
          refine ⟨Prod.ext (Nat.mod_eq_of_lt <| (pairQuotAt_lt ..).trans_le
            (Nat.pow_le_pow_right two_pos (by omega))).symm rfl, rfl⟩
  · simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    obtain ⟨hi, hps, hti, hvl, _, _⟩ := hinv
    rw [ite_eq_right h0, L.sideBit_ite_eq]
    exact (pageReadVirtBoundedProg_framedTriple (hvL.hwEq ▸ hvL.hpaged h0)
      (inFrontier_paged hfr h0) hi hps hti L.side (hvl.symm ▸ hidx)).mono le_rfl
      fun _ _ ⟨hr, ht⟩ => ⟨by simpa only [slotIoPairAt, h0, ↓reduceIte] using hr, ht⟩

/-- Write `(q, v)` at virtual index `idx` in `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 22`). -/
def slotIoWriteProg : SlotIoLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (idx, qv)) =>
    if L.usePaged = 0 then
      if idx < L.pgL.nCap then
        if L.sideBit = 0 then
          writePairGenProg ((L.pgL.pairCfg, idx), qv)
        else do
          let sp ← Memory.read L.pgL.metaBase
          if idx < sp then
            writePairGenProg ((L.splitCfgLo, idx), qv)
          else
            writePairGenProg ((L.splitCfgHi, idx), qv)
      else
        pure ()
    else
      pageWriteVirtBoundedProg (L.pgL, ((if L.sideBit = 0 then 0 else 1, idx), qv))

theorem rwConfined_slotIoWriteProg {L : SlotIoLayout} {idx q v : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoWriteProg (L, (idx, (q, v)))) := by
  unfold slotIoWriteProg
  refine Memory.RWConfined.ite (fun h0 => Memory.RWConfined.ite (fun hidx =>
    Memory.RWConfined.ite
      (fun hs => rwConfined_writePairGen hw hidx
        ((owned_direct h0 hs).trans hR) ((owned_direct h0 hs).trans hW))
      (fun hs => Memory.RWConfined.read_bind (hR (owned_split_meta h0 hs))
        (Memory.RWConfined.ite
          (fun _ => rwConfined_writePairGen hw hidx
            ((owned_split_lo h0 hs).trans hR) ((owned_split_lo h0 hs).trans hW))
          (fun _ => rwConfined_writePairGen hw hidx
            ((owned_split_hi h0 hs).trans hR) ((owned_split_hi h0 hs).trans hW)))))
    (fun _ => Memory.RWConfined.pure _))
    (fun h0 => rwConfined_pageWriteVirtBoundedProg hw ((owned_paged h0).trans hR)
      (Set.subset_union_right.trans ((owned_paged h0).trans hW)))

private theorem frontier_slotIoWriteProg {L : SlotIoLayout} {idx q v : ℕ} {s : Memory.State}
    (hw : 0 < L.pgL.w) :
    ((Memory.spec 0).clientState s (slotIoWriteProg (L, (idx, (q, v))))).frontier = s.frontier :=
  (rwConfined_slotIoWriteProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq

theorem realizesBounded_slotIoWrite :
    RealizesBounded .exact slotIoWriteProg
      (WordEncoding.encode (α := SlotIoLayout × (ℕ × (ℕ × ℕ)))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePairGen, realizesBounded_pageWriteVirt] cases ⟨L, idx, q, v⟩
  all_goals obtain ⟨hv, hfr⟩ := h
  all_goals first
    | exact readPairPre_pairCfg hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitLo hv hfr ‹_› ‹_› ‹_›
    | exact readPairPre_splitHi hv hfr ‹_› ‹_› ‹_›
    | exact hv.hpaged ‹_›
    | exact inFrontier_paged hfr ‹_›
    | exact Nat.one_lt_two_pow hv.hw.ne'

private theorem split_pair_congr_write {b₁ q₁ b₂ q₂ vB w d₁ d₂ q v qMask : ℕ} (mem : ℕ → ℕ)
    (hdisj : b₁ + wOffV q₁ vB w d₁ + 1 < b₂ + wOffQ q₂ vB w d₂ ∨
      b₂ + wOffV q₂ vB w d₂ + 1 < b₁ + wOffQ q₁ vB w d₁) :
    (pairQuotAt b₁ q₁ vB w (writePair b₂ q₂ vB w mem d₂ q v) d₁ % 2 ^ qMask,
     pairValAt b₁ q₁ vB w (writePair b₂ q₂ vB w mem d₂ q v) d₁) =
    (pairQuotAt b₁ q₁ vB w mem d₁ % 2 ^ qMask, pairValAt b₁ q₁ vB w mem d₁) := by
  have ⟨hq', hv'⟩ := Prod.mk.inj (pair_eq_of_writePair_outside (q := q) (v := v) mem hdisj)
  rw [hq', hv']

private theorem slotIoWriteProg_split_base {L : SlotIoLayout} {s : Memory.State}
    {len slack idx q v : ℕ} (base qB : ℕ)
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hle_nc : len ≤ L.pgL.nCap) (h0 : L.usePaged = 0) (hidx : idx < len)
    (hq_fit : qB ≤ L.pgL.w)
    (hfr_b : base + packedWords L.pgL.nCap (qB + L.pgL.vBits) L.pgL.w ≤ s.frontier)
    (howned : Set.Ico base (base + packedWords L.pgL.nCap (qB + L.pgL.vBits) L.pgL.w) ⊆ L.ownedSet)
    (hpost : ∀ idx₂ < len,
      slotIoPairAt L (writePair base qB L.pgL.vBits L.pgL.w s.mem idx q v) idx₂ =
        if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂) :
    Memory.FramedTriple L.pgL.w s
      (writePairGenProg ((⟨base, qB, L.pgL.vBits, L.pgL.w⟩, idx), (q, v))) 8 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        (∀ idx₂ < len,
          slotIoPairAt L t.mem idx₂ = if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem = extractPageUnperm L.pgL s.mem ∧
          ∀ idx₂ < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx₂ = slotIoPairAt L.partner s.mem idx₂) := by
  have hlt : idx < L.pgL.nCap := hidx.trans_le hle_nc
  have hwp := writePairGenProg_framedTriple (cfg := ⟨base, qB, L.pgL.vBits, L.pgL.w⟩)
    (n := L.pgL.nCap) (d := idx) (q := q) (v := v) hwf hq_fit hvL.hvBits hlt
    (readPairPre_split_of_bounds base qB hvL hq_fit hfr_b hlt).2.2.2.2
  exact hwp.weaken howned fun _ t ⟨hr, ht⟩ _ => ht ▸
    ⟨hr, wellFormed_writePair (cfg := ⟨base, qB, L.pgL.vBits, L.pgL.w⟩) hwf hq_fit hvL.hvBits,
      rfl, by simpa only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] using hle_nc, hpost,
      fun hne => absurd h0 hne⟩

private theorem slotIoWriteProg_split_framed {L : SlotIoLayout} {s : Memory.State}
    {len slack idx q v : ℕ} (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hfr : L.inFrontier s.frontier) (hle_nc : len ≤ L.pgL.nCap)
    (h0 : L.usePaged = 0) (hs : L.sideBit ≠ 0) (hidx : idx < len)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    Memory.FramedTriple L.pgL.w s
      (do
        let sp ← Memory.read L.pgL.metaBase
        if idx < sp then writePairGenProg ((L.splitCfgLo, idx), (q, v))
        else writePairGenProg ((L.splitCfgHi, idx), (q, v))) 9 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        (∀ idx₂ < len,
          slotIoPairAt L t.mem idx₂ = if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem = extractPageUnperm L.pgL s.mem ∧
          ∀ idx₂ < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx₂ = slotIoPairAt L.partner s.mem idx₂) := by
  obtain ⟨hq_ot, hot_w, hmb_od, hod_ib⟩ := hvL.hsplit h0 hs
  have hfr_sp := inFrontier_split_elim hfr h0 hs
  refine Memory.FramedTriple.read_bind (c := 8) hfr_sp.1 ?_
  by_cases hsp : idx < s.mem L.pgL.metaBase
  · rw [ite_eq_left hsp]
    refine slotIoWriteProg_split_base L.pgL.offDir L.pgL.qBits hwf hvL hle_nc h0 hidx
      hvL.hqBits hfr_sp.2.1 (owned_split_lo h0 hs) fun idx₂ _ => ?_
    have hm_mb : writePair L.pgL.offDir L.pgL.qBits L.pgL.vBits L.pgL.w s.mem idx q v
        L.pgL.metaBase = s.mem L.pgL.metaBase :=
      writePair_apply_of_outside s.mem (Or.inl (by omega))
    simp only [slotIoPairAt, splitPairRead, SlotIoLayout.splitCfg, h0, hs, ↓reduceIte, hm_mb]
    split_ifs with hsp₂ heq
    · subst heq
      simp only [pairQuotAt_writePair_self hvL.hw s.mem hq,
        pairValAt_writePair_self s.mem hv_lt, Nat.mod_eq_of_lt hq]
    · simp only [pairQuotAt_writePair_of_ne hvL.hw s.mem heq,
        pairValAt_writePair_of_ne hvL.hw s.mem heq]
    · omega
    · exact split_pair_congr_write s.mem
        (Or.inr (splitPair_word_lt hvL.hw (Nat.add_le_add_right hq_ot _) hod_ib (by omega)))
  · rw [ite_eq_right hsp]
    refine slotIoWriteProg_split_base L.pgL.itemBase L.pgL.offTail hwf hvL hle_nc h0 hidx
      hot_w hfr_sp.2.2 (owned_split_hi h0 hs) fun idx₂ _ => ?_
    have hm_mb : writePair L.pgL.itemBase L.pgL.offTail L.pgL.vBits L.pgL.w s.mem idx q v
        L.pgL.metaBase = s.mem L.pgL.metaBase :=
      writePair_apply_of_outside s.mem (Or.inl (by omega))
    have hq_hi : q < 2 ^ L.pgL.offTail := hq.trans_le (Nat.pow_le_pow_right two_pos hq_ot)
    simp only [slotIoPairAt, splitPairRead, SlotIoLayout.splitCfg, h0, hs, ↓reduceIte, hm_mb]
    split_ifs with hsp₂ _ heq
    · omega
    · exact split_pair_congr_write s.mem
        (Or.inl (splitPair_word_lt hvL.hw (Nat.add_le_add_right hq_ot _) hod_ib (by omega)))
    · subst heq
      simp only [pairQuotAt_writePair_self hvL.hw s.mem hq_hi,
        pairValAt_writePair_self s.mem hv_lt, Nat.mod_eq_of_lt hq]
    · simp only [pairQuotAt_writePair_of_ne hvL.hw s.mem heq,
        pairValAt_writePair_of_ne hvL.hw s.mem heq]

/-- `Memory.FramedTriple` specification for `slotIoWriteProg` (`cost ≤ 22`, modifies at most
`L.ownedSet`). -/
theorem slotIoWriteProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len slack idx q v : ℕ}
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInvWithSlack s.mem len slack) (hidx : idx < len)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    Memory.FramedTriple L.pgL.w s (slotIoWriteProg (L, (idx, (q, v)))) 22 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        (∀ idx₂ < len,
          slotIoPairAt L t.mem idx₂ = if idx₂ = idx then (q, v) else slotIoPairAt L s.mem idx₂) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem = extractPageUnperm L.pgL s.mem ∧
          ∀ idx₂ < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx₂ = slotIoPairAt L.partner s.mem idx₂) := by
  dsimp only [slotIoWriteProg]
  by_cases h0 : L.usePaged = 0
  · simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    rw [ite_eq_left h0, ite_eq_left (hidx.trans_le hinv)]
    by_cases hs : L.sideBit = 0
    · rw [ite_eq_left hs]
      refine (slotIoWriteProg_split_base L.pgL.itemBase L.pgL.qBits hwf hvL hinv h0 hidx
        hvL.hqBits (by simpa only [SlotIoLayout.inFrontier, h0, hs, ↓reduceIte] using hfr)
        (owned_direct h0 hs) fun idx₂ _ => by
          simp only [slotIoPairAt, arenaPairAt, h0, hs, ↓reduceIte]
          split_ifs with heq
          · subst heq
            simp only [pairQuotAt_writePair_self hvL.hw s.mem hq,
              pairValAt_writePair_self s.mem hv_lt]
          · simp only [pairQuotAt_writePair_of_ne hvL.hw s.mem heq,
              pairValAt_writePair_of_ne hvL.hw s.mem heq]).mono (by decide) fun _ _ h => h
    · rw [ite_eq_right hs]
      exact (slotIoWriteProg_split_framed hwf hvL hfr hinv h0 hs hidx hq hv_lt).mono
        (by decide) fun _ _ h => h
  · rw [ite_eq_right h0, L.sideBit_ite_eq]
    simp only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    obtain ⟨hi, hps, hti, hvl, hcs, hph⟩ := hinv
    exact (pageWriteVirtBoundedProg_framedTriple (hwf := hvL.hwEq ▸ hwf)
      (hvL := hvL.hwEq ▸ hvL.hpaged h0) (inFrontier_paged hfr h0)
      hi hps hti L.side (hvl.symm ▸ hidx) hq hv_lt).weaken
      (Set.subset_union_right.trans (owned_paged h0))
      fun _ t ⟨hr, hwft, hft, hu, hvirt⟩ _ =>
        ⟨hr, hvL.hwEq ▸ hwft, hft, by
          simpa only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte, hu] using
            ⟨hi, hps, hti, hvl, hcs, hph⟩,
          fun idx₂ hidx₂ => by
            simp only [slotIoPairAt, h0, ↓reduceIte, hvirt L.side idx₂ (hvl.symm ▸ hidx₂),
              true_and],
          fun _ => ⟨hu, fun idx₂ hidx₂ => by
            simp only [slotIoPairAt, SlotIoLayout.partner_usePaged, SlotIoLayout.partner_pgL, h0,
              ↓reduceIte, hvirt L.partner.side idx₂ hidx₂,
              ite_eq_right (mt And.left L.partner_side_ne)]⟩⟩

/-! ## Section 3: `slotIoSwapProg` -/

/-- Swap virtual slots `p₁` and `p₂` in `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 80`). -/
def slotIoSwapProg : SlotIoLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ = p₂ then
      pure ()
    else do
      let qv₁ ← slotIoReadProg (L, p₁)
      let qv₂ ← slotIoReadProg (L, p₂)
      slotIoWriteProg (L, (p₁, qv₂))
      slotIoWriteProg (L, (p₂, qv₁))

theorem rwConfined_slotIoSwapProg {L : SlotIoLayout} {p₁ p₂ : ℕ} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoSwapProg (L, (p₁, p₂))) := by
  unfold slotIoSwapProg
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
    Memory.RWConfined.bind_same
      ((rwConfined_slotIoReadProg hw hR).mono Set.Subset.rfl (Set.empty_subset _))
      (Memory.RWConfined.bind_same
        ((rwConfined_slotIoReadProg hw hR).mono Set.Subset.rfl (Set.empty_subset _))
        (Memory.RWConfined.bind_same (rwConfined_slotIoWriteProg hw hR hW)
          (rwConfined_slotIoWriteProg hw hR hW)))

theorem realizesBounded_slotIoSwap :
    RealizesBounded .exact slotIoSwapProg
      (WordEncoding.encode (α := SlotIoLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_slotIoRead, realizesBounded_slotIoWrite] cases ⟨L, p₁, p₂⟩
  all_goals have hw := h.1.hwEq ▸ h.1.hw
  all_goals simp only [frontier_slotIoReadProg hw, frontier_slotIoWriteProg hw, h.2]

/-- `Memory.FramedTriple` specification for `slotIoSwapProg` (`cost ≤ 80`, modifies at most
`L.ownedSet`). -/
theorem slotIoSwapProg_framedTriple {L : SlotIoLayout} {s : Memory.State}
    {len slack p₁ p₂ : ℕ} (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInvWithSlack s.mem len slack)
    (hp₁ : p₁ < len) (hp₂ : p₂ < len) :
    Memory.FramedTriple L.pgL.w s (slotIoSwapProg (L, (p₁, p₂))) 80 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem len slack ∧
        (∀ idx < len,
          slotIoPairAt L t.mem idx = (PhysSwap.mk p₁ p₂).apply (slotIoPairAt L s.mem) idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem = extractPageUnperm L.pgL s.mem ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  dsimp only [slotIoSwapProg]
  by_cases heq : p₁ = p₂
  · rw [ite_eq_left heq]
    exact Memory.FramedTriple.pure
      ⟨rfl, hwf, rfl, hinv, fun _ _ => by simp only [PhysSwap.apply, heq, ↓reduceIte],
        fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · rw [ite_eq_right heq]
    obtain ⟨hq1, hv1⟩ := slotIoPairAt_bounds (L := L) s.mem p₁
    obtain ⟨hq2, hv2⟩ := slotIoPairAt_bounds (L := L) s.mem p₂
    refine ((slotIoReadProg_framedTriple hvL hfr hinv hp₁).call_eq (Set.empty_subset _)
      ((slotIoReadProg_framedTriple hvL hfr hinv hp₂).call_eq (Set.empty_subset _)
      ((slotIoWriteProg_framedTriple hwf hvL hfr hinv hp₁ hq2 hv2).call (c₂ := 22) Set.Subset.rfl
        fun _ t₁ ⟨_, hwft1, hft1, hinv1, harr1, hpart1⟩ _ =>
          (slotIoWriteProg_framedTriple hwft1 hvL (hft1 ▸ hfr) hinv1 hp₂ hq1 hv1).mono le_rfl
            fun _ t₂ ⟨hr, hwft2, hft2, hinv2, harr2, hpart2⟩ =>
              ⟨hr, hwft2, hft2.trans hft1, hinv2, fun idx hidx => by
                rw [harr2 idx hidx]
                split_ifs with hi2
                · subst hi2
                  rw [PhysSwap.apply_p₂]
                · rw [harr1 idx hidx]
                  split_ifs with hi1
                  · subst hi1
                    rw [PhysSwap.apply_p₁]
                  · rw [PhysSwap.apply_of_ne _ _ hi1 hi2],
                fun hnz => L.partner_trans (hpart1 hnz) (hpart2 hnz)⟩))).mono
      (by decide) fun _ _ h => h

/-! ## Section 4: `slotIoAppendProg` and `slotIoPopBackProg` -/

/-- Append `(q, v)` at slot `len` in `L : SlotIoLayout` (`RealizesBounded .exact`, `¬ReadsWidth`,
cost `≤ 1400`). -/
def slotIoAppendProg : SlotIoLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (len, qv)) =>
    if L.usePaged = 0 then
      slotIoWriteProg (L, (len, qv))
    else
      pageAppendBoundedProg (L.pgL, (if L.sideBit = 0 then 0 else 1, qv))

theorem rwConfined_slotIoAppendProg {L : SlotIoLayout} {len q v : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoAppendProg (L, (len, (q, v)))) := by
  unfold slotIoAppendProg
  exact Memory.RWConfined.ite (fun _ => rwConfined_slotIoWriteProg hw hR hW)
    (fun h0 => rwConfined_pageAppendBoundedProg hw
      ((owned_paged h0).trans hR) ((owned_paged h0).trans hW))

theorem realizesBounded_slotIoAppend :
    RealizesBounded .exact slotIoAppendProg
      (WordEncoding.encode (α := SlotIoLayout × (ℕ × (ℕ × ℕ)))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_slotIoWrite, realizesBounded_pageAppendBounded] cases ⟨L, len, q, v⟩
  all_goals first
    | exact h.1.hpaged ‹_›
    | exact inFrontier_paged h.2 ‹_›
    | exact Nat.one_lt_two_pow h.1.hw.ne'

private theorem pageUnperm_virtAt_congr {u : PageUnpermState} {slack : ℕ}
    (hi : u.InvWithSlack slack) {arr₁ arr₂ : ℕ → ℕ × ℕ} {s : Bool} {idx : ℕ}
    (hidx : idx < u.st.virtLen s) (heq : ∀ p < u.st.totalItems, arr₁ p = arr₂ p) :
    u.virtAt arr₁ s idx = u.virtAt arr₂ s idx :=
  heq _ (hi.toPhys_lt hidx)

private theorem slotIoPaged_step_post {L : SlotIoLayout} {mem mem' : ℕ → ℕ}
    {res : PageUnpermState × List PhysSwap} {newLen : ℕ} (arr₁ : ℕ → ℕ × ℕ)
    (h0 : L.usePaged ≠ 0) (hi : (extractPageUnperm L.pgL mem).InvWithSlack 0)
    (hps : (extractPageUnperm L.pgL mem).st.pageSize = L.pgL.pgB)
    (hcs : 0 < (extractPageUnperm L.pgL mem).cleanPhase → L.side = true)
    (hi_res : res.1.InvWithSlack (if (extractPageUnperm L.pgL mem).cleanPhase = 0 then 0 else 24))
    (hp0 : (extractPageUnperm L.pgL mem).cleanPhase = 0 → res.1.cleanPhase = 0)
    (hph : res.1.cleanPhase < 4)
    (hps_r : res.1.st.pageSize = (extractPageUnperm L.pgL mem).st.pageSize)
    (hti_le : res.1.st.totalItems ≤ L.pgL.nCap) (hvl : res.1.st.virtLen L.side = newLen)
    (hvl_o : ∀ s ≠ L.side, res.1.st.virtLen s = (extractPageUnperm L.pgL mem).st.virtLen s)
    (hu : extractPageUnperm L.pgL mem' = res.1)
    (har : ∀ d < L.pgL.nCap, arenaPairAt L.pgL mem' d = applySwaps res.2 arr₁ d)
    (harr₁ : ∀ p < (extractPageUnperm L.pgL mem).st.totalItems, arr₁ p = arenaPairAt L.pgL mem p)
    (hvirt_o : ∀ idx < res.1.st.virtLen L.partner.side,
      res.1.virtAt (applySwaps res.2 arr₁) L.partner.side idx =
        (extractPageUnperm L.pgL mem).virtAt arr₁ L.partner.side idx) :
    L.StateInvWithSlack mem' newLen
      (if L.usePaged = 0 ∨ (extractPageUnperm L.pgL mem).cleanPhase = 0 then 0 else 24) ∧
    (∀ idx < newLen, slotIoPairAt L mem' idx = res.1.virtAt (applySwaps res.2 arr₁) L.side idx) ∧
    (extractPagePair L.pgL mem').virtLen L.partner.side =
      (extractPagePair L.pgL mem).virtLen L.partner.side ∧
    ∀ idx < (extractPagePair L.pgL mem).virtLen L.partner.side,
      slotIoPairAt L.partner mem' idx = slotIoPairAt L.partner mem idx := by
  have hst_t : extractPagePair L.pgL mem' = res.1.st := congrArg PageUnpermState.st hu
  refine ⟨by
    simp only [SlotIoLayout.StateInvWithSlack, h0, false_or, ↓reduceIte, hu]
    exact ⟨hi_res, hps_r.trans hps, hti_le, hvl,
      fun hpos' => hcs (Nat.pos_of_ne_zero fun hz => Nat.ne_of_gt hpos' (hp0 hz)), hph⟩,
    fun idx hidx => by
      simp only [slotIoPairAt, h0, ↓reduceIte, hu]
      exact pageUnperm_virtAt_congr hi_res (hvl.symm ▸ hidx) fun p hp => har p (hp.trans_le hti_le),
    hst_t ▸ hvl_o L.partner.side L.partner_side_ne, fun idx hidx => by
      simp only [slotIoPairAt, SlotIoLayout.partner_usePaged, SlotIoLayout.partner_pgL, h0,
        ↓reduceIte, hu]
      have hidx' : idx < res.1.st.virtLen L.partner.side :=
        (hvl_o L.partner.side L.partner_side_ne).symm ▸ hidx
      rw [pageUnperm_virtAt_congr hi_res hidx' fun p hp => har p (hp.trans_le hti_le),
        hvirt_o idx hidx']
      exact pageUnperm_virtAt_congr hi hidx harr₁⟩

/-- `Memory.FramedTriple` specification for `slotIoAppendProg` (`cost ≤ 1400`, modifies at most
`L.ownedSet`). -/
theorem slotIoAppendProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len q v : ℕ}
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInv s.mem len) (hcap : L.AppendCap s.mem len)
    (hq : q < 2 ^ L.pgL.qBits) (hv_lt : v < 2 ^ L.pgL.vBits) :
    let slack' :=
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple L.pgL.w s (slotIoAppendProg (L, (len, (q, v)))) 1400 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem (len + 1) slack' ∧
        (∀ idx < len + 1,
          slotIoPairAt L t.mem idx = if idx = len then (q, v) else slotIoPairAt L s.mem idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem =
            ((extractPageUnperm L.pgL s.mem).appendSlot L.side).1 ∧
          (extractPagePair L.pgL t.mem).virtLen L.partner.side =
            (extractPagePair L.pgL s.mem).virtLen L.partner.side ∧
          (extractPagePair L.pgL t.mem).totalItems =
            (extractPagePair L.pgL s.mem).totalItems + 1 ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  dsimp only [slotIoAppendProg]
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    have hinv1 : L.StateInvWithSlack s.mem (len + 1) 0 := by
      simpa only [SlotIoLayout.StateInvWithSlack, SlotIoLayout.AppendCap, h0, ↓reduceIte] using hcap
    exact (slotIoWriteProg_framedTriple hwf hvL hfr hinv1 (Nat.lt_succ_self len) hq hv_lt).mono
      (by decide) fun _ _ ⟨hr, hwft, hft, hinv', hp, _⟩ =>
        ⟨hr, hwft, hft, by simpa only [h0, true_or, ↓reduceIte] using hinv', hp,
          fun hne => absurd h0 hne⟩
  · rw [ite_eq_right h0, L.sideBit_ite_eq]
    simp only [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, SlotIoLayout.AppendCap, h0,
      ↓reduceIte] at hinv hcap
    obtain ⟨hi, hps, _, hvl, hcs, hph⟩ := hinv
    obtain ⟨hi_a, hp0_a, _, hph_a, hps_a, hvl_a, hvl_o, hti_a, _, _, hvirt_a⟩ :=
      PageUnpermState.appendSlot_spec hi hcs hph
    refine ((pageAppendBoundedProg_framedTriple (hwf := hvL.hwEq ▸ hwf)
      (hvL.hwEq ▸ hvL.hpaged h0) (inFrontier_paged hfr h0) hi hps hcap L.side hph hq hv_lt).weaken
      (owned_paged h0) fun _ t ⟨hr, hwft, hft, hu, har⟩ _ => ?_).mono (by decide) fun _ _ h => h
    obtain ⟨hinv', hpair', hvl_p, hpair_p⟩ := slotIoPaged_step_post _ h0 hi hps hcs hi_a hp0_a hph_a
      hps_a (hti_a ▸ hcap) (hvl_a.trans (congrArg (· + 1) hvl)) hvl_o hu har
      (fun _ hp => ite_eq_right hp.ne) fun idx hidx => by
        rw [hvirt_a _ L.partner.side idx hidx, ite_eq_right fun h => L.partner_side_ne h.1]
    refine ⟨hr, hvL.hwEq ▸ hwft, hft, hinv', fun idx hidx => ?_,
      fun _ => ⟨hu, hvl_p, (congrArg (·.st.totalItems) hu).trans hti_a, hpair_p⟩⟩
    rw [hpair' idx hidx, hvirt_a _ L.side idx (hvl_a.symm ▸ hvl.symm ▸ hidx)]
    by_cases heq : idx = len
    · subst heq
      simp only [hvl, ↓reduceIte, and_self]
    · simp only [heq, ↓reduceIte, hvl, and_false, slotIoPairAt, h0]
      exact pageUnperm_virtAt_congr hi (hvl.symm ▸ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hidx) heq)
        fun _ hp => ite_eq_right hp.ne

/-- Pop the last virtual slot (`len - 1`) from `L : SlotIoLayout` (`RealizesBounded .exact`,
`¬ReadsWidth`, cost `≤ 1400`). -/
def slotIoPopBackProg : SlotIoLayout → Memory.Prog Unit
  | L =>
    if L.usePaged = 0 then
      pure ()
    else
      pagePopBackBoundedProg (L.pgL, if L.sideBit = 0 then 0 else 1)

theorem rwConfined_slotIoPopBackProg {L : SlotIoLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.pgL.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (slotIoPopBackProg L) := by
  unfold slotIoPopBackProg
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure ())
    (fun h0 => rwConfined_pagePopBackBoundedProg hw
      ((owned_paged h0).trans hR) ((owned_paged h0).trans hW))

theorem realizesBounded_slotIoPopBack :
    RealizesBounded .exact slotIoPopBackProg
      (WordEncoding.encode (α := SlotIoLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pagePopBackBounded] cases L
  all_goals first
    | exact h.1.hpaged ‹_›
    | exact inFrontier_paged h.2 ‹_›
    | exact Nat.one_lt_two_pow h.1.hw.ne'

/-- `Memory.FramedTriple` specification for `slotIoPopBackProg` (`cost ≤ 1400`, modifies at most
`L.ownedSet`). -/
theorem slotIoPopBackProg_framedTriple {L : SlotIoLayout} {s : Memory.State} {len : ℕ}
    (hwf : Memory.WellFormed L.pgL.w s) (hvL : L.Valid L.pgL.w) (hfr : L.inFrontier s.frontier)
    (hinv : L.StateInv s.mem len) (hpos : 0 < len) :
    let slack' :=
      if L.usePaged = 0 ∨ (extractPageUnperm L.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple L.pgL.w s (slotIoPopBackProg L) 1400 L.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed L.pgL.w t ∧ t.frontier = s.frontier ∧
        L.StateInvWithSlack t.mem (len - 1) slack' ∧
        (∀ idx < len - 1, slotIoPairAt L t.mem idx = slotIoPairAt L s.mem idx) ∧
        (L.usePaged ≠ 0 →
          extractPageUnperm L.pgL t.mem =
            ((extractPageUnperm L.pgL s.mem).popBackSlot L.side).1 ∧
          (extractPagePair L.pgL t.mem).virtLen L.partner.side =
            (extractPagePair L.pgL s.mem).virtLen L.partner.side ∧
          (extractPagePair L.pgL t.mem).totalItems + 1 =
            (extractPagePair L.pgL s.mem).totalItems ∧
          ∀ idx < (extractPagePair L.pgL s.mem).virtLen L.partner.side,
            slotIoPairAt L.partner t.mem idx = slotIoPairAt L.partner s.mem idx) := by
  dsimp only
  unfold slotIoPopBackProg
  by_cases h0 : L.usePaged = 0
  · rw [ite_eq_left h0]
    simp only [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, by
      simpa only [SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] using
        (Nat.sub_le len 1).trans hinv,
      fun _ _ => rfl, fun hne => absurd h0 hne⟩
  · rw [ite_eq_right h0, L.sideBit_ite_eq]
    simp only [SlotIoLayout.StateInv, SlotIoLayout.StateInvWithSlack, h0, ↓reduceIte] at hinv
    obtain ⟨hi, hps, hti, hvl, hcs, hph⟩ := hinv
    obtain ⟨hi_p, hp0_p, _, hph_p, hps_p, hvl_p, hvl_o, hti_p, _, _, hvirt_p⟩ :=
      PageUnpermState.popBackSlot_spec hi (hvl.symm ▸ hpos) hph
    refine ((pagePopBackBoundedProg_framedTriple (hwf := hvL.hwEq ▸ hwf)
      (hvL.hwEq ▸ hvL.hpaged h0) (inFrontier_paged hfr h0)
      hi hps hti L.side hph (hvl.symm ▸ hpos)).weaken
      (owned_paged h0) fun _ t ⟨hr, hwft, hft, hu, har⟩ _ => ?_).mono (by decide) fun _ _ h => h
    obtain ⟨hinv', hpair', hvl_partner, hpair_partner⟩ := slotIoPaged_step_post _ h0 hi hps hcs hi_p
      hp0_p hph_p hps_p (by omega) (hvl_p.trans (congrArg (· - 1) hvl)) hvl_o hu har
      (fun _ _ => rfl) fun idx hidx => hvirt_p _ L.partner.side idx hidx
    have htot_pos : 0 < (extractPageUnperm L.pgL s.mem).st.totalItems :=
      (Nat.zero_le _).trans_lt (hi.toPhys_lt (hvl.symm ▸ hpos))
    exact ⟨hr, hvL.hwEq ▸ hwft, hft, hinv', fun idx hidx => by
      rw [hpair' idx hidx, hvirt_p _ L.side idx (hvl_p.symm ▸ hvl.symm ▸ hidx)]
      simp only [slotIoPairAt, h0, ↓reduceIte],
      fun _ => ⟨hu, hvl_partner, by
        change (extractPageUnperm L.pgL t.mem).st.totalItems + 1 =
          (extractPageUnperm L.pgL s.mem).st.totalItems
        rw [hu, hti_p]
        omega, hpair_partner⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
