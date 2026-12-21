/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.WindowOps
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctHash
import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost
import CslibFrontier.Tactic.WramOmega

/-!
# Metadata Frame Laws, Circular-Window Effects, and Compacted Slot Resolution

This module connects the low-level `Memory.Prog` primitives in `WindowOps.lean` to the pure
metadata and circular-window invariants in `Compaction.lean` and `SuccinctHash.lean`:
* cross-region non-interference and `Function.update` laws for `compLmAt`, `compGmAt`, `compTDAt`,
  `compDTAt`, `compQuotAt`, and `compValAt`;
* state-transition specifications for `winGrowRightGenProg`, `winGrowLeftGenProg`,
  `winShrinkRightGenProg`, and `winShrinkLeftGenProg`;
* register-width bounds `fits_mkCompParams` and `fits_const_of_offCompItems`;
* compacted owner-bucket recovery (`recoverOwnerBucketGenProg`) and mathematical key
  reconstruction `reconstructKeyAt` (whose bijection `reconstructKeyAt_spec` is proved in
  `InEpoch.lean`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.recoverOwnerBucketGenProg`:
  compacted owner-bucket recovery accessor.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.reconstructKeyAt`:
  mathematical key reconstruction at dense index `d < n`.

## Main results

* `winGrowRightGenProg_effect`, `winGrowLeftGenProg_effect`, `winShrinkRightGenProg_effect`,
  `winShrinkLeftGenProg_effect`: circular-window effect laws on `Memory.State`.
* `fits_mkCompParams`: all 36 words of `mkCompParams U V w N` fit in `w` bits.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local simp] prog_clientResult_bind StateTransitionSpec.clientState_bind
  prog_clientResult_pure StateTransitionSpec.clientState_pure

/-! ## Section 1: Cross-Region Congruence and Pure `Function.update` Frame Laws -/

theorem compLmAt_congr {metaBase U w N : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, metaBase + offCompLM U w N ≤ addr ∧ addr < metaBase + offCompGM U w N →
      mem₁ addr = mem₂ addr) :
    compLmAt metaBase U w N mem₁ = compLmAt metaBase U w N mem₂ := by
  funext ⟨c, idx⟩
  dsimp only [compLmAt]
  split_ifs with hc
  · exact readPacked_congr hw (fun addr haddr => h addr (by stride_omega)) hc.2
  · rfl

theorem compGmAt_congr {metaBase U w N : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, metaBase + offCompGM U w N ≤ addr ∧ addr < metaBase + offTailToDense U w N →
      mem₁ addr = mem₂ addr) :
    compGmAt metaBase U w N mem₁ = compGmAt metaBase U w N mem₂ :=
  packedView_congr hw (fun addr haddr => h addr (by wram_omega))

theorem compTDAt_congr {metaBase U w N : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, metaBase + offTailToDense U w N ≤ addr ∧ addr < metaBase + offDenseToTail U w N →
      mem₁ addr = mem₂ addr) :
    compTDAt metaBase U w N mem₁ = compTDAt metaBase U w N mem₂ :=
  packedView_congr hw (fun addr haddr => h addr (by wram_omega))

theorem compDTAt_congr {metaBase U w N : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, metaBase + offDenseToTail U w N ≤ addr ∧ addr < metaBase + offCompItems U w N →
      mem₁ addr = mem₂ addr) :
    compDTAt metaBase U w N mem₁ = compDTAt metaBase U w N mem₂ :=
  packedView_congr hw (fun addr haddr => h addr (by wram_omega))

/-- The four compacted metadata views depend only on the words between local metadata and items. -/
theorem compMeta_congr {metaBase U w N : ℕ} (hw : 0 < w) {mem mem' : ℕ → ℕ}
    (h : ∀ a, metaBase + offCompLM U w N ≤ a → a < metaBase + offCompItems U w N →
      mem' a = mem a) :
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem :=
  ⟨compLmAt_congr hw fun a ha => h a ha.1 (by wram_omega),
   compGmAt_congr hw fun a ha => h a (by wram_omega) (by wram_omega),
   compTDAt_congr hw fun a ha => h a (by wram_omega) (by wram_omega),
   compDTAt_congr hw fun a ha => h a (by wram_omega) ha.2⟩

/-- The epoch hash depends only on the words between the header and local metadata. -/
theorem epochHashRep_congr {base U w N : ℕ} {θ : QuotHashSeed U N} {mem mem' : ℕ → ℕ}
    (hrep : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ mem)
    (h : ∀ a, base + epochHdrWords ≤ a → a < base + offCompLM U w N → mem' a = mem a) :
    ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ mem' :=
  have heq a hlo hhi := (h a hlo (by
    simpa only [offCompLM, epochHashSpace, epochQBits, epochHashB, qBits, hashB, Nat.add_assoc]
      using hhi)).symm
  ⟨ReducedKWise.tableRep_congr hrep.1 heq, ReducedKWise.seedRep_congr hrep.2 heq⟩

/-- Changing words below the local metadata preserves both the global metadata and the coupling
to the same fixed-layout state. -/
theorem fixedCoupled_of_above_lm {metaBase itemBase U V w N : ℕ}
    {s_fix s₀ s₁ : Memory.State} (hw : 0 < w)
    (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s₀)
    (habove : ∀ a, metaBase + offCompLM U w N ≤ a → s₁.mem a = s₀.mem a) :
    compGmAt metaBase U w N s₁.mem = compGmAt metaBase U w N s₀.mem ∧
    FixedCoupled metaBase itemBase U V w N s_fix s₁ := by
  obtain ⟨hlm, hgm, htd, hdt⟩ := compMeta_congr hw fun a ha _ => habove a ha
  exact ⟨hgm, hcpl.of_views_eq rfl hlm hgm htd hdt
    (compQuotAt_congr hw fun a ha => habove a (by wram_omega))
    (compValAt_congr hw fun a ha => habove a (by wram_omega))⟩

/-- Updating `LocalMeta[c, idx] := val` updates `compLmAt` via `Function.update` and preserves
all other metadata views, dense item views (`metaBase + offCompItems ≤ itemBase`), and outside
memory. -/
theorem writeCompLM_effect {metaBase itemBase U V w N m_items idx val : ℕ} (c : Fin 9)
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hidx : idx < totalMicroBuckets N) (hval : val < 2 ^ effBucketPosBits N) (mem : ℕ → ℕ) :
    let mem' := writePacked (metaBase + offCompLMSub U w N c.val)
      (effBucketPosBits N) w mem idx val
    compLmAt metaBase U w N mem' = Function.update (compLmAt metaBase U w N mem) (c.val, idx) val ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem ∧
    compQuotAt itemBase U V w N m_items mem' = compQuotAt itemBase U V w N m_items mem ∧
    compValAt itemBase U V w N m_items mem' = compValAt itemBase U V w N m_items mem ∧
    (∀ a, ¬(metaBase + offCompLM U w N ≤ a ∧ a < metaBase + offCompGM U w N) →
      mem' a = mem a) := by
  intro mem'
  have hw_out := writePacked_writeOutside (base := metaBase + offCompLMSub U w N c.val)
    (k := effBucketPosBits N) (val := val) hw hidx (lo := metaBase + offCompLM U w N)
    (hi := metaBase + offCompGM U w N) (by wram_omega) (by stride_omega) mem
  refine ⟨funext fun ⟨c', idx'⟩ => ?_,
    compGmAt_congr hw (hw_out.eq_on_disjoint (Or.inl le_rfl)),
    compTDAt_congr hw (hw_out.eq_on_disjoint (Or.inl (by wram_omega))),
    compDTAt_congr hw (hw_out.eq_on_disjoint (Or.inl (by wram_omega))),
    compQuotAt_congr hw fun a ha => hw_out.eq_outside a (by wram_omega),
    compValAt_congr hw fun a ha => hw_out.eq_outside a (by wram_omega), hw_out.eq_outside⟩
  simp only [compLmAt, Function.update_apply]
  split_ifs with hc' hci hci
  · rcases Prod.mk.inj hci with ⟨rfl, rfl⟩
    exact readPacked_writePacked_self _ _ _ _ _ hval
  · rcases eq_or_ne c' c.val with rfl | hce
    · exact readPacked_writePacked_of_ne hw mem (fun h => hci (Prod.ext rfl h)) val
    · exact readPacked_congr hw (fun a ha =>
        (writePacked_writeOutside hw hidx le_rfl le_rfl mem).eq_outside a
          (by rcases lt_or_gt_of_ne hce with _ | _ <;> stride_omega)) hc'.2
  · rcases Prod.mk.inj hci with ⟨rfl, rfl⟩
    exact absurd ⟨c.isLt, hidx⟩ hc'
  · rfl

/-- Shared update and frame law for writing to a `globalPtrBits N`-packed metadata slice
`[metaBase + off, metaBase + hi)` lying inside `[metaBase + offCompGM, metaBase + offCompItems)`. -/
private theorem writeCompPtrSlice_frame
    {metaBase itemBase U V w N m_items len idx val : ℕ} (off hi : ℕ)
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hidx : idx < len) (hval : val < 2 ^ globalPtrBits N)
    (hlo : offCompGM U w N ≤ off)
    (hlen : off + packedWords len (globalPtrBits N) w ≤ hi)
    (hhi : hi ≤ offCompItems U w N)
    (mem : ℕ → ℕ) :
    let mem' := writePacked (metaBase + off) (globalPtrBits N) w mem idx val
    (fun i => if i < len then readPacked (metaBase + off) (globalPtrBits N) w mem' i else 0) =
      Function.update
        (fun i => if i < len then readPacked (metaBase + off) (globalPtrBits N) w mem i else 0)
        idx val ∧
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    (DisjointIntervals (offCompGM U w N) (offTailToDense U w N) off hi →
      compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem) ∧
    (DisjointIntervals (offTailToDense U w N) (offDenseToTail U w N) off hi →
      compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem) ∧
    (DisjointIntervals (offDenseToTail U w N) (offCompItems U w N) off hi →
      compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem) ∧
    compQuotAt itemBase U V w N m_items mem' = compQuotAt itemBase U V w N m_items mem ∧
    compValAt itemBase U V w N m_items mem' = compValAt itemBase U V w N m_items mem ∧
    (∀ a, ¬(metaBase + off ≤ a ∧ a < metaBase + hi) → mem' a = mem a) := by
  have hw_out := writePacked_writeOutside (base := metaBase + off) (k := globalPtrBits N)
    (val := val) hw hidx (lo := metaBase + off) (hi := metaBase + hi) le_rfl (by omega) mem
  have hshift {a b} (h : DisjointIntervals a b off hi) :
      DisjointIntervals (metaBase + off) (metaBase + hi) (metaBase + a) (metaBase + b) :=
    h.symm.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))
  exact ⟨readPacked_writePacked_bounded hw hidx hval mem,
    compLmAt_congr hw (hw_out.eq_on_disjoint (Or.inr (by omega))),
    fun hd => compGmAt_congr hw (hw_out.eq_on_disjoint (hshift hd)),
    fun hd => compTDAt_congr hw (hw_out.eq_on_disjoint (hshift hd)),
    fun hd => compDTAt_congr hw (hw_out.eq_on_disjoint (hshift hd)),
    compQuotAt_congr hw fun a ha => hw_out.eq_outside a (by omega),
    compValAt_congr hw fun a ha => hw_out.eq_outside a (by omega), hw_out.eq_outside⟩

/-- Updating `GlobalMeta[idx] := val` updates `compGmAt` via `Function.update` and preserves all
other views and outside memory. -/
theorem writeCompGM_effect {metaBase itemBase U V w N m_items idx val : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hidx : idx < globalMetaLen N) (hval : val < 2 ^ globalPtrBits N) (mem : ℕ → ℕ) :
    let mem' := writePacked (metaBase + offCompGM U w N) (globalPtrBits N) w mem idx val
    compGmAt metaBase U w N mem' = Function.update (compGmAt metaBase U w N mem) idx val ∧
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem ∧
    compQuotAt itemBase U V w N m_items mem' = compQuotAt itemBase U V w N m_items mem ∧
    compValAt itemBase U V w N m_items mem' = compValAt itemBase U V w N m_items mem ∧
    (∀ a, ¬(metaBase + offCompGM U w N ≤ a ∧ a < metaBase + offTailToDense U w N) →
      mem' a = mem a) :=
  let ⟨hupd, hlm, _, htd, hdt, hq, hv, hout⟩ := writeCompPtrSlice_frame (itemBase := itemBase)
    (U := U) (V := V) (m_items := m_items) (offCompGM U w N) (offTailToDense U w N) hw hitem hidx
    hval le_rfl (by wram_omega) (by wram_omega) mem
  ⟨hupd, hlm, htd (Or.inr le_rfl), hdt (Or.inr (by wram_omega)), hq, hv, hout⟩

/-- Updating `TailToDense[t] := val` updates `compTDAt` via `Function.update` and preserves all
other views and outside memory. -/
theorem writeCompTD_effect {metaBase itemBase U V w N m_items t val : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (ht : t < maxTailItems N) (hval : val < 2 ^ globalPtrBits N) (mem : ℕ → ℕ) :
    let mem' := writePacked (metaBase + offTailToDense U w N) (globalPtrBits N) w mem t val
    compTDAt metaBase U w N mem' = Function.update (compTDAt metaBase U w N mem) t val ∧
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem ∧
    compQuotAt itemBase U V w N m_items mem' = compQuotAt itemBase U V w N m_items mem ∧
    compValAt itemBase U V w N m_items mem' = compValAt itemBase U V w N m_items mem ∧
    (∀ a, ¬(metaBase + offTailToDense U w N ≤ a ∧ a < metaBase + offDenseToTail U w N) →
      mem' a = mem a) :=
  let ⟨hupd, hlm, hgm, _, hdt, hq, hv, hout⟩ := writeCompPtrSlice_frame (itemBase := itemBase)
    (U := U) (V := V) (m_items := m_items) (offTailToDense U w N) (offDenseToTail U w N) hw hitem
    ht hval (by wram_omega) (by wram_omega) (by wram_omega) mem
  ⟨hupd, hlm, hgm (Or.inl le_rfl), hdt (Or.inr le_rfl), hq, hv, hout⟩

/-- Updating `DenseToTail[r] := val` updates `compDTAt` via `Function.update` and preserves all
other views and outside memory. -/
theorem writeCompDT_effect {metaBase itemBase U V w N m_items r val : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hr : r < maxTailItems N) (hval : val < 2 ^ globalPtrBits N) (mem : ℕ → ℕ) :
    let mem' := writePacked (metaBase + offDenseToTail U w N) (globalPtrBits N) w mem r val
    compDTAt metaBase U w N mem' = Function.update (compDTAt metaBase U w N mem) r val ∧
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compQuotAt itemBase U V w N m_items mem' = compQuotAt itemBase U V w N m_items mem ∧
    compValAt itemBase U V w N m_items mem' = compValAt itemBase U V w N m_items mem ∧
    (∀ a, ¬(metaBase + offDenseToTail U w N ≤ a ∧ a < metaBase + offCompItems U w N) →
      mem' a = mem a) :=
  let ⟨hupd, hlm, hgm, htd, _, hq, hv, hout⟩ := writeCompPtrSlice_frame (itemBase := itemBase)
    (U := U) (V := V) (m_items := m_items) (offDenseToTail U w N) (offCompItems U w N) hw hitem hr
    hval (by wram_omega) (by wram_omega) le_rfl mem
  ⟨hupd, hlm, hgm (Or.inl (by wram_omega)), htd (Or.inl le_rfl), hq, hv, hout⟩

/-- Writing a dense quotient at `itemBase` (`metaBase + offCompItems ≤ itemBase`) preserves all
metadata views at `metaBase`. -/
theorem writeCompQuot_meta_frame {metaBase itemBase U V w N d q : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (mem : ℕ → ℕ) :
    let mem' := writeCompQuot itemBase U V w N mem d q
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem :=
  compMeta_congr hw fun _ _ ha => writeCompQuot_outside hw (Nat.lt_succ_self d) mem (by omega)

/-- Writing a dense value at `itemBase` (`metaBase + offCompItems ≤ itemBase`) preserves all
metadata views at `metaBase`. -/
theorem writeCompVal_meta_frame {metaBase itemBase U V w N d v : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (mem : ℕ → ℕ) :
    let mem' := writeCompVal itemBase U V w N mem d v
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem :=
  compMeta_congr hw fun _ _ ha => writeCompVal_outside hw (Nat.lt_succ_self d) mem (by omega)

/-! ## Section 2: Circular-Window State-Transition Specifications -/

private theorem winUpdatePair_effect_core {metaBase itemBase U V w N m_items t c : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (ht : t < maxTailItems N) (hc : c < maxTailItems N) (s : Memory.State) :
    let mem₁ := writePacked (metaBase + offTailToDense U w N) (globalPtrBits N) w s.mem t c
    let mem₂ := writePacked (metaBase + offDenseToTail U w N) (globalPtrBits N) w mem₁ c t
    compTDAt metaBase U w N mem₂ = Function.update (compTDAt metaBase U w N s.mem) t c ∧
    compDTAt metaBase U w N mem₂ =
      Function.update (compDTAt metaBase U w N s.mem) c t ∧
    compLmAt metaBase U w N mem₂ = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N mem₂ = compGmAt metaBase U w N s.mem ∧
    compQuotAt itemBase U V w N m_items mem₂ = compQuotAt itemBase U V w N m_items s.mem ∧
    compValAt itemBase U V w N m_items mem₂ = compValAt itemBase U V w N m_items s.mem ∧
    (∀ a, ¬(metaBase + offTailToDense U w N ≤ a ∧ a < metaBase + offCompItems U w N) →
      mem₂ a = s.mem a) :=
  let hM := maxTailItems_le_of_pos (Nat.zero_lt_of_lt ht)
  let ⟨htd1, hlm1, hgm1, hdt1, hq1, hv1, hout1⟩ := writeCompTD_effect (itemBase := itemBase)
    (U := U) (V := V) (m_items := m_items) (val := c) hw hitem ht
    (lt_two_pow_globalPtrBits_of_le_n_max (by omega)) s.mem
  let ⟨hdt2, hlm2, hgm2, htd2, hq2, hv2, hout2⟩ := writeCompDT_effect (itemBase := itemBase)
    (U := U) (V := V) (m_items := m_items) (val := t) hw hitem hc
    (lt_two_pow_globalPtrBits_of_le_n_max (by omega)) _
  ⟨htd2.trans htd1, hdt2.trans (congrArg (Function.update · c t) hdt1), hlm2.trans hlm1,
    hgm2.trans hgm1, hq2.trans hq1, hv2.trans hv1,
    fun a ha => (hout2 a (by wram_omega)).trans (hout1 a (by wram_omega))⟩

theorem winGrowRightGenProg_effect {metaBase itemBase U V w N m_items b_win n_win : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hn : n_win < maxTailItems N) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s
      (winGrowRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win)))
    s'.frontier = s.frontier ∧
    compTDAt metaBase U w N s'.mem =
      (winGrowRight (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).1 ∧
    compDTAt metaBase U w N s'.mem =
      (winGrowRight (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).2 ∧
    compLmAt metaBase U w N s'.mem = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N s'.mem = compGmAt metaBase U w N s.mem ∧
    compQuotAt itemBase U V w N m_items s'.mem = compQuotAt itemBase U V w N m_items s.mem ∧
    compValAt itemBase U V w N m_items s'.mem = compValAt itemBase U V w N m_items s.mem ∧
    (∀ a, ¬(metaBase + offTailToDense U w N ≤ a ∧ a < metaBase + offCompItems U w N) →
      s'.mem a = s.mem a) := by
  simpa only [clientState_winGrowRightGenProg] using
    ⟨trivial, winUpdatePair_effect_core hw hitem hn (Nat.mod_lt _ (by omega)) s⟩

theorem winGrowLeftGenProg_effect {metaBase itemBase U V w N m_items b_win n_win : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hn : n_win < maxTailItems N) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s
      (winGrowLeftGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win)))
    s'.frontier = s.frontier ∧
    compTDAt metaBase U w N s'.mem =
      (winGrowLeft (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).1 ∧
    compDTAt metaBase U w N s'.mem =
      (winGrowLeft (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).2 ∧
    compLmAt metaBase U w N s'.mem = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N s'.mem = compGmAt metaBase U w N s.mem ∧
    compQuotAt itemBase U V w N m_items s'.mem = compQuotAt itemBase U V w N m_items s.mem ∧
    compValAt itemBase U V w N m_items s'.mem = compValAt itemBase U V w N m_items s.mem ∧
    (∀ a, ¬(metaBase + offTailToDense U w N ≤ a ∧ a < metaBase + offCompItems U w N) →
      s'.mem a = s.mem a) := by
  simpa only [clientState_winGrowLeftGenProg] using
    ⟨trivial, winUpdatePair_effect_core hw hitem hn (Nat.mod_lt _ (by omega)) s⟩

theorem winShrinkRightGenProg_effect {metaBase itemBase U V w N m_items b_win n_win : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hn : n_win < maxTailItems N)
    (s : Memory.State)
    (hdt_lt : compDTAt metaBase U w N s.mem ((b_win + n_win) % maxTailItems N) < maxTailItems N)
    (htd_lt : compTDAt metaBase U w N s.mem n_win < maxTailItems N) :
    let s' := (Memory.spec 0).clientState s
      (winShrinkRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win)))
    s'.frontier = s.frontier ∧
    compTDAt metaBase U w N s'.mem =
      (winShrinkRight (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).1 ∧
    compDTAt metaBase U w N s'.mem =
      (winShrinkRight (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).2 ∧
    compLmAt metaBase U w N s'.mem = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N s'.mem = compGmAt metaBase U w N s.mem ∧
    compQuotAt itemBase U V w N m_items s'.mem = compQuotAt itemBase U V w N m_items s.mem ∧
    compValAt itemBase U V w N m_items s'.mem = compValAt itemBase U V w N m_items s.mem ∧
    (∀ a, ¬(metaBase + offTailToDense U w N ≤ a ∧ a < metaBase + offCompItems U w N) →
      s'.mem a = s.mem a) := by
  simpa only [clientState_winShrinkRightGenProg (Nat.mod_lt _ (by omega)) hn] using
    ⟨trivial, winUpdatePair_effect_core hw hitem hdt_lt htd_lt s⟩

theorem winShrinkLeftGenProg_effect {metaBase itemBase U V w N m_items b_win n_win : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hn : n_win < maxTailItems N)
    (s : Memory.State)
    (hdt_lt : compDTAt metaBase U w N s.mem (b_win % maxTailItems N) < maxTailItems N)
    (htd_lt : compTDAt metaBase U w N s.mem n_win < maxTailItems N) :
    let s' := (Memory.spec 0).clientState s
      (winShrinkLeftGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win)))
    s'.frontier = s.frontier ∧
    compTDAt metaBase U w N s'.mem =
      (winShrinkLeft (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).1 ∧
    compDTAt metaBase U w N s'.mem =
      (winShrinkLeft (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).2 ∧
    compLmAt metaBase U w N s'.mem = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N s'.mem = compGmAt metaBase U w N s.mem ∧
    compQuotAt itemBase U V w N m_items s'.mem = compQuotAt itemBase U V w N m_items s.mem ∧
    compValAt itemBase U V w N m_items s'.mem = compValAt itemBase U V w N m_items s.mem ∧
    (∀ a, ¬(metaBase + offTailToDense U w N ≤ a ∧ a < metaBase + offCompItems U w N) →
      s'.mem a = s.mem a) := by
  simpa only [clientState_winShrinkLeftGenProg (Nat.mod_lt _ (by omega)) hn] using
    ⟨trivial, winUpdatePair_effect_core hw hitem hdt_lt htd_lt s⟩

/-! ## Section 3: Register-Width Bounds (`fits_mkCompParams`) -/

theorem fits_const_of_offCompItems {U w N metaBase c : ℕ}
    (hfit : Fits w (metaBase + offCompItems U w N)) (hc : c ≤ 225) : Fits w c := by
  wram_omega

theorem fits_of_le_max_N_one {U w N x : ℕ} (hw : 0 < w) (hnU : N ≤ U) (hU : U < 2 ^ w)
    (hx : x ≤ max N 1) : Fits w x :=
  (max_n_one_lt_two_pow_w hw hnU hU).of_le hx

theorem fits_of_le_globalMetaLen_comp {U w N x : ℕ} (hb_pos : 0 < bucketBits N)
    (hw : 0 < w) (hnU : N ≤ U) (hU : U < 2 ^ w) (hx : x ≤ globalMetaLen N) : Fits w x :=
  (max_n_one_lt_two_pow_w hw hnU hU).of_le
    ((hx.trans (globalMetaLen_le_of_bucketBits_pos hb_pos)).trans (le_max_left N 1))

/-- Every entry of `mkCompParams U V w N` fits in a `w`-bit word whenever `0 < w`, `0 < N`,
`N ≤ U < 2 ^ w`, `V ≤ 2 ^ w`, and `Fits w (metaBase + offCompItems U w N)`. -/
theorem fits_mkCompParams {U V w N metaBase : ℕ}
    (hw : 0 < w) (hnU : N ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (metaBase + offCompItems U w N)) (i : Fin 36) :
    Fits w (mkCompParams U V w N i) := by
  have hmax := max_n_one_lt_two_pow_w hw hnU hU
  have h2b := (Nat.pow_le_pow_right two_pos (bucketBits_le_totalMicroBits N)).trans
    (totalMicroBuckets_le N)
  have hmicro : Fits w (numMicroPerBucket N) := by
    fits [totalMicroBuckets_eq_mul N, numBuckets_pos N, totalMicroBuckets_le N]
  obtain ⟨h1, h2, h3, h4⟩ : Fits w (2 * slabSize N) ∧ Fits w (dirSlabsPerBucket N) ∧
      Fits w (tailCapPerBucket N) ∧ Fits w (gmSlabMetaBase N) := by
    rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
    · have := fits_const_of_offCompItems hfit (c := 7) (by decide)
      simp only [slabSize, slabBits, dirSlabsPerBucket, tailCapPerBucket, gmSlabMetaBase,
        gmTailOwnerBase, gmTailPtrBase, gmSlabDirBase, maxTailItems, numBuckets, hb0, ↓reduceIte,
        pow_zero, mul_one, mul_zero, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> fits
    · have hlen := gmSlabMetaBase_add_eq_globalMetaLen hb_pos
      have := fits_of_le_globalMetaLen_comp hb_pos hw hnU hU le_rfl
      have := (slabSize_eq_sq_of_pos hb_pos).1
      exact ⟨by
        fits [numBuckets_mul_slabScale_cubed_le hb_pos, numBuckets_pos N, two_le_slabScale N],
        fits_of_le_globalMetaLen_comp hb_pos hw hnU hU (dirSlabsPerBucket_le_globalMetaLen hb_pos),
        fits_of_le_globalMetaLen_comp hb_pos hw hnU hU (tailCapPerBucket_le_globalMetaLen hb_pos),
        by wram_omega [hlen]⟩
  have := Nat.lt_two_pow_self (n := w)
  have := quotientBits_le_of_le_pow (n := N) hU.le
  have := Nat.clog_le_of_le_pow hV
  have := effBucketPosBits_le_of_lt_pow hnU hU
  have := globalPtrBits_le_of_lt_pow hnU hU
  have := Nat.min_le_left N (effBucketCap N)
  have := slabSize_le_max_n_one N
  have := Nat.lt_two_pow_self (n := bucketBits N)
  simp only [Fits] at *
  fin_cases i <;> simp only [mkCompParams, valBits] <;> first | omega | wram_omega

/-! ## Section 4: Owner-Bucket Recovery and Key Reconstruction -/

private def recoverOwnerTailProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, metaBase), d) => do
    let r ← pure (d % cpMaxTail cp)
    let t ← readCompDTGenProg ((cp, metaBase), r)
    let idx ← pure (cpGmTailOwnerBase cp + t)
    let desc ← readCompGMGenProg ((cp, metaBase), idx)
    pure (desc / cpTailCap cp)

private def RecoverOwnerTailPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), d), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      0 < bucketBits N ∧ 0 < maxTailItems N ∧
      compDTAt metaBase U w N s.mem (d % maxTailItems N) < maxTailItems N

private theorem realizesBounded_recoverOwnerTail :
    RealizesBounded .exact recoverOwnerTailProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      RecoverOwnerTailPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompDTGen, realizesBounded_readCompGMGen]
  all_goals
    rcases d with ⟨⟨_, metaBase⟩, idx_d⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hM_pos, ht_M⟩ := h
    have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
      ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
    have hr_lt := Nat.mod_lt idx_d hM_pos
    have hidx_lt := gmTailOwnerIdx_lt hb_pos ht_M
    simp only [cpMaxTail_mk, cpGmTailOwnerBase_mk, cpTailCap_mk,
      clientResult_readCompDTGenProg hr_lt, clientState_readCompDTGenProg] at *
    first
    | omega
    | exact ⟨henv, by assumption⟩
    | wram_omega [hidx_lt, globalMetaLen_le_of_bucketBits_pos hb_pos]
    | have := slabSize_pos N
      simp only [tailCapPerBucket, hb_pos.ne', ↓reduceIte]
      omega

private theorem gmSlabOwnerBIdx_add4 (N p : ℕ) :
    gmSlabMetaBase N + (p + p + (p + p)) = gmSlabOwnerBIdx N p := by
  wram_omega

private theorem gmSlabOwnerBIdx_div_lt {U w N metaBase d : ℕ} {mem : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hslot : SlotStoreInv N (compGmAt metaBase U w N mem))
    (hd : d < compGmAt metaBase U w N mem 0 * slabSize N) :
    gmSlabOwnerBIdx N (d / slabSize N) < globalMetaLen N :=
  have := slabSize_pos N
  gmSlabOwnerBIdx_lt hb_pos <|
    (by stride_omega : d / slabSize N < compGmAt metaBase U w N mem 0).trans_le
      ((hslot.multi_slab hb_pos).nslabs_eq.trans_le (hslot.multi_slab hb_pos).nslabs_le)

private theorem recoverOwnerTail_bounds {U w N metaBase d : ℕ} {mem : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hslot : SlotStoreInv N (compGmAt metaBase U w N mem))
    (htd : TailDenseInv N (compGmAt metaBase U w N mem 0) (compGmAt metaBase U w N mem 1)
      (compTDAt metaBase U w N mem) (compDTAt metaBase U w N mem))
    (hd_ge : ¬(d < compGmAt metaBase U w N mem 0 * slabSize N))
    (hd : d < epochTotalSlots N (compGmAt metaBase U w N mem)) :
    0 < maxTailItems N ∧ d % maxTailItems N < maxTailItems N ∧
    compDTAt metaBase U w N mem (d % maxTailItems N) < maxTailItems N ∧
    gmTailOwnerIdx N (compDTAt metaBase U w N mem (d % maxTailItems N)) < globalMetaLen N := by
  simp only [epochTotalSlots, hb_pos.ne', ↓reduceIte] at hd
  have ht_lt := (htd.owner_valid d (by omega) hd).1
  have hM_le := (hslot.multi_tail hb_pos).ntails_eq.trans_le (hslot.multi_tail hb_pos).ntails_le
  exact ⟨by omega, Nat.mod_lt _ (by omega), by omega, gmTailOwnerIdx_lt hb_pos (by omega)⟩

/-- Recover `ownerBucketOfDense N gm dt d` in $O(1)$ steps (`Memory.Prog`, `¬ReadsWidth`). -/
def recoverOwnerBucketGenProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, metaBase), d) => do
    let z ← pure 0
    if cpBucketBits cp = z then pure z
    else do
      let n_slabs ← readCompGMGenProg ((cp, metaBase), z)
      let b_tail ← pure (n_slabs * cpSlabSize cp)
      if d < b_tail then do
        let p := d / cpSlabSize cp
        let p2 := p + p
        let idx ← pure (cpGmSlabMetaBase cp + (p2 + p2))
        readCompGMGenProg ((cp, metaBase), idx)
      else
        recoverOwnerTailProg ((cp, metaBase), d)

theorem clientResult_recoverOwnerBucketGenProg {U V w N metaBase d : ℕ} {s : Memory.State}
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (htd : 0 < bucketBits N →
      TailDenseInv N (compGmAt metaBase U w N s.mem 0) (compGmAt metaBase U w N s.mem 1)
        (compTDAt metaBase U w N s.mem) (compDTAt metaBase U w N s.mem))
    (hd : d < epochTotalSlots N (compGmAt metaBase U w N s.mem)) :
    (Memory.spec 0).clientResult s
        (recoverOwnerBucketGenProg ((mkCompParams U V w N, metaBase), d)) =
      ownerBucketOfDense N (compGmAt metaBase U w N s.mem) (compDTAt metaBase U w N s.mem) d := by
  simp only [recoverOwnerBucketGenProg, recoverOwnerTailProg, ownerBucketOfDense,
    succinct_param_simps, pure_bind]
  by_cases hb0 : bucketBits N = 0
  · simp [hb0]
  · have hb_pos := Nat.pos_of_ne_zero hb0
    have h0_lt : 0 < globalMetaLen N := by wram_omega
    simp only [hb0, ↓reduceIte, prog_clientResult_bind, clientResult_readCompGMGenProg h0_lt,
      clientState_readCompGMGenProg]
    by_cases hd_slab : d < compGmAt metaBase U w N s.mem 0 * slabSize N
    · simp only [hd_slab, ↓reduceIte, gmSlabOwnerBIdx_add4,
        clientResult_readCompGMGenProg (gmSlabOwnerBIdx_div_lt hb_pos hslot hd_slab)]
    · obtain ⟨_, hr_lt, _, hidx_lt⟩ := recoverOwnerTail_bounds hb_pos hslot (htd hb_pos) hd_slab hd
      simp [hd_slab, hr_lt, show gmTailOwnerBase N + _ = gmTailOwnerIdx N _ from rfl,
        StateTransitionSpec.clientResult_map, hidx_lt]

theorem clientState_recoverOwnerBucketGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (recoverOwnerBucketGenProg d) = s := by
  rcases d with ⟨⟨cp, metaBase⟩, idx_d⟩
  simp only [recoverOwnerBucketGenProg, recoverOwnerTailProg, pure_bind]
  split_ifs <;> simp [prog_clientState_ite, StateTransitionSpec.clientState_map]

theorem memoryCost_recoverOwnerBucketGenProg_le (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (recoverOwnerBucketGenProg d) s ≤ 6 := by
  rcases d with ⟨⟨cp, metaBase⟩, idx_d⟩
  prog_cost [recoverOwnerBucketGenProg, recoverOwnerTailProg, memoryCost_readCompGMGenProg,
    memoryCost_readCompDTGenProg]

/-- Precondition for recovering the owner bucket of dense item `d`. -/
@[expose] def RecoverOwnerBucketPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), d), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      (0 < bucketBits N →
        TailDenseInv N (compGmAt metaBase U w N s.mem 0) (compGmAt metaBase U w N s.mem 1)
          (compTDAt metaBase U w N s.mem) (compDTAt metaBase U w N s.mem)) ∧
      d < epochTotalSlots N (compGmAt metaBase U w N s.mem)

theorem realizesBounded_recoverOwnerBucketGen :
    RealizesBounded .exact recoverOwnerBucketGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      RecoverOwnerBucketPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompGMGen, realizesBounded_recoverOwnerTail]
  all_goals
    rcases d with ⟨⟨_, metaBase⟩, idx_d⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, htd, hd_lt⟩ := h
    simp only [cpBucketBits_mk, cpSlabSize_mk, cpGmSlabMetaBase_mk] at *
    have hb_pos : 0 < bucketBits N := by omega
    have h0_lt : 0 < globalMetaLen N := by wram_omega
    have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
      ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
    have := hslot.multi_total_le hb_pos
    have := globalMetaLen_le_of_bucketBits_pos hb_pos
    try simp only [clientResult_readCompGMGenProg h0_lt, clientState_readCompGMGenProg] at *
    first
    | exact ⟨henv, h0_lt⟩
    | exact (slabSize_pos N).ne'
    | exact lt_of_le_of_lt (by omega) hU
    | have hidx := gmSlabOwnerBIdx_div_lt hb_pos hslot hc
      first
      | exact gmSlabOwnerBIdx_add4 N _ ▸ ⟨henv, hidx⟩
      | unfold gmSlabOwnerBIdx at hidx
        exact lt_of_le_of_lt (by omega) hU
    | obtain ⟨hM_pos, _, ht_M, _⟩ := recoverOwnerTail_bounds hb_pos hslot (htd hb_pos) hc hd_lt
      exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hM_pos, ht_M⟩

/-- Reconstruct the key `u` stored at dense index `d < n` in `(metaBase, itemBase)`. -/
@[expose] noncomputable def reconstructKeyAt (metaBase itemBase U V w N n : ℕ)
    (θ : QuotHashSeed U N) (mem : ℕ → ℕ) (d : ℕ) : ℕ :=
  let b := ownerBucketOfDense N (compGmAt metaBase U w N mem) (compDTAt metaBase U w N mem) d
  let q := compQuotAt itemBase U V w N n mem d
  feistelReconstruct (bucketBits N) (hValOfSeed U N θ) b q

/-! ## Section 5: `ValidProg w 0` Admissibility for Metadata and Window Primitives -/

theorem validProg_readCompQuotGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : ReadCompQuotPre w d s) : ValidProg w 0 s (readCompQuotGenProg d) :=
  fun _ => validHistory_readCompQuotGen h

theorem validProg_writeCompQuotGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : WriteCompQuotPre w d s) : ValidProg w 0 s (writeCompQuotGenProg d) :=
  fun hm => validHistory_writeCompQuotGen hm.1 h

theorem validProg_readCompValGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : ReadCompValPre w d s) : ValidProg w 0 s (readCompValGenProg d) :=
  fun _ => validHistory_readCompValGen h

theorem validProg_writeCompValGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : WriteCompValPre w d s) : ValidProg w 0 s (writeCompValGenProg d) :=
  fun hm => validHistory_writeCompValGen hm.1 h

theorem validProg_copyCompItemGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (h : CopyCompItemPre w d s) : ValidProg w 0 s (copyCompItemGenProg d) :=
  fun hm => validHistory_copyCompItemGen hm.1 h

theorem validProg_clearCompItemGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : ReadCompQuotPre w d s) : ValidProg w 0 s (clearCompItemGenProg d) :=
  fun hm => validHistory_clearCompItemGen hm.1 h

theorem validProg_readCompLMGen (c : Fin 9) {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : CompLMPre w d s) : ValidProg w 0 s (readCompLMGenProg c d) :=
  fun _ => validHistory_readCompLMGen c h

theorem validProg_writeCompLMGen (c : Fin 9) {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ}
    {s : Memory.State} (h : WriteCompLMPre w d s) : ValidProg w 0 s (writeCompLMGenProg c d) :=
  fun hm => validHistory_writeCompLMGen c hm.1 h

theorem validProg_readCompGMGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : CompGMPre w d s) : ValidProg w 0 s (readCompGMGenProg d) :=
  fun _ => validHistory_readCompGMGen h

theorem validProg_writeCompGMGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : WriteCompGMPre w d s) : ValidProg w 0 s (writeCompGMGenProg d) :=
  fun hm => validHistory_writeCompGMGen hm.1 h

theorem validProg_readCompTDGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : CompTailMapPre w d s) : ValidProg w 0 s (readCompTDGenProg d) :=
  fun _ => validHistory_readCompTDGen h

theorem validProg_writeCompTDGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : WriteCompTailMapPre w d s) : ValidProg w 0 s (writeCompTDGenProg d) :=
  fun hm => validHistory_writeCompTDGen hm.1 h

theorem validProg_readCompDTGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : CompTailMapPre w d s) : ValidProg w 0 s (readCompDTGenProg d) :=
  fun _ => validHistory_readCompDTGen h

theorem validProg_writeCompDTGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : WriteCompTailMapPre w d s) : ValidProg w 0 s (writeCompDTGenProg d) :=
  fun hm => validHistory_writeCompDTGen hm.1 h

theorem validProg_denseOfCircGen {w : ℕ} (d : CompParams × (ℕ × ℕ)) (s : Memory.State) :
    ValidProg w 0 s (denseOfCircGenProg d) :=
  fun _ => validHistory_denseOfCircGen w d s

theorem validProg_denseOfPhysGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : DenseOfPhysPre w d s) : ValidProg w 0 s (denseOfPhysGenProg d) :=
  fun _ => validHistory_denseOfPhysGen h

theorem validProg_winGrowRightGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (h : WinGrowRightPre w d s) : ValidProg w 0 s (winGrowRightGenProg d) :=
  fun hm => validHistory_winGrowRightGen hm.1 h

theorem validProg_winGrowLeftGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (h : WinGrowLeftPre w d s) : ValidProg w 0 s (winGrowLeftGenProg d) :=
  fun hm => validHistory_winGrowLeftGen hm.1 h

theorem validProg_winShrinkRightGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (h : WinShrinkRightPre w d s) : ValidProg w 0 s (winShrinkRightGenProg d) :=
  fun hm => validHistory_winShrinkRightGen hm.1 h

theorem validProg_winShrinkLeftGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (h : WinShrinkLeftPre w d s) : ValidProg w 0 s (winShrinkLeftGenProg d) :=
  fun hm => validHistory_winShrinkLeftGen hm.1 h

theorem validProg_recoverOwnerBucketGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : RecoverOwnerBucketPre w d s) : ValidProg w 0 s (recoverOwnerBucketGenProg d) := by
  rcases d with ⟨⟨_, metaBase⟩, idx_d⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, htd, hd_lt⟩ := h
  have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
  simp only [recoverOwnerBucketGenProg, recoverOwnerTailProg, pure_bind, succinct_param_simps]
  split_ifs with hb0
  · exact validProg_pure _
  · have hb_pos := Nat.pos_of_ne_zero hb0
    have h0_lt : 0 < globalMetaLen N := by wram_omega
    refine validProg_bind (validProg_readCompGMGen ⟨henv, h0_lt⟩) ?_
    simp only [clientState_readCompGMGenProg, clientResult_readCompGMGenProg h0_lt]
    split_ifs with hd_slab
    · exact gmSlabOwnerBIdx_add4 N _ ▸
        validProg_readCompGMGen ⟨henv, gmSlabOwnerBIdx_div_lt hb_pos hslot hd_slab⟩
    · obtain ⟨_, hr_lt, _, hidx_lt⟩ :=
        recoverOwnerTail_bounds hb_pos hslot (htd hb_pos) hd_slab hd_lt
      refine validProg_bind (validProg_readCompDTGen ⟨henv, hr_lt⟩) ?_
      simp only [clientState_readCompDTGenProg, clientResult_readCompDTGenProg hr_lt]
      exact validProg_bind (validProg_readCompGMGen ⟨henv, hidx_lt⟩) (validProg_pure _)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
