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
import CslibFrontier.Tactic.WramOmega
import CslibFrontier.Tactic.ValidProg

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

attribute [local simp] Realization.memoryCost_bind'
attribute [local simp] prog_clientResult_bind StateTransitionSpec.clientState_bind
  prog_clientResult_pure
attribute [local simp] StateTransitionSpec.clientState_pure StateTransitionSpec.clientResult_map
  StateTransitionSpec.clientState_map
attribute [local simp] Realization.memoryCost_map prog_clientResult_read prog_clientState_read
attribute [local simp] prog_memoryCost_read prog_clientResult_write prog_clientState_write
attribute [local simp] prog_memoryCost_write

/-! ## Section 1: Cross-Region Congruence and Pure `Function.update` Frame Laws -/

theorem compLmAt_congr {metaBase U w N : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ addr, metaBase + offCompLM U w N ≤ addr ∧ addr < metaBase + offCompGM U w N →
      mem₁ addr = mem₂ addr) :
    compLmAt metaBase U w N mem₁ = compLmAt metaBase U w N mem₂ := by
  funext ⟨c, idx⟩; unfold compLmAt; dsimp only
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

/-- Monotonicity chain of the five contiguous compacted-epoch section offsets. -/
private theorem offComp_mono (U w N : ℕ) :
    offCompLM U w N ≤ offCompGM U w N ∧
    offCompGM U w N ≤ offTailToDense U w N ∧
    offTailToDense U w N ≤ offDenseToTail U w N ∧
    offDenseToTail U w N ≤ offCompItems U w N :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- The four compacted metadata views depend only on the words between local metadata and items. -/
theorem compMeta_congr {metaBase U w N : ℕ} (hw : 0 < w) {mem mem' : ℕ → ℕ}
    (h : ∀ a, metaBase + offCompLM U w N ≤ a → a < metaBase + offCompItems U w N →
      mem' a = mem a) :
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem := by
  have ⟨h0, h1, h2, h3⟩ := offComp_mono U w N
  exact ⟨compLmAt_congr hw fun a ha => h a (by omega) (by omega),
    compGmAt_congr hw fun a ha => h a (by omega) (by omega),
    compTDAt_congr hw fun a ha => h a (by omega) (by omega),
    compDTAt_congr hw fun a ha => h a (by omega) ha.2⟩

/-- The epoch hash depends only on the words between the header and local metadata. -/
theorem epochHashRep_congr {base U w N : ℕ} {θ : QuotHashSeed U N} {mem mem' : ℕ → ℕ}
    (hrep : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ mem)
    (h : ∀ a, base + epochHdrWords ≤ a → a < base + offCompLM U w N → mem' a = mem a) :
    ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ mem' := by
  have heq : ∀ a, base + epochHdrWords ≤ a →
      a < base + epochHdrWords + ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 →
      mem a = mem' a := fun a hlo hhi => (h a hlo (by
        simpa only [offCompLM, epochHashSpace, epochQBits, epochHashB, qBits, hashB, Nat.add_assoc]
          using hhi)).symm
  exact ⟨ReducedKWise.tableRep_congr hrep.1 heq, ReducedKWise.seedRep_congr hrep.2 heq⟩

/-- Changing words below the local metadata preserves both the global metadata and the coupling
to the same fixed-layout state. -/
theorem fixedCoupled_of_above_lm {metaBase itemBase U V w N : ℕ}
    {s_fix s₀ s₁ : Memory.State} (hw : 0 < w)
    (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s₀)
    (habove : ∀ a, metaBase + offCompLM U w N ≤ a → s₁.mem a = s₀.mem a) :
    compGmAt metaBase U w N s₁.mem = compGmAt metaBase U w N s₀.mem ∧
    FixedCoupled metaBase itemBase U V w N s_fix s₁ := by
  obtain ⟨hlm_eq, hgm_eq, htd_eq, hdt_eq⟩ := compMeta_congr hw
    (fun a ha _ => habove a ha)
  have hlm := offCompLM_le_offCompItems U w N
  exact ⟨hgm_eq, hcpl.of_views_eq rfl hlm_eq hgm_eq htd_eq hdt_eq
    (compQuotAt_congr hw fun a ha => habove a (by omega))
    (compValAt_congr hw fun a ha => habove a (by omega))⟩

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
  have hlm : compLmAt metaBase U w N mem' =
      Function.update (compLmAt metaBase U w N mem) (c.val, idx) val := by
    funext ⟨c', idx'⟩
    by_cases hci : (c', idx') = (c.val, idx)
    · injection hci with hc_eq hidx_eq; subst hc_eq hidx_eq
      rw [Function.update_self]; unfold compLmAt
      simp only [c.isLt, hidx, and_self, ↓reduceIte]
      exact readPacked_writePacked_self _ _ _ _ _ hval
    · rw [Function.update_of_ne hci]; unfold compLmAt; dsimp only
      split_ifs with hc'
      · by_cases hce : c' = c.val
        · subst hce
          exact readPacked_writePacked_of_ne hw mem (fun h => hci (Prod.ext rfl h)) val
        · have hdisj : DisjointIntervals (metaBase + offCompLMSub U w N c')
              (metaBase + offCompLMSub U w N c' +
                packedWords (totalMicroBuckets N) (effBucketPosBits N) w)
              (metaBase + offCompLMSub U w N c.val)
              (metaBase + offCompLMSub U w N c.val +
                packedWords (totalMicroBuckets N) (effBucketPosBits N) w) := by
            rcases lt_or_gt_of_ne hce with _ | _ <;> [left; right] <;> stride_omega
          simpa [hc'.2] using
            congrFun (packedView_writePacked_disjoint hw hidx hdisj mem (val := val)) idx'
      · rfl
  have ⟨_, h1, h2, h3⟩ := offComp_mono U w N
  exact ⟨hlm, compGmAt_congr hw (hw_out.eq_on_disjoint (Or.inl le_rfl)),
    compTDAt_congr hw (hw_out.eq_on_disjoint (Or.inl (by omega))),
    compDTAt_congr hw (hw_out.eq_on_disjoint (Or.inl (by omega))),
    compQuotAt_congr hw fun a ha => hw_out.eq_outside a (by omega),
    compValAt_congr hw fun a ha => hw_out.eq_outside a (by omega), hw_out.eq_outside⟩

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
  have hw_out := writePacked_writeOutside (base := metaBase + off)
    (k := globalPtrBits N) (val := val) hw hidx (lo := metaBase + off)
    (hi := metaBase + hi) le_rfl (by omega) mem
  have hshift : ∀ {a b}, DisjointIntervals a b off hi →
      DisjointIntervals (metaBase + off) (metaBase + hi) (metaBase + a) (metaBase + b) :=
    fun h => h.symm.elim (fun hle => Or.inl (by omega)) (fun hle => Or.inr (by omega))
  exact ⟨readPacked_writePacked_bounded hw hidx hval mem,
    compLmAt_congr hw (hw_out.eq_on_disjoint (Or.inr (by omega))),
    fun hd => compGmAt_congr hw (hw_out.eq_on_disjoint (hshift hd)),
    fun hd => compTDAt_congr hw (hw_out.eq_on_disjoint (hshift hd)),
    fun hd => compDTAt_congr hw (hw_out.eq_on_disjoint (hshift hd)),
    compQuotAt_congr hw fun a ha => hw_out.eq_outside a (by omega),
    compValAt_congr hw fun a ha => hw_out.eq_outside a (by omega),
    hw_out.eq_outside⟩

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
      mem' a = mem a) := by
  have ⟨_, _, h2, h3⟩ := offComp_mono U w N
  obtain ⟨hupd, hlm, _, htd, hdt, hq, hv, hout⟩ :=
    writeCompPtrSlice_frame (itemBase := itemBase) (U := U) (V := V) (m_items := m_items)
      (offCompGM U w N) (offTailToDense U w N) hw hitem hidx hval le_rfl (by wram_omega)
      (by omega) mem
  exact ⟨hupd, hlm, htd (Or.inr le_rfl), hdt (Or.inr h2), hq, hv, hout⟩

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
      mem' a = mem a) := by
  have ⟨_, h1, _, h3⟩ := offComp_mono U w N
  obtain ⟨hupd, hlm, hgm, _, hdt, hq, hv, hout⟩ :=
    writeCompPtrSlice_frame (itemBase := itemBase) (U := U) (V := V) (m_items := m_items)
      (offTailToDense U w N) (offDenseToTail U w N) hw hitem ht hval h1 (by wram_omega) h3 mem
  exact ⟨hupd, hlm, hgm (Or.inl le_rfl), hdt (Or.inr le_rfl), hq, hv, hout⟩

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
      mem' a = mem a) := by
  have ⟨_, h1, h2, _⟩ := offComp_mono U w N
  obtain ⟨hupd, hlm, hgm, htd, _, hq, hv, hout⟩ :=
    writeCompPtrSlice_frame (itemBase := itemBase) (U := U) (V := V) (m_items := m_items)
      (offDenseToTail U w N) (offCompItems U w N) hw hitem hr hval (by omega) (by wram_omega)
      le_rfl mem
  exact ⟨hupd, hlm, hgm (Or.inl h2), htd (Or.inl le_rfl), hq, hv, hout⟩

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

private theorem lt_two_pow_globalPtrBits_of_lt_maxTail {N x : ℕ} (hx : x < maxTailItems N) :
    x < 2 ^ globalPtrBits N := by
  have hM : maxTailItems N ≤ N := maxTailItems_le_of_pos (by omega)
  exact lt_two_pow_globalPtrBits_of_le_n_max (by omega)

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
      mem₂ a = s.mem a) := by
  intro mem₁ mem₂
  have hc_pow := lt_two_pow_globalPtrBits_of_lt_maxTail hc
  have ht_pow := lt_two_pow_globalPtrBits_of_lt_maxTail ht
  obtain ⟨htd1, hlm1, hgm1, hdt1, hq1, hv1, hout1⟩ :=
    writeCompTD_effect (itemBase := itemBase) (U := U) (V := V) (m_items := m_items)
      hw hitem ht hc_pow s.mem
  obtain ⟨hdt2, hlm2, hgm2, htd2, hq2, hv2, hout2⟩ :=
    writeCompDT_effect (itemBase := itemBase) (U := U) (V := V) (m_items := m_items)
      hw hitem hc ht_pow mem₁
  have htd_le : offTailToDense U w N ≤ offDenseToTail U w N := Nat.le_add_right _ _
  have hdt_le : offDenseToTail U w N ≤ offCompItems U w N := Nat.le_add_right _ _
  exact ⟨htd2.trans htd1, hdt2.trans (congrArg (fun f => Function.update f c t) hdt1),
    hlm2.trans hlm1, hgm2.trans hgm1, hq2.trans hq1, hv2.trans hv1,
    fun a ha => (hout2 a (by omega)).trans (hout1 a (by omega))⟩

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
  intro s'
  dsimp only [s']; rw [clientState_winGrowRightGenProg U V w N metaBase b_win n_win s]
  exact ⟨rfl, winUpdatePair_effect_core hw hitem hn (Nat.mod_lt _ (by omega)) s⟩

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
  intro s'
  dsimp only [s']; rw [clientState_winGrowLeftGenProg U V w N metaBase b_win n_win s]
  exact ⟨rfl, winUpdatePair_effect_core hw hitem hn (Nat.mod_lt _ (by omega)) s⟩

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
  intro s'
  have hc_lt : (b_win + n_win) % maxTailItems N < maxTailItems N := Nat.mod_lt _ (by omega)
  dsimp only [s']; rw [clientState_winShrinkRightGenProg hc_lt hn]
  exact ⟨rfl, winUpdatePair_effect_core hw hitem hdt_lt htd_lt s⟩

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
  intro s'
  have hc_lt : b_win % maxTailItems N < maxTailItems N := Nat.mod_lt _ (by omega)
  dsimp only [s']; rw [clientState_winShrinkLeftGenProg hc_lt hn]
  exact ⟨rfl, winUpdatePair_effect_core hw hitem hdt_lt htd_lt s⟩
/-! ## Section 3: Register-Width Bounds (`fits_mkCompParams`) -/

theorem fits_const_of_offCompItems {U w N metaBase c : ℕ}
    (hfit : Fits w (metaBase + offCompItems U w N)) (hc : c ≤ 225) : Fits w c := by
  refine lt_of_le_of_lt ?_ hfit
  wram_omega
theorem fits_of_le_max_N_one {U w N x : ℕ} (hw : 0 < w) (hnU : N ≤ U) (hU : U < 2 ^ w)
    (hx : x ≤ max N 1) : Fits w x :=
  (max_n_one_lt_two_pow_w hw hnU hU).of_le hx
theorem fits_of_le_globalMetaLen_comp {U w N x : ℕ} (hb_pos : 0 < bucketBits N)
    (hw : 0 < w) (hnU : N ≤ U) (hU : U < 2 ^ w) (hx : x ≤ globalMetaLen N) : Fits w x := by
  have hmax := max_n_one_lt_two_pow_w hw hnU hU
  have hlen := globalMetaLen_le_of_bucketBits_pos hb_pos
  exact hmax.of_le (by omega)

/-- Every entry of `mkCompParams U V w N` fits in a `w`-bit word whenever `0 < w`, `0 < N`,
`N ≤ U < 2 ^ w`, `V ≤ 2 ^ w`, and `Fits w (metaBase + offCompItems U w N)`. -/
theorem fits_mkCompParams {U V w N metaBase : ℕ}
    (hw : 0 < w) (hnU : N ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (metaBase + offCompItems U w N)) (i : Fin 36) :
    Fits w (mkCompParams U V w N i) := by
  have hoff : Fits w (offCompItems U w N) := lt_of_le_of_lt (Nat.le_add_left _ _) hfit
  have hmax_fit : Fits w (max N 1) := max_n_one_lt_two_pow_w hw hnU hU
  have h2b_le : 2 ^ bucketBits N ≤ max N 1 :=
    (Nat.pow_le_pow_right two_pos (bucketBits_le_totalMicroBits N)).trans (totalMicroBuckets_le N)
  have h2b_fit : Fits w (2 ^ bucketBits N) := hmax_fit.of_le h2b_le
  have hslab_fit : Fits w (slabSize N) := hmax_fit.of_le (slabSize_le_max_n_one N)
  have h2slab_fit : Fits w (2 * slabSize N) := by
    rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
    · simp only [slabSize, slabBits, hb0, ↓reduceIte, pow_zero]
      exact fits_const_of_offCompItems hfit (by decide)
    · have := (slabSize_eq_sq_of_pos hb_pos).1
      fits [numBuckets_mul_slabScale_cubed_le hb_pos, numBuckets_pos N, two_le_slabScale N]
  have hdir_fit : Fits w (dirSlabsPerBucket N) := by
    rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
    · simp only [dirSlabsPerBucket, hb0, ↓reduceIte]
      exact fits_const_of_offCompItems hfit (by decide)
    · exact fits_of_le_globalMetaLen_comp hb_pos hw hnU hU
        (dirSlabsPerBucket_le_globalMetaLen hb_pos)
  have htail_fit : Fits w (tailCapPerBucket N) := by
    rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
    · simp only [tailCapPerBucket, hb0, ↓reduceIte]
      exact fits_const_of_offCompItems hfit (by decide)
    · exact fits_of_le_globalMetaLen_comp hb_pos hw hnU hU
        (tailCapPerBucket_le_globalMetaLen hb_pos)
  have hgm_fit : Fits w (gmSlabDirBase N) ∧ Fits w (gmTailPtrBase N) ∧
      Fits w (gmTailOwnerBase N) ∧ Fits w (gmSlabMetaBase N) := by
    rcases Nat.eq_zero_or_pos (bucketBits N) with hb0 | hb_pos
    · have h7 : Fits w 7 := fits_const_of_offCompItems hfit (by decide)
      simp only [gmSlabMetaBase, gmTailOwnerBase, gmTailPtrBase, gmSlabDirBase, maxTailItems,
        tailCapPerBucket, dirSlabsPerBucket, numBuckets, hb0, ↓reduceIte, Nat.pow_zero,
        Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      exact ⟨h7, h7, h7, h7⟩
    · have hlen := gmSlabMetaBase_add_eq_globalMetaLen hb_pos
      have hd_le : gmSlabDirBase N ≤ globalMetaLen N := by wram_omega [hlen]
      have hp_le : gmTailPtrBase N ≤ globalMetaLen N := by wram_omega [hlen]
      have ho_le : gmTailOwnerBase N ≤ globalMetaLen N := by wram_omega [hlen]
      have hm_le : gmSlabMetaBase N ≤ globalMetaLen N := by omega
      exact ⟨fits_of_le_globalMetaLen_comp hb_pos hw hnU hU hd_le,
        fits_of_le_globalMetaLen_comp hb_pos hw hnU hU hp_le,
        fits_of_le_globalMetaLen_comp hb_pos hw hnU hU ho_le,
        fits_of_le_globalMetaLen_comp hb_pos hw hnU hU hm_le⟩
  have hmicro_fit : Fits w (numMicroPerBucket N) := by
    have := totalMicroBuckets_eq_mul N
    fits [numBuckets_pos N, totalMicroBuckets_le N]
  have hM_fit : Fits w (maxTailItems N) := by
    rcases Nat.eq_zero_or_pos (maxTailItems N) with h0 | hpos
    · rw [h0]; exact fits_const_of_offCompItems hfit (by decide)
    · exact lt_of_le_of_lt (maxTailItems_le_of_pos hpos |>.trans hnU) hU
  have hoffLM_fit : ∀ c ≤ 8, Fits w (offCompLMSub U w N c) := fun c hc =>
    lt_of_le_of_lt (by stride_omega) hoff
  fin_cases i <;> simp only [mkCompParams, valBits]
  all_goals first
    | fits [Nat.lt_two_pow_self (n := w), quotientBits_le_of_le_pow (n := N) hU.le,
        Nat.clog_le_of_le_pow hV, effBucketPosBits_le_of_lt_pow hnU hU,
        globalPtrBits_le_of_lt_pow hnU hU, Nat.min_le_left N (effBucketCap N),
        hgm_fit.1, hgm_fit.2.1, hgm_fit.2.2.1, hgm_fit.2.2.2]
    | exact hoffLM_fit _ (by decide)
    | wram_omega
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
  have hdt := realizesBounded_readCompDTGen
  have hgm := realizesBounded_readCompGMGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, metaBase⟩, idx_d⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hM_pos, ht_M⟩ := h
    have hb_ne : bucketBits N ≠ 0 := hb_pos.ne'
    have hr_lt : idx_d % maxTailItems N < maxTailItems N := Nat.mod_lt _ hM_pos
    have hidx_lt := gmTailOwnerIdx_lt hb_pos ht_M
    have hlen_le := globalMetaLen_le_of_bucketBits_pos hb_pos
    simp only [cpMaxTail_mk, cpGmTailOwnerBase_mk, cpTailCap_mk,
      clientResult_readCompDTGenProg hr_lt,
      clientState_readCompDTGenProg] at *)
  all_goals try omega
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hr_lt⟩
  all_goals try (unfold gmTailOwnerIdx at hidx_lt
                 exact (lt_of_lt_of_le hidx_lt (hlen_le.trans (by omega))).trans hU)
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hidx_lt⟩
  · have hK := slabSize_pos N
    unfold tailCapPerBucket; rw [ite_eq_right hb_ne]; omega

private theorem gmSlabOwnerBIdx_div_lt {U w N metaBase d : ℕ} {mem : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hslot : SlotStoreInv N (compGmAt metaBase U w N mem))
    (hd : d < compGmAt metaBase U w N mem 0 * slabSize N) :
    gmSlabOwnerBIdx N (d / slabSize N) < globalMetaLen N := by
  have hslab := hslot.multi_slab hb_pos
  have := slabSize_pos N
  exact gmSlabOwnerBIdx_lt hb_pos <|
    (by stride_omega : d / slabSize N < compGmAt metaBase U w N mem 0).trans_le
      (hslab.nslabs_eq.trans_le hslab.nslabs_le)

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
  dsimp only [recoverOwnerBucketGenProg, recoverOwnerTailProg, ownerBucketOfDense,
    cpBucketBits_mk, cpSlabSize_mk, cpGmSlabMetaBase_mk, cpMaxTail_mk,
    cpGmTailOwnerBase_mk, cpTailCap_mk]
  simp only [pure_bind]
  by_cases hb0 : bucketBits N = 0
  · rw [ite_eq_left hb0, ite_eq_left hb0]; rfl
  · rw [ite_eq_right hb0, ite_eq_right hb0]
    have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    have h0_lt : 0 < globalMetaLen N := by wram_omega
    rw [prog_clientResult_bind, clientResult_readCompGMGenProg h0_lt, clientState_readCompGMGenProg]
    by_cases hd_slab : d < compGmAt metaBase U w N s.mem 0 * slabSize N
    · rw [ite_eq_left hd_slab, ite_eq_left hd_slab]
      have hidx_eq : gmSlabMetaBase N + (d / slabSize N + d / slabSize N +
          (d / slabSize N + d / slabSize N)) = gmSlabOwnerBIdx N (d / slabSize N) := by wram_omega
      rw [hidx_eq]
      exact clientResult_readCompGMGenProg (gmSlabOwnerBIdx_div_lt hb_pos hslot hd_slab) s
    · rw [ite_eq_right hd_slab, ite_eq_right hd_slab]
      unfold epochTotalSlots at hd; rw [ite_eq_right hb0] at hd
      have htd' := htd hb_pos
      have htail := hslot.multi_tail hb_pos
      obtain ⟨ht_lt, _⟩ := htd'.owner_valid d (by omega) hd
      have hM_le : compGmAt metaBase U w N s.mem 1 ≤ maxTailItems N :=
        htail.ntails_eq.trans_le htail.ntails_le
      have hM_pos : 0 < maxTailItems N := by omega
      have hr_lt : d % maxTailItems N < maxTailItems N := Nat.mod_lt _ hM_pos
      have ht_M : compDTAt metaBase U w N s.mem (d % maxTailItems N) < maxTailItems N := by omega
      have hidx_lt : gmTailOwnerIdx N (compDTAt metaBase U w N s.mem (d % maxTailItems N)) <
          globalMetaLen N := gmTailOwnerIdx_lt hb_pos ht_M
      have hidx_eq : gmTailOwnerBase N + compDTAt metaBase U w N s.mem (d % maxTailItems N) =
          gmTailOwnerIdx N (compDTAt metaBase U w N s.mem (d % maxTailItems N)) := rfl
      rw [prog_clientResult_bind, clientResult_readCompDTGenProg hr_lt,
        clientState_readCompDTGenProg, hidx_eq, prog_clientResult_bind,
        clientResult_readCompGMGenProg hidx_lt, clientState_readCompGMGenProg,
        prog_clientResult_pure]

theorem clientState_recoverOwnerBucketGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (recoverOwnerBucketGenProg d) = s := by
  rcases d with ⟨⟨cp, metaBase⟩, idx_d⟩
  dsimp only [recoverOwnerBucketGenProg, recoverOwnerTailProg]
  simp only [pure_bind]
  split_ifs
  · rfl
  · simp only [StateTransitionSpec.clientState_bind, clientState_readCompGMGenProg]
    split_ifs <;> simp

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
  have hgm := realizesBounded_readCompGMGen
  have htail_op := realizesBounded_recoverOwnerTail
  realize
  all_goals (
    rcases d with ⟨⟨cp, metaBase⟩, idx_d⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, htd, hd_lt⟩ := h
    simp only [cpBucketBits_mk, cpSlabSize_mk, cpGmSlabMetaBase_mk] at *
    have hb_pos : 0 < bucketBits N := by omega
    have hb_ne : bucketBits N ≠ 0 := hb_pos.ne'
    have h0_lt : 0 < globalMetaLen N := by wram_omega
    have hSN := hslot.multi_total_le hb_pos
    have hlen_le := globalMetaLen_le_of_bucketBits_pos hb_pos
    try simp only [clientResult_readCompGMGenProg h0_lt,
      clientState_readCompGMGenProg] at *)
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, h0_lt⟩
  all_goals try exact (slabSize_pos N).ne'
  all_goals try exact lt_of_le_of_lt (by omega) hU
  · have hidx := gmSlabOwnerBIdx_div_lt hb_pos hslot hc
    unfold gmSlabOwnerBIdx at hidx
    exact lt_of_le_of_lt (by omega) hU
  · have hidx := gmSlabOwnerBIdx_div_lt hb_pos hslot hc
    have heq : gmSlabMetaBase N + (idx_d / slabSize N + idx_d / slabSize N +
        (idx_d / slabSize N + idx_d / slabSize N)) = gmSlabOwnerBIdx N (idx_d / slabSize N) := by
      wram_omega
    rw [heq]
    exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hidx⟩
  · unfold epochTotalSlots at hd_lt; rw [ite_eq_right hb_ne] at hd_lt
    have htd' := htd hb_pos
    have htail := hslot.multi_tail hb_pos
    obtain ⟨ht_lt, _⟩ := htd'.owner_valid idx_d (by omega) hd_lt
    have hM_le : compGmAt metaBase U w N s.mem 1 ≤ maxTailItems N :=
      htail.ntails_eq.trans_le htail.ntails_le
    exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, by omega, by omega⟩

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

attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

theorem validProg_recoverOwnerBucketGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : RecoverOwnerBucketPre w d s) : ValidProg w 0 s (recoverOwnerBucketGenProg d) := by
  rcases d with ⟨⟨cp, metaBase⟩, idx_d⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hslot, htd, hd_lt⟩ := h
  have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
  have h0_lt : 0 < globalMetaLen N := by simp only [globalMetaLen]; omega
  simp only [recoverOwnerBucketGenProg, pure_bind, cpBucketBits_mk, cpSlabSize_mk,
    cpGmSlabMetaBase_mk]
  valid_prog with [clientState_readCompGMGenProg, clientResult_readCompGMGenProg h0_lt]
  · exact validProg_readCompGMGen ⟨henv, h0_lt⟩
  · rename_i hb0 hd_slab
    have heq : gmSlabMetaBase N + (idx_d / slabSize N + idx_d / slabSize N +
        (idx_d / slabSize N + idx_d / slabSize N)) = gmSlabOwnerBIdx N (idx_d / slabSize N) := by
      simp only [gmSlabOwnerBIdx]; omega
    rw [heq]
    exact validProg_readCompGMGen
      ⟨henv, gmSlabOwnerBIdx_div_lt (Nat.pos_of_ne_zero hb0) hslot hd_slab⟩
  · rename_i hb0 hd_ge
    have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    unfold epochTotalSlots at hd_lt
    rw [ite_eq_right hb0] at hd_lt
    obtain ⟨ht_lt, _⟩ := (htd hb_pos).owner_valid idx_d (by omega) hd_lt
    have hM_le : compGmAt metaBase U w N s.mem 1 ≤ maxTailItems N :=
      (hslot.multi_tail hb_pos).ntails_eq.trans_le (hslot.multi_tail hb_pos).ntails_le
    have hr_lt : idx_d % maxTailItems N < maxTailItems N := Nat.mod_lt _ (by omega)
    simp only [recoverOwnerTailProg, pure_bind, cpMaxTail_mk, cpGmTailOwnerBase_mk, cpTailCap_mk]
    valid_prog with [clientState_readCompDTGenProg, clientResult_readCompDTGenProg hr_lt]
    · exact validProg_readCompDTGen ⟨henv, hr_lt⟩
    · exact validProg_readCompGMGen ⟨henv, gmTailOwnerIdx_lt hb_pos (ht_lt.trans_le hM_le)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
