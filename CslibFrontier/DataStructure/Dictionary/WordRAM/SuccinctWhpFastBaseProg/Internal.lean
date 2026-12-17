/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Internal Frame and Packed-Segment Helpers for `SuccinctWhpFastBaseProg`

Privately imported proof infrastructure shared across the `SuccinctWhpFastBaseProg` submodules
(`SliceBuf`, `HeaderBkt`, `SlotArrays`, `LocPoolArrays`, `Overmars`). The exact-cost read-only
specification and its composition rules are shared by the header accessors and Overmars proofs.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- From `s`, `p` leaves the state unchanged, returns `r`, issues exactly `C` memory operations,
and is valid below frontier `F`. -/
structure ExactReadSpec {α : Type} (w F : ℕ) (s : Memory.State) (p : Memory.Prog α) (r : α)
    (C : ℕ) : Prop where
  /-- The final memory state is the initial state. -/
  state : (Memory.spec 0).clientState s p = s
  /-- The result read by the program. -/
  result : (Memory.spec 0).clientResult s p = r
  /-- The exact number of memory operations. -/
  cost : memoryCost p s = C
  /-- Validity of the memory history at word size `w` and frontier `F`. -/
  valid : ValidProg w F s p

/-- Package the state, result, exact cost, and validity of a read-only run. -/
theorem ExactReadSpec.of {α : Type} {w F C : ℕ} {s : Memory.State} {p : Memory.Prog α}
    {r : α} (h : (Memory.spec 0).clientState s p = s ∧ (Memory.spec 0).clientResult s p = r ∧
      memoryCost p s = C ∧ ValidProg w F s p) : ExactReadSpec w F s p r C :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Package the exact cost of a read-only run and identify its result. -/
theorem ExactReadSpec.ofResult {α : Type} {w F C : ℕ} {s : Memory.State} {p : Memory.Prog α}
    {r r' : α} (h : (Memory.spec 0).clientState s p = s ∧ (Memory.spec 0).clientResult s p = r ∧
      memoryCost p s = C ∧ ValidProg w F s p) (hr : r = r') : ExactReadSpec w F s p r' C :=
  hr ▸ ExactReadSpec.of h

/-- Read a specification as a conjunction, with the result and cost rewritten. -/
theorem ExactReadSpec.toAnd {α : Type} {w F C C' : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {r r' : α} (h : ExactReadSpec w F s p r C) (hr : r = r') (hC : C = C') :
    (Memory.spec 0).clientState s p = s ∧ (Memory.spec 0).clientResult s p = r' ∧
      memoryCost p s = C' ∧ ValidProg w F s p :=
  ⟨h.state, hr ▸ h.result, hC ▸ h.cost, h.valid⟩

/-- Read a specification as a conjunction with an upper bound on the exact cost. -/
theorem ExactReadSpec.toAnd_le {α : Type} {w F C C' : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {r r' : α} (h : ExactReadSpec w F s p r C) (hr : r = r') (hC : C ≤ C') :
    (Memory.spec 0).clientState s p = s ∧ (Memory.spec 0).clientResult s p = r' ∧
      memoryCost p s ≤ C' ∧ ValidProg w F s p :=
  ⟨h.state, hr ▸ h.result, h.cost ▸ hC, h.valid⟩

/-- Returning a value leaves memory unchanged and has zero cost. -/
theorem ExactReadSpec.pure {α : Type} {w F : ℕ} {s : Memory.State} (a : α) :
    ExactReadSpec w F s (pure a) a 0 :=
  ⟨rfl, rfl, rfl, validProg_pure a⟩

/-- Peel a read-only prefix `m` off `m >>= k`. -/
theorem ExactReadSpec.bind_eq {α β : Type} {w F C : ℕ} {s : Memory.State}
    {m : Memory.Prog α} {a : α} (hm : ExactReadSpec w F s m a C) (k : α → Memory.Prog β) :
    (Memory.spec 0).clientState s (m >>= k) = (Memory.spec 0).clientState s (k a) ∧
    (Memory.spec 0).clientResult s (m >>= k) = (Memory.spec 0).clientResult s (k a) ∧
    memoryCost (m >>= k) s = C + memoryCost (k a) s ∧
    (ValidProg w F s (k a) → ValidProg w F s (m >>= k)) :=
  have h := bind_of_readOnly hm.state hm.result hm.valid β k
  ⟨h.1, h.2.1, hm.cost ▸ h.2.2.1, h.2.2.2.mpr⟩

/-- Compose read-only runs by adding their costs and passing the first result to the second. -/
theorem ExactReadSpec.bind {α β : Type} {w F C₁ C₂ : ℕ} {s : Memory.State}
    {m : Memory.Prog α} {k : α → Memory.Prog β} {a : α} {b : β}
    (hm : ExactReadSpec w F s m a C₁) (hk : ExactReadSpec w F s (k a) b C₂) :
    ExactReadSpec w F s (m >>= k) b (C₁ + C₂) :=
  have h := hm.bind_eq k
  ⟨h.1.trans hk.state, h.2.1.trans hk.result, h.2.2.1.trans (congrArg _ hk.cost),
    h.2.2.2 hk.valid⟩

/-- Combine read-only branches that both have the same cost. -/
theorem ExactReadSpec.ite {α : Type} {w F C : ℕ} {s : Memory.State} {c : Prop}
    [Decidable c] {p₁ p₂ : Memory.Prog α} {r₁ r₂ : α}
    (h₁ : ExactReadSpec w F s p₁ r₁ C) (h₂ : ExactReadSpec w F s p₂ r₂ C) :
    ExactReadSpec w F s (if c then p₁ else p₂) (if c then r₁ else r₂) C := by
  split_ifs <;> assumption

/-- Use the read-only specification of the then branch when the condition holds. -/
theorem ExactReadSpec.if_pos {α : Type} {w F C : ℕ} {s : Memory.State} {c : Prop}
    [Decidable c] {p₁ p₂ : Memory.Prog α} {r : α} (hc : c) (h : ExactReadSpec w F s p₁ r C) :
    ExactReadSpec w F s (if c then p₁ else p₂) r C := by
  rwa [ite_eq_left hc]

/-- Use the read-only specification of the else branch when the condition fails. -/
theorem ExactReadSpec.if_neg {α : Type} {w F C : ℕ} {s : Memory.State} {c : Prop}
    [Decidable c] {p₁ p₂ : Memory.Prog α} {r : α} (hc : ¬c) (h : ExactReadSpec w F s p₂ r C) :
    ExactReadSpec w F s (if c then p₁ else p₂) r C := by
  rwa [ite_eq_right hc]

/-- Reassociate `off + len ≤ sp` into `base + off + len ≤ base + sp`. -/
theorem seg_add_le {base off len sp : ℕ} (h : off + len ≤ sp) :
    base + off + len ≤ base + sp :=
  Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left h _

/-- Packed-array safety discharge in the form expected by `realizes_readPackedGen` /
`realizes_writePackedGen`. -/
theorem WhpLargeEnv.packed_safe_true {c U V w n_max base off N k idx : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hk : k ≤ w) (hidx : idx < N)
    (hseg : off + packedWords N k w ≤ largeSpaceWhp c U V w n_max) :
    ∃ N', True ∧ 0 < w ∧ k ≤ w ∧ idx < N' ∧ Fits w (base + off + packedWords N' k w) :=
  (henv.packed_safe_of_le hk hidx hseg).imp fun _ h => ⟨trivial, h.2⟩

/-- Congruence for the 10 scalar bucket-metadata fields in `offBktMeta`. -/
theorem bktMeta_congr_of_readPacked {base c U V w n_max b : ℕ} {fs : FastState}
    {mem₁ mem₂ : ℕ → ℕ}
    (h9 : ∀ k < 10,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w mem₂ (16 * b + k) =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w mem₁ (16 * b + k))
    (hm : FastBucketRep base c U V w n_max fs mem₁ b) :
    let bm := offBktMeta c U V w n_max
    let g := globalPtrBits n_max
    readPacked (base + bm) g w mem₂ (16 * b + 0) = fs.bktCount b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 1) = fs.bktSalt b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 2) = fs.liveRole b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 3) = fs.liveInsCount b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 4) = fs.overmarsRole b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 5) = fs.overmarsActive b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 6) = fs.overmarsCursor b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 7) = fs.overmarsInsCount b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 8) = fs.rebDoneFlag b ∧
    readPacked (base + bm) g w mem₂ (16 * b + 9) = fs.rebQueued b :=
  ⟨(h9 0 (by decide)).trans hm.bktCount,
    (h9 1 (by decide)).trans hm.bktSalt,
    (h9 2 (by decide)).trans hm.liveRole,
    (h9 3 (by decide)).trans hm.liveInsCount,
    (h9 4 (by decide)).trans hm.overmarsRole,
    (h9 5 (by decide)).trans hm.overmarsActive,
    (h9 6 (by decide)).trans hm.overmarsCursor,
    (h9 7 (by decide)).trans hm.overmarsInsCount,
    (h9 8 (by decide)).trans hm.rebDoneFlag,
    (h9 9 (by decide)).trans hm.rebQueued⟩

/-- `BufTrieMemRep` invariance when headers `12..15` and `[offTrieChild0, largeSpaceWhp)` are
unchanged (or `offTrieItems0` is only modified at indices `≥ 3 * qEpochWhp`). -/
theorem bufTrieMemRep_congr_nonBuf {base c U V w n_max ep : ℕ} {tr : BufTrie}
    {mem₁ mem₂ : ℕ → ℕ} (hw : 0 < w) (hep : ep = 0 ∨ ep = 1)
    (hhdr : ∀ h, 12 ≤ h → h < 16 → mem₂ (base + h) = mem₁ (base + h))
    (htrie : ∀ a, base + offTrieChild0 c U V w n_max ≤ a →
      a < base + offTrieItems0 c U V w n_max → mem₂ a = mem₁ a)
    (hit0 : ∀ id < 3 * qEpochWhp n_max,
      readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w mem₂ id =
        readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w mem₁ id)
    (hit1 : ∀ a, base + offTrieItems1 c U V w n_max ≤ a →
      a < base + largeSpaceWhp c U V w n_max → mem₂ a = mem₁ a)
    (hrep : BufTrieMemRep base c U V w n_max ep tr mem₁) :
    BufTrieMemRep base c U V w n_max ep tr mem₂ := by
  have hch := largeOffsetChain c U V w n_max
  have hch_eq : ∀ offC, offTrieChild0 c U V w n_max ≤ offC →
      offC + packedWords (trieChildEntriesWhp c n_max) (globalPtrBits n_max) w ≤
        offTrieItems0 c U V w n_max →
      ∀ u < maxTrieNodesWhp c n_max, ∀ ch < 2 ^ bCharWhp n_max,
        readPacked (base + offC) (globalPtrBits n_max) w mem₂ (u * 2 ^ bCharWhp n_max + ch) =
          readPacked (base + offC) (globalPtrBits n_max) w mem₁ (u * 2 ^ bCharWhp n_max + ch) :=
    fun _ hlo hhi u hu ch hch_lt => by
      have hi : u * 2 ^ bCharWhp n_max + ch < trieChildEntriesWhp c n_max :=
        mul_add_lt_mul_bound hu hch_lt
      exact readPacked_congr hw (hidx := hi) fun a ⟨h1, h2⟩ =>
        htrie a (by omega) (by omega)
  have hmeta_eq : ∀ offM, offTrieChild0 c U V w n_max ≤ offM →
      offM + packedWords (6 * maxTrieNodesWhp c n_max) (globalPtrBits n_max) w ≤
        offTrieItems0 c U V w n_max →
      ∀ u < maxTrieNodesWhp c n_max, ∀ k < 4,
        readPacked (base + offM) (globalPtrBits n_max) w mem₂ (4 * u + k) =
          readPacked (base + offM) (globalPtrBits n_max) w mem₁ (4 * u + k) :=
    fun _ hlo hhi u hu k hk =>
      readPacked_congr hw (hidx := show 4 * u + k < 6 * maxTrieNodesWhp c n_max by omega)
        fun a ⟨h1, h2⟩ => htrie a (by omega) (by omega)
  have hit : ∀ id < 3 * qEpochWhp n_max,
      readPacked (base + if ep = 0 then offTrieItems0 c U V w n_max
        else offTrieItems1 c U V w n_max) (globalPtrBits n_max) w mem₂ id =
      readPacked (base + if ep = 0 then offTrieItems0 c U V w n_max
        else offTrieItems1 c U V w n_max) (globalPtrBits n_max) w mem₁ id := by
    rcases hep with rfl | rfl
    · exact hit0
    · rw [ite_eq_right one_ne_zero]
      exact fun id hid => readPacked_congr hw (hidx := show id < 6 * qEpochWhp n_max + 6 by omega)
        fun a ⟨h1, h2⟩ => hit1 a h1 (by omega)
  have hmc := hmeta_eq (if ep = 0 then offTrieMeta0 c U V w n_max else offTrieMeta1 c U V w n_max)
    (by split <;> omega) (by split <;> omega)
  dsimp only [BufTrieMemRep] at hrep ⊢
  obtain ⟨hna, hia, hhdr_na, hhdr_ia, hchild, hpar, hleaf, hitems⟩ := hrep
  refine ⟨hna, hia,
    (hhdr _ (by split <;> decide) (by split <;> decide)).trans hhdr_na,
    (hhdr _ (by split <;> decide) (by split <;> decide)).trans hhdr_ia,
    fun u hu ch hch_lt =>
      (hch_eq _ (by split <;> omega) (by split <;> omega) u hu ch hch_lt).trans
        (hchild u hu ch hch_lt),
    fun u hu1 hu =>
      ⟨(hmc u (hu.trans_le hna) 0 (by decide)).trans (hpar u hu1 hu).1,
       (hmc u (hu.trans_le hna) 1 (by decide)).trans (hpar u hu1 hu).2⟩,
    fun u hu =>
      ⟨(hmc u (hu.trans_le hna) 2 (by decide)).trans (hleaf u hu).1,
       fun hnz => (hmc u (hu.trans_le hna) 3 (by decide)).trans ((hleaf u hu).2 hnz)⟩,
    fun id hid => ⟨(hit id (by omega)).trans (hitems id hid).1,
      (hit _ (by omega)).trans (hitems id hid).2.1,
      (hit _ (by omega)).trans (hitems id hid).2.2⟩⟩

/-- Master frame helper for scalar/array updates that leave `slices` and `buf` unchanged. -/
theorem fastStep_nonSliceNonBuf {base c U V w n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs fs' : FastState} {s s' : Memory.State}
    (hw : 0 < w)
    (hfr : s'.frontier = s.frontier)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hsl_eq : fs'.slices = fs.slices)
    (hbuf_eq : fs'.buf = fs.buf)
    (hfence : ∀ a, (a < base ∨
        (base + 12 ≤ a ∧ a < base + offQuotWhp c w n_max) ∨
        (base + offBtMeta c U V w n_max ≤ a ∧ a < base + offTrieItems0 c U V w n_max) ∨
        base + offTrieItems1 c U V w n_max ≤ a) → s'.mem a = s.mem a)
    (hbm_sl : ∀ idx < 16 * numBucketsWhp n_max, 10 ≤ idx % 16 →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx)
    (hit0 : ∀ id < 3 * qEpochWhp n_max,
      readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w s'.mem id =
        readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w s.mem id)
    (hdc_le : fs'.dirtyCount ≤ qEpochWhp n_max)
    (hhdrs : s'.mem (base + hdrMode) = 1 ∧
      s'.mem (base + hdrPoolFreeTop) = fs'.poolFreeTop ∧
      s'.mem (base + hdrCurEp) = fs'.curEp ∧
      s'.mem (base + hdrEpochClock) = fs'.epochClock ∧
      s'.mem (base + hdrRebStage) = fs'.rebStage ∧
      s'.mem (base + hdrStageCursor) = fs'.stageCursor ∧
      s'.mem (base + hdrDirtyCount) = fs'.dirtyCount ∧
      s'.mem (base + hdrDirtyIdx) = fs'.dirtyIdx ∧
      s'.mem (base + hdrRebCandSalt) = fs'.rebCandSalt ∧
      s'.mem (base + hdrRebScanCursor) = fs'.rebScanCursor ∧
      s'.mem (base + hdrRebInsCount) = fs'.rebInsCount ∧
      s'.mem (base + hdrRebCollision) = fs'.rebCollision)
    (hqv : ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s'.mem i = fs'.quotArr i ∧
      readPacked (base + offValWhp c U w n_max) (valBits V) w s'.mem i = fs'.valArr i)
    (hloc : ∀ b < numBucketsWhp n_max, ∀ loc < totalLocalCoordsWhp n_max,
      readPacked (base + offLocState c U V w n_max) 2 w s'.mem
        (b * totalLocalCoordsWhp n_max + loc) = fs'.locState b loc)
    (hbmeta : ∀ b < numBucketsWhp n_max,
      let bm := offBktMeta c U V w n_max
      let g := globalPtrBits n_max
      readPacked (base + bm) g w s'.mem (16 * b + 0) = fs'.bktCount b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 1) = fs'.bktSalt b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 2) = fs'.liveRole b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 3) = fs'.liveInsCount b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 4) = fs'.overmarsRole b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 5) = fs'.overmarsActive b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 6) = fs'.overmarsCursor b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 7) = fs'.overmarsInsCount b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 8) = fs'.rebDoneFlag b ∧
      readPacked (base + bm) g w s'.mem (16 * b + 9) = fs'.rebQueued b)
    (hbptr : ∀ b < numBucketsWhp n_max, ∀ k < capBackWhp n_max,
      readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s'.mem
        (b * capBackWhp n_max + k) = fs'.backPtr b k)
    (hpool : ∀ j < poolSizeWhp n_max,
      readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s'.mem j =
        fs'.poolFreeStack j ∧
      readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w s'.mem j =
        fs'.poolOwner j)
    (hdirty : ∀ j < fs'.dirtyCount,
      readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w s'.mem
        (3 * qEpochWhp n_max + j) = fs'.dirtyBuckets j) :
    FastStateStep base c U V w n_max θ fs' s s' := by
  have hch := largeOffsetChain c U V w n_max
  have hout : ∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a :=
    fun a ha => hfence a (ha.elim Or.inl fun _ => Or.inr (Or.inr (Or.inr (by omega))))
  have hseed' : SeedWhpMemRep base c U w n_max θ s'.mem :=
    hseed.congr_hash hw fun a ha1 ha2 =>
      (hfence a (Or.inr (Or.inl ⟨by dsimp [offHashBkt] at ha1; omega, ha2⟩))).symm
  have hslices0 := hrep.arrays.slices
  have hbuf0 := hrep.arrays.buf0
  have hbuf1 := hrep.arrays.buf1
  have hbuf_c : ∀ ep, ep = 0 ∨ ep = 1 →
      BufTrieMemRep base c U V w n_max ep (fs.buf ep) s.mem →
      BufTrieMemRep base c U V w n_max ep (fs'.buf ep) s'.mem := fun ep hep htr => by
    rw [hbuf_eq]
    exact bufTrieMemRep_congr_nonBuf hw hep
      (fun h h12 h16 => hfence (base + h) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (fun a ha1 ha2 => hfence a (Or.inr (Or.inr (Or.inl ⟨by omega, ha2⟩))))
      hit0 (fun a ha1 _ => hfence a (Or.inr (Or.inr (Or.inr ha1)))) htr
  rcases hhdrs with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩
  refine ⟨hfr, hseed', ⟨⟨hdc_le, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩,
    fun b hb => ?_, ⟨hqv, hloc, hbptr, hpool, fun sIdx hsIdx => ?_,
      hbuf_c 0 (Or.inl rfl) hbuf0, hbuf_c 1 (Or.inr rfl) hbuf1, hdirty⟩⟩, hout⟩
  · obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hbmeta b hb
    exact ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
  rw [hsl_eq]
  have hrole_lt : sIdx % 3 < 3 := Nat.mod_lt _ (by decide)
  exact bTreeSliceMemRep_congr hw hsIdx
    ⟨hbm_sl _ (by omega) (by omega), hbm_sl _ (by omega) (by omega)⟩
    (fun a ha1 ha2 => hfence a (Or.inr (Or.inr (Or.inl ⟨ha1, by omega⟩))))
    (hslices0 sIdx hsIdx)

private theorem readPacked_writePacked_disj_or_1d {base offR NR kR offW NW kW w idxW valW : ℕ}
    {m : ℕ → ℕ} {f f' : ℕ → ℕ}
    (hw : 0 < w) (hidxW : idxW < NW) (hrep : ∀ i < NR, readPacked (base + offR) kR w m i = f i)
    (h : ((offR + packedWords NR kR w ≤ offW ∨ offW + packedWords NW kW w ≤ offR) ∧ f' = f) ∨
      (offW = offR ∧ kW = kR ∧ valW < 2 ^ kR ∧ f' = Function.update f idxW valW)) :
    ∀ i < NR,
      readPacked (base + offR) kR w (writePacked (base + offW) kW w m idxW valW) i = f' i := by
  rcases h with ⟨hdisj, rfl⟩ | ⟨rfl, rfl, hval, rfl⟩
  · exact fun i hi => (readPacked_writePacked_disjoint hw hi hidxW (by omega)).trans (hrep i hi)
  · intro i hi
    simp only [Function.update_apply]; split_ifs with hip
    · subst hip; exact readPacked_writePacked_self _ _ _ m i hval
    · exact (readPacked_writePacked_of_ne hw m hip valW).trans (hrep i hi)

private theorem readPacked_writePacked_disj_or_2d
    {base offR B L kR offW NW kW w idxW valW : ℕ} {m : ℕ → ℕ} {f f' : ℕ → ℕ → ℕ}
    (hw : 0 < w) (hidxW : idxW < NW)
    (hrep : ∀ b < B, ∀ l < L, readPacked (base + offR) kR w m (b * L + l) = f b l)
    (h : ((offR + packedWords (B * L) kR w ≤ offW ∨ offW + packedWords NW kW w ≤ offR) ∧ f' = f) ∨
      ∃ b l, l < L ∧ offW = offR ∧ kW = kR ∧ idxW = b * L + l ∧ valW < 2 ^ kR ∧
        f' = Function.update f b (Function.update (f b) l valW)) :
    ∀ b < B, ∀ l < L,
      readPacked (base + offR) kR w (writePacked (base + offW) kW w m idxW valW) (b * L + l) =
        f' b l := by
  rcases h with ⟨hdisj, rfl⟩ | ⟨b, l, hl, rfl, rfl, rfl, hval, rfl⟩
  · exact fun b hb l hl =>
      (readPacked_writePacked_disjoint hw (mul_add_lt_mul_bound hb hl) hidxW (by omega)).trans
        (hrep b hb l hl)
  · intro b' hb' l' hl'
    simp only [Function.update_apply, ite_apply]; split_ifs with hbb hll
    · subst hbb hll; exact readPacked_writePacked_self _ _ _ m _ hval
    · subst hbb
      exact (readPacked_writePacked_of_ne hw m
        (fun heq => hll (Nat.mul_add_inj_right hl' hl heq).2) valW).trans (hrep _ hb' l' hl')
    · exact (readPacked_writePacked_of_ne hw m
        (fun heq => hbb (Nat.mul_add_inj_right hl' hl heq).1) valW).trans (hrep b' hb' l' hl')

/-- Frame helper for a single `writePacked` inside `[offQuotWhp, offBtMeta)` disjoint from
`offBktMeta`, updating at most the six pure-array fields of `FastState`. -/
theorem fastStep_pureArray {base c U V w n_max offW NW kW idxW valW : ℕ}
    {θ : SeedWhp c U n_max} {fs fs' : FastState} {s : Memory.State}
    (hw : 0 < w) (hidxW : idxW < NW)
    (hseg_lo : offQuotWhp c w n_max ≤ offW)
    (hseg_hi : offW + packedWords NW kW w ≤ offBtMeta c U V w n_max)
    (hbm_disj : offW + packedWords NW kW w ≤ offBktMeta c U V w n_max ∨
      offFbStart c U V w n_max ≤ offW)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hfs : fs' = { fs with
      quotArr := fs'.quotArr, valArr := fs'.valArr, locState := fs'.locState,
      backPtr := fs'.backPtr, poolFreeStack := fs'.poolFreeStack, poolOwner := fs'.poolOwner })
    (hquot : ((offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w ≤ offW ∨
        offW + packedWords NW kW w ≤ offQuotWhp c w n_max) ∧ fs'.quotArr = fs.quotArr) ∨
      (offW = offQuotWhp c w n_max ∧ kW = quotBitsWhp U n_max ∧ valW < 2 ^ quotBitsWhp U n_max ∧
        fs'.quotArr = Function.update fs.quotArr idxW valW))
    (hval : ((offValWhp c U w n_max + packedWords n_max (valBits V) w ≤ offW ∨
        offW + packedWords NW kW w ≤ offValWhp c U w n_max) ∧ fs'.valArr = fs.valArr) ∨
      (offW = offValWhp c U w n_max ∧ kW = valBits V ∧ valW < 2 ^ valBits V ∧
        fs'.valArr = Function.update fs.valArr idxW valW))
    (hloc : ((offLocState c U V w n_max +
          packedWords (numBucketsWhp n_max * totalLocalCoordsWhp n_max) 2 w ≤ offW ∨
        offW + packedWords NW kW w ≤ offLocState c U V w n_max) ∧ fs'.locState = fs.locState) ∨
      ∃ b l, l < totalLocalCoordsWhp n_max ∧ offW = offLocState c U V w n_max ∧ kW = 2 ∧
        idxW = b * totalLocalCoordsWhp n_max + l ∧ valW < 4 ∧
        fs'.locState = Function.update fs.locState b (Function.update (fs.locState b) l valW))
    (hbptr : ((offBackPtr c U V w n_max +
          packedWords (numBucketsWhp n_max * capBackWhp n_max) (globalPtrBits n_max) w ≤ offW ∨
        offW + packedWords NW kW w ≤ offBackPtr c U V w n_max) ∧ fs'.backPtr = fs.backPtr) ∨
      ∃ b k, k < capBackWhp n_max ∧ offW = offBackPtr c U V w n_max ∧ kW = globalPtrBits n_max ∧
        idxW = b * capBackWhp n_max + k ∧ valW < 2 ^ globalPtrBits n_max ∧
        fs'.backPtr = Function.update fs.backPtr b (Function.update (fs.backPtr b) k valW))
    (hfree : ((offPoolFreeStack c U V w n_max +
          packedWords (poolSizeWhp n_max) (globalPtrBits n_max) w ≤ offW ∨
        offW + packedWords NW kW w ≤ offPoolFreeStack c U V w n_max) ∧
        fs'.poolFreeStack = fs.poolFreeStack) ∨
      (offW = offPoolFreeStack c U V w n_max ∧ kW = globalPtrBits n_max ∧
        valW < 2 ^ globalPtrBits n_max ∧
        fs'.poolFreeStack = Function.update fs.poolFreeStack idxW valW))
    (hown : ((offPoolOwner c U V w n_max +
          packedWords (poolSizeWhp n_max) (globalPtrBits n_max) w ≤ offW ∨
        offW + packedWords NW kW w ≤ offPoolOwner c U V w n_max) ∧
        fs'.poolOwner = fs.poolOwner) ∨
      (offW = offPoolOwner c U V w n_max ∧ kW = globalPtrBits n_max ∧
        valW < 2 ^ globalPtrBits n_max ∧
        fs'.poolOwner = Function.update fs.poolOwner idxW valW)) :
    FastStateStep base c U V w n_max θ fs' s
      { mem := writePacked (base + offW) kW w s.mem idxW valW, frontier := s.frontier } := by
  have hch := largeOffsetChain c U V w n_max
  set m' := writePacked (base + offW) kW w s.mem idxW valW
  have houtW : ∀ a, (a < base + offW ∨ base + offW + packedWords NW kW w ≤ a) → m' a = s.mem a :=
    fun a ha => writePacked_outside hw _ hidxW _ (by cases ha <;> omega)
  have hbm_all : ∀ idx < 16 * numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m' idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx :=
    fun idx hidx => readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
      houtW a (by rcases hbm_disj with h1 | h2 <;> omega)
  have hhdr_eq : ∀ h < 16, m' (base + h) = s.mem (base + h) :=
    fun h _ => houtW (base + h) (Or.inl (by omega))
  obtain ⟨⟨hdc_le0, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩,
    hbmeta0, ⟨hqv0, hloc0, hbptr0, hpool0, -, -, -, hdirty0⟩⟩ := id hrep
  have hdc_e : fs'.dirtyCount = fs.dirtyCount := (congrArg FastState.dirtyCount hfs : _)
  have hquot' := readPacked_writePacked_disj_or_1d hw hidxW (fun i hi => (hqv0 i hi).1) hquot
  have hval' := readPacked_writePacked_disj_or_1d hw hidxW (fun i hi => (hqv0 i hi).2) hval
  have hfree' := readPacked_writePacked_disj_or_1d hw hidxW (fun j hj => (hpool0 j hj).1) hfree
  have hown' := readPacked_writePacked_disj_or_1d hw hidxW (fun j hj => (hpool0 j hj).2) hown
  exact fastStep_nonSliceNonBuf hw rfl hseed hrep
    (congrArg FastState.slices hfs : _) (congrArg FastState.buf hfs : _)
    (fun a ha => houtW a (by rcases ha with h1 | ⟨_, h2⟩ | ⟨h3, _⟩ | h4 <;> omega))
    (fun idx hidx _ => hbm_all idx hidx)
    (fun id hid => readPacked_congr hw (hidx := show id < 6 * qEpochWhp n_max + 6 by omega)
      fun a ⟨ha1, _⟩ => houtW a (Or.inr (by omega)))
    (hdc_e ▸ hdc_le0)
    (by simp (disch := decide) only [hhdr_eq, (congrArg FastState.poolFreeTop hfs : _),
      (congrArg FastState.curEp hfs : _), (congrArg FastState.epochClock hfs : _),
      (congrArg FastState.rebStage hfs : _), (congrArg FastState.stageCursor hfs : _),
      hdc_e, (congrArg FastState.dirtyIdx hfs : _),
      (congrArg FastState.rebCandSalt hfs : _), (congrArg FastState.rebScanCursor hfs : _),
      (congrArg FastState.rebInsCount hfs : _), (congrArg FastState.rebCollision hfs : _),
      hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, and_self])
    (fun i hi => ⟨hquot' i hi, hval' i hi⟩)
    (readPacked_writePacked_disj_or_2d hw hidxW hloc0 hloc)
    (fun b hb => by
      rw [(congrArg FastState.bktCount hfs : _), (congrArg FastState.bktSalt hfs : _),
        (congrArg FastState.liveRole hfs : _), (congrArg FastState.liveInsCount hfs : _),
        (congrArg FastState.overmarsRole hfs : _), (congrArg FastState.overmarsActive hfs : _),
        (congrArg FastState.overmarsCursor hfs : _), (congrArg FastState.overmarsInsCount hfs : _),
        (congrArg FastState.rebDoneFlag hfs : _), (congrArg FastState.rebQueued hfs : _)]
      exact bktMeta_congr_of_readPacked (fs := fs) (fun k hk => hbm_all _ (by omega))
        (hbmeta0 b hb))
    (readPacked_writePacked_disj_or_2d hw hidxW hbptr0 hbptr)
    (fun j hj => ⟨hfree' j hj, hown' j hj⟩)
    (fun j hj => by
      rw [hdc_e] at hj
      rw [(congrArg FastState.dirtyBuckets hfs : _)]
      exact (readPacked_congr hw (hidx :=
        show 3 * qEpochWhp n_max + j < 6 * qEpochWhp n_max + 6 by omega)
        fun a ⟨ha1, _⟩ => houtW a (Or.inr (by omega))).trans (hdirty0 j hj))

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
