/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Params
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Accessors

/-!
# Overflow-Free 2-Slice Pair Streams and Pair-Access `Memory.Prog` Primitives

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`, motivated by [Bender, Farach-Colton,
J. Kuszmaul, and W. Kuszmaul, SOSA 2024][BenderFarachColtonKuszmaulKuszmaul2024].
All definitions and theorems in this module are **original** adaptations to overflow-free 2-slice
`(q_bits, v_bits)` dense pair streams on the Resizable Word RAM.

When `0 < w`, `V = 2 ^ w`, and `2 ^ (w - 1) < U ≤ 2 ^ w`, `keyBits U = w` and `valBits V = w`, so
the combined item width `keyBits U + valBits V = 2 * w` exceeds a single `w`-bit word. Packing each
`(q, v)` pair as two adjacent slices of widths `q_bits ≤ w` and `v_bits ≤ w` via
`ResizableSuccinct.wOffQ`, `ResizableSuccinct.wOffV`, `ResizableSuccinct.pairQuotAt`,
`ResizableSuccinct.pairValAt`, `ResizableSuccinct.writePairQuot`, and
`ResizableSuccinct.writePairVal` keeps every bit-slice access within `[0, w]` bits while using
`packedWords n (q_bits + v_bits) w` words.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.writePair`: combined 2-slice
  `(q_bits, v_bits)` pair write built on `BitPackedArray.packedWords`,
  `ResizableSuccinct.pairQuotAt`, `pairValAt`, `writePairQuot`, and `writePairVal`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PairStreamCfg`, `encPairStreamCfg`:
  `word_enc_structure`-encoded single-stream pair configuration.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.readPairGenProg`,
  `writePairGenProg`, `swapPairGenProg`, `ReadPairPre`, `SwapPairPre`: parameter-free
  (`¬ReadsWidth`) `Memory.Prog` pair accessors and slot swap.

## Main results

* `pairQuotAt_writePair_self`, `pairValAt_writePair_self`, `pairQuotAt_writePair_of_ne`,
  `pairValAt_writePair_of_ne`, `writePair_apply_of_outside`, `writePair_outside`: readback,
  isolation, and outside-frame array laws for 2-slice `(q_bits, v_bits)` dense pair streams.
* `realizesBounded_readPairGen`, `realizesBounded_writePairGen`, `realizesBounded_swapPairGen`:
  parameter-free `RealizesBounded .exact` (`¬ReadsWidth`) certificates.
* `rwConfined_readPairGen`, `rwConfined_writePairGen`, `rwConfined_swapPairGen`:
  allocation-free `Memory.RWConfined` frame certificates.
* `readPairGenProg_framedTriple`, `writePairGenProg_framedTriple`, `swapPairGenProg_framedTriple`,
  `swapPairGenProg_pair_eq`, `wellFormed_writePair`: `Memory.FramedTriple` correctness, costs
  (`4`, `8`, and `24` memory operations), unconditional well-formedness transfer, and frame
  specifications.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made
  Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: Overflow-Free 2-Slice `(q_bits, v_bits)` Dense Pair Stream -/

/-- Unguarded two-slice write of `(q, v)` at slot `d` at `itemBase` (represents the full
`(q_bits, v_bits)` pair when `q_bits ≤ w` and `v_bits ≤ w`). -/
@[expose] def writePair (itemBase q_bits v_bits w : ℕ) (mem : ℕ → ℕ) (d q v : ℕ) : ℕ → ℕ :=
  writePairVal itemBase q_bits v_bits w (writePairQuot itemBase q_bits v_bits w mem d q) d v

/-- Reading the quotient field at `d` after `writePair` returns `q` when `q < 2 ^ q_bits`. -/
@[simp] theorem pairQuotAt_writePair_self {itemBase q_bits v_bits w d q v : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) (hq : q < 2 ^ q_bits) :
    pairQuotAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d = q := by
  rw [writePair, pairQuotAt_writePairVal hw, pairQuotAt_writePairQuot_self mem hq]

/-- Reading the value field at `d` after `writePair` returns `v` when `v < 2 ^ v_bits`. -/
@[simp] theorem pairValAt_writePair_self {itemBase q_bits v_bits w d q v : ℕ}
    (mem : ℕ → ℕ) (hv : v < 2 ^ v_bits) :
    pairValAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d = v :=
  pairValAt_writePairVal_self _ hv

/-- Writing `(q, v)` at slot `d` preserves the quotient field at every slot `d' ≠ d`. -/
theorem pairQuotAt_writePair_of_ne {itemBase q_bits v_bits w d d' q v : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) (hne : d' ≠ d) :
    pairQuotAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d' =
      pairQuotAt itemBase q_bits v_bits w mem d' := by
  rw [writePair, pairQuotAt_writePairVal hw, pairQuotAt_writePairQuot_of_ne hw mem hne]

/-- Writing `(q, v)` at slot `d` preserves the value field at every slot `d' ≠ d`. -/
theorem pairValAt_writePair_of_ne {itemBase q_bits v_bits w d d' q v : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) (hne : d' ≠ d) :
    pairValAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d' =
      pairValAt itemBase q_bits v_bits w mem d' := by
  rw [writePair, pairValAt_writePairVal_of_ne hw _ hne, pairValAt_writePairQuot hw]

/-- Writing `(q, v)` at slot `d` leaves every word address strictly outside
`[itemBase + wOffQ q_bits v_bits w d, itemBase + wOffV q_bits v_bits w d + 1]` unchanged. -/
theorem writePair_apply_of_outside {itemBase q_bits v_bits w d q v addr : ℕ} (mem : ℕ → ℕ)
    (hout : addr < itemBase + wOffQ q_bits v_bits w d ∨
      itemBase + wOffV q_bits v_bits w d + 1 < addr) :
    writePair itemBase q_bits v_bits w mem d q v addr = mem addr := by
  have : wOffQ q_bits v_bits w d ≤ wOffV q_bits v_bits w d := Nat.le_add_right _ _
  rw [writePair, writePairVal, writePairQuot, writeBitSlice_outside (by omega) (by omega),
    writeBitSlice_outside (by omega) (by omega)]

/-- `writePair` at slot `d < n` leaves every word address outside
`[itemBase, itemBase + packedWords n (q_bits + v_bits) w)` unchanged. -/
theorem writePair_outside {itemBase n q_bits v_bits w d q v addr : ℕ} (hw : 0 < w) (hd : d < n)
    (mem : ℕ → ℕ)
    (haddr : ¬(itemBase ≤ addr ∧ addr < itemBase + packedWords n (q_bits + v_bits) w)) :
    writePair itemBase q_bits v_bits w mem d q v addr = mem addr := by
  have := wOffV_add_one_lt_packedWords (q_bits := q_bits) (v_bits := v_bits) hw hd
  exact writePair_apply_of_outside mem (by omega)

/-! ## Section 2: `Memory.Prog` 2-Slice Pair Accessors via `RealizesBounded` and `FramedTriple` -/

/-- Named configuration for a single 2-slice `(qBits, vBits)` pair stream. -/
structure PairStreamCfg where
  /-- Base word address of the pair stream. -/
  itemBase : ℕ
  /-- First-slice (quotient or key) bit-width `≤ w`. -/
  qBits : ℕ
  /-- Second-slice (value) bit-width `≤ w`. -/
  vBits : ℕ
  /-- Ambient machine word bit-width `w`. -/
  w : ℕ

/-- Faithful 4-word register encoding of `PairStreamCfg`: slot 0 `itemBase`, slot 1 `qBits`,
slot 2 `vBits`, slot 3 `w`. -/
word_enc_structure encPairStreamCfg : PairStreamCfg where
  itemBase : wordWords, qBits : wordWords, vBits : wordWords, w : wordWords

instance : WordEncoding PairStreamCfg := ⟨4, encPairStreamCfg⟩

/-- Read `(pairQuotAt, pairValAt)` at index `d` from `cfg : PairStreamCfg` in `Memory.Prog`
(`4` memory reads, `¬ReadsWidth`; word-bounded under `ReadPairPre`). -/
def readPairGenProg : PairStreamCfg × ℕ → Memory.Prog (ℕ × ℕ)
  | (cfg, d) => do
    let wbQ ← compQOffsetProg (((cfg.qBits, cfg.vBits), cfg.w), d)
    let q ← readBitSliceGenProg ((cfg.itemBase, wbQ), (cfg.qBits, cfg.w))
    let wbV ← advanceBitOffsetProg (wbQ, (cfg.qBits, cfg.w))
    let v ← readBitSliceGenProg ((cfg.itemBase, wbV), (cfg.vBits, cfg.w))
    pure (q, v)

/-- `readPairGenProg` returns `(pairQuotAt, pairValAt)`. -/
@[simp] theorem clientResult_readPairGenProg (cfg : PairStreamCfg) (d : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readPairGenProg (cfg, d)) =
      (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d,
        pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d) := by
  simp [readPairGenProg, client_simps, pairQuotAt, pairValAt, wOffV, bOffV]

/-- `readPairGenProg` leaves the memory state unchanged. -/
theorem clientState_readPairGenProg (x : PairStreamCfg × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readPairGenProg x) = s := by
  simp [readPairGenProg, client_simps]

/-- `readPairGenProg` issues exactly `4` memory operations. -/
@[simp] theorem memoryCost_readPairGenProg (x : PairStreamCfg × ℕ) (s : Memory.State) :
    memoryCost (readPairGenProg x) s = 4 := by
  simp [readPairGenProg, Realization.memoryCost_bind', Realization.memoryCost_map]

/-- Precondition for `readPairGenProg` (and `writePairGenProg`). -/
@[expose] def ReadPairPre (w : ℕ) : PairStreamCfg × ℕ → Memory.State → Prop
  | (cfg, d), s =>
    0 < w ∧ w = cfg.w ∧ cfg.qBits ≤ w ∧ cfg.vBits ≤ w ∧
      cfg.itemBase + wOffV cfg.qBits cfg.vBits w d + 1 < s.frontier

private theorem wOffQ_lt_frontier {cfg : PairStreamCfg} {d : ℕ} {s : Memory.State}
    (hfr : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w d + 1 < s.frontier) :
    cfg.itemBase + wOffQ cfg.qBits cfg.vBits cfg.w d + 1 < s.frontier :=
  lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ _) _) 1) hfr

private theorem pairSlice_bounds {w idx : ℕ} {cfg : PairStreamCfg} {s : Memory.State}
    (h : ReadPairPre w (cfg, idx) s) (hfr_fit : Fits w s.frontier) :
    CompQOffsetPre w (((cfg.qBits, cfg.vBits), cfg.w), idx) s ∧
    ReadBitSlicePre w ((cfg.itemBase, wOffQ cfg.qBits cfg.vBits cfg.w idx,
      bOffQ cfg.qBits cfg.vBits cfg.w idx), cfg.qBits, cfg.w) s ∧
    AdvanceBitOffsetPre w ((wOffQ cfg.qBits cfg.vBits cfg.w idx,
      bOffQ cfg.qBits cfg.vBits cfg.w idx), cfg.qBits, cfg.w) s ∧
    ReadBitSlicePre w ((cfg.itemBase, wOffV cfg.qBits cfg.vBits cfg.w idx,
      bOffV cfg.qBits cfg.vBits cfg.w idx), cfg.vBits, cfg.w) s := by
  obtain ⟨hw, rfl, hq, hv, hfr⟩ := h
  have hfrQ := wOffQ_lt_frontier hfr
  exact ⟨⟨hw, rfl, hq, hv, lt_of_le_of_lt (by omega) hfr_fit⟩, ⟨hw, rfl, hq, bOffQ_lt hw, hfrQ⟩,
    ⟨hw, rfl, bOffQ_lt hw, hq,
      (lt_of_le_of_lt (by omega) hfr_fit : Fits cfg.w (wOffV cfg.qBits cfg.vBits cfg.w idx))⟩,
    ⟨hw, rfl, hv, bOffV_lt hw, hfr⟩⟩

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `readPairGenProg`. -/
theorem realizesBounded_readPairGen :
    RealizesBounded .exact readPairGenProg
      (WordEncoding.encode (α := PairStreamCfg × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      ReadPairPre (fun _ _ => 0) := by
  realize [realizesBounded_compQOffset, realizesBounded_advanceBitOffset,
    realizesBounded_readBitSliceGen] cases ⟨cfg, idx⟩
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := pairSlice_bounds h hmem.frontier_fits
    try simp only [clientResult_compQOffsetProg, clientState_compQOffsetProg,
      clientResult_advanceBitOffsetProg, clientState_advanceBitOffsetProg,
      clientState_readBitSliceGenProg]
    first | exact h1 | exact h2 | exact h3 | exact h4

/-- Framed triple specification for `readPairGenProg` (`cost = 4`, `S = ∅`, unchanged state). -/
theorem readPairGenProg_framedTriple {cfg : PairStreamCfg} {d : ℕ} {s : Memory.State}
    (hfr : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w d + 1 < s.frontier) :
    Memory.FramedTriple cfg.w s (readPairGenProg (cfg, d)) 4 ∅ fun r t =>
      r = (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d,
        pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d) ∧ t = s := by
  simp only [readPairGenProg, compQOffsetProg_eq_pure, advanceBitOffsetProg_eq_pure, pure_bind]
  exact Memory.FramedTriple.bind_same (c₁ := 2) (c₂ := 2)
    ((framedTriple_readBitSliceGen (wOffQ_lt_frontier hfr)).mono le_rfl fun _ _ ⟨hs, hq⟩ =>
      Memory.FramedTriple.bind_same (c₁ := 2) (c₂ := 0)
        ((framedTriple_readBitSliceGen (hs.symm ▸ hfr)).mono le_rfl fun _ _ ⟨hs', hv⟩ =>
          Memory.FramedTriple.pure
            ⟨by simp [hq, hv, hs, pairQuotAt, pairValAt, wOffV, bOffV], hs'.trans hs⟩))

/-- Write `(q, v)` at index `d` into `cfg : PairStreamCfg` in `Memory.Prog`
(`8` memory ops, `¬ReadsWidth`; word-bounded under `ReadPairPre`). -/
def writePairGenProg : (PairStreamCfg × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cfg, d), (q, v)) => do
    let wbQ ← compQOffsetProg (((cfg.qBits, cfg.vBits), cfg.w), d)
    writeBitSliceGenProg (((cfg.itemBase, wbQ), (cfg.qBits, cfg.w)), q)
    let wbV ← advanceBitOffsetProg (wbQ, (cfg.qBits, cfg.w))
    writeBitSliceGenProg (((cfg.itemBase, wbV), (cfg.vBits, cfg.w)), v)

/-- `writePairGenProg` updates memory via `writePair` and preserves `s.frontier`. -/
theorem clientState_writePairGenProg (cfg : PairStreamCfg) (d q v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writePairGenProg ((cfg, d), (q, v))) =
      { mem := writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d q v,
        frontier := s.frontier } := by
  simp [writePairGenProg, client_simps, writePair, writePairQuot, writePairVal, wOffV, bOffV]

/-- `writePairGenProg` issues exactly `8` memory operations. -/
@[simp] theorem memoryCost_writePairGenProg
    (x : (PairStreamCfg × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (writePairGenProg x) s = 8 := by
  simp [writePairGenProg, Realization.memoryCost_bind']

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `writePairGenProg`. -/
theorem realizesBounded_writePairGen :
    RealizesBounded .exact writePairGenProg
      (WordEncoding.encode (α := (PairStreamCfg × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((cfg, d), _) s => ReadPairPre w (cfg, d) s) (fun _ _ => 0) := by
  realize [realizesBounded_compQOffset, realizesBounded_advanceBitOffset,
    realizesBounded_writeBitSliceGen] cases ⟨⟨cfg, idx⟩, ⟨q, v⟩⟩
  all_goals
    obtain ⟨h1, h2, h3, h4⟩ := pairSlice_bounds h hmem.frontier_fits
    try simp only [clientResult_compQOffsetProg, clientState_compQOffsetProg,
      clientResult_advanceBitOffsetProg, clientState_advanceBitOffsetProg,
      clientState_writeBitSliceGenProg]
    first | exact h1 | exact h2 | exact h3 | exact h4

private theorem ico_pairWord_subset {cfg : PairStreamCfg} {n wOff : ℕ}
    (hlt : wOff + 1 < packedWords n (cfg.qBits + cfg.vBits) cfg.w) :
    Set.Ico (cfg.itemBase + wOff) (cfg.itemBase + wOff + 2) ⊆
      Set.Ico cfg.itemBase (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) :=
  fun _ ⟨_, _⟩ => ⟨by omega, by omega⟩

/-- Framed triple specification for `writePairGenProg` (`cost = 8`, modifying at most
`[itemBase, itemBase + packedWords n (qBits + vBits) w)` whenever `d < n` and the selected
slot's accessed words lie below `s.frontier`). -/
theorem writePairGenProg_framedTriple {cfg : PairStreamCfg} {n d q v : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hq : cfg.qBits ≤ cfg.w) (hv : cfg.vBits ≤ cfg.w) (hd : d < n)
    (hfr : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w d + 1 < s.frontier) :
    Memory.FramedTriple cfg.w s (writePairGenProg ((cfg, d), (q, v))) 8
      (Set.Ico cfg.itemBase (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w))
      fun r t => r = () ∧
        t = { mem := writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d q v,
              frontier := s.frontier } := by
  have hw : 0 < cfg.w := Nat.pos_of_ne_zero fun h0 =>
    absurd (show s.frontier < 1 by simpa [h0, Fits] using hwf.frontier_fits) (by omega)
  simp only [writePairGenProg, compQOffsetProg_eq_pure, advanceBitOffsetProg_eq_pure, pure_bind]
  refine Memory.FramedTriple.bind_same (c₁ := 4) (c₂ := 4)
    (((framedTriple_writeBitSliceGen hwf
        ⟨hw, rfl, hq, bOffQ_lt hw, wOffQ_lt_frontier hfr⟩).frame_mono
      (ico_pairWord_subset (wOffQ_add_one_lt_packedWords hw hd))).mono le_rfl fun _ s1 hs1 => ?_)
  subst hs1
  exact ((framedTriple_writeBitSliceGen
    (s := ⟨writePairQuot cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d q, s.frontier⟩)
    ⟨hwf.frontier_fits, writeBitSlice_lt_two_pow hq hwf.mem_fits q⟩
    ⟨hw, rfl, hv, bOffV_lt hw, hfr⟩).frame_mono
    (ico_pairWord_subset (wOffV_add_one_lt_packedWords hw hd))).mono le_rfl fun _ _ hs2 =>
      ⟨trivial, hs2⟩

/-- Writing a pair at slot `d` via `writePair` preserves `Memory.WellFormed` unconditionally
whenever `cfg.qBits ≤ cfg.w` and `cfg.vBits ≤ cfg.w`. -/
theorem wellFormed_writePair {cfg : PairStreamCfg} {d q v : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hq : cfg.qBits ≤ cfg.w) (hv : cfg.vBits ≤ cfg.w) :
    Memory.WellFormed cfg.w
      ⟨writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d q v, s.frontier⟩ :=
  ⟨hwf.frontier_fits, fun addr =>
    writeBitSlice_lt_two_pow hv (writeBitSlice_lt_two_pow hq hwf.mem_fits q) v addr⟩

private theorem rwConfined_pairWord {cfg : PairStreamCfg} {n wOff : ℕ} {R : Set ℕ}
    (hlt : wOff + 1 < packedWords n (cfg.qBits + cfg.vBits) cfg.w)
    (hR : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ R) :
    cfg.itemBase + wOff ∈ R ∧ cfg.itemBase + wOff + 1 ∈ R :=
  ⟨hR (ico_pairWord_subset hlt ⟨le_rfl, by omega⟩),
   hR (ico_pairWord_subset hlt ⟨by omega, by omega⟩)⟩

/-- Allocation-free read confinement certificate for `readPairGenProg` on
`[cfg.itemBase, cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w)`. -/
theorem rwConfined_readPairGen {cfg : PairStreamCfg} {n d : ℕ} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < cfg.w) (hd : d < n)
    (hR : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ R) :
    Memory.RWConfined R ∅ s (readPairGenProg (cfg, d)) := by
  let rd {wOff bOff k : ℕ} {t} (h : wOff + 1 < packedWords n (cfg.qBits + cfg.vBits) cfg.w) :=
    rwConfined_readBitSliceGenProg (bOff := bOff) (k := k) (w := cfg.w) (s := t)
      (rwConfined_pairWord h hR).1 (rwConfined_pairWord h hR).2
  simp only [readPairGenProg, compQOffsetProg_eq_pure, advanceBitOffsetProg_eq_pure, pure_bind]
  exact Memory.RWConfined.bind_same (rd (wOffQ_add_one_lt_packedWords hw hd))
    (Memory.RWConfined.bind_same (rd (wOffV_add_one_lt_packedWords hw hd))
      (Memory.RWConfined.pure _))

/-- Allocation-free read/write confinement certificate for `writePairGenProg` on
`[cfg.itemBase, cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w)`. -/
theorem rwConfined_writePairGen {cfg : PairStreamCfg} {n d q v : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < cfg.w) (hd : d < n)
    (hR : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ R)
    (hW : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ W) :
    Memory.RWConfined R W s (writePairGenProg ((cfg, d), (q, v))) := by
  let wr {wOff bOff k val : ℕ} {t} (h : wOff + 1 < packedWords n (cfg.qBits + cfg.vBits) cfg.w) :=
    rwConfined_writeBitSliceGenProg (bOff := bOff) (k := k) (w := cfg.w) (val := val) (s := t)
      (rwConfined_pairWord h hR).1 (rwConfined_pairWord h hR).2
      (rwConfined_pairWord h hW).1 (rwConfined_pairWord h hW).2
  simp only [writePairGenProg, compQOffsetProg_eq_pure, advanceBitOffsetProg_eq_pure, pure_bind]
  exact Memory.RWConfined.bind_same (wr (wOffQ_add_one_lt_packedWords hw hd))
    (wr (wOffV_add_one_lt_packedWords hw hd))

/-- Precondition for `swapPairGenProg`. -/
@[expose] def SwapPairPre (w : ℕ) : PairStreamCfg × (ℕ × ℕ) → Memory.State → Prop
  | (cfg, (p₁, p₂)), s =>
    0 < w ∧ w = cfg.w ∧ cfg.qBits ≤ w ∧ cfg.vBits ≤ w ∧
      cfg.itemBase + wOffV cfg.qBits cfg.vBits w p₁ + 1 < s.frontier ∧
      cfg.itemBase + wOffV cfg.qBits cfg.vBits w p₂ + 1 < s.frontier

/-- Swap physical pair slots `p₁` and `p₂` in `cfg : PairStreamCfg` (`≤ 24` memory ops,
`¬ReadsWidth`). -/
def swapPairGenProg : PairStreamCfg × (ℕ × ℕ) → Memory.Prog Unit
  | (cfg, (p₁, p₂)) =>
    if p₁ = p₂ then
      pure ()
    else do
      let qv₁ ← readPairGenProg (cfg, p₁)
      let qv₂ ← readPairGenProg (cfg, p₂)
      writePairGenProg ((cfg, p₁), qv₂)
      writePairGenProg ((cfg, p₂), qv₁)

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `swapPairGenProg`. -/
theorem realizesBounded_swapPairGen :
    RealizesBounded .exact swapPairGenProg
      (WordEncoding.encode (α := PairStreamCfg × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      SwapPairPre (fun _ _ => 0) := by
  realize [realizesBounded_readPairGen, realizesBounded_writePairGen] cases ⟨cfg, ⟨p₁, p₂⟩⟩
  all_goals
    obtain ⟨hw, rfl, hq, hv, hfr₁, hfr₂⟩ := h
    try simp only [clientState_readPairGenProg, clientResult_readPairGenProg,
      clientState_writePairGenProg]
    first | exact ⟨hw, rfl, hq, hv, hfr₁⟩ | exact ⟨hw, rfl, hq, hv, hfr₂⟩

/-- Allocation-free read/write confinement certificate for `swapPairGenProg` on
`[cfg.itemBase, cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w)`. -/
theorem rwConfined_swapPairGen {cfg : PairStreamCfg} {n p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < cfg.w) (hp₁ : p₁ < n) (hp₂ : p₂ < n)
    (hR : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ R)
    (hW : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ W) :
    Memory.RWConfined R W s (swapPairGenProg (cfg, (p₁, p₂))) :=
  let r {p} (hp : p < n) {t} :=
    (rwConfined_readPairGen (cfg := cfg) (s := t) hw hp hR).mono Set.Subset.rfl (Set.empty_subset _)
  Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure ()) fun _ =>
    Memory.RWConfined.bind_same (r hp₁) (Memory.RWConfined.bind_same (r hp₂)
      (Memory.RWConfined.bind_same (rwConfined_writePairGen hw hp₁ hR hW)
        (rwConfined_writePairGen hw hp₂ hR hW)))

/-- Exact slot-swap semantics of `swapPairGenProg` on `(pairQuotAt, pairValAt)`. -/
theorem swapPairGenProg_pair_eq {cfg : PairStreamCfg} (hw : 0 < cfg.w) (s : Memory.State)
    (p₁ p₂ d : ℕ) :
    let m' := ((Memory.spec 0).clientState s (swapPairGenProg (cfg, (p₁, p₂)))).mem
    (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w m' d,
      pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w m' d) =
      if d = p₁ then
        (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₂,
          pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₂)
      else if d = p₂ then
        (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₁,
          pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₁)
      else
        (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d,
          pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d) := by
  by_cases heq : p₁ = p₂
  · subst heq
    split_ifs <;> simp [swapPairGenProg, client_simps, *]
  · simp only [swapPairGenProg, heq, ↓reduceIte, client_simps, clientState_readPairGenProg,
      clientResult_readPairGenProg, clientState_writePairGenProg]
    split_ifs with hd₁ hd₂ <;> subst_vars <;>
      simp [pairQuotAt_writePair_of_ne hw, pairValAt_writePair_of_ne hw,
        pairQuotAt_lt, pairValAt_lt, *]

/-- Framed triple specification for `swapPairGenProg` (`cost ≤ 24`, modifying at most
`[itemBase, itemBase + packedWords n (qBits + vBits) w)`). -/
theorem swapPairGenProg_framedTriple {cfg : PairStreamCfg} {n p₁ p₂ : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed cfg.w s)
    (hq : cfg.qBits ≤ cfg.w) (hv : cfg.vBits ≤ cfg.w) (hp₁ : p₁ < n) (hp₂ : p₂ < n)
    (hfr₁ : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w p₁ + 1 < s.frontier)
    (hfr₂ : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w p₂ + 1 < s.frontier) :
    Memory.FramedTriple cfg.w s (swapPairGenProg (cfg, (p₁, p₂))) 24
      (Set.Ico cfg.itemBase (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w))
      fun r t => r = () ∧ Memory.WellFormed cfg.w t ∧
        t = (Memory.spec 0).clientState s (swapPairGenProg (cfg, (p₁, p₂))) :=
  Memory.FramedTriple.ite
    (fun heq => Memory.FramedTriple.pure ⟨rfl, hwf, by simp [swapPairGenProg, heq, client_simps]⟩)
    fun heq => ((readPairGenProg_framedTriple hfr₁).call_eq (Set.empty_subset _)
      ((readPairGenProg_framedTriple hfr₂).call_eq (Set.empty_subset _)
        ((writePairGenProg_framedTriple hwf hq hv hp₁ hfr₁).call_eq Set.Subset.rfl
          (writePairGenProg_framedTriple (wellFormed_writePair hwf hq hv) hq hv hp₂ hfr₂)))).mono
      (by decide) fun _ _ ⟨hr, ht⟩ =>
        ⟨hr, ht ▸ wellFormed_writePair (wellFormed_writePair hwf hq hv) hq hv,
          by simp [ht, swapPairGenProg, heq, client_simps, clientState_readPairGenProg,
            clientResult_readPairGenProg, clientState_writePairGenProg]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
