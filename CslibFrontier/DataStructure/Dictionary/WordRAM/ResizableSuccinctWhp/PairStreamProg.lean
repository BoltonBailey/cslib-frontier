/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Params
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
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
  unfold writePair
  rw [pairQuotAt_writePairVal hw, pairQuotAt_writePairQuot_self mem hq]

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
  unfold writePair
  rw [pairQuotAt_writePairVal hw, pairQuotAt_writePairQuot_of_ne hw mem hne]

/-- Writing `(q, v)` at slot `d` preserves the value field at every slot `d' ≠ d`. -/
theorem pairValAt_writePair_of_ne {itemBase q_bits v_bits w d d' q v : ℕ} (hw : 0 < w)
    (mem : ℕ → ℕ) (hne : d' ≠ d) :
    pairValAt itemBase q_bits v_bits w (writePair itemBase q_bits v_bits w mem d q v) d' =
      pairValAt itemBase q_bits v_bits w mem d' := by
  unfold writePair
  rw [pairValAt_writePairVal_of_ne hw _ hne, pairValAt_writePairQuot hw]

/-- Writing `(q, v)` at slot `d` leaves every word address strictly outside
`[itemBase + wOffQ q_bits v_bits w d, itemBase + wOffV q_bits v_bits w d + 1]` unchanged. -/
theorem writePair_apply_of_outside {itemBase q_bits v_bits w d q v addr : ℕ} (mem : ℕ → ℕ)
    (hout : addr < itemBase + wOffQ q_bits v_bits w d ∨
      itemBase + wOffV q_bits v_bits w d + 1 < addr) :
    writePair itemBase q_bits v_bits w mem d q v addr = mem addr := by
  have hle : wOffQ q_bits v_bits w d ≤ wOffV q_bits v_bits w d := Nat.le_add_right _ _
  unfold writePair writePairVal writePairQuot
  rw [writeBitSlice_outside (by omega) (by omega), writeBitSlice_outside (by omega) (by omega)]

/-- `writePair` at slot `d < n` leaves every word address outside
`[itemBase, itemBase + packedWords n (q_bits + v_bits) w)` unchanged. -/
theorem writePair_outside {itemBase n q_bits v_bits w d q v addr : ℕ} (hw : 0 < w) (hd : d < n)
    (mem : ℕ → ℕ)
    (haddr : ¬(itemBase ≤ addr ∧ addr < itemBase + packedWords n (q_bits + v_bits) w)) :
    writePair itemBase q_bits v_bits w mem d q v addr = mem addr := by
  have hltQ := wOffQ_add_one_lt_packedWords (q_bits := q_bits) (v_bits := v_bits) hw hd
  have hltV := wOffV_add_one_lt_packedWords (q_bits := q_bits) (v_bits := v_bits) hw hd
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

private theorem pairSlice_bounds {w itemBase q_bits v_bits idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hq : q_bits ≤ w) (hv : v_bits ≤ w) (hfr_fit : Fits w s.frontier)
    (hfr : itemBase + wOffV q_bits v_bits w idx + 1 < s.frontier) :
    CompQOffsetPre w (((q_bits, v_bits), w), idx) s ∧
    AdvanceBitOffsetPre w
      ((wOffQ q_bits v_bits w idx, bOffQ q_bits v_bits w idx), (q_bits, w)) s ∧
    bOffQ q_bits v_bits w idx < w ∧
    bOffV q_bits v_bits w idx < w ∧
    itemBase + wOffQ q_bits v_bits w idx + 1 < s.frontier := by
  have hleQV : wOffQ q_bits v_bits w idx ≤ wOffV q_bits v_bits w idx := Nat.le_add_right _ _
  have hbQ := bOffQ_lt (q_bits := q_bits) (v_bits := v_bits) (d := idx) hw
  have hbV := bOffV_lt (q_bits := q_bits) (v_bits := v_bits) (d := idx) hw
  have hwoV_fit : Fits w (wOffV q_bits v_bits w idx) := lt_of_le_of_lt (by omega) hfr_fit
  exact ⟨⟨hw, rfl, hq, hv, lt_of_le_of_lt (by omega) hfr_fit⟩,
    ⟨hw, rfl, hbQ, hq, hwoV_fit⟩, hbQ, hbV, by omega⟩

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
  unfold readPairGenProg
  rw [StateTransitionSpec.clientResult_bind, clientState_compQOffsetProg,
    clientResult_compQOffsetProg, StateTransitionSpec.clientResult_bind,
    clientState_readBitSliceGenProg, clientResult_readBitSliceGenProg,
    StateTransitionSpec.clientResult_bind, clientState_advanceBitOffsetProg,
    clientResult_advanceBitOffsetProg, StateTransitionSpec.clientResult_bind,
    clientState_readBitSliceGenProg, clientResult_readBitSliceGenProg,
    StateTransitionSpec.clientResult_pure]
  rfl

/-- `readPairGenProg` leaves the memory state unchanged. -/
theorem clientState_readPairGenProg (x : PairStreamCfg × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readPairGenProg x) = s := by
  rcases x with ⟨cfg, d⟩
  unfold readPairGenProg
  rw [StateTransitionSpec.clientState_bind, clientState_compQOffsetProg,
    StateTransitionSpec.clientState_bind, clientState_readBitSliceGenProg,
    StateTransitionSpec.clientState_bind, clientState_advanceBitOffsetProg,
    StateTransitionSpec.clientState_bind, clientState_readBitSliceGenProg]
  rfl

/-- `readPairGenProg` issues exactly `4` memory operations. -/
@[simp] theorem memoryCost_readPairGenProg (x : PairStreamCfg × ℕ) (s : Memory.State) :
    memoryCost (readPairGenProg x) s = 4 := by
  rcases x with ⟨cfg, d⟩
  unfold readPairGenProg
  simp only [Realization.memoryCost_bind', memoryCost_compQOffsetProg,
    memoryCost_advanceBitOffsetProg, memoryCost_readBitSliceGenProg, memoryCost_pure]

/-- Precondition for `readPairGenProg` (and `writePairGenProg`). -/
@[expose] def ReadPairPre (w : ℕ) : PairStreamCfg × ℕ → Memory.State → Prop
  | (cfg, d), s =>
    0 < w ∧ w = cfg.w ∧ cfg.qBits ≤ w ∧ cfg.vBits ≤ w ∧
      cfg.itemBase + wOffV cfg.qBits cfg.vBits w d + 1 < s.frontier

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `readPairGenProg`. -/
theorem realizesBounded_readPairGen :
    RealizesBounded .exact readPairGenProg
      (WordEncoding.encode (α := PairStreamCfg × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      ReadPairPre (fun _ _ => 0) := by
  have hqo := realizesBounded_compQOffset
  have hadv := realizesBounded_advanceBitOffset
  have hrbs := realizesBounded_readBitSliceGen
  realize
  all_goals (
    rcases d with ⟨cfg, idx⟩
    obtain ⟨hw, hwVal, hq, hv, hfr⟩ := h
    subst hwVal
    dsimp only at *
    try simp only [clientResult_compQOffsetProg,
      clientState_compQOffsetProg, clientResult_advanceBitOffsetProg,
      clientState_advanceBitOffsetProg, clientState_readBitSliceGenProg] at *
    obtain ⟨hco, hadvPre, hbQ, hbV, hfrQ⟩ :=
      pairSlice_bounds hw hq hv hmem.frontier_fits hfr)
  · exact hco
  · exact ⟨hw, rfl, hq, hbQ, hfrQ⟩
  · exact hadvPre
  · exact ⟨hw, rfl, hv, hbV, hfr⟩

/-- Framed triple specification for `readPairGenProg` (`cost = 4`, `S = ∅`, unchanged state). -/
theorem readPairGenProg_framedTriple {cfg : PairStreamCfg} {d : ℕ} {s : Memory.State}
    (hfr : cfg.itemBase + wOffV cfg.qBits cfg.vBits cfg.w d + 1 < s.frontier) :
    Memory.FramedTriple cfg.w s (readPairGenProg (cfg, d)) 4 ∅ fun r t =>
      r = (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d,
        pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem d) ∧ t = s := by
  have hvh : (Memory.spec cfg.w).ValidHistory s
      ((Memory.spec cfg.w).clientHistory s (readPairGenProg (cfg, d))) := by
    have hleQV : wOffQ cfg.qBits cfg.vBits cfg.w d ≤ wOffV cfg.qBits cfg.vBits cfg.w d :=
      Nat.le_add_right _ _
    unfold readPairGenProg
    refine validHistory_bind_step (validHistory_compQOffset _ _ _) ?_
    rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
    refine validHistory_bind_step (validHistory_readBitSliceGen (by omega)) ?_
    rw [clientState_readBitSliceGenProg]
    refine validHistory_bind_step (validHistory_advanceBitOffset _ _ _) ?_
    rw [clientState_advanceBitOffsetProg, clientResult_advanceBitOffsetProg]
    refine validHistory_bind_step (validHistory_readBitSliceGen hfr) (validHistory_pure ..)
  exact Memory.FramedTriple.of_readOnly hvh (clientState_readPairGenProg (cfg, d) s)
    (clientResult_readPairGenProg cfg d s) (memoryCost_readPairGenProg (cfg, d) s).le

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
  unfold writePairGenProg
  rw [StateTransitionSpec.clientState_bind, clientState_compQOffsetProg,
    clientResult_compQOffsetProg, StateTransitionSpec.clientState_bind,
    clientState_writeBitSliceGenProg, StateTransitionSpec.clientState_bind,
    clientState_advanceBitOffsetProg, clientResult_advanceBitOffsetProg,
    clientState_writeBitSliceGenProg]
  rfl

/-- `writePairGenProg` issues exactly `8` memory operations. -/
@[simp] theorem memoryCost_writePairGenProg
    (x : (PairStreamCfg × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (writePairGenProg x) s = 8 := by
  rcases x with ⟨⟨cfg, d⟩, ⟨q, v⟩⟩
  simp only [writePairGenProg, Realization.memoryCost_bind',
    memoryCost_compQOffsetProg, memoryCost_advanceBitOffsetProg, memoryCost_writeBitSliceGenProg]

/-- Parameter-free frontier-bounded Word-RAM realization (`¬ReadsWidth`) for `writePairGenProg`. -/
theorem realizesBounded_writePairGen :
    RealizesBounded .exact writePairGenProg
      (WordEncoding.encode (α := (PairStreamCfg × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((cfg, d), _) s => ReadPairPre w (cfg, d) s) (fun _ _ => 0) := by
  have hqo := realizesBounded_compQOffset
  have hadv := realizesBounded_advanceBitOffset
  have hwbs := realizesBounded_writeBitSliceGen
  realize
  all_goals (
    rcases d with ⟨⟨cfg, idx⟩, ⟨q, v⟩⟩
    obtain ⟨hw, hwVal, hq, hv, hfr⟩ := h
    subst hwVal
    dsimp only at *
    try simp only [clientResult_compQOffsetProg,
      clientState_compQOffsetProg, clientResult_advanceBitOffsetProg,
      clientState_advanceBitOffsetProg, clientState_writeBitSliceGenProg] at *
    obtain ⟨hco, hadvPre, hbQ, hbV, hfrQ⟩ :=
      pairSlice_bounds hw hq hv hmem.frontier_fits hfr)
  · exact hco
  · exact ⟨hw, rfl, hq, hbQ, hfrQ⟩
  · exact hadvPre
  · exact ⟨hw, rfl, hv, hbV, hfr⟩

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
  have hw : 0 < cfg.w := Nat.pos_of_ne_zero fun h0 => by
    have h1 : s.frontier < 2 ^ cfg.w := hwf.frontier_fits
    rw [h0, pow_zero] at h1
    omega
  have hleQV : wOffQ cfg.qBits cfg.vBits cfg.w d ≤ wOffV cfg.qBits cfg.vBits cfg.w d :=
    Nat.le_add_right _ _
  have hvh : (Memory.spec cfg.w).ValidHistory s
      ((Memory.spec cfg.w).clientHistory s (writePairGenProg ((cfg, d), (q, v)))) := by
    unfold writePairGenProg
    refine validHistory_bind_step (validHistory_compQOffset _ _ _) ?_
    rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
    have hv1 : (Memory.spec cfg.w).ValidHistory s ((Memory.spec cfg.w).clientHistory s
        (writeBitSliceGenProg (((cfg.itemBase, (wOffQ cfg.qBits cfg.vBits cfg.w d,
          bOffQ cfg.qBits cfg.vBits cfg.w d)), (cfg.qBits, cfg.w)), q))) :=
      validHistory_writeBitSliceGen hwf ⟨hw, rfl, hq, bOffQ_lt hw, by omega⟩
    refine validHistory_bind_step hv1 ?_
    have hwf1 := wellFormed_clientState hwf hv1
    rw [clientState_writeBitSliceGenProg] at hwf1 ⊢
    refine validHistory_bind_step (validHistory_advanceBitOffset _ _ _) ?_
    rw [clientState_advanceBitOffsetProg, clientResult_advanceBitOffsetProg]
    exact validHistory_writeBitSliceGen hwf1 ⟨hw, rfl, hv, bOffV_lt hw, hfr⟩
  refine framedTriple_iff_realization.mpr ⟨hvh, (memoryCost_writePairGenProg _ s).le, ?_,
    rfl, clientState_writePairGenProg cfg d q v s⟩
  rw [clientState_writePairGenProg]
  refine ⟨le_rfl, fun a _ ha => writePair_outside hw hd s.mem ?_⟩
  simpa only [Set.mem_Ico] using ha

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
  ⟨hR ⟨Nat.le_add_right _ _, by omega⟩,
   hR ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _), by omega⟩⟩

/-- Allocation-free read confinement certificate for `readPairGenProg` on
`[cfg.itemBase, cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w)`. -/
theorem rwConfined_readPairGen {cfg : PairStreamCfg} {n d : ℕ} {R : Set ℕ} {s : Memory.State}
    (hw : 0 < cfg.w) (hd : d < n)
    (hR : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ R) :
    Memory.RWConfined R ∅ s (readPairGenProg (cfg, d)) := by
  have hQ := rwConfined_pairWord
    (wOffQ_add_one_lt_packedWords (n := n) (q_bits := cfg.qBits) (v_bits := cfg.vBits) hw hd) hR
  have hV := wOffV_add_one_lt_packedWords (n := n) (q_bits := cfg.qBits) (v_bits := cfg.vBits) hw hd
  unfold wOffV at hV
  have hV' := rwConfined_pairWord hV hR
  unfold readPairGenProg
  refine Memory.RWConfined.bind_same (rwConfined_compQOffsetProg _) ?_
  rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
  refine Memory.RWConfined.bind_same (rwConfined_readBitSliceGenProg hQ.1 hQ.2) ?_
  rw [clientState_readBitSliceGenProg]
  refine Memory.RWConfined.bind_same (rwConfined_advanceBitOffsetProg _) ?_
  rw [clientState_advanceBitOffsetProg, clientResult_advanceBitOffsetProg]
  exact Memory.RWConfined.bind_same (rwConfined_readBitSliceGenProg hV'.1 hV'.2)
    (Memory.RWConfined.pure _)

/-- Allocation-free read/write confinement certificate for `writePairGenProg` on
`[cfg.itemBase, cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w)`. -/
theorem rwConfined_writePairGen {cfg : PairStreamCfg} {n d q v : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < cfg.w) (hd : d < n)
    (hR : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ R)
    (hW : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ W) :
    Memory.RWConfined R W s (writePairGenProg ((cfg, d), (q, v))) := by
  have hQlt :=
    wOffQ_add_one_lt_packedWords (n := n) (q_bits := cfg.qBits) (v_bits := cfg.vBits) hw hd
  have hVlt :=
    wOffV_add_one_lt_packedWords (n := n) (q_bits := cfg.qBits) (v_bits := cfg.vBits) hw hd
  unfold wOffV at hVlt
  have hQR := rwConfined_pairWord hQlt hR
  have hQW := rwConfined_pairWord hQlt hW
  have hVR := rwConfined_pairWord hVlt hR
  have hVW := rwConfined_pairWord hVlt hW
  unfold writePairGenProg
  refine Memory.RWConfined.bind_same (rwConfined_compQOffsetProg _) ?_
  rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
  refine Memory.RWConfined.bind_same
    (rwConfined_writeBitSliceGenProg hQR.1 hQR.2 hQW.1 hQW.2) ?_
  rw [clientState_writeBitSliceGenProg]
  refine Memory.RWConfined.bind_same (rwConfined_advanceBitOffsetProg _) ?_
  rw [clientState_advanceBitOffsetProg, clientResult_advanceBitOffsetProg]
  exact rwConfined_writeBitSliceGenProg hVR.1 hVR.2 hVW.1 hVW.2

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
  have hrp := realizesBounded_readPairGen
  have hwp := realizesBounded_writePairGen
  realize
  all_goals (
    rcases d with ⟨cfg, ⟨p₁, p₂⟩⟩
    obtain ⟨hw, hwVal, hq, hv, hfr₁, hfr₂⟩ := h
    subst hwVal
    dsimp only at *
    try simp only [clientResult_readPairGenProg,
      clientState_readPairGenProg, clientState_writePairGenProg] at *)
  all_goals try exact ⟨hw, rfl, hq, hv, hfr₁⟩
  all_goals exact ⟨hw, rfl, hq, hv, hfr₂⟩

/-- Allocation-free read/write confinement certificate for `swapPairGenProg` on
`[cfg.itemBase, cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w)`. -/
theorem rwConfined_swapPairGen {cfg : PairStreamCfg} {n p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < cfg.w) (hp₁ : p₁ < n) (hp₂ : p₂ < n)
    (hR : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ R)
    (hW : Set.Ico cfg.itemBase
      (cfg.itemBase + packedWords n (cfg.qBits + cfg.vBits) cfg.w) ⊆ W) :
    Memory.RWConfined R W s (swapPairGenProg (cfg, (p₁, p₂))) := by
  unfold swapPairGenProg
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure ()) fun _ => ?_
  refine Memory.RWConfined.bind_same
    ((rwConfined_readPairGen hw hp₁ hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_readPairGenProg, clientResult_readPairGenProg]
  refine Memory.RWConfined.bind_same
    ((rwConfined_readPairGen hw hp₂ hR).mono Set.Subset.rfl (Set.empty_subset _)) ?_
  rw [clientState_readPairGenProg, clientResult_readPairGenProg]
  refine Memory.RWConfined.bind_same (rwConfined_writePairGen hw hp₁ hR hW) ?_
  rw [clientState_writePairGenProg]
  exact rwConfined_writePairGen hw hp₂ hR hW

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
  dsimp only
  unfold swapPairGenProg
  dsimp only
  by_cases heq : p₁ = p₂
  · rw [ite_eq_left heq, StateTransitionSpec.clientState_pure]
    subst heq
    split_ifs <;> simp [*]
  · rw [ite_eq_right heq, StateTransitionSpec.clientState_bind, clientState_readPairGenProg,
      clientResult_readPairGenProg, StateTransitionSpec.clientState_bind,
      clientState_readPairGenProg, clientResult_readPairGenProg,
      StateTransitionSpec.clientState_bind, clientState_writePairGenProg,
      clientState_writePairGenProg]
    by_cases hd₁ : d = p₁
    · subst hd₁
      rw [ite_eq_left rfl, pairQuotAt_writePair_of_ne hw _ heq,
        pairValAt_writePair_of_ne hw _ heq, pairQuotAt_writePair_self hw _ (pairQuotAt_lt ..),
        pairValAt_writePair_self _ (pairValAt_lt ..)]
    · by_cases hd₂ : d = p₂
      · subst hd₂
        rw [ite_eq_right hd₁, ite_eq_left rfl,
          pairQuotAt_writePair_self hw _ (pairQuotAt_lt ..),
          pairValAt_writePair_self _ (pairValAt_lt ..)]
      · rw [ite_eq_right hd₁, ite_eq_right hd₂, pairQuotAt_writePair_of_ne hw _ hd₂,
          pairValAt_writePair_of_ne hw _ hd₂, pairQuotAt_writePair_of_ne hw _ hd₁,
          pairValAt_writePair_of_ne hw _ hd₁]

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
        t = (Memory.spec 0).clientState s (swapPairGenProg (cfg, (p₁, p₂))) := by
  unfold swapPairGenProg
  dsimp only
  by_cases heq : p₁ = p₂
  · rw [ite_eq_left heq]
    exact Memory.FramedTriple.pure
      ⟨rfl, hwf, ((Memory.spec 0).clientState_pure s ()).symm⟩
  · rw [ite_eq_right heq]
    have hr₁ := readPairGenProg_framedTriple hfr₁
    have hr₂ := readPairGenProg_framedTriple hfr₂
    have hw₁ := writePairGenProg_framedTriple
      (q := pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₂)
      (v := pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₂) hwf hq hv hp₁ hfr₁
    have hwf₁ : Memory.WellFormed cfg.w
        ⟨writePair cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₁
          (pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₂)
          (pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₂), s.frontier⟩ :=
      wellFormed_writePair hwf hq hv
    have hw₂ := writePairGenProg_framedTriple (s := ⟨_, s.frontier⟩)
      (q := pairQuotAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₁)
      (v := pairValAt cfg.itemBase cfg.qBits cfg.vBits cfg.w s.mem p₁) hwf₁ hq hv hp₂ hfr₂
    refine (hr₁.call_eq (Set.empty_subset _)
      (hr₂.call_eq (Set.empty_subset _)
        (hw₁.call_eq Set.Subset.rfl hw₂))).mono (by decide) fun r t ⟨hr, ht⟩ => ?_
    refine ⟨hr, ht ▸ wellFormed_writePair hwf₁ hq hv, ?_⟩
    rw [ht, StateTransitionSpec.clientState_bind, clientState_readPairGenProg,
      clientResult_readPairGenProg, StateTransitionSpec.clientState_bind,
      clientState_readPairGenProg, clientResult_readPairGenProg,
      StateTransitionSpec.clientState_bind, clientState_writePairGenProg,
      clientState_writePairGenProg]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
