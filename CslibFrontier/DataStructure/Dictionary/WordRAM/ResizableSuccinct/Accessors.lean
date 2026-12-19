/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.BitSlice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Compaction
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.DataStructure.StateTransition.ClientMap

/-!
# `Memory.Prog` Dense Pair-Stream Primitives via `realize`

This module implements overflow-free `Memory.Prog` leaf accessors for the compacted epoch layout
over the generic bit-slice primitives in `BitPackedArrayProg.BitSlice` (`readBitSliceGenProg`,
`writeBitSliceGenProg`), and certifies every primitive with `RealizesBounded .exact`
(`¬ReadsWidth`) via `by realize`:
* dense `(quotient, value)` pair-stream accessors (`readCompQuotGenProg`, `writeCompQuotGenProg`,
  `readCompValGenProg`, `writeCompValGenProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.packedOffsetProg`,
  `compQOffsetProg`, `advanceBitOffsetProg`: overflow-free word-and-bit offset `Memory.Prog`
  helpers.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.readCompQuotGenProg`,
  `writeCompQuotGenProg`, `readCompValGenProg`, `writeCompValGenProg`: dense item stream
  `Memory.Prog` primitives.

## Main results

* `compQOffsetProg_eq_pure`, `advanceBitOffsetProg_eq_pure`: direct pure-value equations for the
  offset helpers.
* `realizesBounded_readCompQuotGen`, `realizesBounded_writeCompQuotGen`,
  `realizesBounded_readCompValGen`, `realizesBounded_writeCompValGen`: parameter-free
  `RealizesBounded .exact` certificates.
* `rwConfined_compQOffsetProg`, `rwConfined_advanceBitOffsetProg`,
  `rwConfined_readCompQuotGenProg`, `rwConfined_writeCompQuotGenProg`,
  `rwConfined_readCompValGenProg`, `rwConfined_writeCompValGenProg`: `Memory.RWConfined` frame
  certificates.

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

/-! ## Section 1: `Memory.Prog` Simp Lemmas -/

theorem prog_clientResult_bind {α β : Type} (p : Memory.Prog α)
    (k : α → Memory.Prog β) (s : Memory.State) :
    (Memory.spec 0).clientResult s (p >>= k) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s p)
        (k ((Memory.spec 0).clientResult s p)) := (Memory.spec 0).clientResult_bind p k s
attribute [local simp] Realization.memoryCost_bind'

theorem prog_clientResult_pure {α : Type} (x : α) (s : Memory.State) :
    (Memory.spec 0).clientResult s (pure x : Memory.Prog α) = x := rfl
theorem prog_clientResult_read (a : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (Memory.read a) = s.mem a := rfl
theorem prog_clientState_read (a : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (Memory.read a) = s := rfl
theorem prog_memoryCost_read (a : ℕ) (s : Memory.State) :
    memoryCost (Memory.read a) s = 1 := rfl
theorem prog_clientResult_write (a v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (Memory.write a v) = () := rfl
theorem prog_clientState_write (a v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (Memory.write a v) =
      { mem := Function.update s.mem a v, frontier := s.frontier } := rfl
theorem prog_memoryCost_write (a v : ℕ) (s : Memory.State) :
    memoryCost (Memory.write a v) s = 1 := rfl

attribute [local simp] prog_clientResult_bind StateTransitionSpec.clientState_bind
  prog_clientResult_pure StateTransitionSpec.clientState_pure StateTransitionSpec.clientResult_map
  StateTransitionSpec.clientState_map Realization.memoryCost_map prog_clientResult_read
  prog_clientState_read prog_memoryCost_read prog_clientResult_write prog_clientState_write
  prog_memoryCost_write

/-! ## Section 2: Overflow-Free Packed-Offset Helper -/

/-- Compute `(wordOffset k wVal idx, bitOffset k wVal idx)` overflow-free in `Memory.Prog`. -/
@[expose] def packedOffsetProg : (ℕ × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((k, wVal), idx) => do
    let prodMod := (idx % wVal) * k
    let wOff := (idx / wVal) * k + prodMod / wVal
    let bOff := prodMod % wVal
    pure (wOff, bOff)

/-- `packedOffsetProg` reduces purely to `(wordOffset k wVal idx, bitOffset k wVal idx)`. -/
theorem packedOffsetProg_eq_pure (k wVal idx : ℕ) :
    packedOffsetProg ((k, wVal), idx) = pure (wordOffset k wVal idx, bitOffset k wVal idx) := rfl

@[simp] theorem clientResult_packedOffsetProg (k w idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (packedOffsetProg ((k, w), idx)) =
      (wordOffset k w idx, bitOffset k w idx) := by rfl

@[simp] theorem clientState_packedOffsetProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (packedOffsetProg d) = s := by
  rcases d with ⟨⟨k, wVal⟩, idx⟩; rfl

@[simp] theorem memoryCost_packedOffsetProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (packedOffsetProg d) s = 0 := by
  rcases d with ⟨⟨k, wVal⟩, idx⟩; rfl

/-- Precondition for `packedOffsetProg`. -/
private def PackedOffsetPre (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((k, wVal), idx), _s =>
    0 < w ∧ w = wVal ∧ k ≤ w ∧ Fits w (wordOffset k w idx)

private theorem realizesBounded_packedOffset :
    RealizesBounded .exact packedOffsetProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      PackedOffsetPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨k, wVal⟩, idx⟩
    obtain ⟨hw, hwVal, hkw, hwo⟩ := h
    subst hwVal
    dsimp only at *
    have hwo_def : (idx / w) * k + ((idx % w) * k) / w < 2 ^ w := hwo)
  all_goals try exact hw.ne'
  all_goals try exact mod_mul_lt_two_pow hw hkw idx
  change _ < 2 ^ w; omega

/-! ## Section 3: Dense `(quotient, value)` Pair-Stream `Memory.Prog` Primitives -/

/-- Compute `(wOffQ q_bits v_bits wVal d, bOffQ q_bits v_bits wVal d)` overflow-free. -/
@[expose] def compQOffsetProg : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (((q_bits, v_bits), wVal), d) => do
    let wbQ ← packedOffsetProg ((q_bits, wVal), d)
    let wbV ← packedOffsetProg ((v_bits, wVal), d)
    let bsum := wbQ.2 + wbV.2
    pure (wbQ.1 + wbV.1 + bsum / wVal, bsum % wVal)

/-- `compQOffsetProg` reduces purely to `(wOffQ q_bits v_bits w d, bOffQ q_bits v_bits w d)`. -/
theorem compQOffsetProg_eq_pure (q_bits v_bits w d : ℕ) :
    compQOffsetProg (((q_bits, v_bits), w), d) =
      pure (wOffQ q_bits v_bits w d, bOffQ q_bits v_bits w d) := by
  simp [compQOffsetProg, packedOffsetProg_eq_pure, wOffQ, bOffQ]

@[simp] theorem clientResult_compQOffsetProg (q_bits v_bits w d : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (compQOffsetProg (((q_bits, v_bits), w), d)) =
      (wOffQ q_bits v_bits w d, bOffQ q_bits v_bits w d) := by
  simp [compQOffsetProg, wOffQ, bOffQ]

@[simp] theorem clientState_compQOffsetProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (compQOffsetProg d) = s := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  simp [compQOffsetProg]

@[simp] theorem memoryCost_compQOffsetProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (compQOffsetProg d) s = 0 := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  simp [compQOffsetProg]

/-- Precondition for `compQOffsetProg`. -/
@[expose] def CompQOffsetPre (w : ℕ) : ((ℕ × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((q_bits, v_bits), wVal), d), _s =>
    0 < w ∧ w = wVal ∧ q_bits ≤ w ∧ v_bits ≤ w ∧ Fits w (wOffQ q_bits v_bits w d)

theorem realizesBounded_compQOffset :
    RealizesBounded .exact compQOffsetProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      CompQOffsetPre (fun _ _ => 0) := by
  have hpo := realizesBounded_packedOffset
  realize
  all_goals (
    rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
    obtain ⟨hw, hwVal, hq, hv, hwo⟩ := h
    subst hwVal
    dsimp only at *
    try simp only [clientResult_packedOffsetProg, clientState_packedOffsetProg] at *
    have hwo_def : wordOffset q_bits w idx + wordOffset v_bits w idx +
        (bitOffset q_bits w idx + bitOffset v_bits w idx) / w < 2 ^ w := hwo
    have hdiv_ge := Nat.zero_le ((bitOffset q_bits w idx + bitOffset v_bits w idx) / w)
    have hbq : bitOffset q_bits w idx < w := bitOffset_lt hw
    have hbv : bitOffset v_bits w idx < w := bitOffset_lt hw
    have h2w : 2 * w ≤ 2 ^ w := Nat.mul_le_pow (a := 2) (by decide) w
    have hbsum : bitOffset q_bits w idx + bitOffset v_bits w idx < 2 ^ w := by omega)
  · unfold PackedOffsetPre; exact ⟨hw, rfl, hq, hwo.of_le (by unfold wOffQ; omega)⟩
  · unfold PackedOffsetPre; exact ⟨hw, rfl, hv, hwo.of_le (by unfold wOffQ; omega)⟩
  all_goals try exact hw.ne'
  all_goals try exact hbsum
  change _ < 2 ^ w; omega

/-- Advance a word-and-bit offset `(wOff, bOff)` by `delta` bits on a `wVal`-bit machine;
every intermediate and output value fits in `wVal` bits under `AdvanceBitOffsetPre`. -/
@[expose] def advanceBitOffsetProg : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((wOff, bOff), (delta, wVal)) =>
    let bsum := bOff + delta
    pure (wOff + bsum / wVal, bsum % wVal)

/-- `advanceBitOffsetProg` reduces purely to
`(wOff + (bOff + delta) / wVal, (bOff + delta) % wVal)`. -/
theorem advanceBitOffsetProg_eq_pure (wOff bOff delta wVal : ℕ) :
    advanceBitOffsetProg ((wOff, bOff), (delta, wVal)) =
      pure (wOff + (bOff + delta) / wVal, (bOff + delta) % wVal) := rfl

@[simp] theorem clientResult_advanceBitOffsetProg (wOff bOff delta wVal : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (advanceBitOffsetProg ((wOff, bOff), (delta, wVal))) =
      (wOff + (bOff + delta) / wVal, (bOff + delta) % wVal) := by
  simp [advanceBitOffsetProg]

@[simp] theorem clientState_advanceBitOffsetProg (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (advanceBitOffsetProg d) = s := by
  rcases d with ⟨⟨wOff, bOff⟩, ⟨delta, wVal⟩⟩
  simp [advanceBitOffsetProg]

@[simp] theorem memoryCost_advanceBitOffsetProg (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (advanceBitOffsetProg d) s = 0 := by
  rcases d with ⟨⟨wOff, bOff⟩, ⟨delta, wVal⟩⟩
  simp [advanceBitOffsetProg]

/-- Precondition for `advanceBitOffsetProg`. -/
@[expose] def AdvanceBitOffsetPre (w : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((wOff, bOff), (delta, wVal)), _s =>
    0 < w ∧ w = wVal ∧ bOff < w ∧ delta ≤ w ∧ Fits w (wOff + (bOff + delta) / w)

theorem realizesBounded_advanceBitOffset :
    RealizesBounded .exact advanceBitOffsetProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ × ℕ))
      AdvanceBitOffsetPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨wOff, bOff⟩, ⟨delta, wVal⟩⟩
    obtain ⟨hw, hwVal, hb, hd, hwo⟩ := h
    subst hwVal
    dsimp only at *
    have h2w : 2 * w ≤ 2 ^ w := Nat.mul_le_pow (a := 2) (by decide) w)
  all_goals first
    | exact hw.ne'
    | exact hwo
    | exact lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hb hd) (by omega)

/-- Compute `(wOffV q_bits v_bits wVal d, bOffV q_bits v_bits wVal d)` overflow-free. -/
@[expose] def compVOffsetProg : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (((q_bits, v_bits), wVal), d) => do
    let wb ← compQOffsetProg (((q_bits, v_bits), wVal), d)
    advanceBitOffsetProg (wb, (q_bits, wVal))

/-- `compVOffsetProg` reduces purely to `(wOffV q_bits v_bits w d, bOffV q_bits v_bits w d)`. -/
theorem compVOffsetProg_eq_pure (q_bits v_bits w d : ℕ) :
    compVOffsetProg (((q_bits, v_bits), w), d) =
      pure (wOffV q_bits v_bits w d, bOffV q_bits v_bits w d) := by
  simp [compVOffsetProg, compQOffsetProg_eq_pure, advanceBitOffsetProg_eq_pure, wOffV, bOffV]

@[simp] theorem clientResult_compVOffsetProg (q_bits v_bits w d : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (compVOffsetProg (((q_bits, v_bits), w), d)) =
      (wOffV q_bits v_bits w d, bOffV q_bits v_bits w d) := by
  simp [compVOffsetProg, wOffV, bOffV]

@[simp] theorem clientState_compVOffsetProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (compVOffsetProg d) = s := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  simp [compVOffsetProg]

@[simp] theorem memoryCost_compVOffsetProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (compVOffsetProg d) s = 0 := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  simp [compVOffsetProg]

/-- Precondition for `compVOffsetProg`. -/
private def CompVOffsetPre (w : ℕ) : ((ℕ × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((q_bits, v_bits), wVal), d), s =>
    0 < w ∧ w = wVal ∧ q_bits ≤ w ∧ v_bits ≤ w ∧ wOffV q_bits v_bits w d < s.frontier

private theorem realizesBounded_compVOffset :
    RealizesBounded .exact compVOffsetProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      CompVOffsetPre (fun _ _ => 0) := by
  have hqo := realizesBounded_compQOffset
  have hadv := realizesBounded_advanceBitOffset
  realize
  all_goals (
    rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
    obtain ⟨hw, hwVal, hq, hv, hwo⟩ := h
    subst hwVal
    dsimp only at *
    try simp only [clientResult_compQOffsetProg, clientState_compQOffsetProg] at *)
  · have hle : wOffQ q_bits v_bits w idx ≤ wOffV q_bits v_bits w idx := Nat.le_add_right _ _
    exact ⟨hw, rfl, hq, hv, lt_of_le_of_lt (hle.trans_lt hwo).le hmem.frontier_fits⟩
  · exact ⟨hw, rfl, bOffQ_lt hw, hq, hwo.trans hmem.frontier_fits⟩

/-- Entry precondition for dense `(quotient, value)` stream operations at `itemBase`. -/
@[expose] def CompItemEnv (w : ℕ) (cp : CompParams) (itemBase m_items : ℕ)
    (s : Memory.State) : Prop :=
  ∃ U V N,
    0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
    cp = mkCompParams U V w N ∧
    itemBase + compactedItemWords U V w N m_items ≤ s.frontier

/-- Entry precondition for compacted metadata and circular-window operations at `metaBase`. -/
@[expose] def CompMetaEnv (w : ℕ) (cp : CompParams) (metaBase : ℕ) (s : Memory.State) : Prop :=
  ∃ U V N,
    0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
    cp = mkCompParams U V w N ∧
    metaBase + offCompItems U w N ≤ s.frontier

/-- Read `compQuotAt itemBase U V w N m_items s.mem d` in `Memory.Prog`. -/
@[expose] def readCompQuotGenProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, itemBase), d) => do
    let q_bits ← pure (cpQuotBits cp)
    let v_bits ← pure (cpValBits cp)
    let wVal ← pure (cpW cp)
    let wb ← compQOffsetProg (((q_bits, v_bits), wVal), d)
    readBitSliceGenProg ((itemBase, wb), (q_bits, wVal))

theorem clientResult_readCompQuotGenProg {U V w N m_items itemBase d : ℕ}
    (hd : d < m_items) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (readCompQuotGenProg ((mkCompParams U V w N, itemBase), d)) =
      compQuotAt itemBase U V w N m_items s.mem d := by
  simp [readCompQuotGenProg, compQuotAt, hd]
@[simp] theorem clientState_readCompQuotGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readCompQuotGenProg d) = s := by
  rcases d with ⟨⟨cp, itemBase⟩, idx⟩
  simp [readCompQuotGenProg]
@[simp] theorem memoryCost_readCompQuotGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readCompQuotGenProg d) s = 2 := by
  rcases d with ⟨⟨cp, itemBase⟩, idx⟩; simp [readCompQuotGenProg]
/-- Precondition for `readCompQuotGenProg`. -/
@[expose] def ReadCompQuotPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, itemBase), d), s => ∃ m_items, CompItemEnv w cp itemBase m_items s ∧ d < m_items

theorem realizesBounded_readCompQuotGen :
    RealizesBounded .exact readCompQuotGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      ReadCompQuotPre (fun _ _ => 0) := by
  have hqo := realizesBounded_compQOffset
  have hrbs := realizesBounded_readBitSliceGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, itemBase⟩, idx⟩
    obtain ⟨m_items, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hidx⟩ := h
    simp only [cpQuotBits_mk, cpValBits_mk, cpW_mk, clientResult_compQOffsetProg,
      clientState_compQOffsetProg] at *
    have hq : quotientBits U N ≤ w := quotientBits_le_of_le_pow hU.le
    have hv : valBits V ≤ w := Nat.clog_le_of_le_pow hV
    have hlt : wOffQ (quotientBits U N) (valBits V) w idx + 1 <
        compactedItemWords U V w N m_items := wOffQ_add_one_lt_packedWords hw hidx)
  all_goals try exact ⟨hw, rfl, hq, hv, lt_of_le_of_lt (by omega) hmem.frontier_fits⟩
  exact ⟨hw, rfl, hq, bOffQ_lt hw, by omega⟩

/-- Write `q` into `compQuotAt` at dense index `d` in `Memory.Prog`. -/
@[expose] def writeCompQuotGenProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, itemBase), d), q) => do
    let q_bits ← pure (cpQuotBits cp)
    let v_bits ← pure (cpValBits cp)
    let wVal ← pure (cpW cp)
    let wb ← compQOffsetProg (((q_bits, v_bits), wVal), d)
    writeBitSliceGenProg (((itemBase, wb), (q_bits, wVal)), q)

@[simp] theorem clientResult_writeCompQuotGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeCompQuotGenProg d) = () := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, q⟩; simp [writeCompQuotGenProg]
@[simp] theorem clientState_writeCompQuotGenProg (U V w N itemBase d q : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (writeCompQuotGenProg (((mkCompParams U V w N, itemBase), d), q)) =
      { mem := writeCompQuot itemBase U V w N s.mem d q, frontier := s.frontier } := by
  simp [writeCompQuotGenProg, writeCompQuot]
@[simp] theorem memoryCost_writeCompQuotGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeCompQuotGenProg d) s = 4 := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, q⟩; simp [writeCompQuotGenProg]

/-- Precondition for `writeCompQuotGenProg`. -/
@[expose] def WriteCompQuotPre (w : ℕ) : ((CompParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, itemBase), d), _q), s => ∃ m_items, CompItemEnv w cp itemBase m_items s ∧ d < m_items

theorem realizesBounded_writeCompQuotGen :
    RealizesBounded .exact writeCompQuotGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteCompQuotPre (fun _ _ => 0) := by
  have hqo := realizesBounded_compQOffset
  have hwbs := realizesBounded_writeBitSliceGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, q⟩
    obtain ⟨m_items, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hidx⟩ := h
    simp only [cpQuotBits_mk, cpValBits_mk, cpW_mk, clientResult_compQOffsetProg,
      clientState_compQOffsetProg] at *
    have hq : quotientBits U N ≤ w := quotientBits_le_of_le_pow hU.le
    have hv : valBits V ≤ w := Nat.clog_le_of_le_pow hV
    have hlt : wOffQ (quotientBits U N) (valBits V) w idx + 1 <
        compactedItemWords U V w N m_items := wOffQ_add_one_lt_packedWords hw hidx)
  all_goals try exact ⟨hw, rfl, hq, hv, lt_of_le_of_lt (by omega) hmem.frontier_fits⟩
  exact ⟨hw, rfl, hq, bOffQ_lt hw, by omega⟩

/-- Read `compValAt itemBase U V w N m_items s.mem d` in `Memory.Prog`. -/
@[expose] def readCompValGenProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, itemBase), d) => do
    let q_bits ← pure (cpQuotBits cp)
    let v_bits ← pure (cpValBits cp)
    let wVal ← pure (cpW cp)
    let wb ← compVOffsetProg (((q_bits, v_bits), wVal), d)
    readBitSliceGenProg ((itemBase, wb), (v_bits, wVal))

theorem clientResult_readCompValGenProg {U V w N m_items itemBase d : ℕ}
    (hd : d < m_items) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (readCompValGenProg ((mkCompParams U V w N, itemBase), d)) =
      compValAt itemBase U V w N m_items s.mem d := by
  simp [readCompValGenProg, compValAt, hd]

@[simp] theorem clientState_readCompValGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readCompValGenProg d) = s := by
  rcases d with ⟨⟨cp, itemBase⟩, idx⟩
  simp [readCompValGenProg]
@[simp] theorem memoryCost_readCompValGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readCompValGenProg d) s = 2 := by
  rcases d with ⟨⟨cp, itemBase⟩, idx⟩; simp [readCompValGenProg]

/-- Precondition for `readCompValGenProg`. -/
@[expose] def ReadCompValPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, itemBase), d), s => ∃ m_items, CompItemEnv w cp itemBase m_items s ∧ d < m_items

theorem realizesBounded_readCompValGen :
    RealizesBounded .exact readCompValGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      ReadCompValPre (fun _ _ => 0) := by
  have hvo := realizesBounded_compVOffset
  have hrbs := realizesBounded_readBitSliceGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, itemBase⟩, idx⟩
    obtain ⟨m_items, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hidx⟩ := h
    simp only [cpQuotBits_mk, cpValBits_mk, cpW_mk, clientResult_compVOffsetProg,
      clientState_compVOffsetProg] at *
    have hq : quotientBits U N ≤ w := quotientBits_le_of_le_pow hU.le
    have hv : valBits V ≤ w := Nat.clog_le_of_le_pow hV
    have hlt : wOffV (quotientBits U N) (valBits V) w idx + 1 <
        compactedItemWords U V w N m_items := wOffV_add_one_lt_packedWords hw hidx)
  all_goals try exact ⟨hw, rfl, hq, hv, by omega⟩
  exact ⟨hw, rfl, hv, bOffV_lt hw, by omega⟩

/-- Write `v` into `compValAt` at dense index `d` in `Memory.Prog`. -/
@[expose] def writeCompValGenProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, itemBase), d), v) => do
    let q_bits ← pure (cpQuotBits cp)
    let v_bits ← pure (cpValBits cp)
    let wVal ← pure (cpW cp)
    let wb ← compVOffsetProg (((q_bits, v_bits), wVal), d)
    writeBitSliceGenProg (((itemBase, wb), (v_bits, wVal)), v)

@[simp] theorem clientResult_writeCompValGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeCompValGenProg d) = () := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, v⟩; simp [writeCompValGenProg]
@[simp] theorem clientState_writeCompValGenProg (U V w N itemBase d v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (writeCompValGenProg (((mkCompParams U V w N, itemBase), d), v)) =
      { mem := writeCompVal itemBase U V w N s.mem d v, frontier := s.frontier } := by
  simp [writeCompValGenProg, writeCompVal]
@[simp] theorem memoryCost_writeCompValGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeCompValGenProg d) s = 4 := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, v⟩; simp [writeCompValGenProg]

/-- Precondition for `writeCompValGenProg`. -/
@[expose] def WriteCompValPre (w : ℕ) : ((CompParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, itemBase), d), _v), s => ∃ m_items, CompItemEnv w cp itemBase m_items s ∧ d < m_items

theorem realizesBounded_writeCompValGen :
    RealizesBounded .exact writeCompValGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteCompValPre (fun _ _ => 0) := by
  have hvo := realizesBounded_compVOffset
  have hwbs := realizesBounded_writeBitSliceGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, v⟩
    obtain ⟨m_items, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hidx⟩ := h
    simp only [cpQuotBits_mk, cpValBits_mk, cpW_mk, clientResult_compVOffsetProg,
      clientState_compVOffsetProg] at *
    have hq : quotientBits U N ≤ w := quotientBits_le_of_le_pow hU.le
    have hv : valBits V ≤ w := Nat.clog_le_of_le_pow hV
    have hlt : wOffV (quotientBits U N) (valBits V) w idx + 1 <
        compactedItemWords U V w N m_items := wOffV_add_one_lt_packedWords hw hidx)
  all_goals try (dsimp only [CompVOffsetPre]; exact ⟨hw, rfl, hq, hv, by omega⟩)
  dsimp only [WriteBitSlicePre]; exact ⟨hw, rfl, hv, bOffV_lt hw, by omega⟩

/-! ## Section 4: `Memory.ValidHistory` Admissibility for Leaf Accessors -/

private theorem validHistory_pureProg {α β : Type} {w : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {q : α → Memory.Prog β}
    (hp_v : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hp_s : (Memory.spec 0).clientState s p = s)
    (hq : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (q ((Memory.spec 0).clientResult s p)))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p >>= q)) := by
  change (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (p.bind q))
  rw [validHistory_bind, clientResult_width, clientState_width, hp_s]
  exact ⟨hp_v, hq⟩

/-- `compQOffsetProg` issues no memory operations and therefore has a valid history. -/
theorem validHistory_compQOffset (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (compQOffsetProg d)) := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  trivial

/-- `advanceBitOffsetProg` issues no memory operations and therefore has a valid history. -/
theorem validHistory_advanceBitOffset (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (advanceBitOffsetProg d)) := by
  rcases d with ⟨⟨wOff, bOff⟩, ⟨delta, wVal⟩⟩
  trivial

private theorem validHistory_compVOffset (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (compVOffsetProg d)) := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  exact validHistory_pureProg (validHistory_compQOffset _ _ _)
    (clientState_compQOffsetProg _ _) (validHistory_advanceBitOffset _ _ _)

theorem validHistory_readCompQuotGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : ReadCompQuotPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (readCompQuotGenProg d)) := by
  rcases d with ⟨⟨cp, itemBase⟩, idx⟩
  obtain ⟨m_items, ⟨U, V, N, hw, _hN, _hnU, _hU, _hV, rfl, hfr⟩, hidx⟩ := h
  unfold readCompQuotGenProg; simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine validHistory_pureProg (validHistory_compQOffset _ _ _) (clientState_compQOffsetProg _ _) ?_
  rw [clientResult_compQOffsetProg]
  have hlt : wOffQ (quotientBits U N) (valBits V) w idx + 1 < compactedItemWords U V w N m_items :=
    wOffQ_add_one_lt_packedWords hw hidx
  exact validHistory_readBitSliceGen (by omega)

theorem validHistory_writeCompQuotGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WriteCompQuotPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeCompQuotGenProg d)) := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, q⟩
  obtain ⟨m_items, ⟨U, V, N, hw, _hN, _hnU, hU, _hV, rfl, hfr⟩, hidx⟩ := h
  unfold writeCompQuotGenProg; simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine validHistory_pureProg (validHistory_compQOffset _ _ _) (clientState_compQOffsetProg _ _) ?_
  rw [clientResult_compQOffsetProg]
  have hlt : wOffQ (quotientBits U N) (valBits V) w idx + 1 < compactedItemWords U V w N m_items :=
    wOffQ_add_one_lt_packedWords hw hidx
  exact validHistory_writeBitSliceGen hwf ⟨hw, rfl, quotientBits_le_of_le_pow hU.le, bOffQ_lt hw,
    by omega⟩

theorem validHistory_readCompValGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : ReadCompValPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (readCompValGenProg d)) := by
  rcases d with ⟨⟨cp, itemBase⟩, idx⟩
  obtain ⟨m_items, ⟨U, V, N, hw, _hN, _hnU, _hU, _hV, rfl, hfr⟩, hidx⟩ := h
  unfold readCompValGenProg; simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine validHistory_pureProg (validHistory_compVOffset _ _ _) (clientState_compVOffsetProg _ _) ?_
  rw [clientResult_compVOffsetProg]
  have hlt : wOffV (quotientBits U N) (valBits V) w idx + 1 < compactedItemWords U V w N m_items :=
    wOffV_add_one_lt_packedWords hw hidx
  exact validHistory_readBitSliceGen (by omega)

theorem validHistory_writeCompValGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WriteCompValPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeCompValGenProg d)) := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, idx⟩, v⟩
  obtain ⟨m_items, ⟨U, V, N, hw, _hN, _hnU, _hU, hV, rfl, hfr⟩, hidx⟩ := h
  unfold writeCompValGenProg; simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine validHistory_pureProg (validHistory_compVOffset _ _ _) (clientState_compVOffsetProg _ _) ?_
  rw [clientResult_compVOffsetProg]
  have hlt : wOffV (quotientBits U N) (valBits V) w idx + 1 < compactedItemWords U V w N m_items :=
    wOffV_add_one_lt_packedWords hw hidx
  exact validHistory_writeBitSliceGen hwf ⟨hw, rfl, Nat.clog_le_of_le_pow hV, bOffV_lt hw,
    by omega⟩

/-- Allocation-free read/write confinement for `compQOffsetProg` (pure arithmetic, zero ops). -/
theorem rwConfined_compQOffsetProg (d : ((ℕ × ℕ) × ℕ) × ℕ) {R W : Set ℕ} {s : Memory.State} :
    Memory.RWConfined R W s (compQOffsetProg d) := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  unfold compQOffsetProg packedOffsetProg
  simp only [pure_bind]
  exact Memory.RWConfined.pure _

/-- Allocation-free read/write confinement for `advanceBitOffsetProg` (pure, zero ops). -/
theorem rwConfined_advanceBitOffsetProg (d : (ℕ × ℕ) × (ℕ × ℕ)) {R W : Set ℕ}
    {s : Memory.State} :
    Memory.RWConfined R W s (advanceBitOffsetProg d) := by
  rcases d with ⟨⟨wOff, bOff⟩, ⟨delta, wVal⟩⟩
  unfold advanceBitOffsetProg
  exact Memory.RWConfined.pure _

/-- Allocation-free read/write confinement for `compVOffsetProg` (pure, zero ops). -/
theorem rwConfined_compVOffsetProg (d : ((ℕ × ℕ) × ℕ) × ℕ) {R W : Set ℕ} {s : Memory.State} :
    Memory.RWConfined R W s (compVOffsetProg d) := by
  rcases d with ⟨⟨⟨q_bits, v_bits⟩, wVal⟩, idx⟩
  rw [compVOffsetProg_eq_pure]
  exact Memory.RWConfined.pure _

/-- Read confinement for `readCompQuotGenProg` on
`Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items)` with empty write frame. -/
theorem rwConfined_readCompQuotGenProg {U V w N m_items itemBase d : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < w) (hd : d < m_items)
    (hR : Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items) ⊆ R) :
    Memory.RWConfined R ∅ s (readCompQuotGenProg ((mkCompParams U V w N, itemBase), d)) := by
  have hlt : wOffQ (quotientBits U N) (valBits V) w d + 1 < compactedItemWords U V w N m_items :=
    wOffQ_add_one_lt_packedWords hw hd
  have h0 : itemBase + wOffQ (quotientBits U N) (valBits V) w d ∈ R := hR ⟨by omega, by omega⟩
  have h1 : itemBase + wOffQ (quotientBits U N) (valBits V) w d + 1 ∈ R := hR ⟨by omega, by omega⟩
  unfold readCompQuotGenProg
  simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine Memory.RWConfined.bind_same (rwConfined_compQOffsetProg _) ?_
  rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
  exact rwConfined_readBitSliceGenProg h0 h1

/-- Read/write confinement for `writeCompQuotGenProg` on
`Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items)`. -/
theorem rwConfined_writeCompQuotGenProg {U V w N m_items itemBase d q : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < w) (hd : d < m_items)
    (hR : Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items) ⊆ R)
    (hW : Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items) ⊆ W) :
    Memory.RWConfined R W s
      (writeCompQuotGenProg (((mkCompParams U V w N, itemBase), d), q)) := by
  have hlt : wOffQ (quotientBits U N) (valBits V) w d + 1 < compactedItemWords U V w N m_items :=
    wOffQ_add_one_lt_packedWords hw hd
  have h0R : itemBase + wOffQ (quotientBits U N) (valBits V) w d ∈ R := hR ⟨by omega, by omega⟩
  have h1R : itemBase + wOffQ (quotientBits U N) (valBits V) w d + 1 ∈ R := hR ⟨by omega, by omega⟩
  have h0W : itemBase + wOffQ (quotientBits U N) (valBits V) w d ∈ W := hW ⟨by omega, by omega⟩
  have h1W : itemBase + wOffQ (quotientBits U N) (valBits V) w d + 1 ∈ W := hW ⟨by omega, by omega⟩
  unfold writeCompQuotGenProg
  simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine Memory.RWConfined.bind_same (rwConfined_compQOffsetProg _) ?_
  rw [clientState_compQOffsetProg, clientResult_compQOffsetProg]
  exact rwConfined_writeBitSliceGenProg h0R h1R h0W h1W

/-- Read confinement for `readCompValGenProg` on
`Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items)` with empty write frame. -/
theorem rwConfined_readCompValGenProg {U V w N m_items itemBase d : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < w) (hd : d < m_items)
    (hR : Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items) ⊆ R) :
    Memory.RWConfined R ∅ s (readCompValGenProg ((mkCompParams U V w N, itemBase), d)) := by
  have hlt : wOffV (quotientBits U N) (valBits V) w d + 1 < compactedItemWords U V w N m_items :=
    wOffV_add_one_lt_packedWords hw hd
  have h0 : itemBase + wOffV (quotientBits U N) (valBits V) w d ∈ R := hR ⟨by omega, by omega⟩
  have h1 : itemBase + wOffV (quotientBits U N) (valBits V) w d + 1 ∈ R := hR ⟨by omega, by omega⟩
  unfold readCompValGenProg
  simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine Memory.RWConfined.bind_same (rwConfined_compVOffsetProg _) ?_
  rw [clientState_compVOffsetProg, clientResult_compVOffsetProg]
  exact rwConfined_readBitSliceGenProg h0 h1

/-- Read/write confinement for `writeCompValGenProg` on
`Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items)`. -/
theorem rwConfined_writeCompValGenProg {U V w N m_items itemBase d v : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < w) (hd : d < m_items)
    (hR : Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items) ⊆ R)
    (hW : Set.Ico itemBase (itemBase + compactedItemWords U V w N m_items) ⊆ W) :
    Memory.RWConfined R W s
      (writeCompValGenProg (((mkCompParams U V w N, itemBase), d), v)) := by
  have hlt : wOffV (quotientBits U N) (valBits V) w d + 1 < compactedItemWords U V w N m_items :=
    wOffV_add_one_lt_packedWords hw hd
  have h0R : itemBase + wOffV (quotientBits U N) (valBits V) w d ∈ R := hR ⟨by omega, by omega⟩
  have h1R : itemBase + wOffV (quotientBits U N) (valBits V) w d + 1 ∈ R := hR ⟨by omega, by omega⟩
  have h0W : itemBase + wOffV (quotientBits U N) (valBits V) w d ∈ W := hW ⟨by omega, by omega⟩
  have h1W : itemBase + wOffV (quotientBits U N) (valBits V) w d + 1 ∈ W := hW ⟨by omega, by omega⟩
  unfold writeCompValGenProg
  simp only [pure_bind, cpQuotBits_mk, cpValBits_mk, cpW_mk]
  refine Memory.RWConfined.bind_same (rwConfined_compVOffsetProg _) ?_
  rw [clientState_compVOffsetProg, clientResult_compVOffsetProg]
  exact rwConfined_writeBitSliceGenProg h0R h1R h0W h1W

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
