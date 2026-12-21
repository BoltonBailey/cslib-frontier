/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Accessors
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost
import CslibFrontier.Tactic.WramOmega

/-!
# Metadata and Circular-Window `Memory.Prog` Primitives

This module builds on `Accessors.lean` to provide `RealizesBounded .exact` (`¬ReadsWidth`)
`Memory.Prog` primitives for:
* dense item copy/clear (`copyCompItemGenProg`, `clearCompItemGenProg`);
* compacted metadata arrays (`readCompLMGenProg`, `writeCompLMGenProg`, `readCompGMGenProg`,
  `writeCompGMGenProg`, `readCompTDGenProg`, `writeCompTDGenProg`, `readCompDTGenProg`,
  `writeCompDTGenProg`);
* circular tail-to-dense window transitions (`denseOfCircGenProg`, `denseOfPhysGenProg`,
  `winGrowRightGenProg`, `winGrowLeftGenProg`, `winShrinkRightGenProg`, `winShrinkLeftGenProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.readCompLMGenProg`,
  `writeCompLMGenProg`, `readCompGMGenProg`, `writeCompGMGenProg`, `readCompTDGenProg`,
  `writeCompTDGenProg`, `readCompDTGenProg`, `writeCompDTGenProg`: metadata accessors.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.denseOfCircGenProg`,
  `denseOfPhysGenProg`, `winGrowRightGenProg`, `winGrowLeftGenProg`, `winShrinkRightGenProg`,
  `winShrinkLeftGenProg`: circular window `Memory.Prog` operations.

## Main results

* `realizesBounded_denseOfPhysGen`, `realizesBounded_winGrowRightGen`,
  `realizesBounded_winGrowLeftGen`, `realizesBounded_winShrinkRightGen`,
  `realizesBounded_winShrinkLeftGen`: parameter-free `RealizesBounded .exact` certificates.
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
  prog_clientResult_pure StateTransitionSpec.clientState_pure

/-! ## Section 1: Item Copy/Clear and Metadata Array Accessors -/

/-- Copy `(quot, val)` from dense slot `src` to `dst` at `itemBase`. -/
def copyCompItemGenProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cp, itemBase), (src, dst)) => do
    let q ← readCompQuotGenProg ((cp, itemBase), src)
    let v ← readCompValGenProg ((cp, itemBase), src)
    writeCompQuotGenProg (((cp, itemBase), dst), q)
    writeCompValGenProg (((cp, itemBase), dst), v)

/-- `copyCompItemGenProg` returns `()`. -/
@[simp] theorem clientResult_copyCompItemGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientResult s (copyCompItemGenProg d) = () :=
  match d with | ((_, _), (_, _)) => by simp [copyCompItemGenProg]

/-- Copying dense item slot `src` (`src < m_items`) to `dst` writes its quotient and value into
`dst` and preserves `s.frontier`. -/
theorem clientState_copyCompItemGenProg {U V w N m_items itemBase src dst : ℕ}
    (hsrc : src < m_items) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (src, dst))) =
      { mem := writeCompVal itemBase U V w N
          (writeCompQuot itemBase U V w N s.mem dst (compQuotAt itemBase U V w N m_items s.mem src))
          dst (compValAt itemBase U V w N m_items s.mem src),
        frontier := s.frontier } := by
  simp [copyCompItemGenProg, clientResult_readCompQuotGenProg hsrc,
    clientResult_readCompValGenProg hsrc]

/-- `copyCompItemGenProg` issues `12` memory operations. -/
@[simp] theorem memoryCost_copyCompItemGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (copyCompItemGenProg d) s = 12 :=
  match d with | ((_, _), (_, _)) => by simp [copyCompItemGenProg]

/-- Precondition for copying an item between two compacted item slots. -/
@[expose] def CopyCompItemPre (w : ℕ) : (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, itemBase), (src, dst)), s =>
    ∃ m_items, CompItemEnv w cp itemBase m_items s ∧ src < m_items ∧ dst < m_items

private theorem compItemEnv_of_frontier_le {w cp itemBase m} {s₁ s₂ : Memory.State}
    (h : CompItemEnv w cp itemBase m s₁) (hfr : s₁.frontier ≤ s₂.frontier) :
    CompItemEnv w cp itemBase m s₂ :=
  let ⟨U, V, N, hw, hN, hnU, hU, hV, hcp, hle⟩ := h
  ⟨U, V, N, hw, hN, hnU, hU, hV, hcp, hle.trans hfr⟩

/-- Exact, width-independent realization certificate for `copyCompItemGenProg`. -/
theorem realizesBounded_copyCompItemGen :
    RealizesBounded .exact copyCompItemGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      CopyCompItemPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompQuotGen, realizesBounded_readCompValGen,
    realizesBounded_writeCompQuotGen, realizesBounded_writeCompValGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    obtain ⟨m, henv, _, _⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := id henv
    simp only [clientState_readCompQuotGenProg, clientState_readCompValGenProg,
      clientState_writeCompQuotGenProg] at *
    exact ⟨m, compItemEnv_of_frontier_le henv le_rfl, by assumption⟩

/-- Clear `(quot, val)` to `(0, 0)` at dense index `d` before shrinking trailing words. -/
def clearCompItemGenProg : (CompParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, itemBase), d) => do
    let z ← pure 0
    writeCompQuotGenProg (((cp, itemBase), d), z)
    writeCompValGenProg (((cp, itemBase), d), z)

/-- `clearCompItemGenProg` returns `()`. -/
@[simp] theorem clientResult_clearCompItemGenProg
    (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (clearCompItemGenProg d) = () :=
  match d with | ((_, _), _) => by simp [clearCompItemGenProg]

/-- Clearing dense slot `d` writes `0` to both its quotient and value, preserving `s.frontier`. -/
theorem clientState_clearCompItemGenProg (U V w N itemBase d : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (clearCompItemGenProg ((mkCompParams U V w N, itemBase), d)) =
      { mem := writeCompVal itemBase U V w N (writeCompQuot itemBase U V w N s.mem d 0) d 0,
        frontier := s.frontier } := by
  simp [clearCompItemGenProg]

/-- `clearCompItemGenProg` issues `8` memory operations. -/
@[simp] theorem memoryCost_clearCompItemGenProg
    (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (clearCompItemGenProg d) s = 8 :=
  match d with | ((_, _), _) => by simp [clearCompItemGenProg]

/-- Exact, width-independent realization certificate for `clearCompItemGenProg`. -/
theorem realizesBounded_clearCompItemGen :
    RealizesBounded .exact clearCompItemGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      ReadCompQuotPre (fun _ _ => 0) := by
  realize [realizesBounded_writeCompQuotGen, realizesBounded_writeCompValGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, _⟩
    obtain ⟨m, henv, hidx⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := id henv
    simpa only [clientState_writeCompQuotGenProg] using
      ⟨m, compItemEnv_of_frontier_le henv le_rfl, hidx⟩

/-- Read `LocalMeta[c, idx]` at `metaBase` in `Memory.Prog`. -/
def readCompLMGenProg (c : Fin 9) : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, metaBase), idx) => do
    let off ← pure (cpOffLMSub c cp)
    let k ← pure (cpLmBits cp)
    let wVal ← pure (cpW cp)
    readPackedGenProg (((metaBase, off), (k, wVal)), idx)

/-- Reading `LocalMeta[c, idx]` returns `compLmAt metaBase U w N s.mem (c.val, idx)`. -/
@[simp] theorem clientResult_readCompLMGenProg (c : Fin 9) {U V w N metaBase idx : ℕ}
    (hidx : idx < totalMicroBuckets N) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (readCompLMGenProg c ((mkCompParams U V w N, metaBase), idx)) =
      compLmAt metaBase U w N s.mem (c.val, idx) := by
  simp [readCompLMGenProg, readPackedGenProg, cpOffLMSub_mk, compLmAt, c.isLt, hidx]

/-- `readCompLMGenProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_readCompLMGenProg
    (c : Fin 9) (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readCompLMGenProg c d) = s :=
  match d with | ((_, _), _) => rfl

/-- `readCompLMGenProg` issues `2` memory operations. -/
@[simp] theorem memoryCost_readCompLMGenProg
    (c : Fin 9) (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readCompLMGenProg c d) s = 2 :=
  match d with | ((_, _), _) => memoryCost_readPackedProg ..

private theorem compMetaEnv_of_frontier_le {w cp metaBase} {s₁ s₂ : Memory.State}
    (h : CompMetaEnv w cp metaBase s₁) (hfr : s₁.frontier ≤ s₂.frontier) :
    CompMetaEnv w cp metaBase s₂ :=
  let ⟨U, V, N, hw, hN, hnU, hU, hV, hcp, hle⟩ := h
  ⟨U, V, N, hw, hN, hnU, hU, hV, hcp, hle.trans hfr⟩

private theorem rpPre {w metaBase idx : ℕ} {cp : CompParams}
    {s : Memory.State} {off k len : CompParams → ℕ}
    (h : CompMetaEnv w cp metaBase s ∧ idx < len cp)
    (hfr_fit : Fits w s.frontier)
    (hk_le : ∀ {U V N}, N ≤ U → U < 2 ^ w → k (mkCompParams U V w N) ≤ w)
    (hend : ∀ U V N, off (mkCompParams U V w N) +
        packedWords (len (mkCompParams U V w N)) (k (mkCompParams U V w N)) w ≤
      offCompItems U w N := by
        intro U V N
        simp only [Function.comp_apply, succinct_param_simps, cpOffLMSub_mk]
        stride_omega) :
    ∃ N, w = cpW cp ∧ 0 < w ∧ k cp ≤ w ∧ idx < N ∧
      Fits w (metaBase + off cp + packedWords N (k cp) w) :=
  match cp, h with
  | _, ⟨⟨U, V, N, hw, _, hnU, hU, _, rfl, hfr⟩, hidx⟩ =>
      ⟨len (mkCompParams U V w N), rfl, hw, hk_le hnU hU, hidx,
        hfr_fit.of_le ((Nat.add_assoc .. ▸ Nat.add_le_add_left (hend U V N) metaBase).trans hfr)⟩

/-- Precondition for reading from local metadata array `LM`. -/
@[expose] def CompLMPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), idx), s => CompMetaEnv w cp metaBase s ∧ idx < totalMicroBuckets (cpN cp)

/-- Exact, width-independent realization certificate for `readCompLMGenProg c`. -/
theorem realizesBounded_readCompLMGen (c : Fin 9) :
    RealizesBounded .exact (readCompLMGenProg c)
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      CompLMPre (fun _ _ => 0) := by
  fin_cases c <;> (
    realize [realizesBounded_readPackedGen]
    rcases d with ⟨⟨_, _⟩, _⟩
    exact rpPre (len := totalMicroBuckets ∘ cpN) h hmem.frontier_fits effBucketPosBits_le_of_lt_pow)

/-- Write `val` into `LocalMeta[c, idx]` at `metaBase` in `Memory.Prog`. -/
def writeCompLMGenProg (c : Fin 9) : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), idx), val) => do
    let off ← pure (cpOffLMSub c cp)
    let k ← pure (cpLmBits cp)
    let wVal ← pure (cpW cp)
    writePackedGenProg ((((metaBase, off), (k, wVal)), idx), val)

/-- `writeCompLMGenProg` returns `()`. -/
@[simp] theorem clientResult_writeCompLMGenProg
    (c : Fin 9) (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeCompLMGenProg c d) = () :=
  match d with | (((_, _), _), _) => rfl

/-- Writing `val` to `LocalMeta[c, idx]` updates that packed slot and preserves `s.frontier`. -/
@[simp] theorem clientState_writeCompLMGenProg
    (c : Fin 9) (U V w N metaBase idx val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (writeCompLMGenProg c (((mkCompParams U V w N, metaBase), idx), val)) =
      { mem := writePacked (metaBase + offCompLMSub U w N c.val)
          (effBucketPosBits N) w s.mem idx val,
        frontier := s.frontier } := by
  simp [writeCompLMGenProg, writePackedGenProg, clientState_writePackedProg]

/-- `writeCompLMGenProg` preserves `s.frontier`. -/
theorem frontier_writeCompLMGenProg (c : Fin 9) (d : ((CompParams × ℕ) × ℕ) × ℕ)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (writeCompLMGenProg c d)).frontier = s.frontier :=
  match d with | (((_, _), _), _) => rfl

/-- `writeCompLMGenProg` issues `4` memory operations. -/
@[simp] theorem memoryCost_writeCompLMGenProg
    (c : Fin 9) (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeCompLMGenProg c d) s = 4 :=
  match d with | (((_, _), _), _) => memoryCost_writePackedProg ..

/-- Precondition for writing to local metadata array `LM`. -/
@[expose] def WriteCompLMPre (w : ℕ) : ((CompParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, metaBase), idx), _val), s =>
    CompMetaEnv w cp metaBase s ∧ idx < totalMicroBuckets (cpN cp)

/-- Exact, width-independent realization certificate for `writeCompLMGenProg c`. -/
theorem realizesBounded_writeCompLMGen (c : Fin 9) :
    RealizesBounded .exact (writeCompLMGenProg c)
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteCompLMPre (fun _ _ => 0) := by
  fin_cases c <;> (
    realize [realizesBounded_writePackedGen]
    rcases d with ⟨⟨⟨_, _⟩, _⟩, _⟩
    exact rpPre (len := totalMicroBuckets ∘ cpN) h hmem.frontier_fits effBucketPosBits_le_of_lt_pow)

/-- Read `GlobalMeta[idx]` at `metaBase` in `Memory.Prog`. -/
def readCompGMGenProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, metaBase), idx) => do
    let off ← pure (cpOffGM cp)
    let k ← pure (cpGmBits cp)
    let wVal ← pure (cpW cp)
    readPackedGenProg (((metaBase, off), (k, wVal)), idx)

/-- Reading `GlobalMeta[idx]` returns `compGmAt metaBase U w N s.mem idx`. -/
@[simp] theorem clientResult_readCompGMGenProg {U V w N metaBase idx : ℕ}
    (hidx : idx < globalMetaLen N) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (readCompGMGenProg ((mkCompParams U V w N, metaBase), idx)) =
      compGmAt metaBase U w N s.mem idx := by
  simp [readCompGMGenProg, readPackedGenProg, compGmAt, hidx]

/-- `readCompGMGenProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_readCompGMGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readCompGMGenProg d) = s :=
  match d with | ((_, _), _) => rfl

/-- `readCompGMGenProg` issues `2` memory operations. -/
@[simp] theorem memoryCost_readCompGMGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readCompGMGenProg d) s = 2 :=
  match d with | ((_, _), _) => memoryCost_readPackedProg ..

/-- Precondition for reading from global metadata array `GM`. -/
@[expose] def CompGMPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), idx), s => CompMetaEnv w cp metaBase s ∧ idx < globalMetaLen (cpN cp)

/-- Exact, width-independent realization certificate for `readCompGMGenProg`. -/
theorem realizesBounded_readCompGMGen :
    RealizesBounded .exact readCompGMGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      CompGMPre (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  rcases d with ⟨⟨_, _⟩, _⟩
  exact rpPre (len := globalMetaLen ∘ cpN) h hmem.frontier_fits globalPtrBits_le_of_lt_pow

/-- Write `val` into `GlobalMeta[idx]` at `metaBase` in `Memory.Prog`. -/
def writeCompGMGenProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), idx), val) => do
    let off ← pure (cpOffGM cp)
    let k ← pure (cpGmBits cp)
    let wVal ← pure (cpW cp)
    writePackedGenProg ((((metaBase, off), (k, wVal)), idx), val)

/-- `writeCompGMGenProg` returns `()`. -/
@[simp] theorem clientResult_writeCompGMGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeCompGMGenProg d) = () :=
  match d with | (((_, _), _), _) => rfl

/-- Writing `val` to `GlobalMeta[idx]` updates that packed slot and preserves `s.frontier`. -/
@[simp] theorem clientState_writeCompGMGenProg (U V w N metaBase idx val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (writeCompGMGenProg (((mkCompParams U V w N, metaBase), idx), val)) =
      { mem := writePacked (metaBase + offCompGM U w N) (globalPtrBits N) w s.mem idx val,
        frontier := s.frontier } := by
  simp [writeCompGMGenProg, writePackedGenProg, clientState_writePackedProg]

/-- `writeCompGMGenProg` issues `4` memory operations. -/
@[simp] theorem memoryCost_writeCompGMGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeCompGMGenProg d) s = 4 :=
  match d with | (((_, _), _), _) => memoryCost_writePackedProg ..

/-- Precondition for writing to global metadata array `GM`. -/
@[expose] def WriteCompGMPre (w : ℕ) : ((CompParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, metaBase), idx), _val), s =>
    CompMetaEnv w cp metaBase s ∧ idx < globalMetaLen (cpN cp)

/-- Exact, width-independent realization certificate for `writeCompGMGenProg`. -/
theorem realizesBounded_writeCompGMGen :
    RealizesBounded .exact writeCompGMGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteCompGMPre (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  rcases d with ⟨⟨⟨_, _⟩, _⟩, _⟩
  exact rpPre (len := globalMetaLen ∘ cpN) h hmem.frontier_fits globalPtrBits_le_of_lt_pow

/-- Read `TailToDense[t]` at `metaBase` in `Memory.Prog`. -/
def readCompTDGenProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, metaBase), t) => do
    let off ← pure (cpOffTD cp)
    let k ← pure (cpGmBits cp)
    let wVal ← pure (cpW cp)
    readPackedGenProg (((metaBase, off), (k, wVal)), t)

/-- Reading `TailToDense[t]` (`t < maxTailItems N`) returns `compTDAt metaBase U w N s.mem t`. -/
@[simp] theorem clientResult_readCompTDGenProg {U V w N metaBase t : ℕ}
    (ht : t < maxTailItems N) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (readCompTDGenProg ((mkCompParams U V w N, metaBase), t)) =
      compTDAt metaBase U w N s.mem t := by
  simp [readCompTDGenProg, readPackedGenProg, compTDAt, ht]

/-- `readCompTDGenProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_readCompTDGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readCompTDGenProg d) = s :=
  match d with | ((_, _), _) => rfl

/-- `readCompTDGenProg` issues `2` memory operations. -/
@[simp] theorem memoryCost_readCompTDGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readCompTDGenProg d) s = 2 :=
  match d with | ((_, _), _) => memoryCost_readPackedProg ..

/-- Precondition for reading from tail map `TailToDense`. -/
@[expose] def CompTailMapPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), idx), s => CompMetaEnv w cp metaBase s ∧ idx < cpMaxTail cp

/-- Exact, width-independent realization certificate for `readCompTDGenProg`. -/
theorem realizesBounded_readCompTDGen :
    RealizesBounded .exact readCompTDGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      CompTailMapPre (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  rcases d with ⟨⟨_, _⟩, _⟩
  exact rpPre h hmem.frontier_fits globalPtrBits_le_of_lt_pow

/-- Write `val` into `TailToDense[t]` at `metaBase` in `Memory.Prog`. -/
def writeCompTDGenProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), t), val) => do
    let off ← pure (cpOffTD cp)
    let k ← pure (cpGmBits cp)
    let wVal ← pure (cpW cp)
    writePackedGenProg ((((metaBase, off), (k, wVal)), t), val)

/-- `writeCompTDGenProg` returns `()`. -/
@[simp] theorem clientResult_writeCompTDGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeCompTDGenProg d) = () :=
  match d with | (((_, _), _), _) => rfl

/-- Writing `val` to `TailToDense[t]` updates that packed slot and preserves `s.frontier`. -/
@[simp] theorem clientState_writeCompTDGenProg (U V w N metaBase t val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (writeCompTDGenProg (((mkCompParams U V w N, metaBase), t), val)) =
      { mem := writePacked (metaBase + offTailToDense U w N) (globalPtrBits N) w s.mem t val,
        frontier := s.frontier } := by
  simp [writeCompTDGenProg, writePackedGenProg, clientState_writePackedProg]

/-- `writeCompTDGenProg` issues `4` memory operations. -/
@[simp] theorem memoryCost_writeCompTDGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeCompTDGenProg d) s = 4 :=
  match d with | (((_, _), _), _) => memoryCost_writePackedProg ..

/-- Precondition for writing to tail map `TailToDense`. -/
@[expose] def WriteCompTailMapPre (w : ℕ) : ((CompParams × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, metaBase), idx), _val), s => CompMetaEnv w cp metaBase s ∧ idx < cpMaxTail cp

/-- Exact, width-independent realization certificate for `writeCompTDGenProg`. -/
theorem realizesBounded_writeCompTDGen :
    RealizesBounded .exact writeCompTDGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteCompTailMapPre (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  rcases d with ⟨⟨⟨_, _⟩, _⟩, _⟩
  exact rpPre h hmem.frontier_fits globalPtrBits_le_of_lt_pow

/-- Read `DenseToTail[r]` at `metaBase` in `Memory.Prog`. -/
def readCompDTGenProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, metaBase), r) => do
    let off ← pure (cpOffDT cp)
    let k ← pure (cpGmBits cp)
    let wVal ← pure (cpW cp)
    readPackedGenProg (((metaBase, off), (k, wVal)), r)

/-- Reading `DenseToTail[r]` (`r < maxTailItems N`) returns `compDTAt metaBase U w N s.mem r`. -/
@[simp] theorem clientResult_readCompDTGenProg {U V w N metaBase r : ℕ}
    (hr : r < maxTailItems N) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (readCompDTGenProg ((mkCompParams U V w N, metaBase), r)) =
      compDTAt metaBase U w N s.mem r := by
  simp [readCompDTGenProg, readPackedGenProg, compDTAt, hr]

/-- `readCompDTGenProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_readCompDTGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readCompDTGenProg d) = s :=
  match d with | ((_, _), _) => rfl

/-- `readCompDTGenProg` issues `2` memory operations. -/
@[simp] theorem memoryCost_readCompDTGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readCompDTGenProg d) s = 2 :=
  match d with | ((_, _), _) => memoryCost_readPackedProg ..

/-- Exact, width-independent realization certificate for `readCompDTGenProg`. -/
theorem realizesBounded_readCompDTGen :
    RealizesBounded .exact readCompDTGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      CompTailMapPre (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen]
  rcases d with ⟨⟨_, _⟩, _⟩
  exact rpPre h hmem.frontier_fits globalPtrBits_le_of_lt_pow

/-- Write `val` into `DenseToTail[r]` at `metaBase` in `Memory.Prog`. -/
def writeCompDTGenProg : ((CompParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, metaBase), r), val) => do
    let off ← pure (cpOffDT cp)
    let k ← pure (cpGmBits cp)
    let wVal ← pure (cpW cp)
    writePackedGenProg ((((metaBase, off), (k, wVal)), r), val)

/-- `writeCompDTGenProg` returns `()`. -/
@[simp] theorem clientResult_writeCompDTGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeCompDTGenProg d) = () :=
  match d with | (((_, _), _), _) => rfl

/-- Writing `val` to `DenseToTail[r]` updates that packed slot and preserves `s.frontier`. -/
@[simp] theorem clientState_writeCompDTGenProg (U V w N metaBase r val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (writeCompDTGenProg (((mkCompParams U V w N, metaBase), r), val)) =
      { mem := writePacked (metaBase + offDenseToTail U w N) (globalPtrBits N) w s.mem r val,
        frontier := s.frontier } := by
  simp [writeCompDTGenProg, writePackedGenProg, clientState_writePackedProg]

/-- `writeCompDTGenProg` issues `4` memory operations. -/
@[simp] theorem memoryCost_writeCompDTGenProg
    (d : ((CompParams × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (writeCompDTGenProg d) s = 4 :=
  match d with | (((_, _), _), _) => memoryCost_writePackedProg ..

/-- Exact, width-independent realization certificate for `writeCompDTGenProg`. -/
theorem realizesBounded_writeCompDTGen :
    RealizesBounded .exact writeCompDTGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteCompTailMapPre (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen]
  rcases d with ⟨⟨⟨_, _⟩, _⟩, _⟩
  exact rpPre h hmem.frontier_fits globalPtrBits_le_of_lt_pow

/-! ## Section 2: Circular-Window Transitions, Owner-Bucket Recovery, and `fits_mkCompParams` -/

/-- When positive, the tail-capacity bound `maxTailItems N` is at most `N`. -/
theorem maxTailItems_le_of_pos {N : ℕ} (hM : 0 < maxTailItems N) : maxTailItems N ≤ N := by
  have hb_pos : 0 < bucketBits N :=
    Nat.pos_of_ne_zero fun hb0 => by simp [maxTailItems, tailCapPerBucket, hb0] at hM
  wram_omega [gmSlabMetaBase_add_eq_globalMetaLen hb_pos, globalMetaLen_le_of_bucketBits_pos hb_pos]

private theorem denseOfCirc_eq_ite {M b_win c : ℕ} (hc : 0 < M → c < M) :
    denseOfCirc M b_win c =
      if M = 0 then b_win
      else if c < b_win % M then b_win + (c + (M - b_win % M))
      else b_win + (c - b_win % M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · rfl
  · have := hc hpos
    have := Nat.mod_lt b_win hpos
    simp only [denseOfCirc, hpos.ne', ↓reduceIte]
    split_ifs
    · exact congrArg (b_win + ·) ((Nat.mod_eq_of_lt (by omega)).trans (by omega))
    · rw [show c + M - b_win % M = (c - b_win % M) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

/-- Overflow-free evaluation of `denseOfCirc (cpMaxTail cp) b_win c` in `Memory.Prog`. -/
def denseOfCircGenProg : CompParams × (ℕ × ℕ) → Memory.Prog ℕ
  | (cp, (b_win, c)) => do
    let z ← pure 0
    if cpMaxTail cp = z then pure b_win
    else do
      let M ← pure (cpMaxTail cp)
      let rem ← pure (b_win % M)
      if c < rem then
        pure (b_win + (c + (M - rem)))
      else
        pure (b_win + (c - rem))

/-- `denseOfCircGenProg` returns `denseOfCirc (maxTailItems N) b_win c` when
`0 < maxTailItems N → c < maxTailItems N`. -/
theorem clientResult_denseOfCircGenProg {U V w N b_win c : ℕ}
    (hc : 0 < maxTailItems N → c < maxTailItems N) (s : Memory.State) :
    (Memory.spec 0).clientResult s
        (denseOfCircGenProg (mkCompParams U V w N, (b_win, c))) =
      denseOfCirc (maxTailItems N) b_win c := by
  rw [denseOfCirc_eq_ite hc]
  simp only [denseOfCircGenProg, pure_bind, cpMaxTail_mk]
  split_ifs <;> rfl

/-- `denseOfCircGenProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_denseOfCircGenProg (d : CompParams × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (denseOfCircGenProg d) = s := by
  rcases d with ⟨_, ⟨_, _⟩⟩
  simp only [denseOfCircGenProg, pure_bind]
  split_ifs <;> rfl

/-- `denseOfCircGenProg` issues `0` memory operations. -/
@[simp] theorem memoryCost_denseOfCircGenProg (d : CompParams × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (denseOfCircGenProg d) s = 0 :=
  match d with | (_, (_, _)) => by prog_cost [denseOfCircGenProg]

/-- Precondition for circular tail offset mapping `denseOfCirc`. -/
@[expose] def DenseOfCircPre (w : ℕ) : CompParams × (ℕ × ℕ) → Memory.State → Prop
  | (cp, (b_win, c)), _s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧ b_win ≤ N ∧
      (0 < maxTailItems N →
        c < maxTailItems N ∧ denseOfCirc (maxTailItems N) b_win c ≤ N)

/-- Exact, width-independent realization certificate for `denseOfCircGenProg`. -/
theorem realizesBounded_denseOfCircGen :
    RealizesBounded .exact denseOfCircGenProg
      (WordEncoding.encode (α := CompParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      DenseOfCircPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨_, ⟨b_win, c⟩⟩
    obtain ⟨U, V, N, _, _, hnU, hU, _, rfl, hbN, hM_cond⟩ := h
    simp only [cpMaxTail_mk, Fits] at *
    have hM_pos : 0 < maxTailItems N := by omega
    obtain ⟨hc_lt, hd_le⟩ := hM_cond hM_pos
    have := maxTailItems_le_of_pos hM_pos
    have := Nat.mod_lt b_win hM_pos
    rw [denseOfCirc_eq_ite (fun _ => hc_lt), ite_eq_right hM_pos.ne'] at hd_le
    first
    | omega
    | split_ifs at hd_le
      omega

/-- Map physical slot `g < N` to dense index `denseOfPhys N gm td g` in `Memory.Prog`. -/
def denseOfPhysGenProg : (CompParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, metaBase), g) => do
    let z ← pure 0
    if cpBucketBits cp = z then pure g
    else do
      let n_slabs ← readCompGMGenProg ((cp, metaBase), z)
      let b_tail ← pure (n_slabs * cpSlabSize cp)
      if g < b_tail then pure g
      else do
        let t ← pure (cpNSubOne cp - g)
        let c ← readCompTDGenProg ((cp, metaBase), t)
        denseOfCircGenProg (cp, (b_tail, c))

/-- `denseOfPhysGenProg` returns `denseOfPhys N` applied to the packed `GlobalMeta` and
`TailToDense` arrays at `metaBase`. -/
theorem clientResult_denseOfPhysGenProg {U V w N metaBase g : ℕ} {s : Memory.State}
    (ht_lt : 0 < bucketBits N → ¬(g < compGmAt metaBase U w N s.mem 0 * slabSize N) →
      N - 1 - g < maxTailItems N ∧
      compTDAt metaBase U w N s.mem (N - 1 - g) < maxTailItems N) :
    (Memory.spec 0).clientResult s
        (denseOfPhysGenProg ((mkCompParams U V w N, metaBase), g)) =
      denseOfPhys N (compGmAt metaBase U w N s.mem) (compTDAt metaBase U w N s.mem) g := by
  simp only [denseOfPhysGenProg, denseOfPhys, succinct_param_simps, pure_bind]
  by_cases hb0 : bucketBits N = 0
  · simp [hb0]
  · have h0_lt : 0 < globalMetaLen N := by wram_omega
    simp only [hb0, ↓reduceIte, prog_clientResult_bind, clientResult_readCompGMGenProg h0_lt,
      clientState_readCompGMGenProg]
    by_cases hg_lt : g < compGmAt metaBase U w N s.mem 0 * slabSize N
    · simp [hg_lt]
    · obtain ⟨ht1, ht2⟩ := ht_lt (Nat.pos_of_ne_zero hb0) hg_lt
      simp [hg_lt, ht1, clientResult_denseOfCircGenProg (fun _ => ht2)]

/-- `denseOfPhysGenProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_denseOfPhysGenProg (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (denseOfPhysGenProg d) = s := by
  rcases d with ⟨⟨_, _⟩, _⟩
  simp only [denseOfPhysGenProg, pure_bind]
  split_ifs <;> simp [prog_clientState_ite]

/-- `denseOfPhysGenProg` issues at most `4` memory operations (`2` for `GlobalMeta[0]` and `2` for
`TailToDense[t]`). -/
theorem memoryCost_denseOfPhysGenProg_le (d : (CompParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (denseOfPhysGenProg d) s ≤ 4 :=
  match d with
  | ((_, _), _) => by
      prog_cost [denseOfPhysGenProg, memoryCost_readCompGMGenProg, memoryCost_readCompTDGenProg,
        memoryCost_denseOfCircGenProg]

/-- Precondition for mapping physical slot index to dense index `denseOfPhys`. -/
@[expose] def DenseOfPhysPre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), g), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧ g < N ∧
      (0 < bucketBits N →
        compGmAt metaBase U w N s.mem 0 * slabSize N ≤ N ∧
        (¬(g < compGmAt metaBase U w N s.mem 0 * slabSize N) →
          N - 1 - g < maxTailItems N ∧
          compTDAt metaBase U w N s.mem (N - 1 - g) < maxTailItems N ∧
          denseOfCirc (maxTailItems N) (compGmAt metaBase U w N s.mem 0 * slabSize N)
            (compTDAt metaBase U w N s.mem (N - 1 - g)) ≤ N))

/-- Exact, width-independent realization certificate for `denseOfPhysGenProg`. -/
theorem realizesBounded_denseOfPhysGen :
    RealizesBounded .exact denseOfPhysGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      DenseOfPhysPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompGMGen, realizesBounded_readCompTDGen,
    realizesBounded_denseOfCircGen]
  all_goals
    rcases d with ⟨⟨_, metaBase⟩, _⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hg_lt, hb_cond⟩ := h
    have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
      ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
    simp only [succinct_param_simps, Fits] at *
    have h0_lt : 0 < globalMetaLen N := by wram_omega
    obtain ⟨hb_tail_le, htail_cond⟩ := hb_cond (by omega)
    try simp only [clientResult_readCompGMGenProg h0_lt, clientState_readCompGMGenProg] at *
    first
    | omega
    | exact ⟨henv, h0_lt⟩
    | obtain ⟨ht_lt, hc_lt, hd_le⟩ := htail_cond (by omega)
      try simp only [clientResult_readCompTDGenProg ht_lt, clientState_readCompTDGenProg] at *
      first
      | exact ⟨henv, ht_lt⟩
      | exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_tail_le, fun _ => ⟨hc_lt, hd_le⟩⟩

/-- Grow circular window `[b_win, b_win + n_win)` on the right by 1 (`winGrowRight`). -/
def winGrowRightGenProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cp, metaBase), (b_win, n_win)) => do
    let c ← pure ((b_win + n_win) % cpMaxTail cp)
    writeCompTDGenProg (((cp, metaBase), n_win), c)
    writeCompDTGenProg (((cp, metaBase), c), n_win)

/-- `winGrowRightGenProg` issues `8` memory operations. -/
@[simp] theorem memoryCost_winGrowRightGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (winGrowRightGenProg d) s = 8 :=
  match d with | ((_, _), (_, _)) => by simp [winGrowRightGenProg]

/-- Precondition for growing the circular window on the right. -/
@[expose] def WinGrowRightPre (w : ℕ) : (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, metaBase), (b_win, n_win)), s =>
    CompMetaEnv w cp metaBase s ∧ n_win < cpMaxTail cp ∧ b_win + n_win ≤ cpN cp

/-- Exact, width-independent realization certificate for `winGrowRightGenProg`. -/
theorem realizesBounded_winGrowRightGen :
    RealizesBounded .exact winGrowRightGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      WinGrowRightPre (fun _ _ => 0) := by
  realize [realizesBounded_writeCompTDGen, realizesBounded_writeCompDTGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    obtain ⟨U, V, N, _, _, hnU, hU, _, rfl, _⟩ := h.1
    obtain ⟨henv, hn_lt, hbn_le⟩ := h
    simp only [succinct_param_simps, clientState_writeCompTDGenProg, Fits] at *
    first
    | omega
    | exact ⟨compMetaEnv_of_frontier_le henv le_rfl, hn_lt⟩
    | exact ⟨compMetaEnv_of_frontier_le henv le_rfl, Nat.mod_lt _ (by omega)⟩

/-- Growing the circular window on the right links `TailToDense[n_win]` and `DenseToTail[c]` for
`c = (b_win + n_win) % maxTailItems N`, preserving `s.frontier`. -/
theorem clientState_winGrowRightGenProg (U V w N metaBase b_win n_win : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (winGrowRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win))) =
      { mem := writePacked (metaBase + offDenseToTail U w N) (globalPtrBits N) w
          (writePacked (metaBase + offTailToDense U w N) (globalPtrBits N) w s.mem n_win
            ((b_win + n_win) % maxTailItems N))
          ((b_win + n_win) % maxTailItems N) n_win,
        frontier := s.frontier } := by
  simp [winGrowRightGenProg]

/-- Grow circular window `[b_win + 1, b_win + 1 + n_win)` on the left by 1 (`winGrowLeft`). -/
def winGrowLeftGenProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cp, metaBase), (b_win, n_win)) => do
    let c ← pure (b_win % cpMaxTail cp)
    writeCompTDGenProg (((cp, metaBase), n_win), c)
    writeCompDTGenProg (((cp, metaBase), c), n_win)

/-- `winGrowLeftGenProg` issues `8` memory operations. -/
@[simp] theorem memoryCost_winGrowLeftGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (winGrowLeftGenProg d) s = 8 :=
  match d with | ((_, _), (_, _)) => by simp [winGrowLeftGenProg]

/-- Precondition for growing the circular window on the left. -/
@[expose] def WinGrowLeftPre (w : ℕ) : (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, metaBase), (b_win, n_win)), s =>
    CompMetaEnv w cp metaBase s ∧ n_win < cpMaxTail cp ∧ b_win ≤ cpN cp

/-- Exact, width-independent realization certificate for `winGrowLeftGenProg`. -/
theorem realizesBounded_winGrowLeftGen :
    RealizesBounded .exact winGrowLeftGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      WinGrowLeftPre (fun _ _ => 0) := by
  realize [realizesBounded_writeCompTDGen, realizesBounded_writeCompDTGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    obtain ⟨U, V, N, _, _, _, _, _, rfl, _⟩ := h.1
    obtain ⟨henv, hn_lt, _⟩ := h
    simp only [succinct_param_simps, clientState_writeCompTDGenProg, Fits] at *
    first
    | omega
    | exact ⟨compMetaEnv_of_frontier_le henv le_rfl, hn_lt⟩
    | exact ⟨compMetaEnv_of_frontier_le henv le_rfl, Nat.mod_lt _ (by omega)⟩

/-- Growing the circular window on the left links `TailToDense[n_win]` and `DenseToTail[c]` for
`c = b_win % maxTailItems N`, preserving `s.frontier`. -/
theorem clientState_winGrowLeftGenProg (U V w N metaBase b_win n_win : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (winGrowLeftGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win))) =
      { mem := writePacked (metaBase + offDenseToTail U w N) (globalPtrBits N) w
          (writePacked (metaBase + offTailToDense U w N) (globalPtrBits N) w s.mem n_win
            (b_win % maxTailItems N))
          (b_win % maxTailItems N) n_win,
        frontier := s.frontier } := by
  simp [winGrowLeftGenProg]

/-- Shrink circular window `[b_win, b_win + n_win + 1)` on the right by 1 (`winShrinkRight`). -/
def winShrinkRightGenProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cp, metaBase), (b_win, n_win)) => do
    let c_rem ← pure ((b_win + n_win) % cpMaxTail cp)
    let t_rem ← readCompDTGenProg ((cp, metaBase), c_rem)
    let c_last ← readCompTDGenProg ((cp, metaBase), n_win)
    writeCompTDGenProg (((cp, metaBase), t_rem), c_last)
    writeCompDTGenProg (((cp, metaBase), c_last), t_rem)

/-- `winShrinkRightGenProg` issues `12` memory operations. -/
@[simp] theorem memoryCost_winShrinkRightGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (winShrinkRightGenProg d) s = 12 :=
  match d with | ((_, _), (_, _)) => by simp [winShrinkRightGenProg]

/-- Precondition for shrinking the circular window on the right. -/
@[expose] def WinShrinkRightPre (w : ℕ) : (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, metaBase), (b_win, n_win)), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      n_win < maxTailItems N ∧ b_win + n_win ≤ N ∧
      compDTAt metaBase U w N s.mem ((b_win + n_win) % maxTailItems N) < maxTailItems N ∧
      compTDAt metaBase U w N s.mem n_win < maxTailItems N

/-- Exact, width-independent realization certificate for `winShrinkRightGenProg`. -/
theorem realizesBounded_winShrinkRightGen :
    RealizesBounded .exact winShrinkRightGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      WinShrinkRightPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompDTGen, realizesBounded_readCompTDGen,
    realizesBounded_writeCompTDGen, realizesBounded_writeCompDTGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, ⟨b_win, n_win⟩⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hn_lt, hbn_le, hdt_lt, htd_lt⟩ := h
    have hcrem_lt := Nat.mod_lt (b_win + n_win) (by omega : 0 < maxTailItems N)
    simp only [cpMaxTail_mk, Fits, clientResult_readCompDTGenProg hcrem_lt,
      clientState_readCompDTGenProg, clientResult_readCompTDGenProg hn_lt,
      clientState_readCompTDGenProg, clientState_writeCompTDGenProg] at *
    first | omega | exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by assumption⟩

/-- Shrink circular window `[b_win, b_win + n_win + 1)` on the left by 1 (`winShrinkLeft`). -/
def winShrinkLeftGenProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((cp, metaBase), (b_win, n_win)) => do
    let c_rem ← pure (b_win % cpMaxTail cp)
    let t_rem ← readCompDTGenProg ((cp, metaBase), c_rem)
    let c_last ← readCompTDGenProg ((cp, metaBase), n_win)
    writeCompTDGenProg (((cp, metaBase), t_rem), c_last)
    writeCompDTGenProg (((cp, metaBase), c_last), t_rem)

/-- `winShrinkLeftGenProg` issues `12` memory operations. -/
@[simp] theorem memoryCost_winShrinkLeftGenProg
    (d : (CompParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (winShrinkLeftGenProg d) s = 12 :=
  match d with | ((_, _), (_, _)) => by simp [winShrinkLeftGenProg]

/-- Precondition for shrinking the circular window on the left. -/
@[expose] def WinShrinkLeftPre (w : ℕ) : (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, metaBase), (b_win, n_win)), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      n_win < maxTailItems N ∧ b_win ≤ N ∧
      compDTAt metaBase U w N s.mem (b_win % maxTailItems N) < maxTailItems N ∧
      compTDAt metaBase U w N s.mem n_win < maxTailItems N

/-- Exact, width-independent realization certificate for `winShrinkLeftGenProg`. -/
theorem realizesBounded_winShrinkLeftGen :
    RealizesBounded .exact winShrinkLeftGenProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      WinShrinkLeftPre (fun _ _ => 0) := by
  realize [realizesBounded_readCompDTGen, realizesBounded_readCompTDGen,
    realizesBounded_writeCompTDGen, realizesBounded_writeCompDTGen]
  all_goals
    rcases d with ⟨⟨_, _⟩, ⟨b_win, n_win⟩⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hn_lt, _, hdt_lt, htd_lt⟩ := h
    have hcrem_lt := Nat.mod_lt b_win (by omega : 0 < maxTailItems N)
    simp only [cpMaxTail_mk, Fits, clientResult_readCompDTGenProg hcrem_lt,
      clientState_readCompDTGenProg, clientResult_readCompTDGenProg hn_lt,
      clientState_readCompTDGenProg, clientState_writeCompTDGenProg] at *
    first | omega | exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by assumption⟩

/-- Final memory state of `winShrinkRightGenProg`, linking `DenseToTail[c_rem]` with
`TailToDense[n_win]` for `c_rem = (b_win + n_win) % maxTailItems N` and preserving `s.frontier`. -/
theorem clientState_winShrinkRightGenProg {U V w N metaBase b_win n_win : ℕ} {s : Memory.State}
    (hc : (b_win + n_win) % maxTailItems N < maxTailItems N) (hn : n_win < maxTailItems N) :
    (Memory.spec 0).clientState s
        (winShrinkRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win))) =
      { mem := writePacked (metaBase + offDenseToTail U w N) (globalPtrBits N) w
          (writePacked (metaBase + offTailToDense U w N) (globalPtrBits N) w s.mem
            (compDTAt metaBase U w N s.mem ((b_win + n_win) % maxTailItems N))
            (compTDAt metaBase U w N s.mem n_win))
          (compTDAt metaBase U w N s.mem n_win)
          (compDTAt metaBase U w N s.mem ((b_win + n_win) % maxTailItems N)),
        frontier := s.frontier } := by
  simp [winShrinkRightGenProg, hc, hn]

/-- Final memory state of `winShrinkLeftGenProg`, linking `DenseToTail[c_rem]` with
`TailToDense[n_win]` for `c_rem = b_win % maxTailItems N` and preserving `s.frontier`. -/
theorem clientState_winShrinkLeftGenProg {U V w N metaBase b_win n_win : ℕ} {s : Memory.State}
    (hc : b_win % maxTailItems N < maxTailItems N) (hn : n_win < maxTailItems N) :
    (Memory.spec 0).clientState s
        (winShrinkLeftGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win))) =
      { mem := writePacked (metaBase + offDenseToTail U w N) (globalPtrBits N) w
          (writePacked (metaBase + offTailToDense U w N) (globalPtrBits N) w s.mem
            (compDTAt metaBase U w N s.mem (b_win % maxTailItems N))
            (compTDAt metaBase U w N s.mem n_win))
          (compTDAt metaBase U w N s.mem n_win)
          (compDTAt metaBase U w N s.mem (b_win % maxTailItems N)),
        frontier := s.frontier } := by
  simp [winShrinkLeftGenProg, hc, hn]

/-! ## Section 3: `Memory.ValidHistory` Admissibility for Metadata and Window Accessors -/

private theorem vh_writeCompItem_pair {w m_items itemBase dst q v : ℕ} {cp : CompParams}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (henv : CompItemEnv w cp itemBase m_items s) (hdst : dst < m_items) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (do
      writeCompQuotGenProg (((cp, itemBase), dst), q)
      writeCompValGenProg (((cp, itemBase), dst), v))) :=
  validHistory_bind_inv (Inv := fun t => Memory.WellFormed w t ∧ s.frontier ≤ t.frontier)
    ⟨hwf, le_rfl⟩ (validHistory_writeCompQuotGen hwf ⟨m_items, henv, hdst⟩) fun _ _ ⟨hwf₁, hfr₁⟩ =>
      validHistory_writeCompValGen hwf₁ ⟨m_items, compItemEnv_of_frontier_le henv hfr₁, hdst⟩

/-- `copyCompItemGenProg` has a valid memory history under `CopyCompItemPre`. -/
theorem validHistory_copyCompItemGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : CopyCompItemPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (copyCompItemGenProg d)) := by
  rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  obtain ⟨m, henv, hsrc, hdst⟩ := h
  exact validHistory_bind_step (validHistory_readCompQuotGen ⟨m, henv, hsrc⟩) (by
    rw [clientState_readCompQuotGenProg]
    exact validHistory_bind_step (validHistory_readCompValGen ⟨m, henv, hsrc⟩) (by
      rw [clientState_readCompValGenProg]
      exact vh_writeCompItem_pair hwf henv hdst))

/-- `clearCompItemGenProg` has a valid memory history under `ReadCompQuotPre`. -/
theorem validHistory_clearCompItemGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : ReadCompQuotPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (clearCompItemGenProg d)) :=
  match d, h with | ((_, _), _), ⟨_, henv, hidx⟩ => vh_writeCompItem_pair hwf henv hidx

private theorem vh_readPacked {w metaBase idx : ℕ} {cp : CompParams}
    {s : Memory.State} {off k len : CompParams → ℕ}
    (h : CompMetaEnv w cp metaBase s ∧ idx < len cp)
    (hend : ∀ U V N, off (mkCompParams U V w N) +
        packedWords (len (mkCompParams U V w N)) (k (mkCompParams U V w N)) w ≤
      offCompItems U w N := by
        intro U V N
        simp only [Function.comp_apply, succinct_param_simps, cpOffLMSub_mk]
        stride_omega) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readPackedProg metaBase (off cp) (k cp) (cpW cp) idx)) :=
  match cp, h with
  | _, ⟨⟨U, V, N, hw, _, _, _, _, rfl, hfr⟩, hidx⟩ =>
      validHistory_readPackedProg (N := len (mkCompParams U V w N)) hw hidx
        ((Nat.add_assoc .. ▸ Nat.add_le_add_left (hend U V N) metaBase).trans hfr)

private theorem vh_writePacked {w metaBase idx val : ℕ} {cp : CompParams}
    {s : Memory.State} {off k len : CompParams → ℕ} (hwf : Memory.WellFormed w s)
    (h : CompMetaEnv w cp metaBase s ∧ idx < len cp)
    (hk_le : ∀ {U V N}, N ≤ U → U < 2 ^ w → k (mkCompParams U V w N) ≤ w)
    (hend : ∀ U V N, off (mkCompParams U V w N) +
        packedWords (len (mkCompParams U V w N)) (k (mkCompParams U V w N)) w ≤
      offCompItems U w N := by
        intro U V N
        simp only [Function.comp_apply, succinct_param_simps, cpOffLMSub_mk]
        stride_omega) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (writePackedProg metaBase (off cp) (k cp) (cpW cp) idx val)) :=
  match cp, h with
  | _, ⟨⟨U, V, N, hw, _, hnU, hU, _, rfl, hfr⟩, hidx⟩ =>
      validHistory_writePackedProg (N := len (mkCompParams U V w N)) hw (hk_le hnU hU) hidx hwf
        ((Nat.add_assoc .. ▸ Nat.add_le_add_left (hend U V N) metaBase).trans hfr)

/-- `readCompLMGenProg` has a valid memory history under `CompLMPre`. -/
theorem validHistory_readCompLMGen (c : Fin 9) {w : ℕ} {d : (CompParams × ℕ) × ℕ}
    {s : Memory.State} (h : CompLMPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (readCompLMGenProg c d)) :=
  match d with | ((_, _), _) => vh_readPacked (len := totalMicroBuckets ∘ cpN) h

/-- `writeCompLMGenProg` has a valid memory history under `WriteCompLMPre`. -/
theorem validHistory_writeCompLMGen (c : Fin 9) {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (h : WriteCompLMPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeCompLMGenProg c d)) :=
  match d with
  | (((_, _), _), _) =>
    vh_writePacked (len := totalMicroBuckets ∘ cpN) hwf h effBucketPosBits_le_of_lt_pow

/-- `readCompGMGenProg` has a valid memory history under `CompGMPre`. -/
theorem validHistory_readCompGMGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : CompGMPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (readCompGMGenProg d)) :=
  match d with | ((_, _), _) => vh_readPacked (len := globalMetaLen ∘ cpN) h

/-- `writeCompGMGenProg` has a valid memory history under `WriteCompGMPre`. -/
theorem validHistory_writeCompGMGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WriteCompGMPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeCompGMGenProg d)) :=
  match d with
  | (((_, _), _), _) =>
    vh_writePacked (len := globalMetaLen ∘ cpN) hwf h globalPtrBits_le_of_lt_pow

/-- `readCompTDGenProg` has a valid memory history under `CompTailMapPre`. -/
theorem validHistory_readCompTDGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : CompTailMapPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (readCompTDGenProg d)) :=
  match d with | ((_, _), _) => vh_readPacked h

/-- `writeCompTDGenProg` has a valid memory history under `WriteCompTailMapPre`. -/
theorem validHistory_writeCompTDGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WriteCompTailMapPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeCompTDGenProg d)) :=
  match d with | (((_, _), _), _) => vh_writePacked hwf h globalPtrBits_le_of_lt_pow

/-- `readCompDTGenProg` has a valid memory history under `CompTailMapPre`. -/
theorem validHistory_readCompDTGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : CompTailMapPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (readCompDTGenProg d)) :=
  match d with | ((_, _), _) => vh_readPacked h

/-- `writeCompDTGenProg` has a valid memory history under `WriteCompTailMapPre`. -/
theorem validHistory_writeCompDTGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WriteCompTailMapPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeCompDTGenProg d)) :=
  match d with | (((_, _), _), _) => vh_writePacked hwf h globalPtrBits_le_of_lt_pow

/-- `denseOfCircGenProg` performs no memory accesses, so its history is always valid. -/
theorem validHistory_denseOfCircGen (w : ℕ) (d : CompParams × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (denseOfCircGenProg d)) := by
  rcases d with ⟨_, ⟨_, _⟩⟩
  simp only [denseOfCircGenProg, pure_bind]
  split_ifs <;> trivial

/-- `denseOfPhysGenProg` has a valid memory history under `DenseOfPhysPre`. -/
theorem validHistory_denseOfPhysGen {w : ℕ} {d : (CompParams × ℕ) × ℕ} {s : Memory.State}
    (h : DenseOfPhysPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (denseOfPhysGenProg d)) := by
  rcases d with ⟨⟨_, metaBase⟩, _⟩
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, _, hb_cond⟩ := h
  have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
  simp only [denseOfPhysGenProg, pure_bind, succinct_param_simps]
  split_ifs with hb0
  · trivial
  · have h0_lt : 0 < globalMetaLen N := by wram_omega
    refine validHistory_bind_step (validHistory_readCompGMGen ⟨henv, h0_lt⟩) ?_
    simp only [clientState_readCompGMGenProg, clientResult_readCompGMGenProg h0_lt]
    split_ifs with hg_lt
    · trivial
    · exact validHistory_bind_step
        (validHistory_readCompTDGen ⟨henv, ((hb_cond (Nat.pos_of_ne_zero hb0)).2 hg_lt).1⟩)
        (validHistory_denseOfCircGen w _ _)

private theorem vh_winGrowPair {w : ℕ} {cp : CompParams} {metaBase n c : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (henv : CompMetaEnv w cp metaBase s)
    (hn_lt : n < cpMaxTail cp) (hc : c < cpMaxTail cp) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (do
      writeCompTDGenProg (((cp, metaBase), n), c)
      writeCompDTGenProg (((cp, metaBase), c), n))) :=
  validHistory_bind_inv (Inv := fun t => Memory.WellFormed w t ∧ s.frontier ≤ t.frontier)
    ⟨hwf, le_rfl⟩ (validHistory_writeCompTDGen hwf ⟨henv, hn_lt⟩) fun _ _ ⟨hwf₁, hfr₁⟩ =>
      validHistory_writeCompDTGen hwf₁ ⟨compMetaEnv_of_frontier_le henv hfr₁, hc⟩

/-- `winGrowRightGenProg` has a valid memory history under `WinGrowRightPre`. -/
theorem validHistory_winGrowRightGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WinGrowRightPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (winGrowRightGenProg d)) :=
  match d with
  | ((_, _), (_, _)) => vh_winGrowPair hwf h.1 h.2.1 (Nat.mod_lt _ (Nat.zero_lt_of_lt h.2.1))

/-- `winGrowLeftGenProg` has a valid memory history under `WinGrowLeftPre`. -/
theorem validHistory_winGrowLeftGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WinGrowLeftPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (winGrowLeftGenProg d)) :=
  match d with
  | ((_, _), (_, _)) => vh_winGrowPair hwf h.1 h.2.1 (Nat.mod_lt _ (Nat.zero_lt_of_lt h.2.1))

private theorem vh_winShrink {w metaBase c_raw n_win : ℕ} {cp : CompParams} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (h : ∃ U V N, 0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧ cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧ n_win < maxTailItems N ∧ c_raw ≤ N ∧
      compDTAt metaBase U w N s.mem (c_raw % maxTailItems N) < maxTailItems N ∧
      compTDAt metaBase U w N s.mem n_win < maxTailItems N) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (do
      let c_rem ← pure (c_raw % cpMaxTail cp)
      let t_rem ← readCompDTGenProg ((cp, metaBase), c_rem)
      let c_last ← readCompTDGenProg ((cp, metaBase), n_win)
      writeCompTDGenProg (((cp, metaBase), t_rem), c_last)
      writeCompDTGenProg (((cp, metaBase), c_last), t_rem))) := by
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hn_lt, _, hdt_lt, htd_lt⟩ := h
  have henv : CompMetaEnv w (mkCompParams U V w N) metaBase s :=
    ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩
  have hc := Nat.mod_lt c_raw (by omega : 0 < maxTailItems N)
  simp only [pure_bind, cpMaxTail_mk]
  refine validHistory_bind_step (validHistory_readCompDTGen ⟨henv, hc⟩) ?_
  rw [clientState_readCompDTGenProg, clientResult_readCompDTGenProg hc]
  refine validHistory_bind_step (validHistory_readCompTDGen ⟨henv, hn_lt⟩) ?_
  rw [clientState_readCompTDGenProg, clientResult_readCompTDGenProg hn_lt]
  exact vh_winGrowPair hwf henv hdt_lt htd_lt

/-- `winShrinkRightGenProg` has a valid memory history under `WinShrinkRightPre`. -/
theorem validHistory_winShrinkRightGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WinShrinkRightPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (winShrinkRightGenProg d)) :=
  match d with | ((_, _), (_, _)) => vh_winShrink hwf h

/-- `winShrinkLeftGenProg` has a valid memory history under `WinShrinkLeftPre`. -/
theorem validHistory_winShrinkLeftGen {w : ℕ} {d : (CompParams × ℕ) × (ℕ × ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : WinShrinkLeftPre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (winShrinkLeftGenProg d)) :=
  match d with | ((_, _), (_, _)) => vh_winShrink hwf h

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
