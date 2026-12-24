/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Hash.Blake3Encoding
public import CslibFrontier.Crypto.Protocols.Hash.Blake3Tree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificates for BLAKE3 Tree Mode

Uniform `ComputableInPolyTime` certificates for BLAKE3 tree-mode evaluation (`chunkOutput`,
`chunkTrace`, `mergeWhileEven`, `finalizeStack`, `treeRootOutputOpt`, `subtreeOutputOpt`) over
structured query records and the canonical encodings in `Blake3Encoding`.

*Encoding convention (unary numeric fields):* `encChunkEvalReq`, `encChunkTraceReq`,
`encSubtreeEvalReq`, `encMergeReq`, `encFinalizeReq`, and `encOutput` encode the numeric fields
`idx`, `base`, `total`, `counter`, and `blockLen` in unary (`encUnary`). Consequently, the five
standalone certificates `computableInPolyTime_chunkOutput`, `computableInPolyTime_chunkTrace`,
`computableInPolyTime_mergeWhileEven`, `computableInPolyTime_finalizeStack`, and
`computableInPolyTime_subtreeOutputOpt` certify pseudo-polynomial time in those numeric values
(polynomial in unary `idx`/`base`/`total`/`counter`, not in their binary bit-lengths). In contrast,
`computableInPolyTime_treeRootOutputOpt` starts at chunk offset `0`, so all internal chunk counters
are bounded by the dense `chunks` list length (with `blockLen` encoded in unary per block).

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 1.1–1.3, 2.4, 3.1, 4.1–4.3, and 5.1.
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto.Protocols.Hash Cslib.Crypto.Protocols.Hash.Blake3Tree Turing.MultiTapeTM

/-! ### Total `Option`-returning wrappers and structured request records -/

/-- Total `Option`-returning wrapper around `Blake3Tree.treeRootOutput` (`none` on `[]`). -/
@[expose] def treeRootOutputOpt {CV Block : Type} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (chunks : List (Chunk Block)) :
    Option (Output CV Block) :=
  if h : chunks ≠ [] then some (treeRootOutput compress pairCV key mode chunks h) else none

/-- Total `Option`-returning wrapper around `Blake3Tree.subtreeOutput` (`none` on `[]`). -/
@[expose] def subtreeOutputOpt {CV Block : Type} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (base : ℕ) (chunks : List (Chunk Block)) :
    Option (Output CV Block) :=
  if h : chunks ≠ [] then some (subtreeOutput compress pairCV key mode base chunks h) else none

/-- Total `Option`-returning wrapper around `extractSubtreeCollisionFuel`. -/
@[expose] def extractSubtreeCollisionOpt {CV Block : Type} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block) (key₁ key₂ : CV)
    (mode : Mode) (isRoot : Bool) (chunks₁ chunks₂ : List (Chunk Block)) :
    Option (CompressInput CV Block × CompressInput CV Block) :=
  if h₁ : chunks₁ ≠ [] then
    if h₂ : chunks₂ ≠ [] then
      some (extractSubtreeCollisionFuel compress pairCV key₁ key₂ mode
        (chunks₁.length + chunks₂.length) 0 isRoot chunks₁ h₁ chunks₂ h₂ le_rfl)
    else none
  else none

/-- Total `Option`-returning wrapper around `extractTreeCollision`. -/
@[expose] def extractTreeCollisionOpt {CV Block : Type} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (q₁ q₂ : TreeQuery CV Block) : Option (CompressInput CV Block × CompressInput CV Block) :=
  if h₁ : q₁.chunks ≠ [] then
    if h₂ : q₂.chunks ≠ [] then
      some (extractTreeCollision compress pairCV q₁.key q₁.mode q₁.chunks h₁
        q₂.key q₂.mode q₂.chunks h₂)
    else none
  else none

/-- Structured request for parameterized `chunkOutput` evaluation. -/
structure ChunkEvalReq (Param CV Block : Type) where
  /-- Compression family parameter. -/
  param : Param
  /-- Initial 8-word chaining value. -/
  key : CV
  /-- Chunk index counter. -/
  idx : ℕ
  /-- BLAKE3 hashing mode. -/
  mode : Mode
  /-- Chunk to evaluate. -/
  chunk : Chunk Block

/-- Structure encoding of `ChunkEvalReq` with unary chunk index `idx` (and unary `blockLen` per
block). -/
enc_structure encChunkEvalReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    ChunkEvalReq Param CV Block where
  param : encParam, key : encCV, idx : encUnary, mode : encMode, chunk : (encChunk Block encBlock)

/-- Structured request for parameterized `chunkTrace` evaluation. -/
structure ChunkTraceReq (Param CV Block : Type) where
  /-- Compression family parameter. -/
  param : Param
  /-- Initial 8-word chaining value. -/
  key : CV
  /-- Chunk index counter. -/
  idx : ℕ
  /-- BLAKE3 hashing mode. -/
  mode : Mode
  /-- Whether the chunk is also the root node. -/
  isRoot : Bool
  /-- Chunk to trace. -/
  chunk : Chunk Block

/-- Structure encoding of `ChunkTraceReq` with unary chunk index `idx` (and unary `blockLen` per
block). -/
enc_structure encChunkTraceReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    ChunkTraceReq Param CV Block where
  param : encParam, key : encCV, idx : encUnary, mode : encMode, isRoot : encBool,
  chunk : (encChunk Block encBlock)

/-- Structured request for parameterized `treeRootOutputOpt` evaluation. -/
structure TreeEvalReq (Param CV Block : Type) where
  /-- Compression family parameter. -/
  param : Param
  /-- Initial 8-word chaining value. -/
  key : CV
  /-- BLAKE3 hashing mode. -/
  mode : Mode
  /-- Sequence of chunks. -/
  chunks : List (Chunk Block)

/-- Structure encoding of `TreeEvalReq` (with unary `blockLen` per block). -/
enc_structure encTreeEvalReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    TreeEvalReq Param CV Block where
  param : encParam, key : encCV, mode : encMode, chunks : (encChunks encBlock)

/-- Structured request for parameterized `subtreeOutputOpt` evaluation at chunk offset `base`. -/
structure SubtreeEvalReq (Param CV Block : Type) where
  /-- Compression family parameter. -/
  param : Param
  /-- Initial 8-word chaining value. -/
  key : CV
  /-- BLAKE3 hashing mode. -/
  mode : Mode
  /-- Starting chunk index offset. -/
  base : ℕ
  /-- Sequence of chunks. -/
  chunks : List (Chunk Block)

/-- Structure encoding of `SubtreeEvalReq` with unary starting chunk offset `base` (and unary
`blockLen` per block). -/
enc_structure encSubtreeEvalReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    SubtreeEvalReq Param CV Block where
  param : encParam, key : encCV, mode : encMode, base : encUnary, chunks : (encChunks encBlock)

/-- Structured request for parameterized `mergeWhileEven` CV-stack merging. -/
structure MergeReq (Param CV : Type) where
  /-- Compression family parameter. -/
  param : Param
  /-- Initial 8-word chaining value. -/
  key : CV
  /-- BLAKE3 hashing mode. -/
  mode : Mode
  /-- Completed chunk count driving trailing-zero parent merges. -/
  total : ℕ
  /-- Newly computed chaining value to push and merge. -/
  cv : CV
  /-- Active subtree CV stack (most recent subtree first). -/
  stack : List CV

/-- Structure encoding of `MergeReq` with unary completed chunk count `total`. -/
enc_structure encMergeReq (Param : Type) (CV : Type) (encParam : Param ↪ List Bool)
    (encCV : CV ↪ List Bool) : MergeReq Param CV where
  param : encParam, key : encCV, mode : encMode, total : encUnary, cv : encCV,
  stack : (encList encCV)

/-- Structured request for parameterized `finalizeStack` CV-stack finalization. -/
structure FinalizeReq (Param CV Block : Type) where
  /-- Compression family parameter. -/
  param : Param
  /-- Initial 8-word chaining value. -/
  key : CV
  /-- BLAKE3 hashing mode. -/
  mode : Mode
  /-- Rightmost pending `Output` node to fold upward. -/
  out : Output CV Block
  /-- Remaining left-subtree CV stack to fold into parent nodes. -/
  stack : List CV

/-- Structure encoding of `FinalizeReq` with unary `counter` and `blockLen` in `out`
(`encOutput`). -/
enc_structure encFinalizeReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    FinalizeReq Param CV Block where
  param : encParam, key : encCV, mode : encMode, out : (encOutput CV Block encCV encBlock),
  stack : (encList encCV)

/-! ### Private fold parameter/state records and shift reduction -/

private structure ChunkPar (Param : Type) where
  param : Param
  idx : ℕ
  mode : Mode

private enc_structure encChunkPar (Param : Type) (encParam : Param ↪ List Bool) :
    ChunkPar Param where
  param : encParam, idx : encUnary, mode : encMode

private structure ChunkAcc (CV Block : Type) where
  cv : CV
  cur : BlockInput Block

private enc_structure encChunkAcc (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : ChunkAcc CV Block where
  cv : encCV, cur : (encBlockInput Block encBlock)

private structure TraceAcc (CV Block : Type) where
  cv : CV
  cur : BlockInput Block
  trace : List (CompressInput CV Block)

private enc_structure encTraceAcc (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : TraceAcc CV Block where
  cv : encCV, cur : (encBlockInput Block encBlock),
  trace : (encList (encCompressInput CV Block encCV encBlock))

private structure TreePar (Param CV : Type) where
  param : Param
  key : CV
  mode : Mode

private enc_structure encTreePar (Param : Type) (CV : Type) (encParam : Param ↪ List Bool)
    (encCV : CV ↪ List Bool) : TreePar Param CV where
  param : encParam, key : encCV, mode : encMode

private structure MergeState (CV : Type) where
  total : ℕ
  cv : CV
  stack : List CV

private enc_structure encMergeState (CV : Type) (encCV : CV ↪ List Bool) : MergeState CV where
  total : encUnary, cv : encCV, stack : (encList encCV)

private structure StreamState (CV Block : Type) where
  idx : ℕ
  stack : List CV
  cur : Chunk Block

private enc_structure encStreamState (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : StreamState CV Block where
  idx : encUnary, stack : (encList encCV), cur : (encChunk Block encBlock)

private structure StreamReq (Param CV Block : Type) where
  param : Param
  key : CV
  mode : Mode
  first : Chunk Block
  rest : List (Chunk Block)

private enc_structure encStreamReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    StreamReq Param CV Block where
  param : encParam, key : encCV, mode : encMode, first : (encChunk Block encBlock),
  rest : (encChunks encBlock)

private def shiftCompress {CV Block : Type} (base : ℕ) (compress : CompressInput CV Block → CV)
    (inp : CompressInput CV Block) : CV :=
  compress { inp with counter := if inp.flags &&& flagParent = 0#32 then inp.counter + base else
    inp.counter }

private theorem flagParent_and_mode_eq_zero (m : Mode) : m.flag &&& flagParent = 0#32 := by
  cases m <;> decide

private theorem chunkEnd_and_parent_eq_zero (m : Mode) :
    (flagChunkEnd ||| m.flag) &&& flagParent = 0#32 := by
  cases m <;> decide

private theorem chunkStart_and_parent_eq_zero (m : Mode) :
    (flagChunkStart ||| m.flag) &&& flagParent = 0#32 := by
  cases m <;> decide

private theorem chunkStartEnd_and_parent_eq_zero (m : Mode) :
    (flagChunkStart ||| flagChunkEnd ||| m.flag) &&& flagParent = 0#32 := by
  cases m <;> decide

private theorem parent_flag_and_parent_ne_zero (m : Mode) :
    (flagParent ||| m.flag) &&& flagParent ≠ 0#32 := by
  cases m <;> decide

private theorem chunkTail_shift {CV Block : Type} (compress : CompressInput CV Block → CV)
    (base idx : ℕ) (mode : Mode) :
    ∀ (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block)),
      (chunkTail (shiftCompress base compress) idx mode cv cur rest).chainingValue
          (shiftCompress base compress) =
        (chunkTail compress (idx + base) mode cv cur rest).chainingValue compress
  | cv, cur, [] => by
    simp only [chunkTail, Output.chainingValue, Output.toInput, shiftCompress,
      chunkEnd_and_parent_eq_zero, ↓reduceIte]
  | cv, cur, next :: more => by
    simp only [chunkTail, shiftCompress, flagParent_and_mode_eq_zero, ↓reduceIte]
    exact chunkTail_shift compress base idx mode _ next more

private theorem chunkOutput_shift_cv {CV Block : Type} (compress : CompressInput CV Block → CV)
    (key : CV) (base idx : ℕ) (mode : Mode) (c : Chunk Block) :
    (chunkOutput (shiftCompress base compress) key idx mode c).chainingValue
        (shiftCompress base compress) =
      (chunkOutput compress key (idx + base) mode c).chainingValue compress := by
  cases h : c.rest with
  | nil =>
    simp only [chunkOutput, h, Output.chainingValue, Output.toInput, shiftCompress,
      chunkStartEnd_and_parent_eq_zero, ↓reduceIte]
  | cons next more =>
    simp only [chunkOutput, h, shiftCompress, chunkStart_and_parent_eq_zero, ↓reduceIte]
    exact chunkTail_shift compress base idx mode _ next more

private theorem subtreeOutput_shift {CV Block : Type} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (base : ℕ) (key : CV) (mode : Mode) :
    ∀ (k : ℕ) (cs : List (Chunk Block)) (hne : cs ≠ []),
      (subtreeOutput (shiftCompress base compress) pairCV key mode k cs hne).chainingValue
          (shiftCompress base compress) =
        (subtreeOutput compress pairCV key mode (k + base) cs hne).chainingValue compress ∧
      (2 ≤ cs.length →
        subtreeOutput (shiftCompress base compress) pairCV key mode k cs hne =
          subtreeOutput compress pairCV key mode (k + base) cs hne)
  | k, cs, hne => by
    by_cases hlen : cs.length ≤ 1
    · obtain ⟨c, rfl⟩ :=
        List.length_eq_one_iff.mp (Nat.le_antisymm hlen (List.length_pos_of_ne_nil hne))
      exact ⟨by simpa only [subtreeOutput_singleton] using
        chunkOutput_shift_cv compress key base k mode c, fun h => absurd h (by simp)⟩
    · have hge : 2 ≤ cs.length := by omega
      have hlt := largestPowerOfTwoLt_lt (by omega : 1 ≤ cs.length)
      have hpos := largestPowerOfTwoLt_pos hge
      have hlne : cs.take (largestPowerOfTwoLt cs.length) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this; omega
      have hrne : cs.drop (largestPowerOfTwoLt cs.length) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at this; omega
      have hL := (subtreeOutput_shift compress pairCV base key mode k _ hlne).1
      have hR := (subtreeOutput_shift compress pairCV base key mode
        (k + largestPowerOfTwoLt cs.length) _ hrne).1
      have heq : subtreeOutput (shiftCompress base compress) pairCV key mode k cs hne =
          subtreeOutput compress pairCV key mode (k + base) cs hne := by
        rw [subtreeOutput_of_two_le _ _ _ _ _ hge hne hlne hrne,
            subtreeOutput_of_two_le _ _ _ _ _ hge hne hlne hrne,
            hL, show k + base + largestPowerOfTwoLt cs.length =
              k + largestPowerOfTwoLt cs.length + base by omega, hR]
      refine ⟨?_, fun _ => heq⟩
      rw [heq, subtreeOutput_of_two_le _ _ _ _ _ hge hne hlne hrne]
      simp only [Output.chainingValue, Output.toInput, parentOutput, shiftCompress,
        parent_flag_and_parent_ne_zero, ↓reduceIte]
termination_by _ cs _ => cs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

private theorem subtreeOutput_eq_treeRootOutput_shift {CV Block : Type}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (base : ℕ) (key : CV) (mode : Mode) {cs : List (Chunk Block)} (hne : cs ≠ [])
    (hge : 2 ≤ cs.length) :
    subtreeOutput compress pairCV key mode base cs hne =
      treeRootOutput (shiftCompress base compress) pairCV key mode cs hne := by
  simpa only [treeRootOutput, Nat.zero_add] using
    ((subtreeOutput_shift compress pairCV base key mode 0 cs hne).2 hge).symm

/-! ### Polynomial-time certificates for BLAKE3 primitives -/

private local instance : Finite Mode := Finite.of_equiv (Bool × Bool) modeEquivBoolProd.symm

@[local fun_prop]
private theorem computableInPolyTime_modeFlag :
    ComputableInPolyTime Mode.flag encMode (encBitVec 32) :=
  ComputableInPolyTime.of_finite _

private theorem encCompressInput_length_le {CV Block : Type} {encCV : CV ↪ List Bool}
    {encBlock : Block ↪ List Bool} (inp : CompressInput CV Block) :
    (encCompressInput CV Block encCV encBlock inp).length ≤
      2 * (encCV inp.cv).length + 2 * (encBlock inp.block).length +
        2 * inp.counter + 2 * inp.blockLen + 40 := by
  have hbv := length_encBitVec 32 inp.flags
  simp only [encCompressInput_apply, encCompressInputFields]
  enc_len

private theorem foldl_replicate_fixed {α : Type*} (step : α → Unit → α) (st : α)
    (h : step st () = st) : ∀ j, (List.replicate j ()).foldl step st = st
  | 0 => rfl
  | j + 1 => by simp only [List.replicate_succ, List.foldl_cons, h, foldl_replicate_fixed step st h]

section WithCompress

variable {Param CV Block : Type} {encParam : Param ↪ List Bool}
  {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
  {compress : Param → CompressInput CV Block → CV} {pairCV : Param → CV → CV → Block}
  {cvBound : Param → ℕ}
  (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
    (encParamCompress encParam encCV encBlock) encCV)
  (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
    (encParamPairCV encParam encCV) encBlock)
  (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
  (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d)

private theorem chunkTail_eq_foldl (c : CompressInput CV Block → CV) (idx : ℕ) (m : Mode)
    (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block)) :
    let res := rest.foldl (fun (acc : ChunkAcc CV Block) next =>
      ⟨c ⟨acc.cv, acc.cur.block, idx, acc.cur.blockLen, m.flag⟩, next⟩) ⟨cv, cur⟩
    chunkTail c idx m cv cur rest =
      ⟨res.cv, res.cur.block, idx, res.cur.blockLen, flagChunkEnd ||| m.flag⟩ := by
  induction rest generalizing cv cur with
  | nil => rfl
  | cons next more ih => exact ih _ next

private theorem chunkTraceTail_eq_foldl (c : CompressInput CV Block → CV) (idx ec : ℕ) (m : Mode)
    (ef : BitVec 32) (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block))
    (acc : List (CompressInput CV Block)) :
    let r := rest.foldl (fun (st : TraceAcc CV Block) next =>
      let inp : CompressInput CV Block := ⟨st.cv, st.cur.block, idx, st.cur.blockLen, m.flag⟩
      ⟨c inp, next, inp :: st.trace⟩) ⟨cv, cur, acc⟩
    chunkTraceTail c idx ec m ef cv cur rest acc =
      ⟨r.cv, r.cur.block, ec, r.cur.blockLen, ef⟩ :: r.trace := by
  induction rest generalizing cv cur acc with
  | nil => rfl
  | cons next more ih => exact ih _ next _

private def mergeStep (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) (st : MergeState CV) (_ : Unit) : MergeState CV :=
  if 0 < st.total ∧ st.total % 2 = 0 then
    match st.stack.head? with
    | none => ⟨0, st.cv, []⟩
    | some leftCV =>
      ⟨st.total / 2, (parentOutput p key m leftCV st.cv).chainingValue c, st.stack.tail⟩
  else st

private theorem mergeWhileEven_eq_foldl (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) :
    ∀ k tot cv stk, stk.length ≤ k →
      let r := (List.replicate k ()).foldl (mergeStep c p key m) ⟨tot, cv, stk⟩
      r.cv :: r.stack = mergeWhileEven c p key m tot cv stk
  | 0, tot, cv, stk, hle => by
    obtain rfl : stk = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases tot with
    | zero => rfl
    | succ _ => simp only [List.replicate_zero, List.foldl_nil, mergeWhileEven]; split_ifs <;> rfl
  | k + 1, 0, cv, stk, _ => by
    rw [foldl_replicate_fixed _ _ (by simp [mergeStep]), mergeWhileEven.eq_def]
  | k + 1, tot + 1, cv, stk, hle => by
    simp only [List.replicate_succ, List.foldl_cons, mergeStep]
    rw [mergeWhileEven.eq_def]
    by_cases hev : (tot + 1) % 2 = 0
    · simp only [Nat.zero_lt_succ, hev, and_self, ↓reduceIte]
      cases stk with
      | nil =>
        rw [foldl_replicate_fixed _ _ (by simp [mergeStep])]
        rfl
      | cons leftCV rest =>
        exact mergeWhileEven_eq_foldl c p key m k ((tot + 1) / 2) _ rest (by simp at hle; omega)
    · simp only [Nat.zero_lt_succ, hev, and_false, ↓reduceIte]
      rw [foldl_replicate_fixed _ _ (by simp [mergeStep, hev])]

private theorem finalizeStack_eq_foldl (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) (out : Output CV Block) (stk : List CV) :
    stk.foldl (fun o l => parentOutput p key m l (o.chainingValue c)) out =
      finalizeStack c p key m out stk := by
  induction stk generalizing out with
  | nil => rfl
  | cons _ _ ih => exact ih _

private def streamStep (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) (st : StreamState CV Block) (next : Chunk Block) :
    StreamState CV Block :=
  ⟨st.idx + 1, mergeWhileEven c p key m (st.idx + 1)
    ((chunkOutput c key st.idx m st.cur).chainingValue c) st.stack, next⟩

private theorem streamLoop_eq_foldl (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key : CV) (m : Mode) (idx : ℕ) (stk : List CV) (cur : Chunk Block)
    (rest : List (Chunk Block)) :
    let r := rest.foldl (streamStep c p key m) ⟨idx, stk, cur⟩
    finalizeStack c p key m (chunkOutput c key r.idx m r.cur) r.stack =
      streamLoop c p key m idx stk cur rest := by
  induction rest generalizing idx stk cur with
  | nil => rfl
  | cons next more ih => exact ih _ _ next

include hCompress hCVBound hCVLen
open ComputableInPolyTime

omit hCompress hCVBound hCVLen in
private theorem cvBound_le_poly {cB dB n : ℕ} {d : Param}
    (hBpoly : ∀ a : Param, (encUnary (cvBound a)).length ≤ cB * ((encParam a).length + 1) ^ dB)
    (hd : (encParam d).length ≤ n) : cvBound d ≤ cB * (n + 1) ^ dB :=
  (show cvBound d ≤ cB * ((encParam d).length + 1) ^ dB by
    simpa only [encUnary_apply, List.length_replicate] using hBpoly d).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

omit hCompress hCVBound hCVLen in
private theorem blockInput_mem_len_le {c : Chunk Block} {cur : BlockInput Block}
    (h : cur = c.first ∨ cur ∈ c.rest) :
    (encBlockInput Block encBlock cur).length ≤ (encChunk Block encBlock c).length := by
  rcases h with rfl | hm
  · enc_len [encChunk_apply, encChunkFields]
  · exact (SizedListEncoding.length_elem_le (encA := encBlockInput Block encBlock)
      (encL := encList (encBlockInput Block encBlock)) c.rest cur hm).trans
      (by enc_len [encChunk_apply, encChunkFields])

omit hCompress hCVBound hCVLen in
private theorem chunkFirstInput_poly :
    ComputableInPolyTime
      (fun r : ChunkEvalReq Param CV Block =>
        (⟨r.key, r.chunk.first.block, r.idx, r.chunk.first.blockLen,
          flagChunkStart ||| r.mode.flag⟩ : CompressInput CV Block))
      (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encCompressInput CV Block encCV encBlock) := by
  polytime

omit hCVBound hCVLen in
private theorem chunkFirstCompress_poly :
    ComputableInPolyTime
      (fun r : ChunkEvalReq Param CV Block =>
        compress r.param ⟨r.key, r.chunk.first.block, r.idx, r.chunk.first.blockLen,
          flagChunkStart ||| r.mode.flag⟩)
      (encChunkEvalReq Param CV Block encParam encCV encBlock) encCV := by
  have _ := hCompress
  polytime

private theorem chunkOutput_foldl_poly :
    let step : ChunkPar Param → ChunkAcc CV Block → BlockInput Block → ChunkAcc CV Block :=
      fun par acc next =>
        ⟨compress par.param ⟨acc.cv, acc.cur.block, par.idx, acc.cur.blockLen, par.mode.flag⟩, next⟩
    ComputableInPolyTime
      (fun r : ChunkEvalReq Param CV Block =>
        match r.chunk.rest with
        | [] => (⟨r.key, r.chunk.first⟩ : ChunkAcc CV Block)
        | next :: more => more.foldl (step ⟨r.param, r.idx, r.mode⟩)
            ⟨compress r.param ⟨r.key, r.chunk.first.block, r.idx, r.chunk.first.blockLen,
              flagChunkStart ||| r.mode.flag⟩, next⟩)
      (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encChunkAcc CV Block encCV encBlock) := by
  intro step
  let encIn := encChunkEvalReq Param CV Block encParam encCV encBlock
  let fc (r : ChunkEvalReq Param CV Block) : CV :=
    compress r.param ⟨r.key, r.chunk.first.block, r.idx, r.chunk.first.blockLen,
      flagChunkStart ||| r.mode.flag⟩
  have _ := hCompress
  have _ : ComputableInPolyTime fc encIn encCV := chunkFirstCompress_poly hCompress
  have _ : ComputableInPolyTime (fun r : ChunkEvalReq Param CV Block =>
      r.chunk.rest.headD r.chunk.first) encIn (encBlockInput Block encBlock) :=
    listHeadDWithInput (by polytime) (by polytime)
  obtain ⟨cB, dB, hBpoly⟩ := hCVBound.polyBounded_length.exists_le
  have hinit : ComputableInPolyTime (fun r : ChunkEvalReq Param CV Block =>
      match r.chunk.rest with
      | [] => (⟨r.key, r.chunk.first⟩ : ChunkAcc CV Block)
      | next :: _ => ⟨fc r, next⟩) encIn (encChunkAcc CV Block encCV encBlock) :=
    (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun r : ChunkEvalReq Param CV Block =>
        r.chunk.rest.isEmpty) encIn encBool)
      (by polytime : ComputableInPolyTime (fun r : ChunkEvalReq Param CV Block =>
        (⟨r.key, r.chunk.first⟩ : ChunkAcc CV Block)) encIn (encChunkAcc CV Block encCV encBlock))
      (by polytime : ComputableInPolyTime (fun r : ChunkEvalReq Param CV Block =>
        (⟨fc r, r.chunk.rest.headD r.chunk.first⟩ : ChunkAcc CV Block))
        encIn (encChunkAcc CV Block encCV encBlock))).of_enc_eq fun r => by
    cases r.chunk.rest <;> rfl
  exact (foldlWith_inv (encA := encBlockInput Block encBlock)
    (encL := encList (encBlockInput Block encBlock))
    (par := fun r : ChunkEvalReq Param CV Block => (⟨r.param, r.idx, r.mode⟩ : ChunkPar Param))
    (list := fun r : ChunkEvalReq Param CV Block => r.chunk.rest.tail)
    (step := step) (by polytime) (by polytime) hinit (by dsimp only [step]; polytime)
    (inv := fun r acc => (encCV acc.cv).length ≤ max (encCV r.key).length (cvBound r.param) ∧
      (acc.cur = r.chunk.first ∨ acc.cur ∈ r.chunk.rest))
    (fun r => by
      cases r.chunk.rest
      · exact ⟨Nat.le_max_left _ _, Or.inl rfl⟩
      · exact ⟨(hCVLen r.param _).trans (Nat.le_max_right _ _), Or.inr List.mem_cons_self⟩)
    (fun r _ _ ha _ =>
      ⟨(hCVLen r.param _).trans (Nat.le_max_right _ _), Or.inr (List.mem_of_mem_tail ha)⟩)
    (size := fun r =>
      2 * ((encIn r).length + cB * ((encIn r).length + 1) ^ dB) + (encIn r).length + 2)
    (by growth_poly) fun r ⟨cv, cur⟩ ⟨h1, h2⟩ => by
      dsimp only at h1 h2
      have hcb := cvBound_le_poly hBpoly (by enc_len [encIn, encChunkEvalReq_apply,
        encChunkEvalReqFields] : (encParam r.param).length ≤ (encIn r).length)
      have hk : (encCV r.key).length ≤ (encIn r).length := by
        enc_len [encIn, encChunkEvalReq_apply, encChunkEvalReqFields]
      have hb2 : (encBlockInput Block encBlock cur).length ≤ (encIn r).length :=
        (blockInput_mem_len_le h2).trans (by enc_len [encIn, encChunkEvalReq_apply,
          encChunkEvalReqFields])
      enc_len [encChunkAcc_apply, encChunkAccFields]).of_enc_eq fun r => by
    cases r.chunk.rest <;> rfl

/-- Pseudo-polynomial-time certificate for `chunkOutput` with unary chunk index `idx` (and unary
`blockLen`/`counter` in input and `encOutput`). -/
theorem computableInPolyTime_chunkOutput :
    ComputableInPolyTime
      (fun r : ChunkEvalReq Param CV Block =>
        chunkOutput (compress r.param) r.key r.idx r.mode r.chunk)
      (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encOutput CV Block encCV encBlock) := by
  have _ := chunkOutput_foldl_poly hCompress hCVBound hCVLen
  exact (by polytime : ComputableInPolyTime (fun r : ChunkEvalReq Param CV Block =>
      let res : ChunkAcc CV Block := match r.chunk.rest with
        | [] => ⟨r.key, r.chunk.first⟩
        | next :: more => more.foldl (fun acc next =>
            ⟨compress r.param ⟨acc.cv, acc.cur.block, r.idx, acc.cur.blockLen, r.mode.flag⟩, next⟩)
            ⟨compress r.param ⟨r.key, r.chunk.first.block, r.idx, r.chunk.first.blockLen,
              flagChunkStart ||| r.mode.flag⟩, next⟩
      (⟨res.cv, res.cur.block, r.idx, res.cur.blockLen,
        if r.chunk.rest.isEmpty then flagChunkStart ||| flagChunkEnd ||| r.mode.flag
        else flagChunkEnd ||| r.mode.flag⟩ : Output CV Block))
      (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encOutput CV Block encCV encBlock)).of_enc_eq fun ⟨d, key, idx, mode, ⟨first, rest⟩⟩ => by
    cases rest with
    | nil => rfl
    | cons next more =>
      simpa only [chunkOutput, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] using
        congrArg (encOutput CV Block encCV encBlock)
          (chunkTail_eq_foldl (compress d) idx mode _ next more)

omit hCompress hCVBound hCVLen in
private theorem chunkTrace_entry_len {r : ChunkEvalReq Param CV Block}
    {cv : CV} {cur : BlockInput Block} {fl : BitVec 32} {cB dB : ℕ}
    (hcb : cvBound r.param ≤
      cB * ((encChunkEvalReq Param CV Block encParam encCV encBlock r).length + 1) ^ dB)
    (hcv : (encCV cv).length ≤ max (encCV r.key).length (cvBound r.param))
    (hcur : cur = r.chunk.first ∨ cur ∈ r.chunk.rest) :
    let n := (encChunkEvalReq Param CV Block encParam encCV encBlock r).length
    (encCompressInput CV Block encCV encBlock ⟨cv, cur.block, r.idx, cur.blockLen, fl⟩).length ≤
      2 * (n + cB * (n + 1) ^ dB) + 6 * n + 40 := by
  intro n
  have h1 : (encCV r.key).length ≤ n := by
    enc_len [n, encChunkEvalReq_apply, encChunkEvalReqFields]
  have h2 : r.idx ≤ n := by enc_len [n, encChunkEvalReq_apply, encChunkEvalReqFields]
  have h3 : (encBlockInput Block encBlock cur).length ≤ n :=
    (blockInput_mem_len_le hcur).trans
      (by enc_len [n, encChunkEvalReq_apply, encChunkEvalReqFields])
  have hblk : (encBlock cur.block).length + cur.blockLen ≤ n := by
    have : (encBlock cur.block).length + cur.blockLen ≤
        (encBlockInput Block encBlock cur).length := by
      enc_len [encBlockInput_apply, encBlockInputFields]
    omega
  dsimp only [n] at h1 h2 h3 hblk ⊢
  exact (encCompressInput_length_le _).trans (by dsimp only; omega)

private theorem chunkTrace_foldl_poly :
    let step : ChunkPar Param → TraceAcc CV Block → BlockInput Block → TraceAcc CV Block :=
      fun par acc next =>
        let inp : CompressInput CV Block :=
          ⟨acc.cv, acc.cur.block, par.idx, acc.cur.blockLen, par.mode.flag⟩
        ⟨compress par.param inp, next, inp :: acc.trace⟩
    ComputableInPolyTime
      (fun r : ChunkEvalReq Param CV Block =>
        match r.chunk.rest with
        | [] => (⟨r.key, r.chunk.first, []⟩ : TraceAcc CV Block)
        | next :: more =>
          let inp₀ : CompressInput CV Block := ⟨r.key, r.chunk.first.block, r.idx,
            r.chunk.first.blockLen, flagChunkStart ||| r.mode.flag⟩
          more.foldl (step ⟨r.param, r.idx, r.mode⟩) ⟨compress r.param inp₀, next, [inp₀]⟩)
      (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encTraceAcc CV Block encCV encBlock) := by
  intro step
  let encIn := encChunkEvalReq Param CV Block encParam encCV encBlock
  let encBI := encBlockInput Block encBlock
  let inp0 (r : ChunkEvalReq Param CV Block) : CompressInput CV Block :=
    ⟨r.key, r.chunk.first.block, r.idx, r.chunk.first.blockLen, flagChunkStart ||| r.mode.flag⟩
  let fc (r : ChunkEvalReq Param CV Block) : CV := compress r.param (inp0 r)
  have _ : ComputableInPolyTime inp0 encIn _ := chunkFirstInput_poly
  have _ := hCompress
  have _ : ComputableInPolyTime fc encIn encCV := chunkFirstCompress_poly hCompress
  have _ : ComputableInPolyTime (fun r : ChunkEvalReq Param CV Block =>
      r.chunk.rest.headD r.chunk.first) encIn encBI :=
    listHeadDWithInput (by polytime) (by polytime)
  obtain ⟨cB, dB, hBpoly⟩ := hCVBound.polyBounded_length.exists_le
  let elemB (r : ChunkEvalReq Param CV Block) : ℕ :=
    2 * ((encIn r).length + cB * ((encIn r).length + 1) ^ dB) + 6 * (encIn r).length + 40
  have hcb (r : ChunkEvalReq Param CV Block) := cvBound_le_poly hBpoly
    (by enc_len [encIn, encChunkEvalReq_apply, encChunkEvalReqFields] :
      (encParam r.param).length ≤ (encIn r).length)
  exact ((foldlWith_spec (encA := encBI) (encL := encList encBI)
    (par := fun r : ChunkEvalReq Param CV Block => (⟨r.param, r.idx, r.mode⟩ : ChunkPar Param))
    (list := fun r : ChunkEvalReq Param CV Block => r.chunk.rest.tail) (step := step)
    (init := fun r : ChunkEvalReq Param CV Block =>
      if r.chunk.rest.isEmpty then (⟨r.key, r.chunk.first, []⟩ : TraceAcc CV Block)
      else ⟨fc r, r.chunk.rest.headD r.chunk.first, [inp0 r]⟩)
    (by polytime) (by polytime) (by polytime) (by dsimp only [step]; polytime)
    (invariant := fun r pre acc =>
      (encCV acc.cv).length ≤ max (encCV r.key).length (cvBound r.param) ∧
      (acc.cur = r.chunk.first ∨ acc.cur ∈ r.chunk.rest) ∧ acc.trace.length ≤ pre.length + 1 ∧
      ∀ inp ∈ acc.trace, (encCompressInput CV Block encCV encBlock inp).length ≤ elemB r)
    (fun r => by
      cases r.chunk.rest with
      | nil => exact ⟨Nat.le_max_left _ _, Or.inl rfl, by simp, fun _ hm => by simp at hm⟩
      | cons _ _ =>
        exact ⟨(hCVLen r.param _).trans (Nat.le_max_right _ _), Or.inr List.mem_cons_self, by simp,
          fun inp h => (List.mem_singleton.mp h) ▸ chunkTrace_entry_len (hcb r)
            (Nat.le_max_left _ _) (Or.inl rfl)⟩)
    (fun r _ _ _ hpre ⟨hcv, hcur, _, hall⟩ => by
      dsimp only [step]
      exact ⟨(hCVLen r.param _).trans (Nat.le_max_right _ _),
        Or.inr (List.mem_of_mem_tail (hpre.subset (by simp))), by simp; omega,
        fun inp h => (List.mem_cons.mp h).elim
          (fun he => he ▸ chunkTrace_entry_len (hcb r) hcv hcur) (hall inp)⟩)
    (size := fun r => 2 * ((encIn r).length + cB * ((encIn r).length + 1) ^ dB) +
      2 * (encIn r).length + ((encIn r).length + 1) * (2 * elemB r + 1) + 8)
    (by dsimp only [elemB]; growth_poly) fun r pre ⟨cv, cur, tr⟩ hpre ⟨hcv, hcur, hlen, hall⟩ => by
      dsimp only at hcv hcur hlen hall
      have hcb' := hcb r
      have hcurLen := blockInput_mem_len_le (encBlock := encBlock) hcur
      have hfld : (encCV r.key).length + (encChunk Block encBlock r.chunk).length ≤
          (encIn r).length := by enc_len [encIn, encChunkEvalReq_apply, encChunkEvalReqFields]
      have hpreLen : pre.length ≤ (encChunk Block encBlock r.chunk).length :=
        ((List.IsPrefix.length_le hpre).trans (by simp)).trans
          ((Turing.MultiTapeTM.length_le_length_encList encBI r.chunk.rest).trans
            (by enc_len [encBI, encChunk_apply, encChunkFields]))
      have hlistLen := length_encList_le_mul (encCompressInput CV Block encCV encBlock)
        (by omega : tr.length ≤ (encIn r).length + 1) hall
      enc_len [encTraceAcc_apply, encTraceAccFields]).1).of_enc_eq fun r => by
    cases r.chunk.rest <;> rfl

/-- Pseudo-polynomial-time certificate for `chunkTrace` with unary chunk index `idx` (and unary
`blockLen`/`counter` in input and trace entries). -/
theorem computableInPolyTime_chunkTrace :
    ComputableInPolyTime
      (fun r : ChunkTraceReq Param CV Block =>
        chunkTrace (compress r.param) r.key r.idx r.mode r.isRoot r.chunk)
      (encChunkTraceReq Param CV Block encParam encCV encBlock)
      (encList (encCompressInput CV Block encCV encBlock)) := by
  let fold (r : ChunkEvalReq Param CV Block) : TraceAcc CV Block := match r.chunk.rest with
    | [] => ⟨r.key, r.chunk.first, []⟩
    | next :: more =>
      let inp₀ : CompressInput CV Block := ⟨r.key, r.chunk.first.block, r.idx,
        r.chunk.first.blockLen, flagChunkStart ||| r.mode.flag⟩
      more.foldl (fun st next =>
        let inp : CompressInput CV Block :=
          ⟨st.cv, st.cur.block, r.idx, st.cur.blockLen, r.mode.flag⟩
        ⟨compress r.param inp, next, inp :: st.trace⟩) ⟨compress r.param inp₀, next, [inp₀]⟩
  have _ : ComputableInPolyTime fold (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encTraceAcc CV Block encCV encBlock) := chunkTrace_foldl_poly hCompress hCVBound hCVLen
  exact (by polytime : ComputableInPolyTime (fun r : ChunkTraceReq Param CV Block =>
      let acc := fold ⟨r.param, r.key, r.idx, r.mode, r.chunk⟩
      let ec := if r.isRoot then 0 else r.idx
      let fl := if r.chunk.rest.isEmpty then
          flagChunkStart |||
            (flagChunkEnd ||| r.mode.flag ||| (if r.isRoot then flagRoot else 0#32))
        else flagChunkEnd ||| r.mode.flag ||| (if r.isRoot then flagRoot else 0#32)
      (⟨acc.cv, acc.cur.block, ec, acc.cur.blockLen, fl⟩ : CompressInput CV Block) :: acc.trace)
      (encChunkTraceReq Param CV Block encParam encCV encBlock)
      (encList (encCompressInput CV Block encCV encBlock))).of_enc_eq
    fun ⟨d, key, idx, mode, isRoot, ⟨first, rest⟩⟩ => by
      cases rest with
      | nil => rfl
      | cons next more =>
        simpa only [chunkTrace, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fold] using
          congrArg (encList (encCompressInput CV Block encCV encBlock))
            (chunkTraceTail_eq_foldl (compress d) idx _ mode _ _ next more _)

include hPair

omit hCVBound hCVLen in
private theorem computableInPolyTime_mergeStep :
    ComputableInPolyTime
      (fun q : (TreePar Param CV × MergeState CV) × Unit =>
        mergeStep (compress q.1.1.param) (pairCV q.1.1.param) q.1.1.key q.1.1.mode q.1.2 q.2)
      (encProd (encProd (encTreePar Param CV encParam encCV) (encMergeState CV encCV)) encUnit)
      (encMergeState CV encCV) := by
  let encQ :=
    encProd (encProd (encTreePar Param CV encParam encCV) (encMergeState CV encCV)) encUnit
  have _ := hCompress
  have _ := hPair
  have _ : ComputableInPolyTime (List.head? (α := CV)) (encList encCV)
      (encSilentOption encCV) := head? _
  have _ := unary_div' (by polytime : ComputableInPolyTime
    (fun q : (TreePar Param CV × MergeState CV) × Unit => q.1.2.total) encQ encUnary) (.const 2)
  have _ := unary_mod' (by polytime : ComputableInPolyTime
    (fun q : (TreePar Param CV × MergeState CV) × Unit => q.1.2.total) encQ encUnary) (.const 2)
  unfold mergeStep parentOutput Output.chainingValue Output.toInput
  option_match_to_elim
  polytime

/-- Pseudo-polynomial-time certificate for `Blake3Tree.mergeWhileEven` with unary chunk count
`total` (polynomial in unary `total`, not `log total`). -/
theorem computableInPolyTime_mergeWhileEven :
    ComputableInPolyTime
      (fun r : MergeReq Param CV =>
        mergeWhileEven (compress r.param) (pairCV r.param) r.key r.mode r.total r.cv r.stack)
      (encMergeReq Param CV encParam encCV) (encList encCV) := by
  let encIn := encMergeReq Param CV encParam encCV
  obtain ⟨cB, dB, hBpoly⟩ := hCVBound.polyBounded_length.exists_le
  have hfold := foldlWith_inv (encIn := encIn) (encA := encUnit) (encL := encList encUnit)
    (encP := encTreePar Param CV encParam encCV) (encB := encMergeState CV encCV)
    (par := fun r : MergeReq Param CV => ⟨r.param, r.key, r.mode⟩)
    (list := fun r : MergeReq Param CV => List.replicate r.stack.length ())
    (step := fun par st _ =>
      mergeStep (compress par.param) (pairCV par.param) par.key par.mode st ())
    (init := fun r : MergeReq Param CV => ⟨r.total, r.cv, r.stack⟩)
    (by polytime) (by polytime) (by polytime) (computableInPolyTime_mergeStep hCompress hPair)
    (inv := fun r st => st.total ≤ r.total ∧
      (encCV st.cv).length ≤ max (encCV r.cv).length (cvBound r.param) ∧
      (encList encCV st.stack).length ≤ (encList encCV r.stack).length)
    (fun _ => ⟨le_rfl, Nat.le_max_left _ _, le_rfl⟩)
    (fun r st _ _ ⟨h1, h2, h3⟩ => by
      dsimp only [mergeStep]
      split_ifs
      · cases hs : st.stack with
        | nil => exact ⟨Nat.zero_le _, h2, by simp [hs] at h3 ⊢⟩
        | cons l rest => exact ⟨(Nat.div_le_self _ _).trans h1,
            (hCVLen r.param _).trans (Nat.le_max_right _ _),
            (by enc_len : (encList encCV rest).length ≤ _).trans (hs ▸ h3)⟩
      · exact ⟨h1, h2, h3⟩)
    (size := fun r => 5 * (encIn r).length + 2 * (cB * ((encIn r).length + 1) ^ dB) + 6)
    (by growth_poly) fun r ⟨s1, s2, s3⟩ ⟨h1, h2, h3⟩ => by
      have hreq : (encParam r.param).length + r.total + (encCV r.cv).length +
          (encList encCV r.stack).length ≤ (encIn r).length := by
        enc_len [encIn, encMergeReq_apply, encMergeReqFields]
      have hcb := cvBound_le_poly hBpoly (by omega : (encParam r.param).length ≤ (encIn r).length)
      dsimp only at h1 h2 h3
      enc_len [encMergeState_apply, encMergeStateFields]
  exact ((by polytime : ComputableInPolyTime (fun st : MergeState CV => st.cv :: st.stack)
      (encMergeState CV encCV) (encList encCV)).comp hfold).of_enc_eq fun r =>
    congrArg (encList encCV) (mergeWhileEven_eq_foldl _ _ r.key r.mode _ r.total r.cv _ le_rfl).symm

/-- Pseudo-polynomial-time certificate for `Blake3Tree.finalizeStack` with unary `counter` and
`blockLen` in `out` (`encOutput`). -/
theorem computableInPolyTime_finalizeStack :
    ComputableInPolyTime
      (fun r : FinalizeReq Param CV Block =>
        finalizeStack (compress r.param) (pairCV r.param) r.key r.mode r.out r.stack)
      (encFinalizeReq Param CV Block encParam encCV encBlock)
      (encOutput CV Block encCV encBlock) := by
  let encIn := encFinalizeReq Param CV Block encParam encCV encBlock
  have _ := hCompress
  have _ := hPair
  obtain ⟨cB, dB, hBpoly⟩ := hCVBound.polyBounded_length.exists_le
  obtain ⟨cP, dP, hPpoly⟩ := hPair.polyBounded_length.exists_le
  let bCap (r : FinalizeReq Param CV Block) : ℕ :=
    cP * (2 * ((encIn r).length + 2 * ((encIn r).length + cB * ((encIn r).length + 1) ^ dB) + 4) +
      1) ^ dP
  exact (foldlWith_inv (encA := encCV) (encL := encList encCV)
    (step := fun (par : TreePar Param CV) (out : Output CV Block) (l : CV) =>
      parentOutput (pairCV par.param) par.key par.mode l (out.chainingValue (compress par.param)))
    (par := fun r : FinalizeReq Param CV Block => ⟨r.param, r.key, r.mode⟩)
    (list := fun r => r.stack) (init := fun r => r.out)
    (by polytime) (by polytime) (by polytime)
    (by unfold parentOutput Output.chainingValue Output.toInput; polytime)
    (inv := fun r out => out = r.out ∨ (out.inputCV = r.key ∧ out.counter = 0 ∧
      out.blockLen = 64 ∧ (encBlock out.block).length ≤ bCap r))
    (fun _ => Or.inl rfl)
    (fun r out l hl _ => Or.inr ⟨rfl, rfl, rfl, by
      have hreq : (encParam r.param).length + (encList encCV r.stack).length ≤ (encIn r).length :=
        by enc_len [encIn, encFinalizeReq_apply, encFinalizeReqFields]
      have hcb := cvBound_le_poly hBpoly (by omega : (encParam r.param).length ≤ (encIn r).length)
      have hll := (SizedListEncoding.length_elem_le (encA := encCV) (encL := encList encCV)
        r.stack l hl).trans (by omega : (encList encCV r.stack).length ≤ (encIn r).length)
      have hrl := (hCVLen r.param out.toInput).trans hcb
      exact (hPpoly (r.param, l, out.chainingValue (compress r.param))).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by enc_len [Output.chainingValue]) _))⟩)
    (size := fun r => 2 * (encIn r).length + 2 * bCap r + 200) (by dsimp only [bCap]; growth_poly)
    fun r out hinv => by
      rcases hinv with rfl | ⟨hcv, hcnt, hbl, hblk⟩
      · enc_len [encIn, encFinalizeReq_apply, encFinalizeReqFields]
      · have hbv := length_encBitVec 32 out.flags
        have : (encCV out.inputCV).length ≤ (encIn r).length := by
          rw [hcv]; enc_len [encIn, encFinalizeReq_apply, encFinalizeReqFields]
        simp only [encOutput_apply, encOutputFields, hcnt, hbl]
        enc_len).of_enc_eq fun r =>
    congrArg _ (finalizeStack_eq_foldl _ _ r.key r.mode r.out r.stack).symm

omit hCompress hPair hCVBound in
private theorem mergeWhileEven_bounds (d : Param) (key : CV) (mode : Mode) :
    ∀ tot cv stk,
      (mergeWhileEven (compress d) (pairCV d) key mode tot cv stk).length ≤ stk.length + 1 ∧
      ∀ c ∈ mergeWhileEven (compress d) (pairCV d) key mode tot cv stk,
        (encCV c).length ≤ max (encCV cv).length (cvBound d) ∨ c ∈ stk
  | 0, _, _ => ⟨by simp [mergeWhileEven], fun _ hc =>
      (List.mem_cons.mp (by simpa [mergeWhileEven] using hc)).imp
        (fun h => by subst h; exact Nat.le_max_left _ _) id⟩
  | m + 1, _, [] => by
    rw [mergeWhileEven.eq_def]
    dsimp only
    split_ifs <;>
      exact ⟨by simp, fun _ hc => Or.inl ((by simpa using hc : _ = _) ▸ Nat.le_max_left _ _)⟩
  | m + 1, _, l :: r => by
    rw [mergeWhileEven.eq_def]
    dsimp only
    split_ifs
    · obtain ⟨hl, hall⟩ := mergeWhileEven_bounds d key mode ((m + 1) / 2) _ r
      exact ⟨by simp only [List.length_cons]; omega, fun c hc => (hall c hc).imp
        (fun hle => (hle.trans (max_le (hCVLen d _) le_rfl)).trans (Nat.le_max_right _ _))
        (List.mem_cons_of_mem _)⟩
    · exact ⟨by simp, fun _ hc =>
        (List.mem_cons.mp hc).imp (fun h => by subst h; exact Nat.le_max_left _ _) id⟩
termination_by tot => tot

private theorem streamLoop_fold_poly :
    ComputableInPolyTime
      (fun r : StreamReq Param CV Block =>
        r.rest.foldl (streamStep (compress r.param) (pairCV r.param) r.key r.mode)
          ⟨0, [], r.first⟩)
      (encStreamReq Param CV Block encParam encCV encBlock)
      (encStreamState CV Block encCV encBlock) := by
  let encNe := encStreamReq Param CV Block encParam encCV encBlock
  let co (r : ChunkEvalReq Param CV Block) :=
    chunkOutput (compress r.param) r.key r.idx r.mode r.chunk
  let mw (r : MergeReq Param CV) :=
    mergeWhileEven (compress r.param) (pairCV r.param) r.key r.mode r.total r.cv r.stack
  have _ := hCompress
  have _ : ComputableInPolyTime co _ _ := computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have _ : ComputableInPolyTime mw _ _ :=
    computableInPolyTime_mergeWhileEven hCompress hPair hCVBound hCVLen
  obtain ⟨cB, dB, hBpoly⟩ := hCVBound.polyBounded_length.exists_le
  exact (foldlWith_spec (encIn := encNe) (encA := encChunk Block encBlock)
    (encL := encChunks encBlock) (encP := encTreePar Param CV encParam encCV)
    (encB := encStreamState CV Block encCV encBlock)
    (par := fun r : StreamReq Param CV Block => ⟨r.param, r.key, r.mode⟩)
    (list := fun r => r.rest) (init := fun r => ⟨0, [], r.first⟩)
    (step := fun par st next =>
      streamStep (compress par.param) (pairCV par.param) par.key par.mode st next)
    (by polytime) (by polytime) (by polytime)
    (by
      change ComputableInPolyTime
        (fun q : (TreePar Param CV × StreamState CV Block) × Chunk Block =>
          (⟨q.1.2.idx + 1, mw ⟨q.1.1.param, q.1.1.key, q.1.1.mode, q.1.2.idx + 1,
            (co ⟨q.1.1.param, q.1.1.key, q.1.2.idx, q.1.1.mode, q.1.2.cur⟩).chainingValue
              (compress q.1.1.param), q.1.2.stack⟩, q.2⟩ : StreamState CV Block)) _ _
      unfold Output.chainingValue Output.toInput
      polytime)
    (invariant := fun r pre st => st.idx = pre.length ∧ st.stack.length ≤ pre.length ∧
      (∀ c ∈ st.stack, (encCV c).length ≤ cvBound r.param) ∧ (st.cur = r.first ∨ st.cur ∈ r.rest))
    (fun _ => ⟨rfl, le_rfl, fun _ h => by simp at h, Or.inl rfl⟩)
    (fun r pre st _ hpre ⟨h1, h2, h3, _⟩ => by
      obtain ⟨hl, hall⟩ := mergeWhileEven_bounds (pairCV := pairCV) hCVLen r.param r.key r.mode
        (st.idx + 1) ((chunkOutput (compress r.param) r.key st.idx r.mode st.cur).chainingValue
          (compress r.param)) st.stack
      exact ⟨by simp [streamStep, h1],
        by simp only [streamStep, List.length_append, List.length_singleton]; omega,
        fun c hc => (hall c hc).elim (fun hle => hle.trans (max_le (hCVLen r.param _) le_rfl))
          (h3 c), Or.inr (hpre.subset (by simp [streamStep]))⟩)
    (size := fun r => 3 * (encNe r).length +
      2 * ((encNe r).length * (2 * (cB * ((encNe r).length + 1) ^ dB) + 1)) + 8)
    (by growth_poly) fun r pre ⟨s1, stk, cur⟩ hpre ⟨h1, h2, h3, h4⟩ => by
      dsimp only at h1 h2 h3 h4
      have hreq : (encParam r.param).length + (encChunk Block encBlock r.first).length +
          (encList (encChunk Block encBlock) r.rest).length ≤ (encNe r).length := by
        enc_len [encNe, encStreamReq_apply, encStreamReqFields, encChunks]
      have hcb := cvBound_le_poly hBpoly (by omega : (encParam r.param).length ≤ (encNe r).length)
      have hpreLen : pre.length ≤ (encNe r).length := (List.IsPrefix.length_le hpre).trans
        ((Turing.MultiTapeTM.length_le_length_encList (encChunk Block encBlock) r.rest).trans
          (by omega))
      have hstkLen := length_encList_le_mul encCV (h2.trans hpreLen) fun c hc => (h3 c hc).trans hcb
      have hcurLen : (encChunk Block encBlock cur).length ≤ (encNe r).length :=
        h4.elim (fun h => h ▸ by omega) fun hm =>
          (SizedListEncoding.length_elem_le (encA := encChunk Block encBlock)
            (encL := encList (encChunk Block encBlock)) r.rest cur hm).trans (by omega)
      have : s1 ≤ (encNe r).length := h1 ▸ hpreLen
      enc_len [encStreamState_apply, encStreamStateFields]).1

/-- Polynomial-time certificate for `treeRootOutputOpt` (starts at chunk index `0`, so internal
chunk counters are bounded by `chunks.length`; `blockLen` per block is encoded in unary). -/
theorem computableInPolyTime_treeRootOutputOpt :
    ComputableInPolyTime
      (fun r : TreeEvalReq Param CV Block =>
        treeRootOutputOpt (compress r.param) (pairCV r.param) r.key r.mode r.chunks)
      (encTreeEvalReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) := by
  let co (r : ChunkEvalReq Param CV Block) :=
    chunkOutput (compress r.param) r.key r.idx r.mode r.chunk
  let fin (r : FinalizeReq Param CV Block) :=
    finalizeStack (compress r.param) (pairCV r.param) r.key r.mode r.out r.stack
  let sl (r : StreamReq Param CV Block) :=
    r.rest.foldl (streamStep (compress r.param) (pairCV r.param) r.key r.mode) ⟨0, [], r.first⟩
  have _ : ComputableInPolyTime co _ _ := computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have _ : ComputableInPolyTime fin _ _ :=
    computableInPolyTime_finalizeStack hCompress hPair hCVBound hCVLen
  have _ : ComputableInPolyTime sl _ _ := streamLoop_fold_poly hCompress hPair hCVBound hCVLen
  have _ : ComputableInPolyTime (List.head? (α := Chunk Block)) (encChunks encBlock)
      (encSilentOption (encChunk Block encBlock)) := head? _
  refine (by option_match_to_elim; polytime :
    ComputableInPolyTime (fun r : TreeEvalReq Param CV Block =>
      match r.chunks.head? with
      | none => none
      | some c =>
        let st := sl ⟨r.param, r.key, r.mode, c, r.chunks.tail⟩
        some (fin ⟨r.param, r.key, r.mode, co ⟨r.param, r.key, st.idx, r.mode, st.cur⟩,
          st.stack⟩)) _ _).of_enc_eq fun ⟨d, k, m, cs⟩ => ?_
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [treeRootOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte,
      List.head?_cons, List.tail_cons, fin, co, sl]
    rw [streamLoop_eq_foldl, ← streamRootOutput, streamRootOutput_eq_treeRootOutput]

omit hPair hCVBound hCVLen in
private theorem computableInPolyTime_shiftCompress :
    ComputableInPolyTime
      (fun q : (Param × ℕ) × CompressInput CV Block => shiftCompress q.1.2 (compress q.1.1) q.2)
      (encParamCompress (encProd encParam encUnary) encCV encBlock) encCV := by
  have _ := hCompress
  unfold shiftCompress
  polytime

/-- Pseudo-polynomial-time certificate for `subtreeOutputOpt` at unary-encoded chunk index offset
`base` (polynomial in unary `base`, not `log base`). -/
theorem computableInPolyTime_subtreeOutputOpt :
    ComputableInPolyTime
      (fun r : SubtreeEvalReq Param CV Block =>
        subtreeOutputOpt (compress r.param) (pairCV r.param) r.key r.mode r.base r.chunks)
      (encSubtreeEvalReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) := by
  let co (r : ChunkEvalReq Param CV Block) :=
    chunkOutput (compress r.param) r.key r.idx r.mode r.chunk
  let tr (r : TreeEvalReq (Param × ℕ) CV Block) :=
    treeRootOutputOpt (shiftCompress r.param.2 (compress r.param.1)) (pairCV r.param.1) r.key r.mode
      r.chunks
  have hpairShift : ComputableInPolyTime (fun q : (Param × ℕ) × CV × CV => pairCV q.1.1 q.2.1 q.2.2)
      (encParamPairCV (encProd encParam encUnary) encCV) encBlock := by
    have _ := hPair; polytime
  have _ : ComputableInPolyTime tr
      (encTreeEvalReq (Param × ℕ) CV Block (encProd encParam encUnary) encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) :=
    computableInPolyTime_treeRootOutputOpt
      (encParam := encProd encParam encUnary)
      (compress := fun q => shiftCompress q.2 (compress q.1))
      (pairCV := fun q => pairCV q.1) (cvBound := fun q => cvBound q.1)
      (computableInPolyTime_shiftCompress hCompress) hpairShift
      (by have _ := hCVBound; polytime) (fun q inp => hCVLen q.1 _)
  have _ : ComputableInPolyTime co (encChunkEvalReq Param CV Block encParam encCV encBlock)
      (encOutput CV Block encCV encBlock) :=
    computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have hhd : ComputableInPolyTime (fun r : SubtreeEvalReq Param CV Block => r.chunks.head?)
      (encSubtreeEvalReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encChunk Block encBlock)) := (head? _).comp (by polytime)
  have hsingle : ComputableInPolyTime (fun r : SubtreeEvalReq Param CV Block =>
      r.chunks.head?.elim none fun c => some (co ⟨r.param, r.key, r.base, r.mode, c⟩))
      (encSubtreeEvalReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)) :=
    hhd.optionElimWithInput (const none) (by polytime)
  exact (ite_decide
    (by polytime : ComputableInPolyTime (fun r : SubtreeEvalReq Param CV Block =>
      decide (r.chunks.length = 1))
      (encSubtreeEvalReq Param CV Block encParam encCV encBlock) encBool)
    hsingle
    (by polytime : ComputableInPolyTime (fun r : SubtreeEvalReq Param CV Block =>
      tr ⟨(r.param, r.base), r.key, r.mode, r.chunks⟩)
      (encSubtreeEvalReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encOutput CV Block encCV encBlock)))).of_enc_eq
    fun ⟨d, k, m, base, cs⟩ => by
    cases cs with
    | nil => rfl
    | cons c rest =>
      cases rest with
      | nil => simp [subtreeOutputOpt, co]
      | cons c₂ r =>
        simp only [subtreeOutputOpt, treeRootOutputOpt, tr, ne_eq, reduceCtorEq, not_false_eq_true,
          ↓reduceDIte, List.length_cons, Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
        exact congrArg (encSilentOption (encOutput CV Block encCV encBlock))
          (congrArg some (subtreeOutput_eq_treeRootOutput_shift (compress d) (pairCV d) base k m
            (List.cons_ne_nil _ _) (by simp)))

end WithCompress

-- Witness: `encSubtreeEvalReq` and `encMergeReq` scale linearly in unary `base`/`total`, while
-- `treeRootOutputOpt` starts at chunk counter `0` without an external offset.
private example :
    let c0 : Chunk Unit := ⟨⟨(), 0⟩, []⟩
    let s0 : SubtreeEvalReq Unit Unit Unit := ⟨(), (), .hash, 0, [c0]⟩
    let s8 : SubtreeEvalReq Unit Unit Unit := ⟨(), (), .hash, 8, [c0]⟩
    let m0 : MergeReq Unit Unit := ⟨(), (), .hash, 0, (), [()]⟩
    let m8 : MergeReq Unit Unit := ⟨(), (), .hash, 8, (), [()]⟩
    (encSubtreeEvalReq Unit Unit Unit encUnit encUnit encUnit s0).length + 8 ≤
      (encSubtreeEvalReq Unit Unit Unit encUnit encUnit encUnit s8).length ∧
    (encMergeReq Unit Unit encUnit encUnit m0).length + 8 ≤
      (encMergeReq Unit Unit encUnit encUnit m8).length ∧
    (treeRootOutputOpt (fun _ => ()) (fun _ _ => ()) () .hash [c0]).map Output.counter =
      some 0 := by
  decide

end Cslib.Crypto.Protocols.Hash.Blake3
