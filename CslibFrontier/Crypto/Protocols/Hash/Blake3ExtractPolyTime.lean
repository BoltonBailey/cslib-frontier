/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Hash.Blake3PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.MerkleSplit.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Collision Extraction and Word-Level Certificates for BLAKE3

Uniform `ComputableInPolyTime` certificates for deterministic BLAKE3 tree collision extraction
(`extractChunkCollision`, `extractSubtreeCollisionOpt`, `extractTreeCollisionOpt`) and the
canonical word-level validity, root-input, and collision-extraction maps consumed by
`Blake3Security`.

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 1.1–1.3, 2.4, 3.1, 4.1–4.3, and 5.1.
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto.Protocols.Hash Cslib.Crypto.Protocols.Hash.Blake3Tree Turing.MultiTapeTM

/-! ### Private extraction parameter/state structures and fold equivalence -/

private structure ExtractPar (Param CV : Type) where
  param : Param
  key₁ : CV
  key₂ : CV
  mode : Mode

private enc_structure encExtractPar (Param : Type) (CV : Type) (encParam : Param ↪ List Bool)
    (encCV : CV ↪ List Bool) : ExtractPar Param CV where
  param : encParam, key₁ : encCV, key₂ : encCV, mode : encMode

private structure ExtractState (CV Block : Type) where
  base : ℕ
  isRoot : Bool
  chunks₁ : List (Chunk Block)
  chunks₂ : List (Chunk Block)
  found : Option (CompressInput CV Block × CompressInput CV Block)

private enc_structure encExtractState (CV : Type) (Block : Type) (encCV : CV ↪ List Bool)
    (encBlock : Block ↪ List Bool) : ExtractState CV Block where
  base : encUnary, isRoot : encBool, chunks₁ : (encChunks encBlock), chunks₂ : (encChunks encBlock),
  found : (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
    (encCompressInput CV Block encCV encBlock)))

private structure ChunkColReq (Param CV Block : Type) where
  param : Param
  key₁ : CV
  key₂ : CV
  idx : ℕ
  mode : Mode
  isRoot : Bool
  c₁ : Chunk Block
  c₂ : Chunk Block

private enc_structure encChunkColReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    ChunkColReq Param CV Block where
  param : encParam, key₁ : encCV, key₂ : encCV, idx : encUnary, mode : encMode, isRoot : encBool,
  c₁ : (encChunk Block encBlock), c₂ : (encChunk Block encBlock)

private structure SubtreeColReq (Param CV Block : Type) where
  param : Param
  key₁ : CV
  key₂ : CV
  mode : Mode
  isRoot : Bool
  chunks₁ : List (Chunk Block)
  chunks₂ : List (Chunk Block)

private enc_structure encSubtreeColReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    SubtreeColReq Param CV Block where
  param : encParam, key₁ : encCV, key₂ : encCV, mode : encMode, isRoot : encBool,
  chunks₁ : (encChunks encBlock), chunks₂ : (encChunks encBlock)

private structure TreeColReq (Param CV Block : Type) where
  param : Param
  q₁ : TreeQuery CV Block
  q₂ : TreeQuery CV Block

private enc_structure encTreeColReq (Param : Type) (CV : Type) (Block : Type)
    (encParam : Param ↪ List Bool) (encCV : CV ↪ List Bool) (encBlock : Block ↪ List Bool) :
    TreeColReq Param CV Block where
  param : encParam, q₁ : (encTreeQuery CV Block encCV encBlock),
  q₂ : (encTreeQuery CV Block encCV encBlock)

section ExtractFold

variable {CV Block : Type} [DecidableEq CV] [DecidableEq Block]

private def extractHeadChunkCol (c : CompressInput CV Block → CV) (key₁ key₂ : CV) (idx : ℕ)
    (mode : Mode) (isRoot : Bool) (cs₁ cs₂ : List (Chunk Block)) :
    Option (CompressInput CV Block × CompressInput CV Block) :=
  match cs₁.head?, cs₂.head? with
  | some c₁, some c₂ => some (extractChunkCollision c key₁ key₂ idx mode isRoot c₁ c₂)
  | _, _ => none

private def extractStep (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (key₁ key₂ : CV) (mode : Mode) (st : ExtractState CV Block) (_ : Unit) :
    ExtractState CV Block :=
  match st.found with
  | some res => ⟨0, false, [], [], some res⟩
  | none =>
    if st.chunks₁.isEmpty ∨ st.chunks₂.isEmpty then ⟨0, false, [], [], none⟩
    else if st.chunks₁.length = 1 ∧ st.chunks₂.length = 1 then
      ⟨0, false, [], [],
        extractHeadChunkCol c key₁ key₂ st.base mode st.isRoot st.chunks₁ st.chunks₂⟩
    else
      match subtreeOutputOpt c p key₁ mode st.base st.chunks₁,
        subtreeOutputOpt c p key₂ mode st.base st.chunks₂ with
      | some o₁, some o₂ =>
        let in₁ := if st.isRoot then o₁.toRootInput 0 else o₁.toInput
        let in₂ := if st.isRoot then o₂.toRootInput 0 else o₂.toInput
        if st.chunks₁.length = 1 ∨ st.chunks₂.length = 1 ∨ in₁ ≠ in₂ then
          ⟨0, false, [], [], some (in₁, in₂)⟩
        else
          let k₁ := largestPowerOfTwoLt st.chunks₁.length
          let k₂ := largestPowerOfTwoLt st.chunks₂.length
          let (l₁, l₂) := (st.chunks₁.take k₁, st.chunks₂.take k₂)
          if l₁ ≠ l₂ then ⟨st.base, false, l₁, l₂, none⟩
          else ⟨st.base + k₁, false, st.chunks₁.drop k₁, st.chunks₂.drop k₂, none⟩
      | _, _ => ⟨0, false, [], [], none⟩

private theorem extractStep_done (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (k₁ k₂ : CV) (m : Mode) (res : CompressInput CV Block × CompressInput CV Block) :
    ∀ j, ((List.replicate j ()).foldl (extractStep c p k₁ k₂ m)
        ⟨0, false, [], [], some res⟩).found = some res
  | 0 => rfl
  | j + 1 => by
    simp only [List.replicate_succ, List.foldl_cons, extractStep]
    exact extractStep_done c p k₁ k₂ m res j

private theorem extractSubtreeCollisionFuel_eq_foldl (c : CompressInput CV Block → CV)
    (p : CV → CV → Block) (k₁ k₂ : CV) (m : Mode) :
    ∀ fuel base isRoot (cs₁ : List (Chunk Block)) (h₁ : cs₁ ≠ [])
      (cs₂ : List (Chunk Block)) (h₂ : cs₂ ≠ []) (hle : cs₁.length + cs₂.length ≤ fuel),
      ((List.replicate fuel ()).foldl (extractStep c p k₁ k₂ m)
        ⟨base, isRoot, cs₁, cs₂, none⟩).found =
      some (extractSubtreeCollisionFuel c p k₁ k₂ m fuel base isRoot cs₁ h₁ cs₂ h₂ hle)
  | 0, _, _, cs₁, h₁, _, _, hle => absurd (List.length_pos_of_ne_nil h₁) (by omega)
  | fuel + 1, base, isRoot, cs₁, h₁, cs₂, h₂, hle => by
    match cs₁, h₁, cs₂, h₂ with
    | [], h, _, _ | _, _, [], h => exact absurd rfl h
    | [c₁], _, [c₂], _ =>
      simpa only [List.replicate_succ, List.foldl_cons, extractStep, extractHeadChunkCol,
        List.isEmpty_cons, Bool.false_eq_true, or_self, List.head?_cons, List.length_singleton,
        and_self, ↓reduceIte, extractSubtreeCollisionFuel]
        using extractStep_done c p k₁ k₂ m _ fuel
    | [c₁], _, c₂₁ :: c₂₂ :: r₂, _ =>
      have hne2 : (c₂₁ :: c₂₂ :: r₂).length ≠ 1 := by simp
      cases isRoot <;>
        simpa only [List.replicate_succ, List.foldl_cons, extractStep, List.isEmpty_cons,
          Bool.false_eq_true, or_self, subtreeOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true,
          ↓reduceDIte, List.length_singleton, hne2, and_false, true_or, ↓reduceIte,
          extractSubtreeCollisionFuel, subtreeOutput_singleton]
          using extractStep_done c p k₁ k₂ m _ fuel
    | c₁₁ :: c₁₂ :: r₁, _, [c₂], _ =>
      have hne1 : (c₁₁ :: c₁₂ :: r₁).length ≠ 1 := by simp
      cases isRoot <;>
        simpa only [List.replicate_succ, List.foldl_cons, extractStep, List.isEmpty_cons,
          Bool.false_eq_true, or_self, subtreeOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true,
          ↓reduceDIte, List.length_singleton, hne1, false_and, or_true, true_or, ↓reduceIte,
          extractSubtreeCollisionFuel, subtreeOutput_singleton]
          using extractStep_done c p k₁ k₂ m _ fuel
    | c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _ =>
      have hne1 : (c₁₁ :: c₁₂ :: r₁).length ≠ 1 := by simp
      have hne2 : (c₂₁ :: c₂₂ :: r₂).length ≠ 1 := by simp
      cases isRoot <;>
        simp only [List.replicate_succ, List.foldl_cons, extractStep, List.isEmpty_cons,
          Bool.false_eq_true, or_self, subtreeOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true,
          ↓reduceDIte, hne1, hne2, and_self, false_or, ↓reduceIte, extractSubtreeCollisionFuel] <;>
        split_ifs
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel _ false _ _ _ _ _
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel base false _ _ _ _ _
      · exact extractStep_done c p k₁ k₂ m _ fuel
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel _ false _ _ _ _ _
      · exact extractSubtreeCollisionFuel_eq_foldl c p k₁ k₂ m fuel base false _ _ _ _ _
      · exact extractStep_done c p k₁ k₂ m _ fuel

omit [DecidableEq Block] in
private theorem encChunks_take_drop_le {encBlock : Block ↪ List Bool}
    (l : List (Chunk Block)) (k : ℕ) :
    (encChunks encBlock (l.take k)).length ≤ (encChunks encBlock l).length ∧
    (encChunks encBlock (l.drop k)).length ≤ (encChunks encBlock l).length := by
  have : (encChunks encBlock l).length =
      (encChunks encBlock (l.take k)).length + (encChunks encBlock (l.drop k)).length := by
    rw [← List.length_append, ← encList_append, List.take_append_drop]
  omega

private theorem extractStep_spec {encBlock : Block ↪ List Bool}
    (c : CompressInput CV Block → CV) (p : CV → CV → Block) (k₁ k₂ : CV) (m : Mode)
    (cs₁₀ cs₂₀ : List (Chunk Block)) (st : ExtractState CV Block)
    (hnone : st.found = none) (hb : st.base + st.chunks₁.length ≤ cs₁₀.length)
    (h1 : (encChunks encBlock st.chunks₁).length ≤ (encChunks encBlock cs₁₀).length)
    (h2 : (encChunks encBlock st.chunks₂).length ≤ (encChunks encBlock cs₂₀).length) :
    let st' := extractStep c p k₁ k₂ m st ()
    (∀ res, st'.found = some res → st' = ⟨0, false, [], [], some res⟩) ∧
    (st'.found = none →
      st'.base + st'.chunks₁.length ≤ cs₁₀.length ∧
      (encChunks encBlock st'.chunks₁).length ≤ (encChunks encBlock cs₁₀).length ∧
      (encChunks encBlock st'.chunks₂).length ≤ (encChunks encBlock cs₂₀).length) := by
  dsimp only [extractStep]
  rw [hnone]
  dsimp only
  by_cases hemp : st.chunks₁.isEmpty ∨ st.chunks₂.isEmpty
  · simp only [eq_true hemp, ↓reduceIte, encChunks]
    simp
  · simp only [eq_false hemp, ↓reduceIte]
    by_cases hlen : st.chunks₁.length = 1 ∧ st.chunks₂.length = 1
    · simp only [eq_true hlen, ↓reduceIte]
      exact ⟨fun _ h => congrArg (ExtractState.mk 0 false [] []) h, fun _ => by simp [encChunks]⟩
    · simp only [eq_false hlen, ↓reduceIte]
      cases subtreeOutputOpt c p k₁ m st.base st.chunks₁ with
      | none => simp [encChunks]
      | some o₁ =>
        cases subtreeOutputOpt c p k₂ m st.base st.chunks₂ with
        | none => simp [encChunks]
        | some o₂ =>
          dsimp only
          by_cases hc : st.chunks₁.length = 1 ∨ st.chunks₂.length = 1 ∨
              (if st.isRoot then o₁.toRootInput 0 else o₁.toInput) ≠
                (if st.isRoot then o₂.toRootInput 0 else o₂.toInput)
          · simp only [eq_true hc, ↓reduceIte]
            exact ⟨fun _ h => congrArg (ExtractState.mk 0 false [] []) h, fun h => nomatch h⟩
          · simp only [eq_false hc, ↓reduceIte]
            by_cases htk : st.chunks₁.take (largestPowerOfTwoLt st.chunks₁.length) ≠
                st.chunks₂.take (largestPowerOfTwoLt st.chunks₂.length)
            · simp only [eq_true htk, ↓reduceIte]
              exact ⟨(fun _ h => nomatch h), fun _ => ⟨by simp only [List.length_take]; omega,
                (encChunks_take_drop_le _ _).1.trans h1, (encChunks_take_drop_le _ _).1.trans h2⟩⟩
            · simp only [eq_false htk, ↓reduceIte]
              have hlt := largestPowerOfTwoLt_lt
                (by cases hcs : st.chunks₁ <;> simp [hcs] at hemp ⊢ : 1 ≤ st.chunks₁.length)
              exact ⟨(fun _ h => nomatch h), fun _ => ⟨by simp only [List.length_drop]; omega,
                (encChunks_take_drop_le _ _).2.trans h1, (encChunks_take_drop_le _ _).2.trans h2⟩⟩

end ExtractFold

section ExtractPoly

variable {Param CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  {encParam : Param ↪ List Bool} {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
  {compress : Param → CompressInput CV Block → CV} {pairCV : Param → CV → CV → Block}
  {cvBound : Param → ℕ}
  (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
    (encParamCompress encParam encCV encBlock) encCV)
  (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
    (encParamPairCV encParam encCV) encBlock)
  (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
  (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d)
include hCompress hCVBound hCVLen
open ComputableInPolyTime

private theorem computableInPolyTime_extractChunkCollision :
    ComputableInPolyTime
      (fun r : ChunkColReq Param CV Block =>
        extractChunkCollision (compress r.param) r.key₁ r.key₂ r.idx r.mode r.isRoot r.c₁ r.c₂)
      (encChunkColReq Param CV Block encParam encCV encBlock)
      (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock)) := by
  let encIn := encChunkColReq Param CV Block encParam encCV encBlock
  have hco := computableInPolyTime_chunkOutput hCompress hCVBound hCVLen
  have hct := computableInPolyTime_chunkTrace hCompress hCVBound hCVLen
  have _ : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      chunkOutput (compress r.param) r.key₁ r.idx r.mode r.c₁) encIn _ :=
    hco.comp (by polytime : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      (⟨r.param, r.key₁, r.idx, r.mode, r.c₁⟩ : ChunkEvalReq Param CV Block)) encIn _)
  have _ : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      chunkOutput (compress r.param) r.key₂ r.idx r.mode r.c₂) encIn _ :=
    hco.comp (by polytime : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      (⟨r.param, r.key₂, r.idx, r.mode, r.c₂⟩ : ChunkEvalReq Param CV Block)) encIn _)
  have _ : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      chunkTrace (compress r.param) r.key₁ r.idx r.mode r.isRoot r.c₁) encIn _ :=
    hct.comp (by polytime : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      (⟨r.param, r.key₁, r.idx, r.mode, r.isRoot, r.c₁⟩ : ChunkTraceReq Param CV Block)) encIn _)
  have _ : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      chunkTrace (compress r.param) r.key₂ r.idx r.mode r.isRoot r.c₂) encIn _ :=
    hct.comp (by polytime : ComputableInPolyTime (fun r : ChunkColReq Param CV Block =>
      (⟨r.param, r.key₂, r.idx, r.mode, r.isRoot, r.c₂⟩ : ChunkTraceReq Param CV Block)) encIn _)
  unfold extractChunkCollision Output.toRootInput Output.toInput
  option_match_to_elim
  polytime

private theorem computableInPolyTime_extractHeadChunkCol :
    ComputableInPolyTime
      (fun q : (ExtractPar Param CV × ExtractState CV Block) × Unit =>
        extractHeadChunkCol (compress q.1.1.param) q.1.1.key₁ q.1.1.key₂ q.1.2.base q.1.1.mode
          q.1.2.isRoot q.1.2.chunks₁ q.1.2.chunks₂)
      (encProd (encProd (encExtractPar Param CV encParam encCV)
        (encExtractState CV Block encCV encBlock)) encUnit)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) := by
  let cc (r : ChunkColReq Param CV Block) :=
    extractChunkCollision (compress r.param) r.key₁ r.key₂ r.idx r.mode r.isRoot r.c₁ r.c₂
  have _ : ComputableInPolyTime (List.head? (α := Chunk Block)) (encChunks encBlock)
      (encSilentOption (encChunk Block encBlock)) := head? _
  have _ : ComputableInPolyTime cc _ _ :=
    computableInPolyTime_extractChunkCollision hCompress hCVBound hCVLen
  change ComputableInPolyTime (fun q : (ExtractPar Param CV × ExtractState CV Block) × Unit =>
    match q.1.2.chunks₁.head?, q.1.2.chunks₂.head? with
    | some c₁, some c₂ => some (cc ⟨q.1.1.param, q.1.1.key₁, q.1.1.key₂, q.1.2.base, q.1.1.mode,
        q.1.2.isRoot, c₁, c₂⟩)
    | _, _ => none) _ _
  option_match_to_elim
  polytime

include hPair

omit [DecidableEq CV] [DecidableEq Block] in
private theorem subtreeOutputOpt_comp {α : Type} (encIn : α ↪ List Bool)
    {fP : α → Param} {fK : α → CV} {fM : α → Mode} {fB : α → ℕ} {fC : α → List (Chunk Block)}
    (hP : ComputableInPolyTime fP encIn encParam := by polytime)
    (hK : ComputableInPolyTime fK encIn encCV := by polytime)
    (hM : ComputableInPolyTime fM encIn encMode := by polytime)
    (hB : ComputableInPolyTime fB encIn encUnary := by polytime)
    (hC : ComputableInPolyTime fC encIn (encChunks encBlock) := by polytime) :
    ComputableInPolyTime
      (fun a => subtreeOutputOpt (compress (fP a)) (pairCV (fP a)) (fK a) (fM a) (fB a) (fC a))
      encIn (encSilentOption (encOutput CV Block encCV encBlock)) :=
  (computableInPolyTime_subtreeOutputOpt hCompress hPair hCVBound hCVLen).comp
    (by polytime : ComputableInPolyTime
      (fun a => (⟨fP a, fK a, fM a, fB a, fC a⟩ : SubtreeEvalReq Param CV Block)) encIn _)

private theorem computableInPolyTime_extractStep :
    ComputableInPolyTime
      (fun q : (ExtractPar Param CV × ExtractState CV Block) × Unit =>
        extractStep (compress q.1.1.param) (pairCV q.1.1.param) q.1.1.key₁ q.1.1.key₂ q.1.1.mode
          q.1.2 q.2)
      (encProd (encProd (encExtractPar Param CV encParam encCV)
        (encExtractState CV Block encCV encBlock)) encUnit)
      (encExtractState CV Block encCV encBlock) := by
  let encQ := encProd (encProd (encExtractPar Param CV encParam encCV)
    (encExtractState CV Block encCV encBlock)) encUnit
  have _ := computableInPolyTime_largestPowerOfTwoLt
  have _ := computableInPolyTime_extractHeadChunkCol hCompress hCVBound hCVLen
  have _ := subtreeOutputOpt_comp hCompress hPair hCVBound hCVLen encQ
    (fP := (·.1.1.param)) (fK := (·.1.1.key₁)) (fM := (·.1.1.mode))
    (fB := (·.1.2.base)) (fC := (·.1.2.chunks₁))
  have _ := subtreeOutputOpt_comp hCompress hPair hCVBound hCVLen encQ
    (fP := (·.1.1.param)) (fK := (·.1.1.key₂)) (fM := (·.1.1.mode))
    (fB := (·.1.2.base)) (fC := (·.1.2.chunks₂))
  unfold extractStep Output.toRootInput Output.toInput
  option_match_to_elim
  polytime

omit [DecidableEq CV] [DecidableEq Block] hCompress hPair hCVBound hCVLen in
private theorem extractSubtree_base_len (r : SubtreeColReq Param CV Block)
    (st : ExtractState CV Block) (hnone : st.found = none)
    (hb : st.base + st.chunks₁.length ≤ r.chunks₁.length)
    (h1 : (encChunks encBlock st.chunks₁).length ≤ (encChunks encBlock r.chunks₁).length)
    (h2 : (encChunks encBlock st.chunks₂).length ≤ (encChunks encBlock r.chunks₂).length) :
    (encExtractState CV Block encCV encBlock st).length ≤
      6 * (encSubtreeColReq Param CV Block encParam encCV encBlock r).length + 12 := by
  let encIn := encSubtreeColReq Param CV Block encParam encCV encBlock
  rcases st with ⟨s1, s2, s3, s4, s5⟩
  dsimp only at hnone hb h1 h2
  have hbase : s1 ≤ (encIn r).length := (Nat.le_add_right _ _).trans
    (hb.trans ((Turing.MultiTapeTM.length_le_length_encList (encChunk Block encBlock)
        r.chunks₁).trans
      (by enc_len [encIn, encSubtreeColReq_apply, encSubtreeColReqFields, encChunks])))
  have hcs1 : (encChunks encBlock s3).length ≤ (encIn r).length :=
    h1.trans (by enc_len [encIn, encSubtreeColReq_apply, encSubtreeColReqFields])
  have hcs2 : (encChunks encBlock s4).length ≤ (encIn r).length :=
    h2.trans (by enc_len [encIn, encSubtreeColReq_apply, encSubtreeColReqFields])
  subst hnone
  dsimp only [encIn] at hbase hcs1 hcs2
  enc_len [encExtractState_apply, encExtractStateFields]

private theorem extractSubtree_fold_poly :
    ComputableInPolyTime
      (fun r : SubtreeColReq Param CV Block =>
        (List.replicate (r.chunks₁.length + r.chunks₂.length) ()).foldl
          (extractStep (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode)
          ⟨0, r.isRoot, r.chunks₁, r.chunks₂, none⟩)
      (encSubtreeColReq Param CV Block encParam encCV encBlock)
      (encExtractState CV Block encCV encBlock) := by
  let encIn := encSubtreeColReq Param CV Block encParam encCV encBlock
  let encSt := encExtractState CV Block encCV encBlock
  let encArg := encProd (encProd (encExtractPar Param CV encParam encCV) encSt) encUnit
  have hstep := computableInPolyTime_extractStep hCompress hPair hCVBound hCVLen
  obtain ⟨cS, dS, hSpoly⟩ := hstep.polyBounded_length.exists_le
  let baseB (r : SubtreeColReq Param CV Block) : ℕ := 6 * (encIn r).length + 12
  let stepB (r : SubtreeColReq Param CV Block) : ℕ :=
    cS * (8 * (encIn r).length + 2 * baseB r + 24) ^ dS + baseB r + 8
  have baseLen := @extractSubtree_base_len Param CV Block encParam encCV encBlock
  exact foldlWith_inv (encA := encUnit) (encL := encList encUnit)
    (step := fun (par : ExtractPar Param CV) st _ =>
      extractStep (compress par.param) (pairCV par.param) par.key₁ par.key₂ par.mode st ())
    (par := fun r : SubtreeColReq Param CV Block => ⟨r.param, r.key₁, r.key₂, r.mode⟩)
    (list := fun r => List.replicate (r.chunks₁.length + r.chunks₂.length) ())
    (init := fun r => ⟨0, r.isRoot, r.chunks₁, r.chunks₂, none⟩)
    (by polytime) (by polytime) (by polytime) hstep
    (inv := fun r st => (st.found = none ∧ st.base + st.chunks₁.length ≤ r.chunks₁.length ∧
        (encChunks encBlock st.chunks₁).length ≤ (encChunks encBlock r.chunks₁).length ∧
        (encChunks encBlock st.chunks₂).length ≤ (encChunks encBlock r.chunks₂).length) ∨
      (∃ res, st = ⟨0, false, [], [], some res⟩ ∧ (encSt st).length ≤ stepB r))
    (fun _ => Or.inl ⟨rfl, by simp, le_rfl, le_rfl⟩)
    (fun r st _ _ hinv => by
      rcases hinv with ⟨hnone, hb, h1, h2⟩ | ⟨res, rfl, hlen⟩
      · have hsp := extractStep_spec (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode
          r.chunks₁ r.chunks₂ st hnone hb h1 h2
        cases hnext : (extractStep (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode st
            ()).found with
        | some res =>
          let arg : (ExtractPar Param CV × ExtractState CV Block) × Unit :=
            ((⟨r.param, r.key₁, r.key₂, r.mode⟩, st), ())
          have hstLen := baseLen r st hnone hb h1 h2
          have hpar : (encExtractPar Param CV encParam encCV
              ⟨r.param, r.key₁, r.key₂, r.mode⟩).length ≤
              2 * (encSubtreeColReq Param CV Block encParam encCV encBlock r).length + 4 := by
            enc_len [encExtractPar_apply, encExtractParFields,
              encSubtreeColReq_apply, encSubtreeColReqFields]
          have hargLen : (encArg arg).length + 1 ≤ 8 * (encIn r).length + 2 * baseB r + 24 := by
            enc_len [encArg, encSt, encIn, baseB, arg, encUnit_apply]
          exact Or.inr ⟨res, hsp.1 res hnext, (hSpoly arg).trans
            ((Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hargLen dS)).trans
              (by dsimp only [stepB]; omega))⟩
        | none => exact Or.inl ⟨rfl, hsp.2 hnext⟩
      · exact Or.inr ⟨res, rfl, hlen⟩)
    (size := stepB) (by dsimp only [stepB, baseB]; growth_poly) fun r st hinv =>
      hinv.elim (fun ⟨hnone, hb, h1, h2⟩ =>
        (baseLen r st hnone hb h1 h2).trans (by dsimp only [stepB, baseB, encIn]; omega))
        fun ⟨_, _, h⟩ => h

private theorem computableInPolyTime_extractSubtreeCollisionOpt :
    ComputableInPolyTime
      (fun r : SubtreeColReq Param CV Block =>
        extractSubtreeCollisionOpt (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode
          r.isRoot r.chunks₁ r.chunks₂)
      (encSubtreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) := by
  have _ := extractSubtree_fold_poly hCompress hPair hCVBound hCVLen
  exact (by polytime : ComputableInPolyTime (fun r : SubtreeColReq Param CV Block =>
      if ¬r.chunks₁.isEmpty ∧ ¬r.chunks₂.isEmpty then
        ((List.replicate (r.chunks₁.length + r.chunks₂.length) ()).foldl
          (extractStep (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode)
          ⟨0, r.isRoot, r.chunks₁, r.chunks₂, none⟩).found
      else none) _ _).of_enc_eq fun ⟨d, k₁, k₂, m, r, cs₁, cs₂⟩ => by
    cases cs₁ with
    | nil => simp [extractSubtreeCollisionOpt]
    | cons _ _ =>
      cases cs₂ with
      | nil => simp [extractSubtreeCollisionOpt]
      | cons _ _ =>
        simp only [extractSubtreeCollisionOpt, List.isEmpty_cons, Bool.false_eq_true,
          not_false_eq_true, and_self, ne_eq, reduceCtorEq, ↓reduceDIte, ↓reduceIte]
        exact congrArg _ (extractSubtreeCollisionFuel_eq_foldl (compress d) (pairCV d) k₁ k₂ m _
          0 r _ (List.cons_ne_nil _ _) _ (List.cons_ne_nil _ _) le_rfl).symm

private theorem computableInPolyTime_extractTreeCollisionOpt :
    ComputableInPolyTime
      (fun r : TreeColReq Param CV Block =>
        extractTreeCollisionOpt (compress r.param) (pairCV r.param) r.q₁ r.q₂)
      (encTreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock))) := by
  let tr (r : TreeEvalReq Param CV Block) :=
    treeRootOutputOpt (compress r.param) (pairCV r.param) r.key r.mode r.chunks
  let es (r : SubtreeColReq Param CV Block) :=
    extractSubtreeCollisionOpt (compress r.param) (pairCV r.param) r.key₁ r.key₂ r.mode r.isRoot
      r.chunks₁ r.chunks₂
  have _ : ComputableInPolyTime tr _ _ :=
    computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have _ : ComputableInPolyTime es _ _ :=
    computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  exact (by unfold Output.toRootInput; option_match_to_elim; polytime :
    ComputableInPolyTime (fun r : TreeColReq Param CV Block =>
      if r.q₁.mode = r.q₂.mode then
        es ⟨r.param, r.q₁.key, r.q₂.key, r.q₁.mode, true, r.q₁.chunks, r.q₂.chunks⟩
      else
        match tr ⟨r.param, r.q₁.key, r.q₁.mode, r.q₁.chunks⟩,
          tr ⟨r.param, r.q₂.key, r.q₂.mode, r.q₂.chunks⟩ with
        | some o₁, some o₂ => some (o₁.toRootInput 0, o₂.toRootInput 0)
        | _, _ => none)
      (encTreeColReq Param CV Block encParam encCV encBlock)
      (encSilentOption (encProd (encCompressInput CV Block encCV encBlock)
        (encCompressInput CV Block encCV encBlock)))).of_enc_eq fun ⟨d, q₁, q₂⟩ => by
    by_cases h1 : q₁.chunks = []
    · simp [extractTreeCollisionOpt, es, tr, extractSubtreeCollisionOpt, treeRootOutputOpt, h1]
    · by_cases h2 : q₂.chunks = []
      · simp [extractTreeCollisionOpt, es, tr, extractSubtreeCollisionOpt, treeRootOutputOpt,
          h1, h2]
      · by_cases hm : q₁.mode = q₂.mode <;>
          simp [extractTreeCollisionOpt, extractTreeCollision, es, tr, extractSubtreeCollisionOpt,
            treeRootOutputOpt, h1, h2, hm]

end ExtractPoly

/-! ### Canonical word-level definitions and polynomial-time certificates -/

/-- Parameter-indexed domain restriction for a BLAKE3 compression family at security parameter `n`
and public parameter `d : Param`.

Restricts `CompressInput` fields to admissible chaining values (`validCV`), message blocks
(`validBlock`), counters (`counter < counterBound n d`), block byte lengths
(`blockLen ≤ blockLenBound n d`), and the 7 defined BLAKE3 flag bits
(`flags &&& ~~~0x7f#32 = 0#32`). For asymptotic `CollisionResistantForOn` transfers, instantiate
`CV` and `Block` as unbounded carriers (such as `List Bool`) whose `(n, d)`-dependent fixed-length
slices are selected by `validCV` and `validBlock`. -/
structure CompressDomain (Param CV Block : Type) where
  /-- Admissible chaining values at `(n, d)`. -/
  validCV : ℕ → Param → CV → Bool
  /-- Admissible message blocks at `(n, d)`. -/
  validBlock : ℕ → Param → Block → Bool
  /-- Strict upper bound on `CompressInput.counter` (and on `TreeQuery.chunks.length`). -/
  counterBound : ℕ → Param → ℕ
  /-- Inclusive upper bound on `CompressInput.blockLen` (at least `64` for parent nodes). -/
  blockLenBound : ℕ → Param → ℕ

/-- Check whether a `CompressInput` lies in `dom` at `(n, d)`, including restriction to the 7
defined BLAKE3 flag bits `0x01..0x40`. -/
@[expose] def CompressDomain.validInput {Param CV Block : Type}
    (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
    (inp : CompressInput CV Block) : Bool :=
  dom.validCV n d inp.cv && dom.validBlock n d inp.block &&
    decide (inp.counter < dom.counterBound n d) &&
    decide (inp.blockLen ≤ dom.blockLenBound n d) &&
    decide (inp.flags &&& ~~~0x7f#32 = 0#32)

/-- Check whether every block of a `Chunk` lies in `dom` at `(n, d)`. -/
@[expose] def CompressDomain.validChunk {Param CV Block : Type}
    (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param) (c : Chunk Block) : Bool :=
  dom.validBlock n d c.first.block && decide (c.first.blockLen ≤ dom.blockLenBound n d) &&
    c.rest.all fun b => dom.validBlock n d b.block && decide (b.blockLen ≤ dom.blockLenBound n d)

/-- Check whether a chunk list lies in `dom` at `(n, d)`: non-empty,
`chunks.length ≤ dom.counterBound n d`, and every chunk block in `dom`. -/
@[expose] def CompressDomain.validChunks {Param CV Block : Type}
    (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
    (chunks : List (Chunk Block)) : Bool :=
  !chunks.isEmpty && decide (chunks.length ≤ dom.counterBound n d) &&
    chunks.all (dom.validChunk n d)

/-- Check whether a `TreeQuery` lies in `dom` at `(n, d)`: non-empty chunks, valid initial chaining
value `key`, `chunks.length ≤ dom.counterBound n d`, and every chunk block in `dom`. -/
@[expose] def CompressDomain.validQuery {Param CV Block : Type}
    (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param) (q : TreeQuery CV Block) : Bool :=
  !q.chunks.isEmpty && dom.validCV n d q.key &&
    decide (q.chunks.length ≤ dom.counterBound n d) &&
    q.chunks.all (dom.validChunk n d)

section WordDefs

variable {Param CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
  (decCV : Decoder encCV) (decBlock : Decoder encBlock)

/-- Underlying compression function lifted to canonical `encCompressInput`-encoded words. -/
@[expose] def compressWord (compress : Param → CompressInput CV Block → CV)
    (d : Param) (w : List Bool) : Option CV :=
  ((partialDecCompressInput decCV decBlock).decode w).map (compress d)

/-- Parameter-indexed validity test for canonical `encCompressInput`-encoded words in `dom`. -/
@[expose] def validCompressWord (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
    (w : List Bool) : Bool :=
  match (partialDecCompressInput decCV decBlock).decode w with
  | some inp => dom.validInput n d inp
  | none => false

/-- BLAKE3 `treeRoot` lifted to canonical `encTreeQuery`-encoded words (`none` on empty chunks). -/
@[expose] def blake3TreeRootWord (compress : Param → CompressInput CV Block → CV)
    (pairCV : Param → CV → CV → Block) (d : Param) (w : List Bool) : Option CV :=
  ((partialDecTreeQuery decCV decBlock).decode w).bind fun q =>
    if h : q.chunks ≠ [] then some (treeRoot (compress d) (pairCV d) q.key q.mode q.chunks h)
    else none

/-- Parameter-indexed validity test for multi-mode BLAKE3 `TreeQuery` words in `dom`. -/
@[expose] def validBlake3TreeWord (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
    (w : List Bool) : Bool :=
  match (partialDecTreeQuery decCV decBlock).decode w with
  | some q => dom.validQuery n d q
  | none => false

/-- Parameter-indexed validity test restricting `validBlake3TreeWord` to `(key d, mode)`. -/
@[expose] def validBlake3FixedModeWord (dom : CompressDomain Param CV Block)
    (key : Param → CV) (mode : Mode) (n : ℕ) (d : Param) (w : List Bool) : Bool :=
  match (partialDecTreeQuery decCV decBlock).decode w with
  | some q => dom.validQuery n d q && decide (q.key = key d ∧ q.mode = mode)
  | none => false

/-- Explicit collision-extraction map from two encoded `TreeQuery` words to encoded `CompressInput`
words. -/
@[expose] def extractBlake3CollisionWord (c : CompressInput CV Block → CV) (p : CV → CV → Block)
    (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match (partialDecTreeQuery decCV decBlock).decode w₁,
    (partialDecTreeQuery decCV decBlock).decode w₂ with
  | some q₁, some q₂ =>
    match extractTreeCollisionOpt c p q₁ q₂ with
    | some r => (encCompressInput CV Block encCV encBlock r.1,
        encCompressInput CV Block encCV encBlock r.2)
    | none => ([], [])
  | _, _ => ([], [])

/-- Validity predicate for canonical `CompressInput` words in `dom` at `(n, d)` whose `flagRoot`
bit is set. -/
@[expose] def validRootCompressWord (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
    (w : List Bool) : Bool :=
  match (partialDecCompressInput decCV decBlock).decode w with
  | some inp => dom.validInput n d inp && decide (inp.flags &&& flagRoot = flagRoot)
  | none => false

/-- Validity predicate for canonical `CompressInput` words in `dom` at `(n, d)` whose `flagRoot`
bit is clear (`flags &&& flagRoot = 0#32`, strictly disjoint from every root call). -/
@[expose] def validNonRootCompressWord (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
    (w : List Bool) : Bool :=
  match (partialDecCompressInput decCV decBlock).decode w with
  | some inp => dom.validInput n d inp && decide (inp.flags &&& flagRoot = 0#32)
  | none => false

end WordDefs

section KeyedWordDefs

variable {CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool} (decBlock : Decoder encBlock)

/-- Validity predicate for single-mode (`Mode.keyedHash`) externally-root-keyed wrapper queries:
canonical non-empty chunk list in `dom` at `(n, d)`. -/
@[expose] def validBlake3KeyedWord {Param : Type} (dom : CompressDomain Param CV Block)
    (n : ℕ) (d : Param) (w : List Bool) : Bool :=
  match (partialDecChunks decBlock).decode w with
  | some cs => dom.validChunks n d cs | none => false

/-- Map a canonical non-empty chunk list to the encoded root compression input
`(treeRootOutput compressNonRoot pairCV keyInner .keyedHash cs hne).toRootInput 0` under a fixed
public inner chaining value `keyInner`. -/
@[expose] def blake3KeyedRootInputWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w : List Bool) : List Bool :=
  match (partialDecChunks decBlock).decode w with
  | some cs =>
    match treeRootOutputOpt compressNonRoot pairCV keyInner .keyedHash cs with
    | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0) | none => []
  | none => []

/-- Extract encoded non-root `compressNonRoot`-collision words from two colliding chunk lists under
a fixed public inner chaining value `keyInner`. -/
@[expose] def extractBlake3KeyedSubtreeWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match (partialDecChunks decBlock).decode w₁, (partialDecChunks decBlock).decode w₂ with
  | some cs₁, some cs₂ =>
    match extractSubtreeCollisionOpt compressNonRoot pairCV keyInner keyInner .keyedHash false
        cs₁ cs₂ with
    | some p => (encCompressInput CV Block encCV encBlock p.1,
        encCompressInput CV Block encCV encBlock p.2)
    | none => ([], [])
  | _, _ => ([], [])

/-- Validity predicate for multi-mode externally-root-keyed flag-separation queries (`ModeQuery`,
non-empty and in `dom` at `(n, d)`). -/
@[expose] def validBlake3MultiModeWord {Param : Type} (dom : CompressDomain Param CV Block)
    (n : ℕ) (d : Param) (w : List Bool) : Bool :=
  match (partialDecModeQuery decBlock).decode w with
  | some q => dom.validChunks n d q.chunks | none => false

/-- Map a canonical `ModeQuery` to its encoded root compression input
`(treeRootOutput compressNonRoot pairCV keyInner q.mode q.chunks hne).toRootInput 0` under a fixed
public inner chaining value `keyInner`. -/
@[expose] def blake3MultiModeRootInputWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w : List Bool) : List Bool :=
  match (partialDecModeQuery decBlock).decode w with
  | some q =>
    match treeRootOutputOpt compressNonRoot pairCV keyInner q.mode q.chunks with
    | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0) | none => []
  | none => []

/-- Extract encoded non-root `compressNonRoot`-collision words from two colliding `ModeQuery` words
under a fixed public inner chaining value `keyInner`. -/
@[expose] def extractBlake3MultiModeSubtreeWord (compressNonRoot : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (keyInner : CV) (w₁ w₂ : List Bool) : List Bool × List Bool :=
  match (partialDecModeQuery decBlock).decode w₁, (partialDecModeQuery decBlock).decode w₂ with
  | some q₁, some q₂ =>
    match extractSubtreeCollisionOpt compressNonRoot pairCV keyInner keyInner q₁.mode false
        q₁.chunks q₂.chunks with
    | some p => (encCompressInput CV Block encCV encBlock p.1,
        encCompressInput CV Block encCV encBlock p.2)
    | none => ([], [])
  | _, _ => ([], [])

end KeyedWordDefs

section WordPolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_validChunks {α Param CV Block : Type}
    {encIn : α ↪ List Bool} {encBlock : Block ↪ List Bool}
    (dom : CompressDomain Param CV Block) (nOf : α → ℕ) (dOf : α → Param)
    (hValidBlock : ComputableInPolyTime
      (fun p : α × Block => dom.validBlock (nOf p.1) (dOf p.1) p.2)
      (encProd encIn encBlock) encBool)
    (hCounterBound : ComputableInPolyTime (fun a => dom.counterBound (nOf a) (dOf a))
      encIn encNat)
    (hBlockLenBound : ComputableInPolyTime (fun a => dom.blockLenBound (nOf a) (dOf a))
      encIn encNat) :
    ComputableInPolyTime
      (fun p : α × List (Chunk Block) => dom.validChunks (nOf p.1) (dOf p.1) p.2)
      (encProd encIn (encChunks encBlock)) encBool := by
  have hblkIn : ComputableInPolyTime
      (fun p : α × BlockInput Block =>
        dom.validBlock (nOf p.1) (dOf p.1) p.2.block &&
          decide (p.2.blockLen ≤ dom.blockLenBound (nOf p.1) (dOf p.1)))
      (encProd encIn (encBlockInput Block encBlock)) encBool := by
    have _ : ComputableInPolyTime
        (fun p : α × BlockInput Block => dom.validBlock (nOf p.1) (dOf p.1) p.2.block)
        (encProd encIn (encBlockInput Block encBlock)) encBool :=
      hValidBlock.comp ((fst _ _).prod (by polytime))
    have _ : ComputableInPolyTime
        (fun p : α × BlockInput Block =>
          decide (p.2.blockLen ≤ dom.blockLenBound (nOf p.1) (dOf p.1)))
        (encProd encIn (encBlockInput Block encBlock)) encBool :=
      binary_le' (unary_to_binary.comp (by polytime)) (hBlockLenBound.comp (fst _ _))
    polytime
  have hchunk : ComputableInPolyTime
      (fun p : α × Chunk Block => dom.validChunk (nOf p.1) (dOf p.1) p.2)
      (encProd encIn (encChunk Block encBlock)) encBool := by
    have _ : ComputableInPolyTime
        (fun p : α × Chunk Block =>
          dom.validBlock (nOf p.1) (dOf p.1) p.2.first.block &&
            decide (p.2.first.blockLen ≤ dom.blockLenBound (nOf p.1) (dOf p.1)))
        (encProd encIn (encChunk Block encBlock)) encBool :=
      hblkIn.comp ((fst _ _).prod (by polytime))
    have _ : ComputableInPolyTime
        (fun p : α × Chunk Block =>
          p.2.rest.all fun b =>
            dom.validBlock (nOf p.1) (dOf p.1) b.block &&
              decide (b.blockLen ≤ dom.blockLenBound (nOf p.1) (dOf p.1)))
        (encProd encIn (encChunk Block encBlock)) encBool :=
      allWith hblkIn (fst _ _) (by polytime)
    unfold CompressDomain.validChunk
    polytime
  have _ : ComputableInPolyTime
      (fun p : α × List (Chunk Block) =>
        decide (p.2.length ≤ dom.counterBound (nOf p.1) (dOf p.1)))
      (encProd encIn (encChunks encBlock)) encBool :=
    binary_le' ((length_list_binary (encChunk Block encBlock)).comp (snd _ _))
      (hCounterBound.comp (fst _ _))
  have _ : ComputableInPolyTime
      (fun p : α × List (Chunk Block) => p.2.all (dom.validChunk (nOf p.1) (dOf p.1)))
      (encProd encIn (encChunks encBlock)) encBool :=
    allWith hchunk (fst _ _) (snd _ _)
  unfold CompressDomain.validChunks
  polytime

/-- Polynomial-time certificate for `validBlake3KeyedWord`. -/
theorem computableInPolyTime_validBlake3KeyedWord {α Param CV Block : Type}
    {encIn : α ↪ List Bool} {encBlock : Block ↪ List Bool} (decBlock : Decoder encBlock)
    (dom : CompressDomain Param CV Block) (nOf : α → ℕ) (dOf : α → Param)
    (hValidBlock : ComputableInPolyTime
      (fun p : α × Block => dom.validBlock (nOf p.1) (dOf p.1) p.2)
      (encProd encIn encBlock) encBool)
    (hCounterBound : ComputableInPolyTime (fun a => dom.counterBound (nOf a) (dOf a))
      encIn encNat)
    (hBlockLenBound : ComputableInPolyTime (fun a => dom.blockLenBound (nOf a) (dOf a))
      encIn encNat) :
    ComputableInPolyTime
      (fun p : α × List Bool => validBlake3KeyedWord decBlock dom (nOf p.1) (dOf p.1) p.2)
      (encProd encIn encBits) encBool := by
  have _ := (partialDecChunks decBlock).computable
  have _ := computableInPolyTime_validChunks dom nOf dOf hValidBlock hCounterBound hBlockLenBound
  unfold validBlake3KeyedWord
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `validBlake3MultiModeWord`. -/
theorem computableInPolyTime_validBlake3MultiModeWord {α Param CV Block : Type}
    {encIn : α ↪ List Bool} {encBlock : Block ↪ List Bool} (decBlock : Decoder encBlock)
    (dom : CompressDomain Param CV Block) (nOf : α → ℕ) (dOf : α → Param)
    (hValidBlock : ComputableInPolyTime
      (fun p : α × Block => dom.validBlock (nOf p.1) (dOf p.1) p.2)
      (encProd encIn encBlock) encBool)
    (hCounterBound : ComputableInPolyTime (fun a => dom.counterBound (nOf a) (dOf a))
      encIn encNat)
    (hBlockLenBound : ComputableInPolyTime (fun a => dom.blockLenBound (nOf a) (dOf a))
      encIn encNat) :
    ComputableInPolyTime
      (fun p : α × List Bool => validBlake3MultiModeWord decBlock dom (nOf p.1) (dOf p.1) p.2)
      (encProd encIn encBits) encBool := by
  have _ := (partialDecModeQuery decBlock).computable
  have _ := computableInPolyTime_validChunks dom nOf dOf hValidBlock hCounterBound hBlockLenBound
  unfold validBlake3MultiModeWord
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `extractBlake3CollisionWord`. -/
theorem computableInPolyTime_extractBlake3CollisionWord {Param CV Block : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encParam : Param ↪ List Bool} {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
    (decCV : Decoder encCV) (decBlock : Decoder encBlock)
    {compress : Param → CompressInput CV Block → CV} {pairCV : Param → CV → CV → Block}
    {cvBound : Param → ℕ}
    (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
      (encParamCompress encParam encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encParam encCV) encBlock)
    (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
    (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d) :
    ComputableInPolyTime
      (fun x : (ℕ × Param) × (List Bool × List Bool) =>
        extractBlake3CollisionWord decCV decBlock (compress x.1.2) (pairCV x.1.2) x.2.1 x.2.2)
      (encProd (encProd encUnary encParam) (encProd encBits encBits))
      (encProd encBits encBits) := by
  let et (r : TreeColReq Param CV Block) :=
    extractTreeCollisionOpt (compress r.param) (pairCV r.param) r.q₁ r.q₂
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := (partialDecTreeQuery decCV decBlock).computable
  have _ : ComputableInPolyTime et _ _ :=
    computableInPolyTime_extractTreeCollisionOpt hCompress hPair hCVBound hCVLen
  change ComputableInPolyTime (fun x : (ℕ × Param) × (List Bool × List Bool) =>
    match (partialDecTreeQuery decCV decBlock).decode x.2.1,
      (partialDecTreeQuery decCV decBlock).decode x.2.2 with
    | some q₁, some q₂ =>
      match et ⟨x.1.2, q₁, q₂⟩ with
      | some r => (encCompressInput CV Block encCV encBlock r.1,
          encCompressInput CV Block encCV encBlock r.2)
      | none => ([], [])
    | _, _ => ([], [])) _ _
  option_match_to_elim
  polytime

private theorem computableInPolyTime_blake3RootInputWord_of_dec {α CV Block Q : Type}
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    {encQ : Q ↪ List Bool} (pdec : PartialDecoder encQ)
    (modeOf : Q → Mode) (chunksOf : Q → List (Chunk Block))
    (hMode : ComputableInPolyTime modeOf encQ encMode)
    (hChunks : ComputableInPolyTime chunksOf encQ (encChunks encBlock))
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool =>
      match pdec.decode p.2 with
      | some q =>
        match treeRootOutputOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1)
            (modeOf q) (chunksOf q) with
        | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0)
        | none => []
      | none => []) (encProd encIn encBits) encBits := by
  let tr (r : TreeEvalReq α CV Block) :=
    treeRootOutputOpt (compressNonRoot r.param) (pairCV r.param) r.key r.mode r.chunks
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := pdec.computable
  have _ := hMode
  have _ := hChunks
  have _ : ComputableInPolyTime tr _ _ :=
    computableInPolyTime_treeRootOutputOpt hCompress hPair hCVBound hCVLen
  have _ := hKey
  change ComputableInPolyTime (fun p : α × List Bool =>
    match pdec.decode p.2 with
    | some q =>
      match tr ⟨p.1, keyInner p.1, modeOf q, chunksOf q⟩ with
      | some o => encCompressInput CV Block encCV encBlock (o.toRootInput 0)
      | none => []
    | none => []) _ _
  unfold Output.toRootInput
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `blake3KeyedRootInputWord`. -/
theorem computableInPolyTime_blake3KeyedRootInputWord {α CV Block : Type}
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool =>
      blake3KeyedRootInputWord encCV decBlock (compressNonRoot p.1) (pairCV p.1) (keyInner p.1) p.2)
      (encProd encIn encBits) encBits :=
  (computableInPolyTime_blake3RootInputWord_of_dec encCV (partialDecChunks decBlock)
    (fun _ => .keyedHash) id (.const _) .id' hCompress hPair hKey hCVBound hCVLen).of_enc_eq
    fun p => by
      simp only [blake3KeyedRootInputWord]
      cases (partialDecChunks decBlock).decode p.2 <;> rfl

/-- Polynomial-time certificate for `blake3MultiModeRootInputWord`. -/
theorem computableInPolyTime_blake3MultiModeRootInputWord {α CV Block : Type}
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool =>
      blake3MultiModeRootInputWord encCV decBlock (compressNonRoot p.1) (pairCV p.1)
        (keyInner p.1) p.2) (encProd encIn encBits) encBits :=
  (computableInPolyTime_blake3RootInputWord_of_dec encCV (partialDecModeQuery decBlock)
    ModeQuery.mode ModeQuery.chunks (by polytime) (by polytime) hCompress hPair hKey hCVBound
    hCVLen).of_enc_eq fun p => by
      simp only [blake3MultiModeRootInputWord]
      cases (partialDecModeQuery decBlock).decode p.2 <;> rfl

private theorem computableInPolyTime_extractBlake3SubtreeWord_of_dec {α CV Block Q : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    {encQ : Q ↪ List Bool} (pdec : PartialDecoder encQ)
    (modeOf : Q → Mode) (chunksOf : Q → List (Chunk Block))
    (hMode : ComputableInPolyTime modeOf encQ encMode)
    (hChunks : ComputableInPolyTime chunksOf encQ (encChunks encBlock))
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      match pdec.decode p.2.1, pdec.decode p.2.2 with
      | some q₁, some q₂ =>
        match extractSubtreeCollisionOpt (compressNonRoot p.1) (pairCV p.1) (keyInner p.1)
            (keyInner p.1) (modeOf q₁) false (chunksOf q₁) (chunksOf q₂) with
        | some r => (encCompressInput CV Block encCV encBlock r.1,
            encCompressInput CV Block encCV encBlock r.2)
        | none => ([], [])
      | _, _ => ([], [])) (encProd encIn (encProd encBits encBits)) (encProd encBits encBits) := by
  let es (r : SubtreeColReq α CV Block) :=
    extractSubtreeCollisionOpt (compressNonRoot r.param) (pairCV r.param) r.key₁ r.key₂ r.mode
      r.isRoot r.chunks₁ r.chunks₂
  have _ : ComputableInPolyTime (fun x : CompressInput CV Block =>
      encCompressInput CV Block encCV encBlock x)
      (encCompressInput CV Block encCV encBlock) encBits := id'.of_enc_eq fun _ => rfl
  have _ := pdec.computable
  have _ := hMode
  have _ := hChunks
  have _ : ComputableInPolyTime es _ _ :=
    computableInPolyTime_extractSubtreeCollisionOpt hCompress hPair hCVBound hCVLen
  have _ := hKey
  change ComputableInPolyTime (fun p : α × List Bool × List Bool =>
    match pdec.decode p.2.1, pdec.decode p.2.2 with
    | some q₁, some q₂ =>
      match es ⟨p.1, keyInner p.1, keyInner p.1, modeOf q₁, false, chunksOf q₁, chunksOf q₂⟩ with
      | some r => (encCompressInput CV Block encCV encBlock r.1,
          encCompressInput CV Block encCV encBlock r.2)
      | none => ([], [])
    | _, _ => ([], [])) _ _
  option_match_to_elim
  polytime

/-- Polynomial-time certificate for `extractBlake3KeyedSubtreeWord`. -/
theorem computableInPolyTime_extractBlake3KeyedSubtreeWord {α CV Block : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      extractBlake3KeyedSubtreeWord encCV decBlock (compressNonRoot p.1) (pairCV p.1)
        (keyInner p.1) p.2.1 p.2.2)
      (encProd encIn (encProd encBits encBits)) (encProd encBits encBits) :=
  (computableInPolyTime_extractBlake3SubtreeWord_of_dec encCV (partialDecChunks decBlock)
    (fun _ => .keyedHash) id (.const _) .id' hCompress hPair hKey hCVBound hCVLen).of_enc_eq
    fun p => by
      simp only [extractBlake3KeyedSubtreeWord]
      cases (partialDecChunks decBlock).decode p.2.1 <;>
        cases (partialDecChunks decBlock).decode p.2.2 <;> rfl

/-- Polynomial-time certificate for `extractBlake3MultiModeSubtreeWord`. -/
theorem computableInPolyTime_extractBlake3MultiModeSubtreeWord {α CV Block : Type}
    [DecidableEq CV] [DecidableEq Block]
    {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
    (decBlock : Decoder encBlock)
    {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
    {keyInner : α → CV} {cvBound : α → ℕ}
    (hCompress : ComputableInPolyTime
      (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
      (encParamCompress encIn encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encIn encCV) encBlock)
    (hKey : ComputableInPolyTime keyInner encIn encCV)
    (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
    (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a) :
    ComputableInPolyTime (fun p : α × List Bool × List Bool =>
      extractBlake3MultiModeSubtreeWord encCV decBlock (compressNonRoot p.1) (pairCV p.1)
        (keyInner p.1) p.2.1 p.2.2)
      (encProd encIn (encProd encBits encBits)) (encProd encBits encBits) :=
  (computableInPolyTime_extractBlake3SubtreeWord_of_dec encCV (partialDecModeQuery decBlock)
    ModeQuery.mode ModeQuery.chunks (by polytime) (by polytime) hCompress hPair hKey hCVBound
    hCVLen).of_enc_eq fun p => by
      simp only [extractBlake3MultiModeSubtreeWord]
      cases (partialDecModeQuery decBlock).decode p.2.1 <;>
        cases (partialDecModeQuery decBlock).decode p.2.2 <;> rfl

end WordPolyTime

end Cslib.Crypto.Protocols.Hash.Blake3
