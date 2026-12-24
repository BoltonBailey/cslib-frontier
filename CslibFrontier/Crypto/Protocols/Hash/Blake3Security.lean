/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Hash.Blake3ExtractPolyTime
public import CslibFrontier.Crypto.Protocols.Hash.Blake3Tree
public import CslibFrontier.Crypto.Protocols.Hash.HashThenPRFWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.BitString -- shake: keep
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.RealizePPT

/-!
# Probabilistic Security Games and Reductions for BLAKE3 Tree Mode

Probabilistic security games and uniform PPT reductions for the BLAKE3 binary tree hashing mode
([C2SPBLAKE3], Sections 1.1-1.3, 2.4, 3.1, and 4.1-4.3, with Section 5.1 deferring the incremental
CV-stack merge/finalization algorithm used in `Blake3PolyTime` to `blake3.pdf` Section 5.1.2,
Listing 1, pp. 15-17):

1. **Game 1: Tree-Mode CRHF (`collisionGameFor`):** wires `extractTreeCollision` into
   `Cslib.Crypto.collisionGameFor` for both multi-mode `(key, mode, chunks)` and fixed-`(key, mode)`
   queries over strict canonical `PartialDecoder` encodings parameterized by a `(n, d)`-indexed
   `CompressDomain Param CV Block` (`validCV`, `validBlock`, `counter < counterBound n d`,
   `blockLen ≤ blockLenBound n d` with `64 ≤ blockLenBound n d`, and the 7 defined BLAKE3 flag
   bits `flags &&& ~~~0x7f#32 = 0#32`). Requires only that `compress d` preserves `dom.validCV`,
   `pairCV d` maps valid CVs to `dom.validBlock` and is injective on pairs of `compress` outputs
   (directly instantiating raw fixed-length concatenation `l ++ r` from [C2SPBLAKE3] Section 4.3.1
   as well as globally injective pairings). Proves zero-loss bounds, strict-PPT certificates, and
   asymptotic `CollisionResistantForOn` transfers.
   *Model boundaries:* for asymptotic `CollisionResistantForOn` transfers, `CV` and `Block` must
   be unbounded carriers (such as `List Bool`) whose `(n, d)`-dependent fixed-length slices are
   carved out by `dom.validCV` and `dom.validBlock` (a finite `CV` carrier cannot satisfy
   asymptotic `hCR` by pigeonhole, while the concrete bound `succProbability_blake3CollisionGame_le`
   applies directly to fixed-width types such as `BitString 256`); queries are pre-chunked
   non-empty `TreeQuery` lists (byte-stream splitting into 1024-byte chunks of at most 16
   zero-padded 64-byte blocks per Sections 1.3 and 4.2 is not enforced, though `blockLenBound`
   directly supports `blockLen ≤ 64` and `counterBound` supports `counter < 2^64`); `Mode` models
   single-tree mode flags with caller-supplied `key : CV` rather than two-phase `derive_key`
   composition (Section 4.1); `treeRoot` computes only the default 32-byte truncated root digest at
   `outputCounter = 0` (Section 4.3.2, not full 64-byte / multi-block XOF from Section 4.4); and
   `setup : ℕ → PMF Param` is arbitrary.
2. **Games 2-4: Externally-Root-Keyed Hash-then-PRF / MAC Wrapper (concrete reduction bounds;
   NOT native single-key BLAKE3 `keyed_hash`):** library-original concrete reductions for an
   externally-root-keyed wrapper `k ↦ compressRoot k ((treeRootOutput compressNonRoot pairCV
   keyInner ...).toRootInput 0)` in which a fixed public `keyInner : CV` parameterizes all non-root
   `compressNonRoot` calls (`flags &&& flagRoot = 0#32`) and a separate uniform external root key
   `k : RootKey` evaluates `compressRoot k` on `validRootCompressWord` (`flags &&& flagRoot =
   flagRoot`), all guarded by a `CompressDomain Param CV Block` at `(n, d)` (`validCV`,
   `validBlock`, `counter < counterBound n d`, `blockLen ≤ blockLenBound n d` with
   `64 ≤ blockLenBound n d`, and the 7 defined BLAKE3 flag bits `flags &&& ~~~0x7f#32 = 0#32`) so
   out-of-range `ℕ` `blockLen`/`counter` wrap-around and undefined flag bits are excluded.
   *Gap to native single-key BLAKE3 (`Mode.keyedHash`):* `CompressInput` has no external key slot;
   while 1-block chunks (`0x1b#32`) and multi-chunk parent roots (`0x1c#32`) place the key in
   `inp.cv`, a multi-block single chunk (65 to 1024 bytes, `chunks = [⟨b₀, b₁ :: rest⟩]`) feeds `K`
   only into block 0 (`0x11#32`) and chains `cv₁` through `chunkTail`, leaving the root input
   (`0x1a#32`, `CHUNK_END | ROOT | KEYED_HASH`) without `K` at all. Hence native single-key BLAKE3
   PRF/MAC security cannot be obtained from `compressRoot k` via a related-key or dual-PRF step
   alone: it requires keeping `keyInner` secret plus a `cv`-keyed PRF assumption and a cascade-PRF
   reduction along `chunkTail` (demonstrated by a checked 2-block single-chunk `0x1a#32` attack
   witness below).
   *Game 2 (`prfAdvantage_blake3ExternalRootKeyed_le`)* bounds the single-mode (`Mode.keyedHash`)
   externally-root-keyed wrapper by `rootPRFAdvantage` plus non-root subtree collision probability.
   *Game 3 (`succProbability_blake3ExternalRootMacEufCmaGame_le` and
   `succProbability_blake3ExternalRootMacEufCmaGame_le_rootPRF_add_crhf`)* reduces adaptive forgery
   for this externally-root-keyed wrapper to Game 2 plus `1 / Fintype.card CV`.
   *Game 4 (`prfAdvantage_blake3ExternalRootMultiMode_le`)* analyzes cross-mode compression-flag
   separation across all four `Mode` values under a single shared external `RootKey` (note that in
   [C2SPBLAKE3] Section 4.1, `Mode.hash` and Phase-1 `Mode.deriveKeyContext` use public `IV`
   without a secret key, and Phase-2 `Mode.deriveKeyMaterial` uses the context-derived key rather
   than a shared raw key).

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 1.1-1.3, 2.4, 3.1, and 4.1-4.3 (with Section 5.1 deferring the
  incremental CV-stack algorithm to `blake3.pdf` Section 5.1.2, Listing 1).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023],
  Section 6.3 (Theorem 6.2, PRF-to-MAC), Section 7.3 (hash-then-PRF paradigm), and Section 8.1
  (Attack Game 8.1 and Definitions 8.1-8.2, collision resistance).
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Hash Cslib.Crypto.Protocols.Hash.Blake3Tree
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Non-root domain separation and split-compression agreement -/

private theorem mode_flag_and_root (m : Mode) : m.flag &&& flagRoot = 0#32 := by
  cases m <;> decide

private theorem rootFlag_set {CV Block : Type*} (o : Output CV Block) :
    (o.toRootInput 0).flags &&& flagRoot = flagRoot := by
  ext i
  simp only [Output.toRootInput_flags, BitVec.getElem_and, BitVec.getElem_or]
  cases o.flags[i] <;> cases flagRoot[i] <;> rfl

private theorem chunkTraceTail_nonRoot {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (chunkIdx : ℕ) (mode : Mode) :
    ∀ (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block))
      (acc : List (CompressInput CV Block)),
      (∀ x ∈ acc, x.flags &&& flagRoot = 0#32) →
      ∀ x ∈ chunkTraceTail compress chunkIdx chunkIdx mode (flagChunkEnd ||| mode.flag ||| 0#32)
        cv cur rest acc, x.flags &&& flagRoot = 0#32
  | _, _, [], acc, hacc, x, hx => by
    simp only [chunkTraceTail, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · dsimp only; cases mode <;> decide
    · exact hacc x hmem
  | _, _, next :: more, acc, hacc, x, hx => by
    refine chunkTraceTail_nonRoot compress chunkIdx mode _ next more _ (fun y hy => ?_) x hx
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact mode_flag_and_root mode
    · exact hacc y hmem

private theorem chunkTrace_nonRoot {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (key : CV) (chunkIdx : ℕ) (mode : Mode) (c : Chunk Block) :
    ∀ x ∈ chunkTrace compress key chunkIdx mode false c, x.flags &&& flagRoot = 0#32 := by
  cases hrest : c.rest with
  | nil =>
    intro x hx
    simp only [chunkTrace, hrest, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
    subst hx
    dsimp only; cases mode <;> decide
  | cons next more =>
    simp only [chunkTrace, hrest, Bool.false_eq_true, ↓reduceIte]
    refine chunkTraceTail_nonRoot compress chunkIdx mode _ next more _ fun y hy => ?_
    simp only [List.mem_singleton] at hy
    subst hy
    dsimp only; cases mode <;> decide

private theorem extractChunkCollision_nonRoot {CV Block : Type*} [DecidableEq CV]
    [DecidableEq Block] (compress : CompressInput CV Block → CV) (key₁ key₂ : CV)
    (chunkIdx : ℕ) (mode : Mode) (c₁ c₂ : Chunk Block) :
    let p := extractChunkCollision compress key₁ key₂ chunkIdx mode false c₁ c₂
    p.1.flags &&& flagRoot = 0#32 ∧ p.2.flags &&& flagRoot = 0#32 := by
  dsimp only [extractChunkCollision]
  cases hfind : ((chunkTrace compress key₁ chunkIdx mode false c₁).zip
      (chunkTrace compress key₂ chunkIdx mode false c₂)).find? (fun p => decide (p.1 ≠ p.2)) with
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    exact ⟨chunkTrace_nonRoot compress key₁ chunkIdx mode c₁ p.1 (List.of_mem_zip hmem).1,
      chunkTrace_nonRoot compress key₂ chunkIdx mode c₂ p.2 (List.of_mem_zip hmem).2⟩
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte, Output.toInput_flags]
    have h₁ : (chunkOutput compress key₁ chunkIdx mode c₁).flags &&& flagRoot = 0#32 := by
      simpa only [subtreeOutput_singleton] using
        subtreeOutput_flags_and_root compress (fun _ _ => c₁.first.block) key₁ mode chunkIdx [c₁]
          (List.cons_ne_nil _ _)
    have h₂ : (chunkOutput compress key₂ chunkIdx mode c₂).flags &&& flagRoot = 0#32 := by
      simpa only [subtreeOutput_singleton] using
        subtreeOutput_flags_and_root compress (fun _ _ => c₂.first.block) key₂ mode chunkIdx [c₂]
          (List.cons_ne_nil _ _)
    exact ⟨h₁, h₂⟩

private theorem extractSubtreeCollisionFuel_nonRoot {CV Block : Type*} [DecidableEq CV]
    [DecidableEq Block] (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key₁ key₂ : CV) (mode : Mode) :
    ∀ (fuel base : ℕ) (cs₁ : List (Chunk Block)) (hne₁ : cs₁ ≠ [])
      (cs₂ : List (Chunk Block)) (hne₂ : cs₂ ≠ []) (hle : cs₁.length + cs₂.length ≤ fuel),
      let p := extractSubtreeCollisionFuel compress pairCV key₁ key₂ mode fuel base false
        cs₁ hne₁ cs₂ hne₂ hle
      p.1.flags &&& flagRoot = 0#32 ∧ p.2.flags &&& flagRoot = 0#32
  | 0, _, cs₁, hne₁, _, _, hle => absurd (List.length_pos_of_ne_nil hne₁) (by omega)
  | fuel + 1, base, cs₁, hne₁, cs₂, hne₂, hle => by
    match cs₁, hne₁, cs₂, hne₂ with
    | [], h, _, _ | _, _, [], h => exact absurd rfl h
    | [c₁], _, [c₂], _ => exact extractChunkCollision_nonRoot compress key₁ key₂ base mode c₁ c₂
    | [c₁], _, c₂₁ :: c₂₂ :: r₂, _ =>
      simp only [extractSubtreeCollisionFuel, Bool.false_eq_true, ↓reduceIte, Output.toInput_flags]
      have h₁ : (chunkOutput compress key₁ base mode c₁).flags &&& flagRoot = 0#32 := by
        simpa only [subtreeOutput_singleton] using
          subtreeOutput_flags_and_root compress pairCV key₁ mode base [c₁] (List.cons_ne_nil _ _)
      exact ⟨h₁, subtreeOutput_flags_and_root compress pairCV key₂ mode base _ _⟩
    | c₁₁ :: c₁₂ :: r₁, _, [c₂], _ =>
      simp only [extractSubtreeCollisionFuel, Bool.false_eq_true, ↓reduceIte, Output.toInput_flags]
      have h₂ : (chunkOutput compress key₂ base mode c₂).flags &&& flagRoot = 0#32 := by
        simpa only [subtreeOutput_singleton] using
          subtreeOutput_flags_and_root compress pairCV key₂ mode base [c₂] (List.cons_ne_nil _ _)
      exact ⟨subtreeOutput_flags_and_root compress pairCV key₁ mode base _ _, h₂⟩
    | c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _ =>
      simp only [extractSubtreeCollisionFuel, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [Output.toInput_flags]
        exact ⟨subtreeOutput_flags_and_root compress pairCV key₁ mode base _ _,
          subtreeOutput_flags_and_root compress pairCV key₂ mode base _ _⟩
      · exact extractSubtreeCollisionFuel_nonRoot compress pairCV key₁ key₂ mode fuel base _ _ _ _ _
      · exact extractSubtreeCollisionFuel_nonRoot compress pairCV key₁ key₂ mode fuel _ _ _ _ _ _

private theorem treeRootOutput_counter {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (chunks : List (Chunk Block))
    (hne : chunks ≠ []) :
    (treeRootOutput compress pairCV key mode chunks hne).counter = 0 := by
  match chunks, hne with
  | [], h => exact absurd rfl h
  | [c], _ => simp only [treeRootOutput, subtreeOutput_singleton, chunkOutput_counter]
  | c₁ :: c₂ :: r, _ =>
    simp only [treeRootOutput, subtreeOutput, List.length_cons, subtreeOutputFuel, parentOutput]

/-- **Root-Input Injectivity on Mode and Pre-Root `Output`**: matching `toRootInput 0` forces both
the BLAKE3 mode and the entire pre-root `Output` node to coincide. -/
theorem treeRootOutput_eq_of_toRootInput_eq {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block) (key : CV)
    {mode₁ mode₂ : Mode} {chunks₁ : List (Chunk Block)} {hne₁ : chunks₁ ≠ []}
    {chunks₂ : List (Chunk Block)} {hne₂ : chunks₂ ≠ []}
    (h : (treeRootOutput compress pairCV key mode₁ chunks₁ hne₁).toRootInput 0 =
      (treeRootOutput compress pairCV key mode₂ chunks₂ hne₂).toRootInput 0) :
    mode₁ = mode₂ ∧
      treeRootOutput compress pairCV key mode₁ chunks₁ hne₁ =
        treeRootOutput compress pairCV key mode₂ chunks₂ hne₂ := by
  have hm : mode₁ = mode₂ := by
    by_contra hne
    exact rootInput_flags_ne_of_mode_ne compress pairCV key key hne chunks₁ hne₁ chunks₂ hne₂ 0 0
      (congrArg CompressInput.flags h)
  subst hm
  refine ⟨rfl, ?_⟩
  have hclear (f : BitVec 32) (hf : f &&& flagRoot = 0#32) :
      (f ||| flagRoot) &&& ~~~flagRoot = f := by
    ext i
    have hi := congrArg (fun v => v[i]) hf
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
      BitVec.getElem_zero] at hi ⊢
    cases hf1 : f[i] <;> cases hf2 : flagRoot[i] <;> simp_all
  have hf := congrArg (fun x => x.flags &&& ~~~flagRoot) h
  simp only [treeRootOutput, Output.toRootInput_flags,
    hclear _ (subtreeOutput_flags_and_root compress pairCV key mode₁ 0 chunks₁ hne₁),
    hclear _ (subtreeOutput_flags_and_root compress pairCV key mode₁ 0 chunks₂ hne₂)] at hf
  have hcv := congrArg CompressInput.cv h
  have hblk := congrArg CompressInput.block h
  have hlen := congrArg CompressInput.blockLen h
  have hcnt := (treeRootOutput_counter compress pairCV key mode₁ chunks₁ hne₁).trans
    (treeRootOutput_counter compress pairCV key mode₁ chunks₂ hne₂).symm
  cases ho₁ : treeRootOutput compress pairCV key mode₁ chunks₁ hne₁
  cases ho₂ : treeRootOutput compress pairCV key mode₁ chunks₂ hne₂
  simp only [treeRootOutput] at ho₁ ho₂
  simp only [treeRootOutput, ho₁, ho₂, Output.toRootInput] at hcv hblk hlen hf hcnt
  simp only [hcv, hblk, hcnt, hlen, hf]

private theorem chunkTraceTail_parts {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (mode : Mode) :
    ∀ (rest : List (BlockInput Block)) (cv : CV) (cur : BlockInput Block)
      (acc : List (CompressInput CV Block)),
      ∃ tl,
        chunkTraceTail compress 0 0 mode (flagChunkEnd ||| mode.flag ||| 0#32) cv cur rest acc =
          (chunkTail compress 0 mode cv cur rest).toInput :: tl ∧
        chunkTraceTail compress 0 0 mode (flagChunkEnd ||| mode.flag ||| flagRoot) cv cur rest acc =
          (chunkTail compress 0 mode cv cur rest).toRootInput 0 :: tl
  | [], cv, cur, acc =>
    ⟨acc, by simp only [chunkTraceTail, chunkTail, Output.toInput, BitVec.or_zero],
      by simp only [chunkTraceTail, chunkTail, Output.toRootInput]⟩
  | next :: more, cv, cur, acc =>
    chunkTraceTail_parts compress mode more _ next _

private theorem chunkTrace_parts {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (key : CV) (mode : Mode) (c : Chunk Block) :
    ∃ tl,
      chunkTrace compress key 0 mode false c = (chunkOutput compress key 0 mode c).toInput :: tl ∧
      chunkTrace compress key 0 mode true c =
        (chunkOutput compress key 0 mode c).toRootInput 0 :: tl := by
  cases hrest : c.rest with
  | nil =>
    refine ⟨[], ?_, ?_⟩ <;>
      simp only [chunkTrace, chunkOutput, hrest, Bool.false_eq_true, ↓reduceIte, Output.toInput,
        Output.toRootInput, BitVec.or_zero, BitVec.or_assoc]
  | cons next more =>
    simp only [chunkTrace, chunkOutput, hrest, Bool.false_eq_true, ↓reduceIte]
    exact chunkTraceTail_parts compress mode more _ next _

private theorem extractSubtreeCollision_false_eq_tree {CV Block : Type*} [DecidableEq CV]
    [DecidableEq Block] (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) {cs₁ : List (Chunk Block)} (hne₁ : cs₁ ≠ [])
    {cs₂ : List (Chunk Block)} (hne₂ : cs₂ ≠ [])
    (hout : treeRootOutput compress pairCV key mode cs₁ hne₁ =
      treeRootOutput compress pairCV key mode cs₂ hne₂)
    (htne : (extractTreeCollision compress pairCV key mode cs₁ hne₁ key mode cs₂ hne₂).1 ≠
      (extractTreeCollision compress pairCV key mode cs₁ hne₁ key mode cs₂ hne₂).2) :
    extractSubtreeCollisionFuel compress pairCV key key mode (cs₁.length + cs₂.length) 0 false
        cs₁ hne₁ cs₂ hne₂ le_rfl =
      extractTreeCollision compress pairCV key mode cs₁ hne₁ key mode cs₂ hne₂ := by
  simp only [extractTreeCollision, ↓reduceIte] at htne ⊢
  match cs₁, hne₁, cs₂, hne₂ with
  | [], h, _, _ | _, _, [], h => exact absurd rfl h
  | [c₁], _, [c₂], _ =>
    simp only [treeRootOutput, subtreeOutput_singleton] at hout
    obtain ⟨tl₁, hf₁, ht₁⟩ := chunkTrace_parts compress key mode c₁
    obtain ⟨tl₂, hf₂, ht₂⟩ := chunkTrace_parts compress key mode c₂
    simp only [extractSubtreeCollisionFuel, extractChunkCollision, hf₁, hf₂, ht₁, ht₂,
      List.zip_cons_cons, List.find?_cons, hout, ne_eq, not_true_eq_false, decide_false] at htne ⊢
    cases hfind : (tl₁.zip tl₂).find? (fun p => decide (p.1 ≠ p.2)) with
    | some p => rfl
    | none => simp only [hfind, ↓reduceIte] at htne; exact absurd trivial htne
  | [c₁], _, c₂₁ :: c₂₂ :: r₂, _ =>
    have hfl := congrArg Output.flags hout
    simp only [treeRootOutput, subtreeOutput, List.length_cons, subtreeOutputFuel,
      parentOutput_flags] at hfl
    have hneq := parentOutput_flags_ne_chunkOutput_flags compress pairCV key key mode mode key key 0
      c₁ 0#32 (by decide)
    simp only [parentOutput_flags, BitVec.or_zero] at hneq
    exact absurd hfl.symm hneq
  | c₁₁ :: c₁₂ :: r₁, _, [c₂], _ =>
    have hfl := congrArg Output.flags hout
    simp only [treeRootOutput, subtreeOutput, List.length_cons, subtreeOutputFuel,
      parentOutput_flags] at hfl
    have hneq := parentOutput_flags_ne_chunkOutput_flags compress pairCV key key mode mode key key 0
      c₂ 0#32 (by decide)
    simp only [parentOutput_flags, BitVec.or_zero] at hneq
    exact absurd hfl hneq
  | c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _ =>
    simp only [treeRootOutput] at hout
    simp only [List.length_cons, extractSubtreeCollisionFuel, Bool.false_eq_true, ↓reduceIte, hout,
      ne_eq, not_true_eq_false]

/-- **Non-Root Subtree Collision Extraction**: distinct `(mode, chunks)` inputs colliding on
`(treeRootOutput compressNonRoot ...).toRootInput 0` must share the same mode and explicitly yield
a `compressNonRoot` collision whose flags both have `flagRoot` clear (strictly disjoint from every
root compression call by `rootInput_flags_ne_nonRoot`). -/
theorem extractNonRootSubtreeCollision_spec {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compressNonRoot : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (hpair : ∀ i₁ i₂ j₁ j₂,
      pairCV (compressNonRoot i₁) (compressNonRoot i₂) =
          pairCV (compressNonRoot j₁) (compressNonRoot j₂) →
        compressNonRoot i₁ = compressNonRoot j₁ ∧ compressNonRoot i₂ = compressNonRoot j₂)
    (key : CV)
    {mode₁ mode₂ : Mode} {chunks₁ : List (Chunk Block)} {hne₁ : chunks₁ ≠ []}
    {chunks₂ : List (Chunk Block)} {hne₂ : chunks₂ ≠ []}
    (hne : (mode₁, chunks₁) ≠ (mode₂, chunks₂))
    (hcol : (treeRootOutput compressNonRoot pairCV key mode₁ chunks₁ hne₁).toRootInput 0 =
      (treeRootOutput compressNonRoot pairCV key mode₂ chunks₂ hne₂).toRootInput 0) :
    mode₁ = mode₂ ∧
      let p := extractSubtreeCollisionFuel compressNonRoot pairCV key key mode₁
        (chunks₁.length + chunks₂.length) 0 false chunks₁ hne₁ chunks₂ hne₂ le_rfl
      p.1 ≠ p.2 ∧ compressNonRoot p.1 = compressNonRoot p.2 ∧
        p.1.flags &&& flagRoot = 0#32 ∧ p.2.flags &&& flagRoot = 0#32 := by
  obtain ⟨rfl, hout⟩ := treeRootOutput_eq_of_toRootInput_eq compressNonRoot pairCV key hcol
  have hqne : (key, mode₁, chunks₁) ≠ (key, mode₁, chunks₂) :=
    fun h => hne (Prod.ext rfl (Prod.mk.inj (Prod.mk.inj h).2).2)
  have hrootCol : treeRoot compressNonRoot pairCV key mode₁ chunks₁ hne₁ =
      treeRoot compressNonRoot pairCV key mode₁ chunks₂ hne₂ :=
    congrArg (Output.rootChainingValue compressNonRoot) hout
  obtain ⟨htne, htcol⟩ :=
    extractTreeCollision_spec compressNonRoot pairCV hpair hqne hrootCol
  have heq := extractSubtreeCollision_false_eq_tree compressNonRoot pairCV key mode₁ hne₁ hne₂
    hout htne
  obtain ⟨hf₁, hf₂⟩ := extractSubtreeCollisionFuel_nonRoot compressNonRoot pairCV key key mode₁
    (chunks₁.length + chunks₂.length) 0 chunks₁ hne₁ chunks₂ hne₂ le_rfl
  exact ⟨rfl, heq ▸ htne, heq ▸ htcol, hf₁, hf₂⟩

private theorem chunkTail_congr_nonRoot {CV Block : Type*} {c₁ c₂ : CompressInput CV Block → CV}
    (h : ∀ inp, inp.flags &&& flagRoot = 0#32 → c₁ inp = c₂ inp) (chunkIdx : ℕ) (mode : Mode) :
    ∀ (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block)),
      chunkTail c₁ chunkIdx mode cv cur rest = chunkTail c₂ chunkIdx mode cv cur rest
  | _, _, [] => rfl
  | _, _, next :: more => by
    dsimp only [chunkTail]
    rw [h _ (by dsimp only; exact mode_flag_and_root mode)]
    exact chunkTail_congr_nonRoot h chunkIdx mode _ next more

private theorem chunkOutput_congr_nonRoot {CV Block : Type*} {c₁ c₂ : CompressInput CV Block → CV}
    (h : ∀ inp, inp.flags &&& flagRoot = 0#32 → c₁ inp = c₂ inp) (key : CV) (chunkIdx : ℕ)
    (mode : Mode) (chunk : Chunk Block) :
    chunkOutput c₁ key chunkIdx mode chunk = chunkOutput c₂ key chunkIdx mode chunk := by
  cases hrest : chunk.rest with
  | nil => simp only [chunkOutput, hrest]
  | cons next more =>
    dsimp only [chunkOutput]
    rw [hrest]
    dsimp only
    rw [h _ (by dsimp only; cases mode <;> decide)]
    exact chunkTail_congr_nonRoot h chunkIdx mode _ next more

private theorem subtreeOutputFuel_flags_and_root {CV Block : Type*}
    (c : CompressInput CV Block → CV) (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    ∀ (fuel base : ℕ) (chunks : List (Chunk Block)) (hne : chunks ≠ [])
      (hle : chunks.length ≤ fuel),
      (subtreeOutputFuel c pairCV key mode fuel base chunks hne hle).flags &&& flagRoot = 0#32
  | 0, _, cs, hne, hle => absurd (List.length_pos_of_ne_nil hne) (by omega)
  | _ + 1, _, [], hne, _ => absurd rfl hne
  | _ + 1, base, [ch], _, _ => by
    simpa only [subtreeOutputFuel, subtreeOutput_singleton] using
      subtreeOutput_flags_and_root c pairCV key mode base [ch] (List.cons_ne_nil _ _)
  | _ + 1, _, _ :: _ :: _, _, _ => by
    simp only [subtreeOutputFuel, parentOutput_flags]
    cases mode <;> decide

private theorem subtreeOutputFuel_congr_nonRoot {CV Block : Type*}
    {c₁ c₂ : CompressInput CV Block → CV}
    (h : ∀ inp, inp.flags &&& flagRoot = 0#32 → c₁ inp = c₂ inp)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    ∀ (fuel base : ℕ) (chunks : List (Chunk Block)) (hne : chunks ≠ [])
      (hle : chunks.length ≤ fuel),
      subtreeOutputFuel c₁ pairCV key mode fuel base chunks hne hle =
        subtreeOutputFuel c₂ pairCV key mode fuel base chunks hne hle
  | 0, _, cs, hne, hle => absurd (List.length_pos_of_ne_nil hne) (by omega)
  | _ + 1, _, [], hne, _ => absurd rfl hne
  | _ + 1, base, [c], _, _ => chunkOutput_congr_nonRoot h key base mode c
  | fuel + 1, base, c₁' :: c₂' :: rest, _, hle => by
    dsimp only [subtreeOutputFuel]
    have hpos := largestPowerOfTwoLt_pos (n := (c₁' :: c₂' :: rest).length) (by simp)
    have hlt := largestPowerOfTwoLt_lt (n := (c₁' :: c₂' :: rest).length) (by simp)
    have hL := subtreeOutputFuel_congr_nonRoot h pairCV key mode fuel base
      ((c₁' :: c₂' :: rest).take (largestPowerOfTwoLt (c₁' :: c₂' :: rest).length))
      (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
      (by rw [List.length_take]; omega)
    have hR := subtreeOutputFuel_congr_nonRoot h pairCV key mode fuel
      (base + largestPowerOfTwoLt (c₁' :: c₂' :: rest).length)
      ((c₁' :: c₂' :: rest).drop (largestPowerOfTwoLt (c₁' :: c₂' :: rest).length))
      (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega))
      (by rw [List.length_drop]; omega)
    simp only [Output.chainingValue_eq]
    rw [hL, hR,
      h _ (by simp only [Output.toInput_flags]; exact subtreeOutputFuel_flags_and_root ..),
      h _ (by simp only [Output.toInput_flags]; exact subtreeOutputFuel_flags_and_root ..)]

/-- **Deterministic Split-Compression Identity (unkeyed):** any compression function `compress`
agreeing with `compressNonRoot` on non-root flags (`flags &&& flagRoot = 0#32`) and with
`compressRoot` on root flags (`flags &&& flagRoot = flagRoot`) evaluates `treeRoot` identically to
applying `compressRoot` to `(treeRootOutput compressNonRoot ...).toRootInput 0`. Note that this
identity has no external `RootKey` and does not identify native single-key BLAKE3 `keyed_hash` with
`blake3ExternalRootKeyedPRFRealGame`. -/
theorem treeRoot_splitCompress_eq {CV Block : Type*}
    {compress compressNonRoot compressRoot : CompressInput CV Block → CV}
    (hNonRoot : ∀ inp, inp.flags &&& flagRoot = 0#32 → compress inp = compressNonRoot inp)
    (hRoot : ∀ inp, inp.flags &&& flagRoot = flagRoot → compress inp = compressRoot inp)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (chunks : List (Chunk Block))
    (hne : chunks ≠ []) :
    treeRoot compress pairCV key mode chunks hne =
      compressRoot ((treeRootOutput compressNonRoot pairCV key mode chunks hne).toRootInput 0) := by
  have hout : treeRootOutput compress pairCV key mode chunks hne =
      treeRootOutput compressNonRoot pairCV key mode chunks hne :=
    subtreeOutputFuel_congr_nonRoot hNonRoot pairCV key mode chunks.length 0 chunks hne le_rfl
  rw [treeRoot, Output.rootChainingValue_eq, hout]
  exact hRoot _ (rootFlag_set _)

/-! ### Game 1: BLAKE3 Tree-Mode CRHF security games and reductions -/

section ValidDomain

variable {Param CV Block : Type} (dom : CompressDomain Param CV Block)
  (compress : Param → CompressInput CV Block → CV) (pairCV : Param → CV → CV → Block)

private theorem validInput_iff {n : ℕ} {d : Param} {inp : CompressInput CV Block} :
    dom.validInput n d inp = true ↔
      dom.validCV n d inp.cv = true ∧ dom.validBlock n d inp.block = true ∧
      inp.counter < dom.counterBound n d ∧ inp.blockLen ≤ dom.blockLenBound n d ∧
      inp.flags &&& ~~~0x7f#32 = 0#32 := by
  simp only [CompressDomain.validInput, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem validInput_toRootInput {n : ℕ} {d : Param} {o : Output CV Block}
    (h : dom.validInput n d o.toInput = true) :
    dom.validInput n d (o.toRootInput 0) = true := by
  rw [validInput_iff] at h ⊢
  refine ⟨h.1, h.2.1, Nat.zero_lt_of_lt h.2.2.1, h.2.2.2.1, ?_⟩
  rw [Output.toRootInput_flags, BitVec.and_or_distrib_right, ← Output.toInput_flags, h.2.2.2.2]
  decide

private theorem validInput_ifRoot {n : ℕ} {d : Param} (isRoot : Bool) {o₁ o₂ : Output CV Block}
    (h₁ : dom.validInput n d o₁.toInput = true) (h₂ : dom.validInput n d o₂.toInput = true) :
    let p := if isRoot then (o₁.toRootInput 0, o₂.toRootInput 0) else (o₁.toInput, o₂.toInput)
    dom.validInput n d p.1 = true ∧ dom.validInput n d p.2 = true := by
  cases isRoot
  · exact ⟨h₁, h₂⟩
  · exact ⟨validInput_toRootInput dom h₁, validInput_toRootInput dom h₂⟩

private theorem chunkTail_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    {chunkIdx : ℕ} (hidx : chunkIdx < dom.counterBound n d) (mode : Mode) :
    ∀ (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block)),
      dom.validCV n d cv = true → dom.validBlock n d cur.block = true →
      cur.blockLen ≤ dom.blockLenBound n d →
      (∀ b ∈ rest, dom.validBlock n d b.block = true ∧ b.blockLen ≤ dom.blockLenBound n d) →
      dom.validInput n d (chunkTail (compress d) chunkIdx mode cv cur rest).toInput = true
  | cv, cur, [], hcv, hblk, hbl, _ => by
    rw [chunkTail, validInput_iff]
    exact ⟨hcv, hblk, hidx, hbl, by dsimp only [Output.toInput]; cases mode <;> decide⟩
  | cv, cur, next :: more, hcv, hblk, hbl, hrest => by
    have hstep : dom.validInput n d ⟨cv, cur.block, chunkIdx, cur.blockLen, mode.flag⟩ = true :=
      (validInput_iff dom).mpr ⟨hcv, hblk, hidx, hbl, by dsimp only; cases mode <;> decide⟩
    have hnext := hrest next List.mem_cons_self
    exact chunkTail_validInput hCV hidx mode _ next more (hCV _ hstep) hnext.1 hnext.2
      fun b hb => hrest b (List.mem_cons_of_mem _ hb)

private theorem chunkOutput_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    {key : CV} {chunkIdx : ℕ} (mode : Mode) {c : Chunk Block}
    (hkey : dom.validCV n d key = true) (hc : dom.validChunk n d c = true)
    (hidx : chunkIdx < dom.counterBound n d) :
    dom.validInput n d (chunkOutput (compress d) key chunkIdx mode c).toInput = true := by
  simp only [CompressDomain.validChunk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  cases hrest : c.rest with
  | nil =>
    rw [chunkOutput, hrest, validInput_iff]
    exact ⟨hkey, hc.1.1, hidx, hc.1.2, by dsimp only [Output.toInput]; cases mode <;> decide⟩
  | cons next more =>
    simp only [chunkOutput, hrest]
    have h0 : dom.validInput n d
        ⟨key, c.first.block, chunkIdx, c.first.blockLen, flagChunkStart ||| mode.flag⟩ = true :=
      (validInput_iff dom).mpr ⟨hkey, hc.1.1, hidx, hc.1.2, by dsimp only; cases mode <;> decide⟩
    have hnext := hc.2 next (hrest ▸ List.mem_cons_self)
    exact chunkTail_validInput dom compress hCV hidx mode _ next more (hCV _ h0) hnext.1 hnext.2
      fun b hb => hc.2 b (hrest ▸ List.mem_cons_of_mem _ hb)

private theorem subtreeOutputFuel_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    (hPV : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBL : 64 ≤ dom.blockLenBound n d) {key : CV} (mode : Mode)
    (hkey : dom.validCV n d key = true) :
    ∀ (fuel base : ℕ) (cs : List (Chunk Block)) (hne : cs ≠ []) (hle : cs.length ≤ fuel),
      (∀ c ∈ cs, dom.validChunk n d c = true) → base + cs.length ≤ dom.counterBound n d →
      dom.validInput n d
        (subtreeOutputFuel (compress d) (pairCV d) key mode fuel base cs hne hle).toInput = true
  | 0, _, cs, hne, hle, _, _ => absurd (List.length_pos_of_ne_nil hne) (by omega)
  | _ + 1, _, [], hne, _, _, _ => absurd rfl hne
  | _ + 1, base, [c], _, _, hcs, hcnt =>
    chunkOutput_validInput dom compress hCV mode hkey (hcs c List.mem_cons_self)
      (by simp at hcnt; omega)
  | fuel + 1, base, c₁ :: c₂ :: rest, _, hle, hcs, hcnt => by
    have hpos := largestPowerOfTwoLt_pos (n := (c₁ :: c₂ :: rest).length) (by simp)
    have hlt := largestPowerOfTwoLt_lt (n := (c₁ :: c₂ :: rest).length) (by simp)
    have hL := subtreeOutputFuel_validInput hCV hPV hBL mode hkey fuel base
      ((c₁ :: c₂ :: rest).take (largestPowerOfTwoLt (c₁ :: c₂ :: rest).length))
      (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega))
      (by simp only [List.length_take]; omega)
      (fun c hc => hcs c (List.mem_of_mem_take hc)) (by simp only [List.length_take]; omega)
    have hR := subtreeOutputFuel_validInput hCV hPV hBL mode hkey fuel
      (base + largestPowerOfTwoLt (c₁ :: c₂ :: rest).length)
      ((c₁ :: c₂ :: rest).drop (largestPowerOfTwoLt (c₁ :: c₂ :: rest).length))
      (List.ne_nil_of_length_pos (by simp only [List.length_drop]; omega))
      (by simp only [List.length_drop]; omega)
      (fun c hc => hcs c (List.mem_of_mem_drop hc)) (by simp only [List.length_drop]; omega)
    simp only [subtreeOutputFuel, parentOutput, Output.toInput, validInput_iff]
    refine ⟨hkey, hPV _ _ (hCV _ hL) (hCV _ hR), by simp only [List.length_cons] at hcnt; omega,
      hBL, by cases mode <;> decide⟩

private theorem chunkTraceTail_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    {chunkIdx endCounter : ℕ} {mode : Mode} {endFlags : BitVec 32}
    (hidx : chunkIdx < dom.counterBound n d) (hec : endCounter < dom.counterBound n d)
    (hef : endFlags &&& ~~~0x7f#32 = 0#32) :
    ∀ (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block))
      (acc : List (CompressInput CV Block)),
      dom.validCV n d cv = true → dom.validBlock n d cur.block = true →
      cur.blockLen ≤ dom.blockLenBound n d →
      (∀ b ∈ rest, dom.validBlock n d b.block = true ∧ b.blockLen ≤ dom.blockLenBound n d) →
      (∀ x ∈ acc, dom.validInput n d x = true) →
      ∀ x ∈ chunkTraceTail (compress d) chunkIdx endCounter mode endFlags cv cur rest acc,
        dom.validInput n d x = true
  | cv, cur, [], acc, hcv, hblk, hbl, _, hacc, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hm
    · exact (validInput_iff dom).mpr ⟨hcv, hblk, hec, hbl, hef⟩
    · exact hacc x hm
  | cv, cur, next :: more, acc, hcv, hblk, hbl, hrest, hacc, x, hx => by
    have hinp : dom.validInput n d ⟨cv, cur.block, chunkIdx, cur.blockLen, mode.flag⟩ = true :=
      (validInput_iff dom).mpr ⟨hcv, hblk, hidx, hbl, by dsimp only; cases mode <;> decide⟩
    have hnext := hrest next List.mem_cons_self
    exact chunkTraceTail_validInput hCV hidx hec hef _ next more _ (hCV _ hinp) hnext.1 hnext.2
      (fun b hb => hrest b (List.mem_cons_of_mem _ hb))
      (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hinp) (hacc y)) x hx

private theorem chunkTrace_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    {key : CV} {chunkIdx : ℕ} (mode : Mode) (isRoot : Bool) {c : Chunk Block}
    (hkey : dom.validCV n d key = true) (hc : dom.validChunk n d c = true)
    (hidx : chunkIdx < dom.counterBound n d) :
    ∀ x ∈ chunkTrace (compress d) key chunkIdx mode isRoot c, dom.validInput n d x = true := by
  simp only [CompressDomain.validChunk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have hec : (if isRoot then 0 else chunkIdx) < dom.counterBound n d := by
    cases isRoot <;> simp [hidx, Nat.zero_lt_of_lt hidx]
  cases hrest : c.rest with
  | nil =>
    intro x hx
    simp only [chunkTrace, hrest, List.mem_singleton] at hx
    subst hx
    exact (validInput_iff dom).mpr
      ⟨hkey, hc.1.1, hec, hc.1.2, by dsimp only; cases mode <;> cases isRoot <;> decide⟩
  | cons next more =>
    simp only [chunkTrace, hrest]
    have h0 : dom.validInput n d
        ⟨key, c.first.block, chunkIdx, c.first.blockLen, flagChunkStart ||| mode.flag⟩ = true :=
      (validInput_iff dom).mpr ⟨hkey, hc.1.1, hidx, hc.1.2, by dsimp only; cases mode <;> decide⟩
    have hnext := hc.2 next (hrest ▸ List.mem_cons_self)
    exact chunkTraceTail_validInput dom compress hCV hidx hec
      (by cases mode <;> cases isRoot <;> decide) _ next more _ (hCV _ h0) hnext.1 hnext.2
      (fun b hb => hc.2 b (hrest ▸ List.mem_cons_of_mem _ hb))
      (fun y hy => (List.mem_singleton.mp hy) ▸ h0)

private theorem treeRootOutput_toRootInput_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    (hPV : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBL : 64 ≤ dom.blockLenBound n d) {key : CV} (mode : Mode)
    (hkey : dom.validCV n d key = true) {cs : List (Chunk Block)} (hne : cs ≠ [])
    (hcs : dom.validChunks n d cs = true) :
    dom.validInput n d
      ((treeRootOutput (compress d) (pairCV d) key mode cs hne).toRootInput 0) = true := by
  simp only [CompressDomain.validChunks, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hcs
  exact validInput_toRootInput dom (subtreeOutputFuel_validInput dom compress pairCV hCV hPV hBL
    mode hkey cs.length 0 cs hne le_rfl hcs.2 (by omega))

end ValidDomain

section CRHF

variable {Param CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  {encParam : Param ↪ List Bool} {encCV : CV ↪ List Bool} {encBlock : Block ↪ List Bool}
  (decCV : Decoder encCV) (decBlock : Decoder encBlock)
  (dom : CompressDomain Param CV Block)
  (setup : ℕ → PMF Param)
  (compress : Param → CompressInput CV Block → CV) (pairCV : Param → CV → CV → Block)

/-- Canonical `collisionGameFor` experiment for the underlying BLAKE3 compression function on
the parameter-indexed domain `dom`. -/
noncomputable abbrev compressCollisionGame (adversary : CollisionFinderFor Param) (n : ℕ) : Game :=
  collisionGameFor setup (compressWord decCV decBlock compress)
    (validCompressWord decCV decBlock dom) adversary n

/-- Canonical `collisionGameFor` experiment for multi-mode BLAKE3 `(key, mode, chunks)` on `dom`. -/
noncomputable abbrev blake3CollisionGame (adversary : CollisionFinderFor Param) (n : ℕ) : Game :=
  collisionGameFor setup (blake3TreeRootWord decCV decBlock compress pairCV)
    (validBlake3TreeWord decCV decBlock dom) adversary n

/-- Canonical `collisionGameFor` experiment for fixed-`(key, mode)` BLAKE3 tree hashing on `dom`. -/
noncomputable abbrev blake3FixedModeCollisionGame (key : Param → CV) (mode : Mode)
    (adversary : CollisionFinderFor Param) (n : ℕ) : Game :=
  collisionGameFor setup (blake3TreeRootWord decCV decBlock compress pairCV)
    (validBlake3FixedModeWord decCV decBlock dom key mode) adversary n

/-- Explicit collision-finding reduction from BLAKE3 tree collisions to `compress` collisions. -/
@[expose] def blake3ToCompressCollisionFinder (adversary : CollisionFinderFor Param) :
    CollisionFinderFor Param := fun n d => do
  let pair ← adversary n d
  return extractBlake3CollisionWord decCV decBlock (compress d) (pairCV d) pair.1 pair.2

/-- Strict-PPT certificate for `blake3ToCompressCollisionFinder`. -/
theorem isPPTOn_blake3ToCompressCollisionFinder {cvBound : Param → ℕ}
    (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
      (encParamCompress encParam encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encParam encCV) encBlock)
    (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
    (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d)
    {adversary : CollisionFinderFor Param}
    (hAdv : IsPPTOn (encParamWith encParam) encWordPair (fun p => adversary p.1 p.2)) :
    IsPPTOn (encParamWith encParam) encWordPair
      (fun p =>
        blake3ToCompressCollisionFinder decCV decBlock compress pairCV adversary p.1 p.2) := by
  have _ := computableInPolyTime_extractBlake3CollisionWord decCV decBlock hCompress hPair
    hCVBound hCVLen
  realize_ppt [blake3ToCompressCollisionFinder]

private theorem extractChunkCollision_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    {key₁ key₂ : CV} {chunkIdx : ℕ} (mode : Mode) (isRoot : Bool) {c₁ c₂ : Chunk Block}
    (hk₁ : dom.validCV n d key₁ = true) (hk₂ : dom.validCV n d key₂ = true)
    (hc₁ : dom.validChunk n d c₁ = true) (hc₂ : dom.validChunk n d c₂ = true)
    (hidx : chunkIdx < dom.counterBound n d) :
    let p := extractChunkCollision (compress d) key₁ key₂ chunkIdx mode isRoot c₁ c₂
    dom.validInput n d p.1 = true ∧ dom.validInput n d p.2 = true := by
  dsimp only [extractChunkCollision]
  cases hfind : ((chunkTrace (compress d) key₁ chunkIdx mode isRoot c₁).zip
      (chunkTrace (compress d) key₂ chunkIdx mode isRoot c₂)).find? (fun p => decide (p.1 ≠ p.2))
  case some p =>
    have hm := List.mem_of_find?_eq_some hfind
    exact ⟨chunkTrace_validInput dom compress hCV mode isRoot hk₁ hc₁ hidx p.1
        (List.of_mem_zip hm).1,
      chunkTrace_validInput dom compress hCV mode isRoot hk₂ hc₂ hidx p.2 (List.of_mem_zip hm).2⟩
  case none =>
    exact validInput_ifRoot dom isRoot
      (chunkOutput_validInput dom compress hCV mode hk₁ hc₁ hidx)
      (chunkOutput_validInput dom compress hCV mode hk₂ hc₂ hidx)

private theorem extractSubtreeCollisionFuel_validInput {n : ℕ} {d : Param}
    (hCV : ∀ inp, dom.validInput n d inp = true → dom.validCV n d (compress d inp) = true)
    (hPV : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBL : 64 ≤ dom.blockLenBound n d) {key₁ key₂ : CV} (mode : Mode)
    (hk₁ : dom.validCV n d key₁ = true) (hk₂ : dom.validCV n d key₂ = true) :
    ∀ (fuel base : ℕ) (isRoot : Bool)
      (cs₁ : List (Chunk Block)) (hne₁ : cs₁ ≠ [])
      (cs₂ : List (Chunk Block)) (hne₂ : cs₂ ≠ [])
      (hle : cs₁.length + cs₂.length ≤ fuel),
      (∀ c ∈ cs₁, dom.validChunk n d c = true) → (∀ c ∈ cs₂, dom.validChunk n d c = true) →
      base + cs₁.length ≤ dom.counterBound n d → base + cs₂.length ≤ dom.counterBound n d →
      let p := extractSubtreeCollisionFuel (compress d) (pairCV d) key₁ key₂ mode fuel base isRoot
        cs₁ hne₁ cs₂ hne₂ hle
      dom.validInput n d p.1 = true ∧ dom.validInput n d p.2 = true
  | 0, _, _, cs₁, hne₁, _, _, hle, _, _, _, _ =>
    absurd (List.length_pos_of_ne_nil hne₁) (by omega)
  | fuel + 1, base, isRoot, cs₁, hne₁, cs₂, hne₂, hle, hcs₁, hcs₂, hb₁, hb₂ => by
    match cs₁, hne₁, cs₂, hne₂ with
    | [], h, _, _ | _, _, [], h => exact absurd rfl h
    | [c₁], _, [c₂], _ =>
      exact extractChunkCollision_validInput dom compress hCV mode isRoot hk₁ hk₂
        (hcs₁ c₁ List.mem_cons_self) (hcs₂ c₂ List.mem_cons_self) (by simp at hb₁; omega)
    | [c₁], _, c₂₁ :: c₂₂ :: r₂, _ =>
      exact validInput_ifRoot dom isRoot
        (chunkOutput_validInput dom compress hCV mode hk₁ (hcs₁ c₁ List.mem_cons_self)
          (by simp at hb₁; omega))
        (subtreeOutputFuel_validInput dom compress pairCV hCV hPV hBL mode hk₂ _ base
          (c₂₁ :: c₂₂ :: r₂) (List.cons_ne_nil _ _) le_rfl hcs₂ hb₂)
    | c₁₁ :: c₁₂ :: r₁, _, [c₂], _ =>
      exact validInput_ifRoot dom isRoot
        (subtreeOutputFuel_validInput dom compress pairCV hCV hPV hBL mode hk₁ _ base
          (c₁₁ :: c₁₂ :: r₁) (List.cons_ne_nil _ _) le_rfl hcs₁ hb₁)
        (chunkOutput_validInput dom compress hCV mode hk₂ (hcs₂ c₂ List.mem_cons_self)
          (by simp at hb₂; omega))
    | c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _ =>
      have h₁ := subtreeOutputFuel_validInput dom compress pairCV hCV hPV hBL mode hk₁ _ base
        (c₁₁ :: c₁₂ :: r₁) (List.cons_ne_nil _ _) le_rfl hcs₁ hb₁
      have h₂ := subtreeOutputFuel_validInput dom compress pairCV hCV hPV hBL mode hk₂ _ base
        (c₂₁ :: c₂₂ :: r₂) (List.cons_ne_nil _ _) le_rfl hcs₂ hb₂
      have hlt₁ := largestPowerOfTwoLt_lt (n := (c₁₁ :: c₁₂ :: r₁).length) (by simp)
      have hlt₂ := largestPowerOfTwoLt_lt (n := (c₂₁ :: c₂₂ :: r₂).length) (by simp)
      dsimp only [extractSubtreeCollisionFuel]
      by_cases hin :
          (if isRoot then (subtreeOutput (compress d) (pairCV d) key₁ mode base
              (c₁₁ :: c₁₂ :: r₁) (List.cons_ne_nil _ _)).toRootInput 0
            else (subtreeOutput (compress d) (pairCV d) key₁ mode base
              (c₁₁ :: c₁₂ :: r₁) (List.cons_ne_nil _ _)).toInput) ≠
          (if isRoot then (subtreeOutput (compress d) (pairCV d) key₂ mode base
              (c₂₁ :: c₂₂ :: r₂) (List.cons_ne_nil _ _)).toRootInput 0
            else (subtreeOutput (compress d) (pairCV d) key₂ mode base
              (c₂₁ :: c₂₂ :: r₂) (List.cons_ne_nil _ _)).toInput)
      · simp only [eq_true hin, ↓reduceIte]
        cases isRoot
        · exact ⟨h₁, h₂⟩
        · exact ⟨validInput_toRootInput dom h₁, validInput_toRootInput dom h₂⟩
      · simp only [eq_false hin, ↓reduceIte]
        split_ifs with hl
        · exact extractSubtreeCollisionFuel_validInput hCV hPV hBL mode hk₁ hk₂ fuel base false
            _ _ _ _ _ (fun c hc => hcs₁ c (List.mem_of_mem_take hc))
            (fun c hc => hcs₂ c (List.mem_of_mem_take hc))
            (by simp only [List.length_take]; omega) (by simp only [List.length_take]; omega)
        · have hkeq : largestPowerOfTwoLt (c₁₁ :: c₁₂ :: r₁).length =
              largestPowerOfTwoLt (c₂₁ :: c₂₂ :: r₂).length := by
            have := congrArg List.length (Classical.not_not.mp hl)
            simp only [List.length_take] at this; omega
          exact extractSubtreeCollisionFuel_validInput hCV hPV hBL mode hk₁ hk₂ fuel _ false
            _ _ _ _ _ (fun c hc => hcs₁ c (List.mem_of_mem_drop hc))
            (fun c hc => hcs₂ c (List.mem_of_mem_drop hc))
            (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)

private theorem isCollisionFor_extractBlake3CollisionWord {n : ℕ} {d : Param}
    (hCompressValid : ∀ inp, dom.validInput n d inp = true →
      dom.validCV n d (compress d inp) = true)
    (hPairValid : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBlockLen : 64 ≤ dom.blockLenBound n d)
    (hPairInj : ∀ i₁ i₂ j₁ j₂,
      pairCV d (compress d i₁) (compress d i₂) = pairCV d (compress d j₁) (compress d j₂) →
        compress d i₁ = compress d j₁ ∧ compress d i₂ = compress d j₂)
    {w₁ w₂ : List Bool}
    (hcol : isCollisionFor (blake3TreeRootWord decCV decBlock compress pairCV)
      (validBlake3TreeWord decCV decBlock dom) n d w₁ w₂ = true) :
    let p := extractBlake3CollisionWord decCV decBlock (compress d) (pairCV d) w₁ w₂
    isCollisionFor (compressWord decCV decBlock compress)
      (validCompressWord decCV decBlock dom) n d p.1 p.2 = true := by
  rw [isCollisionFor_eq_true_iff] at hcol ⊢
  obtain ⟨hv₁, hv₂, hne, heq⟩ := hcol
  unfold validBlake3TreeWord at hv₁ hv₂
  cases hq₁ : (partialDecTreeQuery decCV decBlock).decode w₁ with
  | none => simp [hq₁] at hv₁
  | some q₁ =>
    cases hq₂ : (partialDecTreeQuery decCV decBlock).decode w₂ with
    | none => simp [hq₂] at hv₂
    | some q₂ =>
      simp only [hq₁, hq₂, CompressDomain.validQuery, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true] at hv₁ hv₂
      obtain ⟨⟨⟨hne₁, hk₁⟩, hlen₁⟩, hcs₁⟩ := hv₁
      obtain ⟨⟨⟨hne₂, hk₂⟩, hlen₂⟩, hcs₂⟩ := hv₂
      have hrootEq : treeRoot (compress d) (pairCV d) q₁.key q₁.mode q₁.chunks hne₁ =
          treeRoot (compress d) (pairCV d) q₂.key q₂.mode q₂.chunks hne₂ := by
        simpa only [blake3TreeRootWord, hq₁, hq₂, Option.bind_some, ne_eq, hne₁, hne₂,
          not_false_eq_true, ↓reduceDIte, Option.some.injEq] using heq
      have hqne : (q₁.key, q₁.mode, q₁.chunks) ≠ (q₂.key, q₂.mode, q₂.chunks) := by
        intro h
        apply hne
        have hqeq : q₁ = q₂ := by cases q₁; cases q₂; simp_all
        rw [← ((partialDecTreeQuery decCV decBlock).decode_eq_some_iff w₁ q₁).mp hq₁,
            ← ((partialDecTreeQuery decCV decBlock).decode_eq_some_iff w₂ q₂).mp hq₂, hqeq]
      obtain ⟨hpne, hpcol⟩ :=
        extractTreeCollision_spec (compress d) (pairCV d) hPairInj hqne hrootEq
      have hdom :
          let r :=
            extractTreeCollision (compress d) (pairCV d) q₁.key q₁.mode q₁.chunks hne₁
              q₂.key q₂.mode q₂.chunks hne₂
          dom.validInput n d r.1 = true ∧ dom.validInput n d r.2 = true := by
        unfold extractTreeCollision
        split_ifs with hm
        · exact extractSubtreeCollisionFuel_validInput dom compress pairCV hCompressValid
            hPairValid hBlockLen q₁.mode hk₁ hk₂ _ 0 true q₁.chunks hne₁ q₂.chunks hne₂ le_rfl
            hcs₁ hcs₂ (by omega) (by omega)
        · exact ⟨validInput_toRootInput dom (subtreeOutputFuel_validInput dom compress pairCV
            hCompressValid hPairValid hBlockLen q₁.mode hk₁ _ 0 q₁.chunks hne₁ le_rfl hcs₁
            (by omega)),
            validInput_toRootInput dom (subtreeOutputFuel_validInput dom compress pairCV
            hCompressValid hPairValid hBlockLen q₂.mode hk₂ _ 0 q₂.chunks hne₂ le_rfl hcs₂
            (by omega))⟩
      simp only [extractBlake3CollisionWord, hq₁, hq₂, extractTreeCollisionOpt, ne_eq, hne₁, hne₂,
        not_false_eq_true, ↓reduceDIte, validCompressWord, compressWord, PartialDecoder.decode_enc,
        Option.map_some, hdom.1, hdom.2, true_and]
      exact ⟨fun h => hpne ((encCompressInput CV Block encCV encBlock).injective h),
        congrArg some hpcol⟩

/-- **Zero-loss Multi-Mode CRHF Game Reduction for BLAKE3 Tree Mode** on domain `dom`. -/
theorem succProbability_blake3CollisionGame_le (adversary : CollisionFinderFor Param) (n : ℕ)
    (hCompressValid : ∀ d inp, dom.validInput n d inp = true →
      dom.validCV n d (compress d inp) = true)
    (hPairValid : ∀ d a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBlockLen : ∀ d, 64 ≤ dom.blockLenBound n d)
    (hPairInj : ∀ d i₁ i₂ j₁ j₂,
      pairCV d (compress d i₁) (compress d i₂) = pairCV d (compress d j₁) (compress d j₂) →
        compress d i₁ = compress d j₁ ∧ compress d i₂ = compress d j₂) :
    Game.succProbability
        (blake3CollisionGame decCV decBlock dom setup compress pairCV adversary n) ≤
      Game.succProbability (compressCollisionGame decCV decBlock dom setup compress
        (blake3ToCompressCollisionFinder decCV decBlock compress pairCV adversary) n) := by
  apply Game.succProbability_mono
  simp only [blake3CollisionGame, compressCollisionGame, collisionGameFor, Game.withSetup,
    collisionExperiment, blake3ToCompressCollisionFinder, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_apply_mono_on_support _ _ fun d _ =>
    PMF.map_true_mono _ fun pair _ hcol =>
      isCollisionFor_extractBlake3CollisionWord decCV decBlock dom compress pairCV
        (hCompressValid d) (hPairValid d) (hBlockLen d) (hPairInj d) hcol

omit [DecidableEq Block] in
private theorem validBlake3TreeWord_of_fixedMode {key : Param → CV} {mode : Mode} {n : ℕ}
    {d : Param} {w : List Bool}
    (h : validBlake3FixedModeWord decCV decBlock dom key mode n d w = true) :
    validBlake3TreeWord decCV decBlock dom n d w = true := by
  unfold validBlake3FixedModeWord at h
  unfold validBlake3TreeWord
  cases hd : (partialDecTreeQuery decCV decBlock).decode w <;> simp_all

/-- **Zero-loss Fixed-`(key, mode)` CRHF Game Reduction for BLAKE3 Tree Mode** on domain `dom`. -/
theorem succProbability_blake3FixedModeCollisionGame_le (key : Param → CV) (mode : Mode)
    (adversary : CollisionFinderFor Param) (n : ℕ)
    (hCompressValid : ∀ d inp, dom.validInput n d inp = true →
      dom.validCV n d (compress d inp) = true)
    (hPairValid : ∀ d a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBlockLen : ∀ d, 64 ≤ dom.blockLenBound n d)
    (hPairInj : ∀ d i₁ i₂ j₁ j₂,
      pairCV d (compress d i₁) (compress d i₂) = pairCV d (compress d j₁) (compress d j₂) →
        compress d i₁ = compress d j₁ ∧ compress d i₂ = compress d j₂) :
    Game.succProbability
        (blake3FixedModeCollisionGame decCV decBlock dom setup compress pairCV key mode
          adversary n) ≤
      Game.succProbability (compressCollisionGame decCV decBlock dom setup compress
        (blake3ToCompressCollisionFinder decCV decBlock compress pairCV adversary) n) := by
  refine (Game.succProbability_mono ?_).trans
    (succProbability_blake3CollisionGame_le decCV decBlock dom setup compress pairCV adversary n
      hCompressValid hPairValid hBlockLen hPairInj)
  simp only [blake3FixedModeCollisionGame, blake3CollisionGame, collisionGameFor, Game.withSetup,
    collisionExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun d _ => PMF.map_true_mono _ fun pair _ hcol => ?_
  rw [isCollisionFor_eq_true_iff] at hcol ⊢
  exact ⟨validBlake3TreeWord_of_fixedMode decCV decBlock dom hcol.1,
    validBlake3TreeWord_of_fixedMode decCV decBlock dom hcol.2.1, hcol.2.2⟩

omit [DecidableEq Block] in
/-- **Asymptotic Multi-Mode `CollisionResistantForOn` Transfer for BLAKE3 Tree Mode**.

Transfers standard-model collision resistance from `compress` over the parameter-indexed
`CompressDomain` predicate `validCompressWord decCV decBlock dom` (enforcing `dom.validCV`,
`dom.validBlock`, `counter < dom.counterBound n d`, `blockLen ≤ dom.blockLenBound n d`, and the 7
defined BLAKE3 flag bits `0x01..0x40`) to pre-chunked non-empty multi-mode `TreeQuery` inputs in
`dom` evaluated by `treeRoot` at `outputCounter = 0`. For asymptotic security, instantiate `CV` and
`Block` as unbounded carriers (such as `List Bool`) whose `(n, d)`-dependent fixed-length slices
are carved out by `dom.validCV` and `dom.validBlock`. -/
theorem collisionResistantForOn_blake3Tree {cvBound : Param → ℕ}
    (hCR : CollisionResistantForOn encParam setup (compressWord decCV decBlock compress)
      (validCompressWord decCV decBlock dom))
    (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
      (encParamCompress encParam encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encParam encCV) encBlock)
    (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
    (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d)
    (hCompressValid : ∀ n d inp, dom.validInput n d inp = true →
      dom.validCV n d (compress d inp) = true)
    (hPairValid : ∀ n d a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBlockLen : ∀ n d, 64 ≤ dom.blockLenBound n d)
    (hPairInj : ∀ d i₁ i₂ j₁ j₂,
      pairCV d (compress d i₁) (compress d i₂) = pairCV d (compress d j₁) (compress d j₂) →
        compress d i₁ = compress d j₁ ∧ compress d i₂ = compress d j₂) :
    CollisionResistantForOn encParam setup (blake3TreeRootWord decCV decBlock compress pairCV)
      (validBlake3TreeWord decCV decBlock dom) := by
  classical
  exact CollisionResistantForOn.of_negligible fun adversary hPPT =>
    negligible_of_le (hCR.negligible _ (isPPTOn_blake3ToCompressCollisionFinder decCV decBlock
      compress pairCV hCompress hPair hCVBound hCVLen hPPT)) fun n =>
      succProbability_blake3CollisionGame_le decCV decBlock dom setup compress pairCV adversary n
        (hCompressValid n) (hPairValid n) (hBlockLen n) hPairInj

omit [DecidableEq Block] in
/-- **Asymptotic Fixed-`(key, mode)` `CollisionResistantForOn` Transfer for BLAKE3 Tree Mode**.

Specializes `collisionResistantForOn_blake3Tree` to pre-chunked non-empty `TreeQuery` inputs in
`dom` pinned to `(key d, mode)` under the same `validCompressWord decCV decBlock dom`
compression-collision assumption, `outputCounter = 0` default root digest, single-tree `Mode`
model, and arbitrary `setup : ℕ → PMF Param`. -/
theorem collisionResistantForOn_blake3FixedMode (key : Param → CV) (mode : Mode)
    {cvBound : Param → ℕ}
    (hCR : CollisionResistantForOn encParam setup (compressWord decCV decBlock compress)
      (validCompressWord decCV decBlock dom))
    (hCompress : ComputableInPolyTime (fun p : Param × CompressInput CV Block => compress p.1 p.2)
      (encParamCompress encParam encCV encBlock) encCV)
    (hPair : ComputableInPolyTime (fun p : Param × CV × CV => pairCV p.1 p.2.1 p.2.2)
      (encParamPairCV encParam encCV) encBlock)
    (hCVBound : ComputableInPolyTime cvBound encParam encUnary)
    (hCVLen : ∀ d inp, (encCV (compress d inp)).length ≤ cvBound d)
    (hCompressValid : ∀ n d inp, dom.validInput n d inp = true →
      dom.validCV n d (compress d inp) = true)
    (hPairValid : ∀ n d a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV d a b) = true)
    (hBlockLen : ∀ n d, 64 ≤ dom.blockLenBound n d)
    (hPairInj : ∀ d i₁ i₂ j₁ j₂,
      pairCV d (compress d i₁) (compress d i₂) = pairCV d (compress d j₁) (compress d j₂) →
        compress d i₁ = compress d j₁ ∧ compress d i₂ = compress d j₂) :
    CollisionResistantForOn encParam setup (blake3TreeRootWord decCV decBlock compress pairCV)
      (validBlake3FixedModeWord decCV decBlock dom key mode) :=
  (collisionResistantForOn_blake3Tree decCV decBlock dom setup compress pairCV hCR hCompress hPair
    hCVBound hCVLen hCompressValid hPairValid hBlockLen hPairInj).mono <|
    Filter.Eventually.of_forall fun _ _ _ _ hw =>
      validBlake3TreeWord_of_fixedMode decCV decBlock dom hw

end CRHF

/-! ### Games 2, 3, and 4: Externally-Root-Keyed Hash-then-PRF / MAC Wrapper -/

section KeyedGames

variable {Param RootKey CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  [Fintype RootKey] [Nonempty RootKey] [Fintype CV] [Nonempty CV]
  (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
  (decCV : Decoder encCV) (decBlock : Decoder encBlock)
  (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
  (compressNonRoot : CompressInput CV Block → CV) (pairCV : CV → CV → Block) (keyInner : CV)
  (compressRoot : RootKey → CompressInput CV Block → CV)

/-- Canonical `collisionGameFor` experiment for `compressNonRoot` restricted strictly to non-root
`CompressInput` words in `dom` at `(n, d)` (`flags &&& flagRoot = 0#32`). -/
noncomputable abbrev nonRootCompressCollisionGame
    (adversary : CollisionFinderFor Unit) (k : ℕ) : Game :=
  collisionGameFor (fun _ => PMF.pure ())
    (compressWord decCV decBlock fun _ => compressNonRoot)
    (fun _ _ w => validNonRootCompressWord decCV decBlock dom n d w) adversary k

/-- Real PRF experiment for an externally keyed root compression `compressRoot` on
`validRootCompressWord decCV decBlock dom n d`. -/
noncomputable abbrev rootPRFRealGame (A : FunctionOracleComp Unit Bool) : ProbComp Bool :=
  wordPRFRealGame (fun k w =>
    match (partialDecCompressInput decCV decBlock).decode w with
    | some inp =>
      if dom.validInput n d inp && decide (inp.flags &&& flagRoot = flagRoot) then
        some (compressRoot k inp)
      else none
    | none => none) encCV A

/-- Ideal PRF experiment on `validRootCompressWord decCV decBlock dom n d`: lazy uniform `CV`
oracle. -/
noncomputable abbrev rootPRFIdealGame (A : FunctionOracleComp Unit Bool) : ProbComp Bool :=
  wordPRFIdealGame (validRootCompressWord decCV decBlock dom n d) encCV A

/-- PRF distinguishing advantage of `A` against externally keyed root compression
`compressRoot` on `validRootCompressWord decCV decBlock dom n d`. -/
noncomputable abbrev rootPRFAdvantage (A : FunctionOracleComp Unit Bool) : ℝ≥0 :=
  wordPRFAdvantage (fun k w =>
    match (partialDecCompressInput decCV decBlock).decode w with
    | some inp =>
      if dom.validInput n d inp && decide (inp.flags &&& flagRoot = flagRoot) then
        some (compressRoot k inp)
      else none
    | none => none) (validRootCompressWord decCV decBlock dom n d) encCV A

/-- Externally-root-keyed hash-then-PRF real experiment for `Mode.keyedHash` on `dom` at `(n, d)`
(not native single-key BLAKE3 `keyed_hash`): evaluates non-root `treeRootOutput` with fixed public
`keyInner` and applies an independent external root key `k : RootKey` via `compressRoot k`. -/
noncomputable abbrev blake3ExternalRootKeyedPRFRealGame (A : FunctionOracleComp Unit Bool) :
    ProbComp Bool :=
  wordPRFRealGame (fun k w =>
    ((partialDecChunks decBlock).decode w).bind fun cs =>
      if dom.validChunks n d cs then
        (treeRootOutputOpt compressNonRoot pairCV keyInner .keyedHash cs).map fun o =>
          compressRoot k (o.toRootInput 0)
      else none) encCV A

/-- Ideal PRF experiment for the externally-root-keyed `Mode.keyedHash` wrapper: lazy uniform
`CV` oracle on chunk lists in `dom` at `(n, d)`. -/
noncomputable abbrev blake3ExternalRootKeyedPRFIdealGame (A : FunctionOracleComp Unit Bool) :
    ProbComp Bool :=
  wordPRFIdealGame (validBlake3KeyedWord decBlock dom n d) encCV A

/-- Hop-1 reduction forwarding chunk lists in `dom` at `(n, d)` via `blake3KeyedRootInputWord`
(fixed public `keyInner`). -/
abbrev blake3ExternalRootToRootPRFAdversary (replyCap : ℕ) (A : FunctionOracleComp Unit Bool) :
    FunctionOracleComp Unit Bool :=
  wordHashToPRFAdversary (validBlake3KeyedWord decBlock dom n d)
    (blake3KeyedRootInputWord encCV decBlock compressNonRoot pairCV keyInner) replyCap A

/-- Hop-2 collision finder extracting a non-root `compressNonRoot` collision from colliding
externally-root-keyed wrapper queries in `dom` at `(n, d)`. -/
noncomputable abbrev blake3ExternalRootSubtreeCollisionFinder (A : FunctionOracleComp Unit Bool) :
    ProbComp (List Bool × List Bool) :=
  wordHashCollisionFinder (validBlake3KeyedWord decBlock dom n d)
    (blake3KeyedRootInputWord encCV decBlock compressNonRoot pairCV keyInner)
    (extractBlake3KeyedSubtreeWord encCV decBlock compressNonRoot pairCV keyInner)
    encCV A

/-- Adaptive chosen-message forgery (`EUF-CMA`) game for the externally-root-keyed
`Mode.keyedHash` wrapper on `dom` at `(n, d)` (not native single-key BLAKE3 MAC). -/
noncomputable abbrev blake3ExternalRootMacEufCmaGame
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) : ProbComp Bool :=
  wordMacEufCmaGame (fun k w =>
    ((partialDecChunks decBlock).decode w).bind fun cs =>
      if dom.validChunks n d cs then
        (treeRootOutputOpt compressNonRoot pairCV keyInner .keyedHash cs).map fun o =>
          compressRoot k (o.toRootInput 0)
      else none) (validBlake3KeyedWord decBlock dom n d) encCV forger

/-- Explicit PRF distinguisher built from an adaptive externally-root-keyed wrapper MAC forger. -/
abbrev blake3ExternalRootMacToPRFDistinguisher (replyCap : ℕ)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) : FunctionOracleComp Unit Bool :=
  wordMacForgerToPRFDistinguisher (validBlake3KeyedWord decBlock dom n d) replyCap forger

/-- Externally-root-keyed multi-mode PRF real experiment serving all four `Mode` compression flags
on `dom` at `(n, d)` under a fixed public `keyInner` and a shared external `compressRoot k` (not
native BLAKE3 mode composition: per [C2SPBLAKE3] Section 4.1, `Mode.hash` and Phase-1
`Mode.deriveKeyContext` use public `IV`, and Phase-2 `Mode.deriveKeyMaterial` uses the
context-derived key). -/
noncomputable abbrev blake3ExternalRootMultiModePRFRealGame (A : FunctionOracleComp Unit Bool) :
    ProbComp Bool :=
  wordPRFRealGame (fun k w =>
    ((partialDecModeQuery decBlock).decode w).bind fun q =>
      if dom.validChunks n d q.chunks then
        (treeRootOutputOpt compressNonRoot pairCV keyInner q.mode q.chunks).map fun o =>
          compressRoot k (o.toRootInput 0)
      else none) encCV A

/-- Ideal PRF experiment for the externally-root-keyed multi-mode wrapper: independent lazy uniform
`CV` replies across all `(mode, chunks)` queries in `dom` at `(n, d)`. -/
noncomputable abbrev blake3ExternalRootMultiModePRFIdealGame (A : FunctionOracleComp Unit Bool) :
    ProbComp Bool :=
  wordPRFIdealGame (validBlake3MultiModeWord decBlock dom n d) encCV A

/-- Hop-1 multi-mode reduction forwarding `(mode, chunks)` queries in `dom` at `(n, d)` to the
single root-PRF oracle. -/
abbrev blake3ExternalRootMultiModeToRootPRFAdversary (replyCap : ℕ)
    (A : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool :=
  wordHashToPRFAdversary (validBlake3MultiModeWord decBlock dom n d)
    (blake3MultiModeRootInputWord encCV decBlock compressNonRoot pairCV keyInner)
    replyCap A

/-- Hop-2 multi-mode collision finder extracting a non-root `compressNonRoot` collision in `dom` at
`(n, d)`. -/
noncomputable abbrev blake3ExternalRootMultiModeSubtreeCollisionFinder
    (A : FunctionOracleComp Unit Bool) : ProbComp (List Bool × List Bool) :=
  wordHashCollisionFinder (validBlake3MultiModeWord decBlock dom n d)
    (blake3MultiModeRootInputWord encCV decBlock compressNonRoot pairCV keyInner)
    (extractBlake3MultiModeSubtreeWord encCV decBlock compressNonRoot pairCV keyInner)
    encCV A

end KeyedGames

/-- Strict oracle-PPT certificate for `blake3ExternalRootMacToPRFDistinguisher`. -/
theorem isOraclePPT_blake3ExternalRootMacToPRFDistinguisher {Param CV Block : Type}
    {encBlock : Block ↪ List Bool} (decBlock : Decoder encBlock)
    (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
    (hValidBlock : ComputableInPolyTime (dom.validBlock n d) encBlock encBool)
    {replyCap : ℕ} {forger : Forger} (hForger : IsOraclePPT encWordPair forger) :
    IsOraclePPT encBool (fun m _ =>
      blake3ExternalRootMacToPRFDistinguisher decBlock dom n d replyCap (forger m [])) :=
  isOraclePPT_wordMacForgerToPRFDistinguisher
    ((computableInPolyTime_validBlake3KeyedWord (encIn := encUnit) decBlock dom (fun _ => n)
      (fun _ => d) (hValidBlock.comp (.snd _ _)) (.const _) (.const _)).comp
      ((ComputableInPolyTime.const ()).prod .id')) hForger

section KeyedPolyTime

variable {α Param CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  {encIn : α ↪ List Bool} (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
  (decBlock : Decoder encBlock)
  (dom : CompressDomain Param CV Block) (nOf : α → ℕ) (dOf : α → Param)
  (hValidBlock : ComputableInPolyTime
    (fun p : α × Block => dom.validBlock (nOf p.1) (dOf p.1) p.2)
    (encProd encIn encBlock) encBool)
  (hCounterBound : ComputableInPolyTime (fun a => dom.counterBound (nOf a) (dOf a)) encIn encNat)
  (hBlockLenBound : ComputableInPolyTime (fun a => dom.blockLenBound (nOf a) (dOf a))
    encIn encNat)
  {compressNonRoot : α → CompressInput CV Block → CV} {pairCV : α → CV → CV → Block}
  {keyInner : α → CV} {cvBound : α → ℕ}
  (hCompress : ComputableInPolyTime
    (fun p : α × CompressInput CV Block => compressNonRoot p.1 p.2)
    (encParamCompress encIn encCV encBlock) encCV)
  (hPair : ComputableInPolyTime (fun p : α × CV × CV => pairCV p.1 p.2.1 p.2.2)
    (encParamPairCV encIn encCV) encBlock)
  (hKey : ComputableInPolyTime keyInner encIn encCV)
  (hCVBound : ComputableInPolyTime cvBound encIn encUnary)
  (hCVLen : ∀ a inp, (encCV (compressNonRoot a inp)).length ≤ cvBound a)
include hValidBlock hCounterBound hBlockLenBound hCompress hPair hKey hCVBound hCVLen

omit [DecidableEq CV] [DecidableEq Block] in
/-- Strict oracle-PPT certificate for `blake3ExternalRootToRootPRFAdversary`. -/
theorem isOraclePPTOn_blake3ExternalRootToRootPRFAdversary {replyCap : α → ℕ}
    (hCap : ComputableInPolyTime replyCap encIn encUnary)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsOraclePPTOn encIn encBool (fun a =>
      blake3ExternalRootToRootPRFAdversary encCV decBlock dom (nOf a) (dOf a) (compressNonRoot a)
        (pairCV a) (keyInner a) (replyCap a) (A a)) :=
  isOraclePPTOn_wordHashToPRFAdversary
    (computableInPolyTime_validBlake3KeyedWord decBlock dom nOf dOf hValidBlock hCounterBound
      hBlockLenBound)
    (computableInPolyTime_blake3KeyedRootInputWord encCV decBlock hCompress hPair hKey hCVBound
      hCVLen) hCap hA

/-- Strict-PPT certificate for `blake3ExternalRootSubtreeCollisionFinder`. -/
theorem isPPTOn_blake3ExternalRootSubtreeCollisionFinder [Fintype CV] [Nonempty CV]
    (hSample : IsPPTOn encIn encBits (fun _ => encCV <$> ProbComp.uniform CV))
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsPPTOn encIn encWordPair (fun a =>
      blake3ExternalRootSubtreeCollisionFinder encCV decBlock dom (nOf a) (dOf a)
        (compressNonRoot a) (pairCV a) (keyInner a) (A a)) :=
  isPPTOn_wordHashCollisionFinder (computableInPolyTime_validBlake3KeyedWord decBlock dom nOf dOf
    hValidBlock hCounterBound hBlockLenBound) (computableInPolyTime_blake3KeyedRootInputWord encCV
    decBlock hCompress hPair hKey hCVBound hCVLen)
    (computableInPolyTime_extractBlake3KeyedSubtreeWord encCV decBlock hCompress hPair hKey
      hCVBound hCVLen) hSample hA

omit [DecidableEq CV] [DecidableEq Block] in
/-- Strict oracle-PPT certificate for `blake3ExternalRootMultiModeToRootPRFAdversary`. -/
theorem isOraclePPTOn_blake3ExternalRootMultiModeToRootPRFAdversary {replyCap : α → ℕ}
    (hCap : ComputableInPolyTime replyCap encIn encUnary)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsOraclePPTOn encIn encBool (fun a =>
      blake3ExternalRootMultiModeToRootPRFAdversary encCV decBlock dom (nOf a) (dOf a)
        (compressNonRoot a) (pairCV a) (keyInner a) (replyCap a) (A a)) :=
  isOraclePPTOn_wordHashToPRFAdversary
    (computableInPolyTime_validBlake3MultiModeWord decBlock dom nOf dOf hValidBlock hCounterBound
      hBlockLenBound)
    (computableInPolyTime_blake3MultiModeRootInputWord encCV decBlock hCompress hPair hKey hCVBound
      hCVLen) hCap hA

/-- Strict-PPT certificate for `blake3ExternalRootMultiModeSubtreeCollisionFinder`. -/
theorem isPPTOn_blake3ExternalRootMultiModeSubtreeCollisionFinder [Fintype CV] [Nonempty CV]
    (hSample : IsPPTOn encIn encBits (fun _ => encCV <$> ProbComp.uniform CV))
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encIn encBool A) :
    IsPPTOn encIn encWordPair (fun a =>
      blake3ExternalRootMultiModeSubtreeCollisionFinder encCV decBlock dom (nOf a) (dOf a)
        (compressNonRoot a) (pairCV a) (keyInner a) (A a)) :=
  isPPTOn_wordHashCollisionFinder (computableInPolyTime_validBlake3MultiModeWord decBlock dom nOf
    dOf hValidBlock hCounterBound hBlockLenBound) (computableInPolyTime_blake3MultiModeRootInputWord
    encCV decBlock hCompress hPair hKey hCVBound hCVLen)
    (computableInPolyTime_extractBlake3MultiModeSubtreeWord encCV decBlock hCompress hPair hKey
      hCVBound hCVLen) hSample hA

end KeyedPolyTime

section KeyedSecurity

variable {Param RootKey CV Block : Type} [DecidableEq CV] [DecidableEq Block]
  [Fintype RootKey] [Nonempty RootKey] [Fintype CV] [Nonempty CV]
  (encCV : CV ↪ List Bool) {encBlock : Block ↪ List Bool}
  (decCV : Decoder encCV) (decBlock : Decoder encBlock)
  (dom : CompressDomain Param CV Block) (n : ℕ) (d : Param)
  (compressNonRoot : CompressInput CV Block → CV) (pairCV : CV → CV → Block) (keyInner : CV)
  (compressRoot : RootKey → CompressInput CV Block → CV)

omit [Fintype RootKey] [Nonempty RootKey] [Fintype CV] [Nonempty CV] in
private theorem isCollisionFor_nonRootSubtree
    (hCompressValid : ∀ inp, dom.validInput n d inp = true →
      dom.validCV n d (compressNonRoot inp) = true)
    (hPairValid : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV a b) = true)
    (hBlockLen : 64 ≤ dom.blockLenBound n d)
    (hKeyValid : dom.validCV n d keyInner = true)
    (hPairInj : ∀ i₁ i₂ j₁ j₂,
      pairCV (compressNonRoot i₁) (compressNonRoot i₂) =
          pairCV (compressNonRoot j₁) (compressNonRoot j₂) →
        compressNonRoot i₁ = compressNonRoot j₁ ∧ compressNonRoot i₂ = compressNonRoot j₂)
    {mode₁ mode₂ : Mode} {cs₁ : List (Chunk Block)} (hne₁ : cs₁ ≠ [])
    {cs₂ : List (Chunk Block)} (hne₂ : cs₂ ≠ [])
    (hvc₁ : dom.validChunks n d cs₁ = true) (hvc₂ : dom.validChunks n d cs₂ = true)
    (hqne : (mode₁, cs₁) ≠ (mode₂, cs₂))
    (hrootEq : (treeRootOutput compressNonRoot pairCV keyInner mode₁ cs₁ hne₁).toRootInput 0 =
      (treeRootOutput compressNonRoot pairCV keyInner mode₂ cs₂ hne₂).toRootInput 0) :
    let p := extractSubtreeCollisionFuel compressNonRoot pairCV keyInner keyInner mode₁
      (cs₁.length + cs₂.length) 0 false cs₁ hne₁ cs₂ hne₂ le_rfl
    isCollisionFor (compressWord decCV decBlock fun _ => compressNonRoot)
      (fun _ _ w => validNonRootCompressWord decCV decBlock dom n d w) 0 ()
      (encCompressInput CV Block encCV encBlock p.1)
      (encCompressInput CV Block encCV encBlock p.2) = true := by
  simp only [CompressDomain.validChunks, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hvc₁ hvc₂
  obtain ⟨_, hpne, hpcol, hf₁, hf₂⟩ := extractNonRootSubtreeCollision_spec compressNonRoot
    pairCV hPairInj keyInner hqne hrootEq
  obtain ⟨hd₁, hd₂⟩ := extractSubtreeCollisionFuel_validInput dom (fun _ => compressNonRoot)
    (fun _ => pairCV) hCompressValid hPairValid hBlockLen mode₁ hKeyValid hKeyValid
    (cs₁.length + cs₂.length) 0 false cs₁ hne₁ cs₂ hne₂ le_rfl hvc₁.2 hvc₂.2 (by omega) (by omega)
  simp only [isCollisionFor_eq_true_iff, validNonRootCompressWord, compressWord,
    PartialDecoder.decode_enc, hd₁, hd₂, hf₁, hf₂, Bool.true_and, decide_true, Option.map_some,
    Option.some.injEq, true_and]
  exact ⟨fun h => hpne ((encCompressInput CV Block encCV encBlock).injective h), hpcol⟩

private theorem ne_nil_of_validChunks {Param CV Block : Type} {dom : CompressDomain Param CV Block}
    {n : ℕ} {d : Param} {cs : List (Chunk Block)} (h : dom.validChunks n d cs = true) :
    cs ≠ [] := by
  simp only [CompressDomain.validChunks, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  exact h.1.1

private theorem prfAdvantage_blake3ExternalRoot_of_dec {Q : Type} {encQ : Q ↪ List Bool}
    (pdec : PartialDecoder encQ) (modeOf : Q → Mode) (chunksOf : Q → List (Chunk Block))
    {valid : List Bool → Bool} {hashWord : List Bool → List Bool}
    {extract : List Bool → List Bool → List Bool × List Bool}
    (hvalid_none : ∀ w, pdec.decode w = none → valid w = false)
    (hvalid_some : ∀ w q, pdec.decode w = some q → valid w = dom.validChunks n d (chunksOf q))
    (hhash_some : ∀ w q (hne : chunksOf q ≠ []), pdec.decode w = some q → hashWord w =
      encCompressInput CV Block encCV encBlock
        ((treeRootOutput compressNonRoot pairCV keyInner (modeOf q) (chunksOf q)
          hne).toRootInput 0))
    (hextract_some : ∀ w₁ w₂ q₁ q₂ (hne₁ : chunksOf q₁ ≠ []) (hne₂ : chunksOf q₂ ≠ []),
      pdec.decode w₁ = some q₁ → pdec.decode w₂ = some q₂ → extract w₁ w₂ =
        let p := extractSubtreeCollisionFuel compressNonRoot pairCV keyInner keyInner (modeOf q₁)
          ((chunksOf q₁).length + (chunksOf q₂).length) 0 false (chunksOf q₁) hne₁ (chunksOf q₂)
          hne₂ le_rfl
        (encCompressInput CV Block encCV encBlock p.1,
          encCompressInput CV Block encCV encBlock p.2))
    (hInj : ∀ q₁ q₂, (modeOf q₁, chunksOf q₁) = (modeOf q₂, chunksOf q₂) → q₁ = q₂)
    (hCompressValid : ∀ inp, dom.validInput n d inp = true →
      dom.validCV n d (compressNonRoot inp) = true)
    (hPairValid : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV a b) = true)
    (hBlockLen : 64 ≤ dom.blockLenBound n d)
    (hKeyValid : dom.validCV n d keyInner = true)
    (hPairInj : ∀ i₁ i₂ j₁ j₂,
      pairCV (compressNonRoot i₁) (compressNonRoot i₂) =
          pairCV (compressNonRoot j₁) (compressNonRoot j₂) →
        compressNonRoot i₁ = compressNonRoot j₁ ∧ compressNonRoot i₂ = compressNonRoot j₂)
    {replyCap : ℕ} (hcap : ∀ cv : CV, (encCV cv).length ≤ replyCap)
    (A : FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (wordPRFRealGame (fun k w => (pdec.decode w).bind fun q =>
          if dom.validChunks n d (chunksOf q) then
            (treeRootOutputOpt compressNonRoot pairCV keyInner (modeOf q) (chunksOf q)).map
              fun o => compressRoot k (o.toRootInput 0)
          else none) encCV A))
        (ProbComp.eval (wordPRFIdealGame valid encCV A)) ≤
      rootPRFAdvantage encCV decCV decBlock dom n d compressRoot
        (wordHashToPRFAdversary valid hashWord replyCap A) +
      Game.succProbability (nonRootCompressCollisionGame encCV decCV decBlock dom n d
        compressNonRoot
        (fun _ _ => wordHashCollisionFinder valid hashWord extract encCV A) 0) := by
  refine prfAdvantage_wordHashThenPRF_le _ _ valid (validRootCompressWord decCV decBlock dom n d)
    hashWord (compressWord decCV decBlock fun _ => compressNonRoot)
    (fun _ _ w => validNonRootCompressWord decCV decBlock dom n d w) extract encCV ?_ ?_ hcap ?_ A
  · intro w hv
    cases hq : pdec.decode w with
    | none => simp [hvalid_none w hq] at hv
    | some q =>
      have hvc : dom.validChunks n d (chunksOf q) = true := (hvalid_some w q hq).symm.trans hv
      have hne := ne_nil_of_validChunks hvc
      have hd := treeRootOutput_toRootInput_validInput dom (fun _ => compressNonRoot)
        (fun _ => pairCV) hCompressValid hPairValid hBlockLen (modeOf q) hKeyValid hne hvc
      simp only [hhash_some w q hne hq, validRootCompressWord, PartialDecoder.decode_enc, hd,
        rootFlag_set, decide_true, Bool.and_self]
  · intro k w
    cases hq : pdec.decode w with
    | none => simp [hvalid_none w hq]
    | some q =>
      rw [hvalid_some w q hq]
      by_cases hvc : dom.validChunks n d (chunksOf q) = true
      · have hne := ne_nil_of_validChunks hvc
        have hd := treeRootOutput_toRootInput_validInput dom (fun _ => compressNonRoot)
          (fun _ => pairCV) hCompressValid hPairValid hBlockLen (modeOf q) hKeyValid hne hvc
        simp only [hhash_some w q hne hq, hvc, ↓reduceIte, ne_eq, hne, not_false_eq_true,
          treeRootOutputOpt, ↓reduceDIte, Option.bind_some, Option.map_some,
          PartialDecoder.decode_enc, hd, rootFlag_set, decide_true, Bool.and_self]
      · simp [hvc]
  · intro w₁ w₂ hv₁ hv₂ hwne hre
    cases hq₁ : pdec.decode w₁ with
    | none => simp [hvalid_none w₁ hq₁] at hv₁
    | some q₁ =>
      cases hq₂ : pdec.decode w₂ with
      | none => simp [hvalid_none w₂ hq₂] at hv₂
      | some q₂ =>
        have hvc₁ : dom.validChunks n d (chunksOf q₁) = true :=
          (hvalid_some w₁ q₁ hq₁).symm.trans hv₁
        have hvc₂ : dom.validChunks n d (chunksOf q₂) = true :=
          (hvalid_some w₂ q₂ hq₂).symm.trans hv₂
        have hne₁ := ne_nil_of_validChunks hvc₁
        have hne₂ := ne_nil_of_validChunks hvc₂
        have hrootEq : (treeRootOutput compressNonRoot pairCV keyInner (modeOf q₁) (chunksOf q₁)
              hne₁).toRootInput 0 =
            (treeRootOutput compressNonRoot pairCV keyInner (modeOf q₂) (chunksOf q₂)
              hne₂).toRootInput 0 :=
          (encCompressInput CV Block encCV encBlock).injective
            (by simpa only [hhash_some w₁ q₁ hne₁ hq₁, hhash_some w₂ q₂ hne₂ hq₂] using hre)
        have hqne : (modeOf q₁, chunksOf q₁) ≠ (modeOf q₂, chunksOf q₂) := fun h => hwne <| by
          rw [← (pdec.decode_eq_some_iff w₁ q₁).mp hq₁, ← (pdec.decode_eq_some_iff w₂ q₂).mp hq₂,
            hInj q₁ q₂ h]
        simpa only [hextract_some w₁ w₂ q₁ q₂ hne₁ hne₂ hq₁ hq₂] using
          isCollisionFor_nonRootSubtree encCV decCV decBlock dom n d compressNonRoot pairCV
            keyInner hCompressValid hPairValid hBlockLen hKeyValid hPairInj hne₁ hne₂ hvc₁ hvc₂
            hqne hrootEq

/-- **Game 2: Externally-Root-Keyed Hash-then-PRF Reduction (`Mode.keyedHash` wrapper, not native
single-key BLAKE3 `keyed_hash`)**: bounds the distinguishing advantage of the externally-root-keyed
wrapper on `dom` at `(n, d)` (fixed public `keyInner : CV` for non-root calls and independent
external `k : RootKey` for `compressRoot k (o.toRootInput 0)`) by `rootPRFAdvantage` of
`blake3ExternalRootToRootPRFAdversary` plus the non-root `compressNonRoot`-collision probability
of `blake3ExternalRootSubtreeCollisionFinder`. Because multi-block single chunks leave
`o.toRootInput 0` (`0x1a#32`) without `K`, this wrapper does not establish native single-key BLAKE3
PRF security. -/
theorem prfAdvantage_blake3ExternalRootKeyed_le
    (hCompressValid : ∀ inp, dom.validInput n d inp = true →
      dom.validCV n d (compressNonRoot inp) = true)
    (hPairValid : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV a b) = true)
    (hBlockLen : 64 ≤ dom.blockLenBound n d)
    (hKeyValid : dom.validCV n d keyInner = true)
    (hPairInj : ∀ i₁ i₂ j₁ j₂,
      pairCV (compressNonRoot i₁) (compressNonRoot i₂) =
          pairCV (compressNonRoot j₁) (compressNonRoot j₂) →
        compressNonRoot i₁ = compressNonRoot j₁ ∧ compressNonRoot i₂ = compressNonRoot j₂)
    {replyCap : ℕ} (hcap : ∀ cv : CV, (encCV cv).length ≤ replyCap)
    (A : FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (blake3ExternalRootKeyedPRFRealGame encCV decBlock dom n d compressNonRoot
          pairCV keyInner compressRoot A))
        (ProbComp.eval (blake3ExternalRootKeyedPRFIdealGame encCV decBlock dom n d A)) ≤
      rootPRFAdvantage encCV decCV decBlock dom n d compressRoot
        (blake3ExternalRootToRootPRFAdversary encCV decBlock dom n d compressNonRoot pairCV
          keyInner replyCap A) +
      Game.succProbability (nonRootCompressCollisionGame encCV decCV decBlock dom n d
        compressNonRoot
        (fun _ _ => blake3ExternalRootSubtreeCollisionFinder encCV decBlock dom n d compressNonRoot
          pairCV keyInner A) 0) :=
  prfAdvantage_blake3ExternalRoot_of_dec encCV decCV decBlock dom n d compressNonRoot pairCV
    keyInner compressRoot (partialDecChunks decBlock) (fun _ => .keyedHash) (fun cs => cs)
    (valid := validBlake3KeyedWord decBlock dom n d)
    (hashWord := blake3KeyedRootInputWord encCV decBlock compressNonRoot pairCV keyInner)
    (extract := extractBlake3KeyedSubtreeWord encCV decBlock compressNonRoot pairCV keyInner)
    (fun _ h => by simp [validBlake3KeyedWord, h]) (fun _ _ h => by simp [validBlake3KeyedWord, h])
    (fun _ _ hne h => by simp [blake3KeyedRootInputWord, h, treeRootOutputOpt, hne])
    (fun _ _ _ _ h₁ h₂ hd₁ hd₂ => by
      simp [extractBlake3KeyedSubtreeWord, hd₁, hd₂, extractSubtreeCollisionOpt, h₁, h₂])
    (fun _ _ h => (Prod.mk.inj h).2) hCompressValid hPairValid hBlockLen hKeyValid hPairInj hcap A

omit [DecidableEq CV] [DecidableEq Block] decCV in
/-- **Game 3: PRF-to-MAC (`EUF-CMA`) Reduction for the Externally-Root-Keyed Wrapper** (not native
single-key BLAKE3 MAC): adaptive forgery on `dom` at `(n, d)` succeeds at most as often as
`blake3ExternalRootMacToPRFDistinguisher` distinguishes `blake3ExternalRootKeyedPRFRealGame` from
`blake3ExternalRootKeyedPRFIdealGame` plus `1 / Fintype.card CV`. -/
theorem succProbability_blake3ExternalRootMacEufCmaGame_le {replyCap : ℕ}
    (hcap : ∀ cv : CV, (encCV cv).length ≤ replyCap)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) :
    Game.succProbability (ProbComp.eval
      (blake3ExternalRootMacEufCmaGame encCV decBlock dom n d compressNonRoot pairCV keyInner
        compressRoot forger)) ≤
      Game.advantage
        (ProbComp.eval (blake3ExternalRootKeyedPRFRealGame encCV decBlock dom n d compressNonRoot
          pairCV keyInner compressRoot
          (blake3ExternalRootMacToPRFDistinguisher decBlock dom n d replyCap forger)))
        (ProbComp.eval (blake3ExternalRootKeyedPRFIdealGame encCV decBlock dom n d
          (blake3ExternalRootMacToPRFDistinguisher decBlock dom n d replyCap forger))) +
      (1 : ℝ≥0) / (Fintype.card CV : ℝ≥0) :=
  succProbability_wordMacEufCmaGame_le _ _ encCV (fun k w hv => by
    unfold validBlake3KeyedWord at hv
    cases hcs : (partialDecChunks decBlock).decode w with
    | none => rfl
    | some cs =>
      simp only [hcs] at hv
      simp only [Option.bind_some, hv, Bool.false_eq_true, ↓reduceIte]) hcap forger

/-- **Composed Externally-Root-Keyed Wrapper `EUF-CMA` Bound** (not native single-key BLAKE3 MAC):
composes `succProbability_blake3ExternalRootMacEufCmaGame_le` with
`prfAdvantage_blake3ExternalRootKeyed_le` in the externally-root-keyed model on `dom` at `(n, d)`
(fixed public `keyInner` for non-root calls and external `k : RootKey` for `compressRoot k`). -/
theorem succProbability_blake3ExternalRootMacEufCmaGame_le_rootPRF_add_crhf
    (hCompressValid : ∀ inp, dom.validInput n d inp = true →
      dom.validCV n d (compressNonRoot inp) = true)
    (hPairValid : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV a b) = true)
    (hBlockLen : 64 ≤ dom.blockLenBound n d)
    (hKeyValid : dom.validCV n d keyInner = true)
    (hPairInj : ∀ i₁ i₂ j₁ j₂,
      pairCV (compressNonRoot i₁) (compressNonRoot i₂) =
          pairCV (compressNonRoot j₁) (compressNonRoot j₂) →
        compressNonRoot i₁ = compressNonRoot j₁ ∧ compressNonRoot i₂ = compressNonRoot j₂)
    {replyCap : ℕ} (hcap : ∀ cv : CV, (encCV cv).length ≤ replyCap)
    (forger : FunctionOracleComp Unit (List Bool × List Bool)) :
    let D := blake3ExternalRootMacToPRFDistinguisher decBlock dom n d replyCap forger
    Game.succProbability (ProbComp.eval
      (blake3ExternalRootMacEufCmaGame encCV decBlock dom n d compressNonRoot pairCV keyInner
        compressRoot forger)) ≤
      rootPRFAdvantage encCV decCV decBlock dom n d compressRoot
        (blake3ExternalRootToRootPRFAdversary encCV decBlock dom n d compressNonRoot pairCV
          keyInner replyCap D) +
      Game.succProbability (nonRootCompressCollisionGame encCV decCV decBlock dom n d
        compressNonRoot
        (fun _ _ => blake3ExternalRootSubtreeCollisionFinder encCV decBlock dom n d compressNonRoot
          pairCV keyInner D) 0) +
      (1 : ℝ≥0) / (Fintype.card CV : ℝ≥0) := by
  intro D
  exact (succProbability_blake3ExternalRootMacEufCmaGame_le encCV decBlock dom n d compressNonRoot
    pairCV keyInner compressRoot hcap forger).trans
    (add_le_add (prfAdvantage_blake3ExternalRootKeyed_le encCV decCV decBlock dom n d
      compressNonRoot pairCV keyInner compressRoot hCompressValid hPairValid hBlockLen hKeyValid
      hPairInj hcap D) le_rfl)

/-- **Game 4: Externally-Root-Keyed Multi-Mode Compression-Flag Separation Bound** (not native
BLAKE3 mode composition): bounds joint distinguishing advantage across all four `Mode` compression
flags for the externally-root-keyed wrapper on `dom` at `(n, d)` (fixed public `keyInner` for
non-root calls and a single shared external `k : RootKey` for `compressRoot`) by the same
single-oracle `rootPRFAdvantage` plus non-root subtree collision probability (zero cross-mode flag
leakage via `rootInput_flags_ne_of_mode_ne`). Per [C2SPBLAKE3] Section 4.1, native `Mode.hash` and
Phase-1 `Mode.deriveKeyContext` use public `IV` without a secret key, and Phase-2
`Mode.deriveKeyMaterial` uses the context-derived key rather than a shared raw key. -/
theorem prfAdvantage_blake3ExternalRootMultiMode_le
    (hCompressValid : ∀ inp, dom.validInput n d inp = true →
      dom.validCV n d (compressNonRoot inp) = true)
    (hPairValid : ∀ a b, dom.validCV n d a = true → dom.validCV n d b = true →
      dom.validBlock n d (pairCV a b) = true)
    (hBlockLen : 64 ≤ dom.blockLenBound n d)
    (hKeyValid : dom.validCV n d keyInner = true)
    (hPairInj : ∀ i₁ i₂ j₁ j₂,
      pairCV (compressNonRoot i₁) (compressNonRoot i₂) =
          pairCV (compressNonRoot j₁) (compressNonRoot j₂) →
        compressNonRoot i₁ = compressNonRoot j₁ ∧ compressNonRoot i₂ = compressNonRoot j₂)
    {replyCap : ℕ} (hcap : ∀ cv : CV, (encCV cv).length ≤ replyCap)
    (A : FunctionOracleComp Unit Bool) :
    Game.advantage
        (ProbComp.eval (blake3ExternalRootMultiModePRFRealGame encCV decBlock dom n d
          compressNonRoot pairCV keyInner compressRoot A))
        (ProbComp.eval (blake3ExternalRootMultiModePRFIdealGame encCV decBlock dom n d A)) ≤
      rootPRFAdvantage encCV decCV decBlock dom n d compressRoot
        (blake3ExternalRootMultiModeToRootPRFAdversary encCV decBlock dom n d compressNonRoot
          pairCV keyInner replyCap A) +
      Game.succProbability (nonRootCompressCollisionGame encCV decCV decBlock dom n d
        compressNonRoot
        (fun _ _ => blake3ExternalRootMultiModeSubtreeCollisionFinder encCV decBlock dom n d
          compressNonRoot pairCV keyInner A) 0) :=
  prfAdvantage_blake3ExternalRoot_of_dec encCV decCV decBlock dom n d compressNonRoot pairCV
    keyInner compressRoot (partialDecModeQuery decBlock) ModeQuery.mode ModeQuery.chunks
    (valid := validBlake3MultiModeWord decBlock dom n d)
    (hashWord := blake3MultiModeRootInputWord encCV decBlock compressNonRoot pairCV keyInner)
    (extract := extractBlake3MultiModeSubtreeWord encCV decBlock compressNonRoot pairCV keyInner)
    (fun _ h => by simp [validBlake3MultiModeWord, h])
    (fun _ _ h => by simp [validBlake3MultiModeWord, h])
    (fun _ _ hne h => by simp [blake3MultiModeRootInputWord, h, treeRootOutputOpt, hne])
    (fun _ _ _ _ h₁ h₂ hd₁ hd₂ => by
      simp [extractBlake3MultiModeSubtreeWord, hd₁, hd₂, extractSubtreeCollisionOpt, h₁, h₂])
    (fun q₁ q₂ h => by cases q₁; cases q₂; simp_all) hCompressValid hPairValid hBlockLen hKeyValid
    hPairInj hcap A

end KeyedSecurity

/-! ### Concrete non-vacuity, FIL domain, and negative attack witnesses -/

private example :
    (∀ (compress : CompressInput (List Bool) (List Bool) → List Bool),
      (∀ inp, (compress inp).length = 32) →
      ∀ i₁ i₂ j₁ j₂, compress i₁ ++ compress i₂ = compress j₁ ++ compress j₂ →
        compress i₁ = compress j₁ ∧ compress i₂ = compress j₂) ∧
    ((1 : ℝ≥0) / (Fintype.card (BitString 4) : ℝ≥0) < 1) ∧
    (∀ cv : BitString 4, (encBitString 4 cv).length ≤ 4) ∧
    (∀ (cNonRoot cRoot : CompressInput (BitString 4) (BitString 4 × BitString 4) → BitString 4)
      (key : BitString 4) (m : Mode)
      (cs : List (Chunk (BitString 4 × BitString 4))) (hne : cs ≠ []),
      treeRoot (fun inp => if inp.flags &&& flagRoot = 0#32 then cNonRoot inp else cRoot inp)
        Prod.mk key m cs hne =
      cRoot ((treeRootOutput cNonRoot Prod.mk key m cs hne).toRootInput 0)) ∧
    (∀ (cNonRoot : CompressInput (BitString 4) (BitString 4 × BitString 4) → BitString 4)
      (key : BitString 4) {m₁ m₂ : Mode}, m₁ ≠ m₂ →
      ∀ (cs₁ : List (Chunk (BitString 4 × BitString 4))) (hne₁ : cs₁ ≠ [])
        (cs₂ : List (Chunk (BitString 4 × BitString 4))) (hne₂ : cs₂ ≠ []),
      (treeRootOutput cNonRoot Prod.mk key m₁ cs₁ hne₁).toRootInput 0 ≠
        (treeRootOutput cNonRoot Prod.mk key m₂ cs₂ hne₂).toRootInput 0) := by
  refine ⟨fun c hlen i₁ i₂ j₁ j₂ h => List.append_inj h ((hlen i₁).trans (hlen j₁).symm), ?_,
    fun cv => by simp, ?_, ?_⟩
  · norm_num [Fintype.card_pi]
  · intro cNonRoot cRoot key m cs hne
    exact treeRoot_splitCompress_eq
      (fun inp hf => by simp [hf])
      (fun inp hf => by
        have hne0 : inp.flags &&& flagRoot ≠ 0#32 := by rw [hf]; decide
        simp [hne0])
      Prod.mk key m cs hne
  · intro cNonRoot key m₁ m₂ hm cs₁ hne₁ cs₂ hne₂ hEq
    exact hm (treeRootOutput_eq_of_toRootInput_eq cNonRoot Prod.mk key hEq).1

-- Positive conditional witness: instantiating `collisionResistantForOn_blake3Tree` on a
-- fixed-input-length (FIL) family over `CV = Block = List Bool` restricted to lengths
-- `(d.length + 1, 2 * (d.length + 1))` with raw concatenation `pairCV = (· ++ ·)`.
private example (compress : List Bool → CompressInput (List Bool) (List Bool) → List Bool)
    (hCompress : ComputableInPolyTime
      (fun p : List Bool × CompressInput (List Bool) (List Bool) => compress p.1 p.2)
      (encParamCompress encBits encBits encBits) encBits)
    (hLen : ∀ d inp, (compress d inp).length = d.length + 1) :
    let dom : CompressDomain (List Bool) (List Bool) (List Bool) :=
      ⟨fun _ d cv => decide (cv.length = d.length + 1),
       fun _ d blk => decide (blk.length = 2 * (d.length + 1)),
       fun _ _ => 2 ^ 64, fun _ _ => 64⟩
    CollisionResistantForOn encBits (fun n => ProbComp.eval (BitString.sampleList n))
      (compressWord Decoder.bits Decoder.bits compress)
      (validCompressWord Decoder.bits Decoder.bits dom) →
    CollisionResistantForOn encBits (fun n => ProbComp.eval (BitString.sampleList n))
      (blake3TreeRootWord Decoder.bits Decoder.bits compress fun _ l r => l ++ r)
      (validBlake3TreeWord Decoder.bits Decoder.bits dom) := by
  intro dom hCR
  refine collisionResistantForOn_blake3Tree Decoder.bits Decoder.bits dom
    (fun n => ProbComp.eval (BitString.sampleList n)) compress (fun _ l r => l ++ r)
    (cvBound := fun d => d.length + 1) hCR hCompress (by polytime) (by polytime)
    (fun d inp => by simp [hLen]) (fun _ d inp _ => by simp [dom, hLen])
    (fun _ d a b ha hb => by simp [dom] at ha hb ⊢; omega) (fun _ _ => le_rfl)
    fun d i₁ i₂ j₁ j₂ h => List.append_inj h ((hLen d i₁).trans (hLen d j₁).symm)

-- Positive acceptance and negative out-of-domain rejection witness for the FIL `CompressDomain`
-- on `CV = Block = List Bool`, plus concrete satisfaction of all non-hardness premises.
private example :
    let dom : CompressDomain (List Bool) (List Bool) (List Bool) :=
      ⟨fun _ d cv => decide (cv.length = d.length + 1),
       fun _ d blk => decide (blk.length = 2 * (d.length + 1)),
       fun _ _ => 2 ^ 64, fun _ _ => 64⟩
    let d : List Bool := [true, false]
    let cv3 : List Bool := [false, false, false]
    let cv4 : List Bool := [false, false, false, false]
    let blk6 : List Bool := List.replicate 6 false
    let blk7 : List Bool := List.replicate 7 false
    let okInp : CompressInput (List Bool) (List Bool) := ⟨cv3, blk6, 0, 64, 0x1b#32⟩
    let badCV : CompressInput (List Bool) (List Bool) := ⟨cv4, blk6, 0, 64, 0x1b#32⟩
    let badBlk : CompressInput (List Bool) (List Bool) := ⟨cv3, blk7, 0, 64, 0x1b#32⟩
    let badLen : CompressInput (List Bool) (List Bool) := ⟨cv3, blk6, 0, 65, 0x1b#32⟩
    let badFlag : CompressInput (List Bool) (List Bool) := ⟨cv3, blk6, 0, 64, 0x80#32⟩
    let okQ : TreeQuery (List Bool) (List Bool) := ⟨cv3, .keyedHash, [⟨⟨blk6, 64⟩, []⟩]⟩
    let badQ : TreeQuery (List Bool) (List Bool) := ⟨cv4, .keyedHash, [⟨⟨blk6, 64⟩, []⟩]⟩
    validCompressWord Decoder.bits Decoder.bits dom 2 d
        (encCompressInput _ _ encBits encBits okInp) = true ∧
      validCompressWord Decoder.bits Decoder.bits dom 2 d
        (encCompressInput _ _ encBits encBits badCV) = false ∧
      validCompressWord Decoder.bits Decoder.bits dom 2 d
        (encCompressInput _ _ encBits encBits badBlk) = false ∧
      validCompressWord Decoder.bits Decoder.bits dom 2 d
        (encCompressInput _ _ encBits encBits badLen) = false ∧
      validCompressWord Decoder.bits Decoder.bits dom 2 d
        (encCompressInput _ _ encBits encBits badFlag) = false ∧
      dom.validInput 2 d ⟨cv3, blk6, 2 ^ 64, 64, 0x1b#32⟩ = false ∧
      validBlake3TreeWord Decoder.bits Decoder.bits dom 2 d
        (encTreeQuery _ _ encBits encBits okQ) = true ∧
      validBlake3TreeWord Decoder.bits Decoder.bits dom 2 d
        (encTreeQuery _ _ encBits encBits badQ) = false ∧
      ComputableInPolyTime
        (fun p : List Bool × CompressInput (List Bool) (List Bool) =>
          List.replicate (p.1.length + 1) false)
        (encParamCompress encBits encBits encBits) encBits := by
  intro dom d cv3 cv4 blk6 blk7 okInp badCV badBlk badLen badFlag okQ badQ
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_, by polytime⟩ <;>
    simp only [validCompressWord, validBlake3TreeWord, PartialDecoder.decode_enc] <;> decide

private example :
    let decCV := Decoder.bitString 4
    let decBlock := Decoder.pair (Decoder.bitString 4) (Decoder.bitString 4)
    let dom : CompressDomain Unit (BitString 4) (BitString 4 × BitString 4) :=
      ⟨fun _ _ _ => true, fun _ _ _ => true, fun _ _ => 2 ^ 64, fun _ _ => 64⟩
    let out₀ : BitString 4 := fun _ => false
    let compress : Unit → CompressInput (BitString 4) (BitString 4 × BitString 4) → BitString 4 :=
      fun _ _ => out₀
    let pairCV : Unit → BitString 4 → BitString 4 → BitString 4 × BitString 4 := fun _ a b => (a, b)
    let q₁ : TreeQuery (BitString 4) (BitString 4 × BitString 4) :=
      ⟨out₀, .keyedHash, [⟨⟨(out₀, out₀), 0⟩, []⟩]⟩
    let q₂ : TreeQuery (BitString 4) (BitString 4 × BitString 4) :=
      ⟨out₀, .keyedHash, [⟨⟨(out₀, out₀), 1⟩, []⟩]⟩
    let encQ := encTreeQuery _ _ (encBitString 4) (encProd (encBitString 4) (encBitString 4))
    let adv : CollisionFinderFor Unit := fun _ _ => pure (encQ q₁, encQ q₂)
    Game.succProbability (blake3CollisionGame decCV decBlock dom (fun _ => PMF.pure ())
        compress pairCV adv 0) = 1 ∧
      Game.succProbability (blake3FixedModeCollisionGame decCV decBlock dom (fun _ => PMF.pure ())
        compress pairCV (fun _ => out₀) .keyedHash adv 0) = 1 ∧
      Game.succProbability (compressCollisionGame decCV decBlock dom (fun _ => PMF.pure ())
        compress (blake3ToCompressCollisionFinder decCV decBlock compress pairCV adv) 0) = 1 ∧
      ¬ CollisionResistantForOn encUnit (fun _ => PMF.pure ())
        (blake3TreeRootWord decCV decBlock compress pairCV)
        (validBlake3TreeWord decCV decBlock dom) ∧
      ¬ CollisionResistantForOn encUnit (fun _ => PMF.pure ())
        (blake3TreeRootWord decCV decBlock compress pairCV)
        (validBlake3FixedModeWord decCV decBlock dom (fun _ => out₀) .keyedHash) := by
  intro decCV decBlock dom out₀ compress pairCV q₁ q₂ encQ adv
  have hvFix : ∀ n b, b ≤ 64 → validBlake3FixedModeWord decCV decBlock dom (fun _ => out₀)
      .keyedHash n () (encQ ⟨out₀, .keyedHash, [⟨⟨(out₀, out₀), b⟩, []⟩]⟩) = true :=
    fun _ b hb => by
    simp only [validBlake3FixedModeWord, encQ, PartialDecoder.decode_enc, dom,
      CompressDomain.validQuery, CompressDomain.validChunk, List.all_cons, List.all_nil,
      List.isEmpty_cons, List.length_cons, List.length_nil, Bool.not_false, Bool.true_and,
      Bool.and_true, and_self, decide_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by norm_num, hb⟩
  have hcolFix : ∀ n, isCollisionFor (blake3TreeRootWord decCV decBlock compress pairCV)
      (validBlake3FixedModeWord decCV decBlock dom (fun _ => out₀) .keyedHash) n ()
      (encQ q₁) (encQ q₂) = true := fun n =>
    (isCollisionFor_eq_true_iff ..).mpr ⟨hvFix n 0 (by decide), hvFix n 1 (by decide), fun h => by
        have hbl := congrArg (fun q => (q.chunks.headD ⟨⟨(out₀, out₀), 0⟩, []⟩).first.blockLen)
          (encQ.injective h)
        simp [q₁, q₂] at hbl,
      by simp only [blake3TreeRootWord, encQ, PartialDecoder.decode_enc, Option.bind_some, q₁, q₂,
        ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte, treeRoot,
        Output.rootChainingValue, compress]⟩
  have hcolTree : ∀ n, isCollisionFor (blake3TreeRootWord decCV decBlock compress pairCV)
      (validBlake3TreeWord decCV decBlock dom) n () (encQ q₁) (encQ q₂) = true := fun n => by
    have hc := (isCollisionFor_eq_true_iff ..).mp (hcolFix n)
    exact (isCollisionFor_eq_true_iff ..).mpr
      ⟨validBlake3TreeWord_of_fixedMode decCV decBlock dom hc.1,
        validBlake3TreeWord_of_fixedMode decCV decBlock dom hc.2.1, hc.2.2⟩
  have hprob {v} (n : ℕ) (h : isCollisionFor (blake3TreeRootWord decCV decBlock compress pairCV) v n
      () (encQ q₁) (encQ q₂) = true) : Game.succProbability (collisionGameFor (fun _ => PMF.pure ())
        (blake3TreeRootWord decCV decBlock compress pairCV) v adv n) = 1 := by
    simp only [collisionGameFor, Game.withSetup, collisionExperiment, adv, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, h, Game.succProbability, PMF.pure_apply_self,
      ENNReal.toNNReal_one]
  refine ⟨hprob 0 (hcolTree 0), hprob 0 (hcolFix 0),
    le_antisymm (Game.succProbability_le_one _) ((hprob 0 (hcolTree 0)).symm.le.trans
      (succProbability_blake3CollisionGame_le decCV decBlock dom (fun _ => PMF.pure ()) compress
        pairCV adv 0 (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => le_rfl)
        (fun _ _ _ _ _ h => Prod.mk.inj h))),
    not_collisionResistantForOn_of_le_succProbability one_ne_zero adv (by realize_ppt)
      fun n => (hprob n (hcolTree n)).symm.le,
    not_collisionResistantForOn_of_le_succProbability one_ne_zero adv (by realize_ppt)
      fun n => (hprob n (hcolFix n)).symm.le⟩

private example :
    let CV := BitString 4
    let Block := BitString 4 × BitString 4
    let encCV : CV ↪ List Bool := encBitString 4
    let encBlock : Block ↪ List Bool := encProd (encBitString 4) (encBitString 4)
    let decBlock : Decoder encBlock := Decoder.pair (Decoder.bitString 4) (Decoder.bitString 4)
    let dom : CompressDomain Unit CV Block :=
      ⟨fun _ _ _ => true, fun _ _ _ => true, fun _ _ => 2 ^ 64, fun _ _ => 64⟩
    let out₀ : CV := fun _ => false
    let cNonRoot : CompressInput CV Block → CV := fun _ => out₀
    let cRoot : Unit → CompressInput CV Block → CV := fun _ _ => out₀
    let c₁ : Chunk Block := ⟨⟨(out₀, out₀), 0⟩, []⟩
    let mKeyed : List Bool := encChunks encBlock [c₁]
    let mMulti : List Bool := encModeQuery Block encBlock ⟨.keyedHash, [c₁]⟩
    let DKeyed : FunctionOracleComp Unit Bool :=
      ProbOracleComp.query ((), mKeyed) >>= fun r => pure (decide (r = encCV out₀))
    let DMulti : FunctionOracleComp Unit Bool :=
      ProbOracleComp.query ((), mMulti) >>= fun r => pure (decide (r = encCV out₀))
    Game.succProbability (ProbComp.eval
        (blake3ExternalRootMacEufCmaGame encCV decBlock dom 0 () cNonRoot Prod.mk out₀ cRoot
          (pure (mKeyed, encCV out₀)))) = 1 ∧
      Game.advantage
        (ProbComp.eval (blake3ExternalRootKeyedPRFRealGame encCV decBlock dom 0 () cNonRoot Prod.mk
          out₀ cRoot DKeyed))
        (ProbComp.eval (blake3ExternalRootKeyedPRFIdealGame encCV decBlock dom 0 () DKeyed)) =
        (15 : ℝ≥0) / 16 ∧
      Game.advantage
        (ProbComp.eval (blake3ExternalRootMultiModePRFRealGame encCV decBlock dom 0 () cNonRoot
          Prod.mk out₀ cRoot DMulti))
        (ProbComp.eval (blake3ExternalRootMultiModePRFIdealGame encCV decBlock dom 0 () DMulti)) =
        (15 : ℝ≥0) / 16 := by
  intro CV Block encCV encBlock decBlock dom out₀ cNonRoot cRoot c₁ mKeyed mMulti DKeyed DMulti
  have hvc : dom.validChunks 0 () [c₁] = true := by
    simp only [CompressDomain.validChunks, CompressDomain.validChunk, dom, c₁, List.isEmpty_cons,
      List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      Bool.and_true]
    decide
  have hvk : validBlake3KeyedWord decBlock dom 0 () mKeyed = true := by
    simp only [validBlake3KeyedWord, mKeyed, PartialDecoder.decode_enc, hvc]
  have hvm : validBlake3MultiModeWord decBlock dom 0 () mMulti = true := by
    simp only [validBlake3MultiModeWord, mMulti, PartialDecoder.decode_enc, hvc]
  have hcard : Fintype.card CV = 16 := by simp [CV, Fintype.card_pi]
  let evalK (k : Unit) (w : List Bool) : Option CV :=
    ((partialDecChunks decBlock).decode w).bind fun cs =>
      if dom.validChunks 0 () cs then
        (treeRootOutputOpt cNonRoot Prod.mk out₀ .keyedHash cs).map fun o =>
          cRoot k (o.toRootInput 0)
      else none
  let evalM (k : Unit) (w : List Bool) : Option CV :=
    ((partialDecModeQuery decBlock).decode w).bind fun q =>
      if dom.validChunks 0 () q.chunks then
        (treeRootOutputOpt cNonRoot Prod.mk out₀ q.mode q.chunks).map fun o =>
          cRoot k (o.toRootInput 0)
      else none
  have htagK : ∀ k : Unit, evalK k mKeyed = some out₀ := fun _ => by
    simp only [evalK, mKeyed, PartialDecoder.decode_enc, Option.bind_some, hvc, ↓reduceIte,
      treeRootOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte, Option.map_some,
      cRoot]
  have htagM : ∀ k : Unit, evalM k mMulti = some out₀ := fun _ => by
    simp only [evalM, mMulti, PartialDecoder.decode_enc, Option.bind_some, hvc, ↓reduceIte,
      treeRootOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte, Option.map_some,
      cRoot]
  refine ⟨succProbability_wordMacEufCmaGame_const (evalKey := evalK) hvk htagK,
    (wordPRFAdvantage_const_query (evalKey := evalK) (encOut := encCV) hvk htagK).trans ?_,
    (wordPRFAdvantage_const_query (evalKey := evalM) (encOut := encCV) hvm htagM).trans ?_⟩
  · rw [hcard]; exact tsub_eq_of_eq_add (by norm_num)
  · rw [hcard]; exact tsub_eq_of_eq_add (by norm_num)

-- Negative witness for the native single-key BLAKE3 multi-block single-chunk (`0x1a#32`) gap:
-- `cRoot` agrees identically with `treeRoot c Prod.mk K .keyedHash` on the diagonal
-- `keyInner = k = K` for all messages, yet leaves the 2-block single chunk `cs₂` (`0x1a#32`)
-- independent of `k` when `keyInner` is public, giving forgery probability `1` and advantage
-- `15 / 16` against both the wrapper and `rootPRFAdvantage`.
private example :
    let decCV := Decoder.bitString 4
    let decBlock := Decoder.pair (Decoder.bitString 4) (Decoder.bitString 4)
    let dom : CompressDomain Unit (BitString 4) (BitString 4 × BitString 4) :=
      ⟨fun _ _ _ => true, fun _ _ _ => true, fun _ _ => 2 ^ 64, fun _ _ => 64⟩
    let z : BitString 4 := fun _ => false
    let c : CompressInput (BitString 4) (BitString 4 × BitString 4) → BitString 4 := fun inp i =>
      xor (xor (xor (inp.cv i) (inp.block.1 i)) (inp.block.2 i)) (inp.flags.getLsbD i.val)
    let cRoot : BitString 4 → CompressInput (BitString 4) (BitString 4 × BitString 4) →
        BitString 4 := fun k inp =>
      if inp.flags &&& (flagChunkStart ||| flagParent) ≠ 0#32 then c { inp with cv := k } else c inp
    let cs₂ : List (Chunk (BitString 4 × BitString 4)) := [⟨⟨(z, z), 64⟩, [⟨(z, z), 1⟩]⟩]
    let o₂ := treeRootOutput c Prod.mk z .keyedHash cs₂ (List.cons_ne_nil _ _)
    let tag₂ := c (o₂.toRootInput 0)
    let m₂ := encChunks (encProd (encBitString 4) (encBitString 4)) cs₂
    let r₂ := encCompressInput _ _ (encBitString 4)
      (encProd (encBitString 4) (encBitString 4)) (o₂.toRootInput 0)
    let ask (w : List Bool) : FunctionOracleComp Unit Bool :=
      ProbOracleComp.query ((), w) >>= fun r => pure (decide (r = encBitString 4 tag₂))
    (∀ (K : BitString 4) (cs : List (Chunk (BitString 4 × BitString 4))) (hne : cs ≠ []),
      cRoot K ((treeRootOutput c Prod.mk K .keyedHash cs hne).toRootInput 0) =
        treeRoot c Prod.mk K .keyedHash cs hne) ∧
      (o₂.toRootInput 0).flags = 0x1a#32 ∧
      Game.succProbability (ProbComp.eval
        (blake3ExternalRootMacEufCmaGame (encBitString 4) decBlock dom 0 () c Prod.mk z cRoot
          (pure (m₂, encBitString 4 tag₂)))) = 1 ∧
      Game.advantage
        (ProbComp.eval (blake3ExternalRootKeyedPRFRealGame (encBitString 4) decBlock dom 0 () c
          Prod.mk z cRoot (ask m₂)))
        (ProbComp.eval (blake3ExternalRootKeyedPRFIdealGame (encBitString 4) decBlock dom 0 ()
          (ask m₂))) = (15 : ℝ≥0) / 16 ∧
      rootPRFAdvantage (encBitString 4) decCV decBlock dom 0 () cRoot (ask r₂) =
        (15 : ℝ≥0) / 16 := by
  intro decCV decBlock dom z c cRoot cs₂ o₂ tag₂ m₂ r₂ ask
  have hnoKey : (0x1a#32 : BitVec 32) &&& (flagChunkStart ||| flagParent) = 0#32 := by decide
  have hflMulti : ∀ (K : BitString 4) b b₁ bs,
      ((treeRootOutput c Prod.mk K .keyedHash [⟨b, b₁ :: bs⟩]
        (List.cons_ne_nil _ _)).toRootInput 0).flags = 0x1a#32 := fun K b b₁ bs => by
    simp only [treeRootOutput, subtreeOutput_singleton, Output.toRootInput_flags,
      chunkOutput_flags, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; decide
  have hdiag : ∀ (K : BitString 4) (cs : List (Chunk (BitString 4 × BitString 4))) (hne : cs ≠ []),
      cRoot K ((treeRootOutput c Prod.mk K .keyedHash cs hne).toRootInput 0) =
        treeRoot c Prod.mk K .keyedHash cs hne := fun K cs hne => by
    match cs, hne with
    | [⟨b, []⟩], _ => simp only [cRoot, treeRoot, treeRootOutput, subtreeOutput_singleton,
        chunkOutput, Output.rootChainingValue, Output.toRootInput, ite_self]
    | [⟨b, b₁ :: bs⟩], _ => simp only [cRoot, treeRoot, Output.rootChainingValue,
        hflMulti K b b₁ bs, hnoKey, ne_eq, not_true_eq_false, ↓reduceIte]
    | _ :: _ :: _, _ => simp only [cRoot, treeRoot, treeRootOutput, subtreeOutput, List.length_cons,
        subtreeOutputFuel, parentOutput, Output.rootChainingValue, Output.toRootInput, ite_self]
  have hfl₂ : (o₂.toRootInput 0).flags = 0x1a#32 := hflMulti z _ _ _
  have hvc₂ : dom.validChunks 0 () cs₂ = true := by
    simp only [CompressDomain.validChunks, CompressDomain.validChunk, dom, cs₂, List.isEmpty_cons,
      List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      Bool.and_true]
    decide
  have hvk : validBlake3KeyedWord decBlock dom 0 () m₂ = true := by
    simp only [validBlake3KeyedWord, m₂, PartialDecoder.decode_enc, hvc₂]
  have hdi₂ : dom.validInput 0 () (o₂.toRootInput 0) = true :=
    treeRootOutput_toRootInput_validInput dom (fun _ => c) (fun _ => Prod.mk) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) le_rfl .keyedHash rfl (List.cons_ne_nil _ _) hvc₂
  have hvr : validRootCompressWord decCV decBlock dom 0 () r₂ = true := by
    simp only [validRootCompressWord, r₂, PartialDecoder.decode_enc, hdi₂, hfl₂, Bool.true_and]
    decide
  have h15 : (1 : ℝ≥0) - 1 / (Fintype.card (BitString 4) : ℝ≥0) = (15 : ℝ≥0) / 16 := by
    have hcard : Fintype.card (BitString 4) = 16 := by simp [Fintype.card_pi]
    rw [hcard]; exact tsub_eq_of_eq_add (by norm_num)
  let evalK (k : BitString 4) (w : List Bool) := ((partialDecChunks decBlock).decode w).bind
    fun cs => if dom.validChunks 0 () cs then
      (treeRootOutputOpt c Prod.mk z .keyedHash cs).map fun o => cRoot k (o.toRootInput 0)
    else none
  have htagK : ∀ k : BitString 4, evalK k m₂ = some tag₂ := fun _ => by
    simp only [evalK, m₂, PartialDecoder.decode_enc, Option.bind_some, hvc₂, ↓reduceIte,
      treeRootOutputOpt, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceDIte, Option.map_some,
      cRoot]
    change some (if (o₂.toRootInput 0).flags &&& (flagChunkStart ||| flagParent) ≠ 0#32 then _
      else c (o₂.toRootInput 0)) = some tag₂
    simp only [hfl₂, hnoKey, ne_eq, not_true_eq_false, ↓reduceIte, tag₂]
  refine ⟨hdiag, hfl₂, succProbability_wordMacEufCmaGame_const (evalKey := evalK) hvk htagK,
    (wordPRFAdvantage_const_query (evalKey := evalK) (encOut := encBitString 4) hvk htagK).trans
      h15,
    by
      dsimp only [rootPRFAdvantage, ask]
      refine (wordPRFAdvantage_const_query hvr fun _ => ?_).trans h15
      have hroot : (0x1a#32 : BitVec 32) &&& flagRoot = flagRoot := by decide
      simp only [r₂, PartialDecoder.decode_enc, hdi₂, hfl₂, hroot, Bool.and_self, decide_true,
        ↓reduceIte, cRoot, hnoKey, ne_eq, not_true_eq_false, tag₂]⟩

-- Positive in-domain (`blockLen ≤ 64`) and negative out-of-domain (`blockLen = 2^32`,
-- `counter = 2^64`, undefined flag bits `0x88#32`/`0x80#32`) witnesses for Games 2-4, plus
-- rejection of a `blockLen = 2^32` wrap-around forgery in `blake3ExternalRootMacEufCmaGame`.
private example :
    let CV := BitString 4
    let Block := BitString 4 × BitString 4
    let encCV : CV ↪ List Bool := encBitString 4
    let encBlock : Block ↪ List Bool := encProd (encBitString 4) (encBitString 4)
    let decCV : Decoder encCV := Decoder.bitString 4
    let decBlock : Decoder encBlock := Decoder.pair (Decoder.bitString 4) (Decoder.bitString 4)
    let dom : CompressDomain Unit CV Block :=
      ⟨fun _ _ _ => true, fun _ _ _ => true, fun _ _ => 2 ^ 64, fun _ _ => 64⟩
    let z : CV := fun _ => false
    let cWrap : CompressInput CV Block → CV := fun inp i =>
      xor (inp.cv i) ((inp.blockLen % 2 ^ 32).testBit i.val)
    let cRootWrap : CV → CompressInput CV Block → CV := fun k inp i =>
      xor (k i) (cWrap inp i)
    let mOk := encChunks encBlock [⟨⟨(z, z), 64⟩, []⟩]
    let mWrap := encChunks encBlock [⟨⟨(z, z), 2 ^ 32⟩, []⟩]
    let mmOk := encModeQuery Block encBlock ⟨.keyedHash, [⟨⟨(z, z), 64⟩, []⟩]⟩
    let mmWrap := encModeQuery Block encBlock ⟨.keyedHash, [⟨⟨(z, z), 2 ^ 32⟩, []⟩]⟩
    let encI := encCompressInput CV Block encCV encBlock
    validBlake3KeyedWord decBlock dom 0 () mOk = true ∧
      validBlake3KeyedWord decBlock dom 0 () mWrap = false ∧
      validBlake3MultiModeWord decBlock dom 0 () mmOk = true ∧
      validBlake3MultiModeWord decBlock dom 0 () mmWrap = false ∧
      validRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 0, 64, 0x1b#32⟩) = true ∧
      validRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 0, 2 ^ 32, 0x1b#32⟩) = false ∧
      validRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 2 ^ 64, 64, 0x1b#32⟩) =
        false ∧
      validRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 0, 64, 0x88#32⟩) = false ∧
      validNonRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 0, 64, 0x13#32⟩) = true ∧
      validNonRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 0, 2 ^ 32, 0x13#32⟩) =
        false ∧
      validNonRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 2 ^ 64, 64, 0x13#32⟩) =
        false ∧
      validNonRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), 0, 64, 0x80#32⟩) = false ∧
      Game.succProbability (ProbComp.eval
        (blake3ExternalRootMacEufCmaGame encCV decBlock dom 0 () cWrap Prod.mk z cRootWrap
          (pure (mWrap, encCV z)))) = 0 ∧
      (∀ A : FunctionOracleComp Unit Bool,
        Game.advantage
            (ProbComp.eval (blake3ExternalRootKeyedPRFRealGame encCV decBlock dom 0 () cWrap
              Prod.mk z cRootWrap A))
            (ProbComp.eval (blake3ExternalRootKeyedPRFIdealGame encCV decBlock dom 0 () A)) ≤
          rootPRFAdvantage encCV decCV decBlock dom 0 () cRootWrap
            (blake3ExternalRootToRootPRFAdversary encCV decBlock dom 0 () cWrap Prod.mk z 4 A) +
          Game.succProbability (nonRootCompressCollisionGame encCV decCV decBlock dom 0 () cWrap
            (fun _ _ => blake3ExternalRootSubtreeCollisionFinder encCV decBlock dom 0 () cWrap
              Prod.mk z A) 0)) := by
  intro CV Block encCV encBlock decCV decBlock dom z cWrap cRootWrap mOk mWrap mmOk mmWrap encI
  have hChunk (b : ℕ) : dom.validChunks 0 () [⟨⟨(z, z), b⟩, []⟩] = decide (b ≤ 64) := by
    simp only [CompressDomain.validChunks, CompressDomain.validChunk, dom, List.isEmpty_cons,
      List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      Bool.and_true]
    have h1 : (1 : ℕ) ≤ 2 ^ 64 := by norm_num
    simp only [h1, decide_true, Bool.true_and]
  have hKeyed (b : ℕ) :
      validBlake3KeyedWord decBlock dom 0 () (encChunks encBlock [⟨⟨(z, z), b⟩, []⟩]) =
        decide (b ≤ 64) := by
    simp only [validBlake3KeyedWord, PartialDecoder.decode_enc, hChunk]
  have hMulti (b : ℕ) :
      validBlake3MultiModeWord decBlock dom 0 ()
        (encModeQuery Block encBlock ⟨.keyedHash, [⟨⟨(z, z), b⟩, []⟩]⟩) = decide (b ≤ 64) := by
    simp only [validBlake3MultiModeWord, PartialDecoder.decode_enc, hChunk]
  have hRoot (c b : ℕ) (f : BitVec 32) :
      validRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), c, b, f⟩) =
        (decide (c < 2 ^ 64) && decide (b ≤ 64) && decide (f &&& ~~~0x7f#32 = 0#32) &&
          decide (f &&& flagRoot = flagRoot)) := by
    simp only [validRootCompressWord, encI, PartialDecoder.decode_enc, CompressDomain.validInput,
      dom, Bool.true_and]
  have hNonRoot (c b : ℕ) (f : BitVec 32) :
      validNonRootCompressWord decCV decBlock dom 0 () (encI ⟨z, (z, z), c, b, f⟩) =
        (decide (c < 2 ^ 64) && decide (b ≤ 64) && decide (f &&& ~~~0x7f#32 = 0#32) &&
          decide (f &&& flagRoot = 0#32)) := by
    simp only [validNonRootCompressWord, encI, PartialDecoder.decode_enc, CompressDomain.validInput,
      dom, Bool.true_and]
  have hWrapFalse : validBlake3KeyedWord decBlock dom 0 () mWrap = false :=
    (hKeyed (2 ^ 32)).trans (decide_eq_false (by norm_num))
  refine ⟨(hKeyed 64).trans (by decide), hWrapFalse, (hMulti 64).trans (by decide),
    (hMulti (2 ^ 32)).trans (decide_eq_false (by norm_num)),
    (hRoot 0 64 0x1b#32).trans (by decide),
    (hRoot 0 (2 ^ 32) 0x1b#32).trans (by norm_num),
    (hRoot (2 ^ 64) 64 0x1b#32).trans (by norm_num),
    (hRoot 0 64 0x88#32).trans (by decide),
    (hNonRoot 0 64 0x13#32).trans (by decide),
    (hNonRoot 0 (2 ^ 32) 0x13#32).trans (by norm_num),
    (hNonRoot (2 ^ 64) 64 0x13#32).trans (by norm_num),
    (hNonRoot 0 64 0x80#32).trans (by decide), ?_, fun A =>
      prfAdvantage_blake3ExternalRootKeyed_le encCV decCV decBlock dom 0 () cWrap Prod.mk z
        cRootWrap (fun _ _ => rfl) (fun _ _ _ _ => rfl) le_rfl rfl
        (fun _ _ _ _ h => Prod.mk.inj h) (fun cv => by simp [encCV, CV]) A⟩
  simp only [blake3ExternalRootMacEufCmaGame, wordMacEufCmaGame, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_runState, ProbOracleComp.runWith_pure, PMF.pure_bind,
    hWrapFalse, Bool.false_and, PMF.bind_const, Game.succProbability, PMF.pure_apply,
    reduceCtorEq, ↓reduceIte, ENNReal.toNNReal_zero]

end Cslib.Crypto.Protocols.Hash.Blake3
