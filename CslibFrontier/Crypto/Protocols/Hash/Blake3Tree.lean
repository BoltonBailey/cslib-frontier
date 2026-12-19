/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.MerkleSplit
public import CslibFrontier.Init

/-!
# BLAKE3 Binary Tree Hashing Mode

This module formalizes the BLAKE3 binary tree hashing mode of operation, compression flag domain
separation, incremental CV-stack streaming algorithm, and deterministic collision extraction from
the C2SP specification ([C2SPBLAKE3], Sections 1.1–1.3, 2.4, 3.1, 4.1–4.4, and 5.1, where Section
5.1 defers the trailing-zero CV-stack merge and finalization algorithm to Section 5.1 / §5.1.2 of
the BLAKE3 paper and reference implementation linked there).

**Model and scope.** All operations are parameterized by an abstract chaining-value carrier `CV`,
a 64-byte message-block carrier `Block`, a parent-block pairing map `pairCV : CV → CV → Block`,
and a truncated compression function `compress : CompressInput CV Block → CV`. Streaming-vs-tree
equivalence and flag domain separation require no assumptions on `compress` or `pairCV`; explicit
collision extraction requires only that `pairCV` is injective on pairs of `compress` outputs
(`∀ i₁ i₂ j₁ j₂, pairCV (compress i₁) (compress i₂) = pairCV (compress j₁) (compress j₂) →
compress i₁ = compress j₁ ∧ compress i₂ = compress j₂`), directly instantiating raw chaining-value
concatenation ([C2SPBLAKE3], Section 4.3.1) on fixed-length compression outputs while subsuming
global `Function.Injective (Function.uncurry pairCV)`. Counters are modeled in `ℕ` rather than
`UInt64`, matching BLAKE3 exactly on all valid inputs (which have length at most `2^64 - 1` bytes,
hence fewer than `2^54` chunks). The 7-round ChaCha compression permutation and byte-to-word
serialization ([C2SPBLAKE3], Sections 2.1–2.3 and 3) are abstracted away by `compress`. This module
provides the executable specification and deterministic collision extractor; canonical probabilistic
CRHF, PRF, `EUF-CMA` MAC, and multi-mode domain-separation security games and uniform PPT
reductions are formalized in `Blake3Security.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.Hash.Blake3Tree.flagChunkStart`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.flagChunkEnd`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.flagParent`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.flagRoot`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.flagKeyedHash`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.flagDeriveKeyContext`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.flagDeriveKeyMaterial`: exact 32-bit BLAKE3 compression
  flag bitmasks ([C2SPBLAKE3], Section 2.4).
* `Cslib.Crypto.Protocols.Hash.Blake3Tree.Mode`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.Mode.flag`: the four BLAKE3 hashing modes (`hash`,
  `keyedHash`, `deriveKeyContext`, `deriveKeyMaterial`) and their mode bitmasks.
* `Cslib.Crypto.Protocols.Hash.Blake3Tree.CompressInput`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.BlockInput`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.Chunk`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.Output`: structured compression inputs, non-empty chunks,
  and pre-root `Output` nodes supporting both default chaining values and XOF output blocks.
* `Cslib.Crypto.Protocols.Hash.Blake3Tree.treeRootOutput`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.treeRoot`: recursive left-complete binary tree hashing
  mode ([C2SPBLAKE3], Sections 4.2–4.3).
* `Cslib.Crypto.Protocols.Hash.Blake3Tree.streamRootOutput`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.streamRoot`: left-to-right incremental CV-stack
  streaming algorithm ([C2SPBLAKE3], Section 5.1, deferring to Section 5.1 / §5.1.2 of the BLAKE3
  paper and reference implementation).
* `Cslib.Crypto.Protocols.Hash.Blake3Tree.extractChunkCollision`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.extractTreeCollision`: deterministic collision extractors
  mapping colliding chunks or `(key, mode, chunks)` triples to an explicit `compress` collision.

## Main results

* `Cslib.Crypto.Protocols.Hash.Blake3Tree.streamRootOutput_eq_treeRootOutput`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.streamRoot_eq_treeRoot`: for every non-empty chunk list,
  the incremental CV-stack algorithm produces the identically equal root `Output` (hence every XOF
  output block and default digest) as the recursive binary tree mode.
* `Cslib.Crypto.Protocols.Hash.Blake3Tree.Mode.flag_injective`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.subtreeOutput_flags_and_root`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.rootInput_flags_ne_of_mode_ne`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.rootInput_flags_ne_nonRoot`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.parentOutput_flags_ne_chunkOutput_flags`: strict
  cross-mode, root-vs-non-root, and parent-vs-chunk flag domain separation.
* `Cslib.Crypto.Protocols.Hash.Blake3Tree.extractChunkCollision_spec`,
  `Cslib.Crypto.Protocols.Hash.Blake3Tree.extractTreeCollision_spec`: any two distinct chunks or
  `(key, mode, chunks)` inputs yielding the same digest explicitly construct a pair of distinct
  `CompressInput`s colliding under `compress`.

## References

* [J. O'Connor, J.-P. Aumasson, S. Neves, Z. Wilcox-O'Hearn, *The BLAKE3 Hashing
  Framework*][C2SPBLAKE3], Sections 1.3, 2.4, 3.1, 4.1–4.4, and 5.1 (and Section 5.1 / §5.1.2 of the
  BLAKE3 paper and reference implementation linked from Section 5.1).
-/

public section

namespace Cslib.Crypto.Protocols.Hash.Blake3Tree

/-! ### Compression function flags and modes ([C2SPBLAKE3], Sections 1.1, 2.4, 4.1) -/

/-- `CHUNK_START` (`0x01`): set on the first block of each chunk ([C2SPBLAKE3], Section 2.4). -/
@[expose] def flagChunkStart : BitVec 32 := 0x01#32

/-- `CHUNK_END` (`0x02`): set on the last block of each chunk ([C2SPBLAKE3], Section 2.4). -/
@[expose] def flagChunkEnd : BitVec 32 := 0x02#32

/-- `PARENT` (`0x04`): set on all internal parent nodes ([C2SPBLAKE3], Section 2.4). -/
@[expose] def flagParent : BitVec 32 := 0x04#32

/-- `ROOT` (`0x08`): set on the final compression of the root node ([C2SPBLAKE3], Section 2.4). -/
@[expose] def flagRoot : BitVec 32 := 0x08#32

/-- `KEYED_HASH` (`0x10`): set on all compressions in keyed hashing mode
([C2SPBLAKE3], Section 2.4). -/
@[expose] def flagKeyedHash : BitVec 32 := 0x10#32

/-- `DERIVE_KEY_CONTEXT` (`0x20`): set on all compressions of the context string in key-derivation
mode ([C2SPBLAKE3], Section 2.4). -/
@[expose] def flagDeriveKeyContext : BitVec 32 := 0x20#32

/-- `DERIVE_KEY_MATERIAL` (`0x40`): set on all compressions of the key material in key-derivation
mode ([C2SPBLAKE3], Section 2.4). -/
@[expose] def flagDeriveKeyMaterial : BitVec 32 := 0x40#32

/-- The four BLAKE3 domain-separated hashing modes ([C2SPBLAKE3], Sections 1.1, 2.4, and 4.1). -/
inductive Mode where
  /-- Unkeyed hashing (`hash`), mode flag `0x00`. -/
  | hash
  /-- Keyed hashing (`keyed_hash`), mode flag `KEYED_HASH` (`0x10`). -/
  | keyedHash
  /-- First phase of `derive_key`, mode flag `DERIVE_KEY_CONTEXT` (`0x20`). -/
  | deriveKeyContext
  /-- Second phase of `derive_key`, mode flag `DERIVE_KEY_MATERIAL` (`0x40`). -/
  | deriveKeyMaterial
  deriving @[expose] DecidableEq, Repr

/-- The 32-bit mode flag bitmask for each BLAKE3 hashing mode ([C2SPBLAKE3], Section 2.4). -/
@[expose] def Mode.flag : Mode → BitVec 32
  | .hash => 0x00#32
  | .keyedHash => flagKeyedHash
  | .deriveKeyContext => flagDeriveKeyContext
  | .deriveKeyMaterial => flagDeriveKeyMaterial

/-- Distinct BLAKE3 modes carry distinct mode bitmasks. -/
theorem Mode.flag_injective : Function.Injective Mode.flag := by
  intro m₁ m₂ h
  cases m₁ <;> cases m₂ <;> first | rfl | exact absurd h (by decide)

/-- Every mode bitmask has its low four structural bits (`0x0f`) clear. -/
@[simp, scoped grind =] theorem Mode.flag_and_low (m : Mode) : m.flag &&& 0x0f#32 = 0#32 := by
  cases m <;> decide

/-- Every mode bitmask is supported within the mode-flag bits (`0x70`). -/
@[simp, scoped grind =] theorem Mode.flag_and_modeMask (m : Mode) :
    m.flag &&& 0x70#32 = m.flag := by
  cases m <;> decide

/-- Combining structural flags (supported outside `0x70`) with a mode flag uniquely determines both
the mode and the structural flags. -/
theorem flags_mode_eq_of_or_eq {s₁ s₂ : BitVec 32} {m₁ m₂ : Mode}
    (hs₁ : s₁ &&& 0x70#32 = 0#32) (hs₂ : s₂ &&& 0x70#32 = 0#32)
    (h : s₁ ||| m₁.flag = s₂ ||| m₂.flag) : m₁ = m₂ ∧ s₁ = s₂ := by
  have hm : m₁ = m₂ := Mode.flag_injective <| by
    have h1 := congrArg (· &&& 0x70#32) h
    simp only [BitVec.and_or_distrib_right, hs₁, hs₂, BitVec.zero_or, Mode.flag_and_modeMask] at h1
    exact h1
  subst hm
  refine ⟨rfl, ?_⟩
  have hclean (s : BitVec 32) (hs : s &&& 0x70#32 = 0#32) : s &&& ~~~0x70#32 = s := by
    have hsplit : (s &&& 0x70#32) ||| (s &&& ~~~0x70#32) = s := by
      rw [← BitVec.and_or_distrib_left, BitVec.or_not_self, BitVec.and_allOnes]
    simpa only [hs, BitVec.zero_or] using hsplit
  have hmc : m₁.flag &&& ~~~0x70#32 = 0#32 := by cases m₁ <;> decide
  have h2 := congrArg (· &&& ~~~0x70#32) h
  simpa only [BitVec.and_or_distrib_right, hclean s₁ hs₁, hclean s₂ hs₂, hmc,
    BitVec.or_zero] using h2

/-! ### Structured inputs, chunks, and pre-root `Output` nodes ([C2SPBLAKE3], Sections 3.1, 4) -/

/-- The five arguments passed to a single BLAKE3 compression invocation
([C2SPBLAKE3], Section 3.1). -/
structure CompressInput (CV Block : Type*) where
  /-- Input 8-word chaining value `h[0..7]`. -/
  cv : CV
  /-- 16-word (64-byte) message block `m[0..15]`. -/
  block : Block
  /-- Block or chunk counter `t` (chunk index for leaves, `0` for parents, output block index for
  XOF root calls). -/
  counter : ℕ
  /-- Number of unpadded data bytes in `block` (`≤ 64`; always `64` for parent nodes). -/
  blockLen : ℕ
  /-- 32-bit compression flag bitfield `flags`. -/
  flags : BitVec 32
  deriving @[expose] DecidableEq, Repr

/-- One message block paired with its unpadded byte length (`0 ≤ blockLen ≤ 64`). -/
structure BlockInput (Block : Type*) where
  /-- The zero-padded 64-byte block. -/
  block : Block
  /-- Number of unpadded data bytes in this block. -/
  blockLen : ℕ
  deriving @[expose] DecidableEq, Repr

/-- A non-empty BLAKE3 chunk consisting of its first block and zero or more subsequent blocks.
Even an empty message forms one single-block chunk with `blockLen = 0`
([C2SPBLAKE3], Section 4.2). -/
structure Chunk (Block : Type*) where
  /-- The first 64-byte block of the chunk (carries `CHUNK_START`). -/
  first : BlockInput Block
  /-- Remaining blocks of the chunk (up to 15 in standard 1024-byte chunks). -/
  rest : List (BlockInput Block)
  deriving @[expose] DecidableEq, Repr

/-- A pre-finalization BLAKE3 node output capturing the last compression call of either a chunk or
a parent node ([C2SPBLAKE3], Sections 4.2–4.4). Evaluating it without `ROOT` yields a non-root
chaining value; evaluating it with `ROOT` and `outputCounter = 0, 1, ...` yields XOF output blocks
and (at `outputCounter = 0`) the default digest. -/
structure Output (CV Block : Type*) where
  /-- Chaining value fed into the node's final compression. -/
  inputCV : CV
  /-- 64-byte block fed into the node's final compression. -/
  block : Block
  /-- Counter for non-root evaluation (chunk index for chunks, `0` for parent nodes). -/
  counter : ℕ
  /-- Byte length of `block` (`64` for parent nodes). -/
  blockLen : ℕ
  /-- Non-root compression flags (never includes `ROOT`). -/
  flags : BitVec 32
  deriving @[expose] DecidableEq, Repr

/-- Convert an `Output` node into its non-root `CompressInput`. -/
@[expose] def Output.toInput {CV Block : Type*} (out : Output CV Block) :
    CompressInput CV Block :=
  ⟨out.inputCV, out.block, out.counter, out.blockLen, out.flags⟩

/-- Convert an `Output` node into its root `CompressInput` at XOF output block counter
`outputCounter`, setting the `ROOT` flag ([C2SPBLAKE3], Section 4.4). -/
@[expose] def Output.toRootInput {CV Block : Type*} (out : Output CV Block)
    (outputCounter : ℕ) : CompressInput CV Block :=
  ⟨out.inputCV, out.block, outputCounter, out.blockLen, out.flags ||| flagRoot⟩

/-- Evaluate an `Output` node as a non-root chaining value. -/
@[expose] def Output.chainingValue {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (out : Output CV Block) : CV :=
  compress out.toInput

/-- Evaluate an `Output` node as the root chaining value (default 32-byte digest at
`outputCounter = 0`, [C2SPBLAKE3], Section 4.3.2). -/
@[expose] def Output.rootChainingValue {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (out : Output CV Block) : CV :=
  compress (out.toRootInput 0)

/-- Non-root `toInput` preserves `flags`. -/
@[simp, scoped grind =] theorem Output.toInput_flags {CV Block : Type*} (out : Output CV Block) :
    out.toInput.flags = out.flags := rfl

/-- Root `toRootInput` sets the `ROOT` bit on `flags`. -/
@[simp, scoped grind =] theorem Output.toRootInput_flags {CV Block : Type*}
    (out : Output CV Block) (t : ℕ) :
    (out.toRootInput t).flags = out.flags ||| flagRoot := rfl

/-- Unfolding equation for `Output.chainingValue`. -/
@[simp, scoped grind =] theorem Output.chainingValue_eq {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (out : Output CV Block) :
    out.chainingValue compress = compress out.toInput := rfl

/-- Unfolding equation for `Output.rootChainingValue`. -/
@[simp, scoped grind =] theorem Output.rootChainingValue_eq {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (out : Output CV Block) :
    out.rootChainingValue compress = compress (out.toRootInput 0) := rfl

/-! ### Chunk and parent-node compression ([C2SPBLAKE3], Sections 4.2 and 4.3.1) -/

/-- Process the remaining blocks `cur :: rest` of a multi-block chunk after `CHUNK_START`, setting
`CHUNK_END` only on the final block ([C2SPBLAKE3], Section 4.2). -/
@[expose] def chunkTail {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (chunkIdx : ℕ) (mode : Mode) :
    CV → BlockInput Block → List (BlockInput Block) → Output CV Block
  | cv, cur, [] => ⟨cv, cur.block, chunkIdx, cur.blockLen, flagChunkEnd ||| mode.flag⟩
  | cv, cur, next :: more =>
    let cv' := compress ⟨cv, cur.block, chunkIdx, cur.blockLen, mode.flag⟩
    chunkTail compress chunkIdx mode cv' next more

/-- Compute the `Output` node of a single chunk at index `chunkIdx` ([C2SPBLAKE3], Section 4.2).
Single-block chunks set both `CHUNK_START` and `CHUNK_END`; multi-block chunks set `CHUNK_START`
on block 0, only `mode.flag` on interior blocks, and `CHUNK_END` on the last block. -/
@[expose] def chunkOutput {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (key : CV) (chunkIdx : ℕ) (mode : Mode) (chunk : Chunk Block) : Output CV Block :=
  match chunk.rest with
  | [] =>
    ⟨key, chunk.first.block, chunkIdx, chunk.first.blockLen,
      flagChunkStart ||| flagChunkEnd ||| mode.flag⟩
  | next :: more =>
    let cv₁ := compress ⟨key, chunk.first.block, chunkIdx, chunk.first.blockLen,
      flagChunkStart ||| mode.flag⟩
    chunkTail compress chunkIdx mode cv₁ next more

/-- Construct the parent `Output` node combining two child chaining values
([C2SPBLAKE3], Section 4.3.1): `h = key`, `m = pairCV leftCV rightCV`, `t = 0`, `len = 64`,
`flags = PARENT | mode.flag`. -/
@[expose] def parentOutput {CV Block : Type*} (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (leftCV rightCV : CV) : Output CV Block :=
  ⟨key, pairCV leftCV rightCV, 0, 64, flagParent ||| mode.flag⟩

/-- `parentOutput` always sets `PARENT | mode.flag`. -/
@[simp, scoped grind =] theorem parentOutput_flags {CV Block : Type*}
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (leftCV rightCV : CV) :
    (parentOutput pairCV key mode leftCV rightCV).flags = flagParent ||| mode.flag := rfl

private theorem chunkTail_flags {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (chunkIdx : ℕ) (mode : Mode) (cv : CV) (cur : BlockInput Block)
    (rest : List (BlockInput Block)) :
    (chunkTail compress chunkIdx mode cv cur rest).flags = flagChunkEnd ||| mode.flag := by
  induction rest generalizing cv cur with
  | nil => rfl
  | cons next more ih => exact ih _ next

private theorem chunkTail_counter {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (chunkIdx : ℕ) (mode : Mode) (cv : CV) (cur : BlockInput Block)
    (rest : List (BlockInput Block)) :
    (chunkTail compress chunkIdx mode cv cur rest).counter = chunkIdx := by
  induction rest generalizing cv cur with
  | nil => rfl
  | cons next more ih => exact ih _ next

/-- The `flags` field of `chunkOutput` is `(CHUNK_START | CHUNK_END | mode)` for a single-block
chunk and `(CHUNK_END | mode)` for a multi-block chunk. -/
theorem chunkOutput_flags {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (key : CV) (chunkIdx : ℕ) (mode : Mode) (chunk : Chunk Block) :
    (chunkOutput compress key chunkIdx mode chunk).flags =
      (if chunk.rest.isEmpty then flagChunkStart ||| flagChunkEnd else flagChunkEnd) |||
        mode.flag := by
  cases hrest : chunk.rest with
  | nil => simp only [chunkOutput, hrest, List.isEmpty_nil, ↓reduceIte]
  | cons next more =>
    simp only [chunkOutput, hrest, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      chunkTail_flags]

/-- The `counter` field of `chunkOutput` equals `chunkIdx`. -/
@[simp, scoped grind =] theorem chunkOutput_counter {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (key : CV) (chunkIdx : ℕ) (mode : Mode)
    (chunk : Chunk Block) :
    (chunkOutput compress key chunkIdx mode chunk).counter = chunkIdx := by
  cases hrest : chunk.rest with
  | nil => simp only [chunkOutput, hrest]
  | cons next more => simp only [chunkOutput, hrest, chunkTail_counter]

/-! ### Recursive left-complete binary tree mode ([C2SPBLAKE3], Section 4.3) -/

/-- Fuel-indexed structurally recursive BLAKE3 subtree evaluator, ensuring direct kernel reduction
in `decide` without well-founded wrappers. -/
@[expose] def subtreeOutputFuel {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    (fuel : ℕ) → ℕ → (chunks : List (Chunk Block)) → chunks ≠ [] → chunks.length ≤ fuel →
    Output CV Block
  | _, _, [], hne, _ => absurd rfl hne
  | _, base, [c], _, _ => chunkOutput compress key base mode c
  | 0, _, _ :: _ :: _, _, hle => absurd hle (by simp)
  | fuel + 1, base, c₁ :: c₂ :: rest, _, hle =>
    let chunks := c₁ :: c₂ :: rest
    let k := largestPowerOfTwoLt chunks.length
    have hclen : chunks.length ≤ fuel + 1 := hle
    have hk_pos : 0 < k := largestPowerOfTwoLt_pos (by simp [chunks])
    have hk_lt : k < chunks.length := largestPowerOfTwoLt_lt (by simp [chunks])
    have hleft_ne : chunks.take k ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega
    have hright_ne : chunks.drop k ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    have hleft_le : (chunks.take k).length ≤ fuel := by
      simp only [List.length_take]
      omega
    have hright_le : (chunks.drop k).length ≤ fuel := by
      simp only [List.length_drop]
      omega
    let leftCV := (subtreeOutputFuel compress pairCV key mode fuel base
      (chunks.take k) hleft_ne hleft_le).chainingValue compress
    let rightCV := (subtreeOutputFuel compress pairCV key mode fuel (base + k)
      (chunks.drop k) hright_ne hright_le).chainingValue compress
    parentOutput pairCV key mode leftCV rightCV

private theorem subtreeOutputFuel_irrel {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) :
    ∀ (f₁ f₂ base : ℕ) (chunks : List (Chunk Block)) (hne : chunks ≠ [])
      (h₁ : chunks.length ≤ f₁) (h₂ : chunks.length ≤ f₂),
      subtreeOutputFuel compress pairCV key mode f₁ base chunks hne h₁ =
        subtreeOutputFuel compress pairCV key mode f₂ base chunks hne h₂
  | _, _, _, [], hne, _, _ => absurd rfl hne
  | f₁, f₂, _, [_], _, _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _, _ :: _ :: _, _, h₁, _ => absurd h₁ (by simp)
  | _, 0, _, _ :: _ :: _, _, _, h₂ => absurd h₂ (by simp)
  | f₁ + 1, f₂ + 1, base, c₁ :: c₂ :: rest, _, h₁, h₂ => by
    simp only [subtreeOutputFuel]
    congr 2
    · exact subtreeOutputFuel_irrel compress pairCV key mode f₁ f₂ base _ _ _ _
    · exact subtreeOutputFuel_irrel compress pairCV key mode f₁ f₂ _ _ _ _ _

/-- Recursive BLAKE3 subtree `Output` for a non-empty slice `chunks` starting at chunk index
`base` ([C2SPBLAKE3], Section 4.3.2). -/
@[expose] def subtreeOutput {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (base : ℕ)
    (chunks : List (Chunk Block)) (hne : chunks ≠ []) : Output CV Block :=
  subtreeOutputFuel compress pairCV key mode chunks.length base chunks hne le_rfl

/-- Unfolding equation for `subtreeOutput` on a single chunk. -/
@[simp, scoped grind =] theorem subtreeOutput_singleton {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base : ℕ) (c : Chunk Block) :
    subtreeOutput compress pairCV key mode base [c] (List.cons_ne_nil _ _) =
      chunkOutput compress key base mode c := rfl

/-- Unfolding equation for `subtreeOutput` on two or more chunks. -/
theorem subtreeOutput_of_two_le {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base : ℕ)
    {chunks : List (Chunk Block)} (hge2 : 2 ≤ chunks.length)
    (hne : chunks ≠ [])
    (hleft : chunks.take (largestPowerOfTwoLt chunks.length) ≠ [])
    (hright : chunks.drop (largestPowerOfTwoLt chunks.length) ≠ []) :
    subtreeOutput compress pairCV key mode base chunks hne =
      parentOutput pairCV key mode
        ((subtreeOutput compress pairCV key mode base
          (chunks.take (largestPowerOfTwoLt chunks.length)) hleft).chainingValue compress)
        ((subtreeOutput compress pairCV key mode (base + largestPowerOfTwoLt chunks.length)
          (chunks.drop (largestPowerOfTwoLt chunks.length)) hright).chainingValue compress) := by
  match chunks, hge2, hne with
  | c₁ :: c₂ :: rest, _, _ =>
    simp only [subtreeOutput, List.length_cons, subtreeOutputFuel]
    congr 2
    · exact subtreeOutputFuel_irrel compress pairCV key mode _ _ base _ _ _ _
    · exact subtreeOutputFuel_irrel compress pairCV key mode _ _ _ _ _ _ _

/-- Recursive BLAKE3 root `Output` for a non-empty chunk list starting at chunk index `0`
([C2SPBLAKE3], Section 4.3). -/
@[expose] def treeRootOutput {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode)
    (chunks : List (Chunk Block)) (hne : chunks ≠ []) : Output CV Block :=
  subtreeOutput compress pairCV key mode 0 chunks hne

/-- Recursive BLAKE3 root chaining value (default 32-byte digest, [C2SPBLAKE3], Section 4.3.2). -/
@[expose] def treeRoot {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode)
    (chunks : List (Chunk Block)) (hne : chunks ≠ []) : CV :=
  (treeRootOutput compress pairCV key mode chunks hne).rootChainingValue compress

/-! ### Incremental streaming CV-stack algorithm ([C2SPBLAKE3], §5.1 / BLAKE3 paper §5.1.2) -/

/-- Pop and merge chaining values from `stack` while `total` is positive and even, halving `total`
after each parent merge, then push the resulting subtree CV onto `stack` ([C2SPBLAKE3], Section 5.1,
deferring to Section 5.1 / §5.1.2 of the BLAKE3 paper and reference implementation). -/
@[expose] def mergeWhileEven {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    ℕ → CV → List CV → List CV
  | 0, cv, stack => cv :: stack
  | total + 1, cv, stack =>
    if (total + 1) % 2 = 0 then
      match stack with
      | [] => [cv]
      | leftCV :: rest =>
        let merged := (parentOutput pairCV key mode leftCV cv).chainingValue compress
        mergeWhileEven compress pairCV key mode ((total + 1) / 2) merged rest
    else
      cv :: stack

/-- Right-to-left stack finalization: merge each stacked left-subtree CV with the current `Output`
node's chaining value to produce the final root `Output` ([C2SPBLAKE3], Section 5.1, deferring to
Section 5.1 / §5.1.2 of the BLAKE3 paper and reference implementation). -/
@[expose] def finalizeStack {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    Output CV Block → List CV → Output CV Block
  | out, [] => out
  | out, leftCV :: rest =>
    finalizeStack compress pairCV key mode
      (parentOutput pairCV key mode leftCV (out.chainingValue compress)) rest

/-- Finalizing against an empty CV stack returns the current `Output` unchanged. -/
@[simp, scoped grind =] theorem finalizeStack_nil {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (out : Output CV Block) :
    finalizeStack compress pairCV key mode out [] = out := rfl

/-- Finalizing against a non-empty CV stack pops the top CV into a parent `Output` node. -/
@[simp, scoped grind =] theorem finalizeStack_cons {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (out : Output CV Block) (leftCV : CV) (rest : List CV) :
    finalizeStack compress pairCV key mode out (leftCV :: rest) =
      finalizeStack compress pairCV key mode
        (parentOutput pairCV key mode leftCV (out.chainingValue compress)) rest := rfl

private theorem finalizeStack_append {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (out : Output CV Block) (s₁ s₂ : List CV) :
    finalizeStack compress pairCV key mode out (s₁ ++ s₂) =
      finalizeStack compress pairCV key mode
        (finalizeStack compress pairCV key mode out s₁) s₂ := by
  induction s₁ generalizing out with
  | nil => rfl
  | cons leftCV rest ih => exact ih _

/-- Streaming chunk loop maintaining the BLAKE3 CV stack left-to-right and finalizing on the last
chunk ([C2SPBLAKE3], Section 5.1, deferring to Section 5.1 / §5.1.2 of the BLAKE3 paper and
reference implementation). -/
@[expose] def streamLoop {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    ℕ → List CV → Chunk Block → List (Chunk Block) → Output CV Block
  | chunkIdx, stack, cur, [] =>
    finalizeStack compress pairCV key mode (chunkOutput compress key chunkIdx mode cur) stack
  | chunkIdx, stack, cur, next :: more =>
    let cv := (chunkOutput compress key chunkIdx mode cur).chainingValue compress
    let stack' := mergeWhileEven compress pairCV key mode (chunkIdx + 1) cv stack
    streamLoop compress pairCV key mode (chunkIdx + 1) stack' next more

/-- Incremental streaming BLAKE3 root `Output` for a non-empty chunk list ([C2SPBLAKE3],
Section 5.1, deferring to Section 5.1 / §5.1.2 of the BLAKE3 paper and reference
implementation). -/
@[expose] def streamRootOutput {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    (chunks : List (Chunk Block)) → chunks ≠ [] → Output CV Block
  | [], hne => absurd rfl hne
  | c :: rest, _ => streamLoop compress pairCV key mode 0 [] c rest

/-- Incremental streaming BLAKE3 root chaining value (default 32-byte digest). -/
@[expose] def streamRoot {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode)
    (chunks : List (Chunk Block)) (hne : chunks ≠ []) : CV :=
  (streamRootOutput compress pairCV key mode chunks hne).rootChainingValue compress

/-! ### Exact equivalence between streaming CV-stack and recursive binary tree mode -/

private def expectedStackFuel {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) :
    (fuel : ℕ) → ℕ → (xs : List (Chunk Block)) → xs.length ≤ fuel → List CV
  | _, _, [], _ => []
  | 0, _, _ :: _, hle => absurd hle (by simp)
  | fuel + 1, base, c :: rest, hle =>
    let xs := c :: rest
    let p := 2 ^ Nat.log2 xs.length
    have hxlen : xs.length ≤ fuel + 1 := hle
    have hpos : 0 < p := Nat.two_pow_pos _
    have hple : p ≤ xs.length := Nat.log2_self_le (by simp [xs])
    have hleft_ne : xs.take p ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega
    have hdrop_le : (xs.drop p).length ≤ fuel := by
      simp only [List.length_drop]
      omega
    expectedStackFuel compress pairCV key mode fuel (base + p) (xs.drop p) hdrop_le ++
      [(subtreeOutput compress pairCV key mode base (xs.take p) hleft_ne).chainingValue compress]

private theorem expectedStackFuel_irrel {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) :
    ∀ (f₁ f₂ base : ℕ) (xs : List (Chunk Block)) (h₁ : xs.length ≤ f₁) (h₂ : xs.length ≤ f₂),
      expectedStackFuel compress pairCV key mode f₁ base xs h₁ =
        expectedStackFuel compress pairCV key mode f₂ base xs h₂
  | f₁, f₂, _, [], _, _ => by cases f₁ <;> cases f₂ <;> rfl
  | 0, _, _, _ :: _, h₁, _ => absurd h₁ (by simp)
  | _, 0, _, _ :: _, _, h₂ => absurd h₂ (by simp)
  | f₁ + 1, f₂ + 1, base, c :: rest, h₁, h₂ => by
    simp only [expectedStackFuel]
    congr 1
    exact expectedStackFuel_irrel compress pairCV key mode f₁ f₂ _ _ _ _

private theorem take_two_pow_log2_ne_nil {α : Type*} {xs : List α} (hne : xs ≠ []) :
    xs.take (2 ^ Nat.log2 xs.length) ≠ [] := by
  have hpos : 0 < 2 ^ Nat.log2 xs.length := Nat.two_pow_pos _
  have hlen : 0 < xs.length := List.length_pos_of_ne_nil hne
  intro h
  have := congrArg List.length h
  simp only [List.length_take, List.length_nil] at this
  omega

/-- Exact binary-decomposition CV stack invariant after ingesting `xs` starting at `base`. -/
private def expectedStack {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (pairCV : CV → CV → Block) (key : CV) (mode : Mode) (base : ℕ)
    (xs : List (Chunk Block)) : List CV :=
  expectedStackFuel compress pairCV key mode xs.length base xs le_rfl

private theorem expectedStack_nil {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base : ℕ) :
    expectedStack compress pairCV key mode base [] = [] := rfl

private theorem expectedStack_of_ne_nil {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base : ℕ)
    {xs : List (Chunk Block)} (hne : xs ≠ [])
    (hleft : xs.take (2 ^ Nat.log2 xs.length) ≠ []) :
    expectedStack compress pairCV key mode base xs =
      expectedStack compress pairCV key mode (base + 2 ^ Nat.log2 xs.length)
        (xs.drop (2 ^ Nat.log2 xs.length)) ++
      [(subtreeOutput compress pairCV key mode base
        (xs.take (2 ^ Nat.log2 xs.length)) hleft).chainingValue compress] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons c rest =>
    simp only [expectedStack, List.length_cons, expectedStackFuel]
    congr 1
    exact expectedStackFuel_irrel compress pairCV key mode _ _ _ _ _ _

private theorem expectedStack_pow_two {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base : ℕ)
    {xs : List (Chunk Block)} {k : ℕ} (hlen : xs.length = 2 ^ k) (hne : xs ≠ []) :
    expectedStack compress pairCV key mode base xs =
      [(subtreeOutput compress pairCV key mode base xs hne).chainingValue compress] := by
  have hlog : 2 ^ Nat.log2 xs.length = xs.length := by rw [hlen, Nat.log2_two_pow]
  have htake : xs.take (2 ^ Nat.log2 xs.length) = xs := by rw [hlog, List.take_length]
  have hdrop : xs.drop (2 ^ Nat.log2 xs.length) = [] := by rw [hlog, List.drop_length]
  rw [expectedStack_of_ne_nil _ _ _ _ _ hne (by simpa only [htake] using hne), hdrop,
    expectedStack_nil, List.nil_append]
  simp only [htake]

private theorem odd_mul_two_pow_add_one {m k : ℕ} (hk : 1 ≤ k) :
    (m * 2 ^ k + 1) % 2 = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  omega

private theorem mergeWhileEven_odd {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) {n : ℕ} (hodd : n % 2 = 1) (cv : CV) (stack : List CV) :
    mergeWhileEven compress pairCV key mode n cv stack = cv :: stack := by
  cases n with
  | zero => omega
  | succ m =>
    unfold mergeWhileEven
    split_ifs with h
    · omega
    · rfl

private theorem mergeWhileEven_two_mul {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) {t : ℕ} (ht : 0 < t) (cv leftCV : CV) (rest : List CV) :
    mergeWhileEven compress pairCV key mode (2 * t) cv (leftCV :: rest) =
      mergeWhileEven compress pairCV key mode t
        ((parentOutput pairCV key mode leftCV cv).chainingValue compress) rest := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * t = m + 1 := ⟨2 * t - 1, by omega⟩
  rw [hm]
  dsimp only [mergeWhileEven]
  split_ifs with h
  · rw [show (m + 1) / 2 = t by omega]
  · omega

private theorem subtreeOutput_pow_two_succ {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base k : ℕ)
    {xs : List (Chunk Block)} (hlen : xs.length + 1 = 2 ^ (k + 1)) (c : Chunk Block)
    (htake_ne : xs.take (2 ^ k) ≠ []) :
    subtreeOutput compress pairCV key mode base (xs ++ [c])
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
    parentOutput pairCV key mode
      ((subtreeOutput compress pairCV key mode base (xs.take (2 ^ k)) htake_ne).chainingValue
        compress)
    ((subtreeOutput compress pairCV key mode (base + 2 ^ k)
      (xs.drop (2 ^ k) ++ [c])
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).chainingValue
        compress) := by
  have hpos := Nat.two_pow_pos k
  have hpow := Nat.pow_succ 2 k
  have hfull_len : (xs ++ [c]).length = 2 ^ (k + 1) := by simpa using hlen
  have hsplit : largestPowerOfTwoLt (xs ++ [c]).length = 2 ^ k := by
    rw [hfull_len, largestPowerOfTwoLt_two_pow_succ]
  have htake_app : (xs ++ [c]).take (2 ^ k) = xs.take (2 ^ k) :=
    List.take_append_of_le_length (by omega)
  have hdrop_app : (xs ++ [c]).drop (2 ^ k) = xs.drop (2 ^ k) ++ [c] :=
    List.drop_append_of_le_length (by omega)
  rw [subtreeOutput_of_two_le _ _ _ _ _ (by omega) _
    (by simpa only [hsplit, htake_app] using htake_ne)
    (by simpa only [hsplit, hdrop_app] using
      List.append_ne_nil_of_right_ne_nil (xs.drop (2 ^ k)) (List.cons_ne_nil c []))]
  simp only [hsplit, htake_app, hdrop_app]

private theorem log2_two_pow_succ_sub_one (k : ℕ) : Nat.log2 (2 ^ (k + 1) - 1) = k := by
  rw [Nat.log2_eq_log_two]
  have h1 := Nat.two_pow_pos k
  have h2 := Nat.two_pow_pos (k + 1)
  have h3 := Nat.pow_succ 2 k
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

/-- When `xs.length + 1 = 2 ^ k`, merging a new chunk CV with counter `t * 2 ^ k` (`t > 0`)
collapses the entire `expectedStack` of `xs` into the single complete subtree CV of `xs ++ [c]`. -/
private theorem mergeWhileEven_pow_two {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) :
    ∀ (k t base : ℕ) (xs : List (Chunk Block)) (c : Chunk Block) (tail : List CV),
      0 < t → xs.length + 1 = 2 ^ k →
      mergeWhileEven compress pairCV key mode (t * 2 ^ k)
        ((chunkOutput compress key (base + xs.length) mode c).chainingValue compress)
        (expectedStack compress pairCV key mode base xs ++ tail) =
      mergeWhileEven compress pairCV key mode t
        ((subtreeOutput compress pairCV key mode base (xs ++ [c])
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))).chainingValue compress)
        tail := by
  intro k
  induction k with
  | zero =>
    intro t base xs c tail _ hlen
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp only [Nat.pow_zero, Nat.mul_one, List.length_nil, Nat.add_zero, expectedStack_nil,
      List.nil_append, subtreeOutput_singleton]
  | succ k ih =>
    intro t base xs c tail ht hlen
    have hpos := Nat.two_pow_pos k
    have hpow := Nat.pow_succ 2 k
    have hxlen : xs.length = 2 ^ (k + 1) - 1 := by omega
    have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlog : Nat.log2 xs.length = k := by rw [hxlen, log2_two_pow_succ_sub_one]
    have htake_ne : xs.take (2 ^ k) ≠ [] := by simpa only [hlog] using take_two_pow_log2_ne_nil hne
    have hdl : (xs.drop (2 ^ k)).length = xs.length - 2 ^ k := List.length_drop
    have hdrop_len : (xs.drop (2 ^ k)).length + 1 = 2 ^ k := by omega
    have hbase_eq : base + xs.length = base + 2 ^ k + (xs.drop (2 ^ k)).length := by omega
    have hmul : t * 2 ^ (k + 1) = 2 * t * 2 ^ k := by
      rw [hpow, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm t 2]
    have hstk := expectedStack_of_ne_nil compress pairCV key mode base hne
      (by simpa only [hlog] using htake_ne)
    simp only [hlog] at hstk
    rw [hstk, List.append_assoc, List.singleton_append, hmul, hbase_eq,
      ih (2 * t) (base + 2 ^ k) (xs.drop (2 ^ k)) c _ (by omega) hdrop_len,
      mergeWhileEven_two_mul _ _ _ _ ht,
      ← subtreeOutput_pow_two_succ _ _ _ _ _ _ hlen c htake_ne]

/-- Binary-counter carry decomposition: if `2 ^ k ≤ n < 2 ^ q`, then `k < q` and
`m * 2 ^ q + n = (m * 2 ^ (q - k) + 1) * 2 ^ k + (n - 2 ^ k)`. -/
private theorem binary_carry_split {k q m n : ℕ} (hle : 2 ^ k ≤ n) (hlt : n < 2 ^ q) :
    k < q ∧ m * 2 ^ q + n = (m * 2 ^ (q - k) + 1) * 2 ^ k + (n - 2 ^ k) := by
  have hk_lt_q : k < q := by
    by_contra hge
    have hpow : 2 ^ q ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨hk_lt_q, ?_⟩
  have hpow : 2 ^ q = 2 ^ (q - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- Pushing one chunk onto `expectedStack base xs ++ tail` when `xs.length + 1` is a power of two
strictly below `2 ^ q`. -/
private theorem mergeWhileEven_expectedStack_full {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) {xs : List (Chunk Block)} {base m q e : ℕ}
    (c : Chunk Block) (tail : List CV)
    (hfull : xs.length + 1 = 2 ^ (e + 1)) (hq : xs.length + 1 < 2 ^ q) :
    mergeWhileEven compress pairCV key mode (m * 2 ^ q + (xs.length + 1))
      ((chunkOutput compress key (base + xs.length) mode c).chainingValue compress)
      (expectedStack compress pairCV key mode base xs ++ tail) =
    expectedStack compress pairCV key mode base (xs ++ [c]) ++ tail := by
  obtain ⟨he1_lt_q, hcnt⟩ := binary_carry_split (m := m) (by omega : 2 ^ (e + 1) ≤ xs.length + 1) hq
  have hcnt' : m * 2 ^ q + (xs.length + 1) = (m * 2 ^ (q - (e + 1)) + 1) * 2 ^ (e + 1) := by omega
  rw [hcnt', mergeWhileEven_pow_two _ _ _ _ (e + 1) (m * 2 ^ (q - (e + 1)) + 1) base xs c tail
    (by omega) hfull, mergeWhileEven_odd _ _ _ _ (odd_mul_two_pow_add_one (by omega))]
  have happ_len : (xs ++ [c]).length = 2 ^ (e + 1) := by
    simp only [List.length_append, List.length_singleton]
    exact hfull
  rw [expectedStack_pow_two _ _ _ _ _ happ_len
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), List.singleton_append]

/-- Pushing one chunk onto `expectedStack base xs ++ tail` with counter
`m * 2 ^ q + (xs.length + 1)` (`xs.length + 1 < 2 ^ q`) yields
`expectedStack base (xs ++ [c]) ++ tail`. -/
private theorem mergeWhileEven_expectedStack_append {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) :
    ∀ (n : ℕ) (xs : List (Chunk Block)), xs.length = n →
      ∀ (base m q : ℕ) (c : Chunk Block) (tail : List CV),
        xs.length + 1 < 2 ^ q →
        mergeWhileEven compress pairCV key mode (m * 2 ^ q + (xs.length + 1))
          ((chunkOutput compress key (base + xs.length) mode c).chainingValue compress)
          (expectedStack compress pairCV key mode base xs ++ tail) =
        expectedStack compress pairCV key mode base (xs ++ [c]) ++ tail := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen base m q c tail hq
    cases xs with
    | nil =>
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by simp [h] at hq
      simp only [List.length_nil, Nat.add_zero, expectedStack_nil, List.nil_append]
      rw [mergeWhileEven_odd _ _ _ _ (odd_mul_two_pow_add_one hq1),
        expectedStack_pow_two _ _ _ _ _ (k := 0) rfl (List.cons_ne_nil _ _)]
      rfl
    | cons x rest =>
      set xs := x :: rest
      set e := Nat.log2 xs.length
      have hp_pos := Nat.two_pow_pos e
      have hp_le : 2 ^ e ≤ xs.length := Nat.log2_self_le (by simp [xs])
      have hxs_lt : xs.length < 2 ^ (e + 1) := Nat.lt_log2_self
      have hpow := Nat.pow_succ 2 e
      have hleft_ne : xs.take (2 ^ e) ≠ [] := take_two_pow_log2_ne_nil (List.cons_ne_nil _ _)
      have hR_len : (xs.drop (2 ^ e)).length = xs.length - 2 ^ e := List.length_drop
      by_cases hfull : (xs.drop (2 ^ e)).length + 1 < 2 ^ e
      · obtain ⟨_, hcnt⟩ := binary_carry_split (m := m) (by omega : 2 ^ e ≤ xs.length + 1) hq
        have hlog_succ : Nat.log2 (xs ++ [c]).length = e := by
          rw [List.length_append, List.length_singleton, Nat.log2_eq_log_two]
          exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
        have htake_app := List.take_append_of_le_length (l₂ := [c]) hp_le
        have hdrop_app := List.drop_append_of_le_length (l₂ := [c]) hp_le
        have hstk_succ := expectedStack_of_ne_nil compress pairCV key mode base (xs := xs ++ [c])
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (by simpa only [hlog_succ, htake_app] using hleft_ne)
        simp only [hlog_succ, htake_app, hdrop_app] at hstk_succ
        rw [expectedStack_of_ne_nil _ _ _ _ _ (List.cons_ne_nil _ _) hleft_ne, List.append_assoc,
          List.singleton_append, hcnt,
          show xs.length + 1 - 2 ^ e = (xs.drop (2 ^ e)).length + 1 by omega,
          show base + xs.length = base + 2 ^ e + (xs.drop (2 ^ e)).length by omega,
          ih _ (by omega) _ rfl (base + 2 ^ e) (m * 2 ^ (q - e) + 1) e c _ hfull,
          hstk_succ, List.append_assoc, List.singleton_append]
      · exact mergeWhileEven_expectedStack_full compress pairCV key mode (e := e) c tail
          (by omega) hq

private theorem finalizeStack_expectedStack {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) :
    ∀ (n : ℕ) (xs : List (Chunk Block)), xs.length = n →
      ∀ (base : ℕ) (c : Chunk Block),
        finalizeStack compress pairCV key mode
          (chunkOutput compress key (base + xs.length) mode c)
          (expectedStack compress pairCV key mode base xs) =
        subtreeOutput compress pairCV key mode base (xs ++ [c])
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen base c
    cases xs with
    | nil =>
      simp only [List.length_nil, Nat.add_zero, expectedStack_nil, finalizeStack_nil,
        List.nil_append, subtreeOutput_singleton]
    | cons x rest =>
      set xs := x :: rest
      set p := 2 ^ Nat.log2 xs.length
      have hp_pos := Nat.two_pow_pos (Nat.log2 xs.length)
      have hp_le : p ≤ xs.length := Nat.log2_self_le (by simp [xs])
      have hleft_ne : xs.take p ≠ [] := take_two_pow_log2_ne_nil (List.cons_ne_nil _ _)
      have hsplit : largestPowerOfTwoLt (xs ++ [c]).length = p := by
        rw [List.length_append, List.length_singleton]
        exact largestPowerOfTwoLt_add_two rest.length
      have htake_app := List.take_append_of_le_length (l₂ := [c]) hp_le
      have hdrop_app := List.drop_append_of_le_length (l₂ := [c]) hp_le
      have hdrop_len : (xs.drop p).length = xs.length - p := List.length_drop
      rw [expectedStack_of_ne_nil _ _ _ _ _ (List.cons_ne_nil _ _) hleft_ne, finalizeStack_append,
        show base + xs.length = base + p + (xs.drop p).length by omega,
        ih _ (by omega) _ rfl (base + p) c, finalizeStack_cons, finalizeStack_nil,
        subtreeOutput_of_two_le (chunks := xs ++ [c]) _ _ _ _ _ (by simp [xs]) _
          (by simpa only [hsplit, htake_app] using hleft_ne)
          (by simpa only [hsplit, hdrop_app] using
            List.append_ne_nil_of_right_ne_nil (xs.drop p) (List.cons_ne_nil c []))]
      simp only [hsplit, htake_app, hdrop_app, p, xs]

private theorem streamLoop_eq_subtreeOutput {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) :
    ∀ (rest pref : List (Chunk Block)) (cur : Chunk Block),
      streamLoop compress pairCV key mode pref.length
        (expectedStack compress pairCV key mode 0 pref) cur rest =
      subtreeOutput compress pairCV key mode 0 (pref ++ cur :: rest)
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | [], pref, cur => by
    simpa only [streamLoop, Nat.zero_add] using
      finalizeStack_expectedStack compress pairCV key mode pref.length pref rfl 0 cur
  | next :: more, pref, cur => by
    have hpush := mergeWhileEven_expectedStack_append compress pairCV key mode
      pref.length pref rfl 0 0 (pref.length + 1) cur [] Nat.lt_two_pow_self
    simp only [Nat.zero_mul, Nat.zero_add, List.append_nil] at hpush
    simp only [streamLoop]
    rw [hpush, show pref.length + 1 = (pref ++ [cur]).length by simp]
    simpa only [List.append_assoc, List.singleton_append] using
      streamLoop_eq_subtreeOutput compress pairCV key mode more (pref ++ [cur]) next

/-- **Streaming-vs-Recursive Equivalence (root `Output` level)**: for every non-empty chunk list,
the incremental CV-stack algorithm produces the identically equal root `Output` node as the
recursive left-complete binary tree mode ([C2SPBLAKE3], Sections 4.3 and 5.1, where Section 5.1
defers the trailing-zero CV-stack merge and finalization algorithm to Section 5.1 / §5.1.2 of the
BLAKE3 paper and reference implementation). In particular, both algorithms produce identical XOF
output blocks for every output counter `t`. -/
theorem streamRootOutput_eq_treeRootOutput {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (chunks : List (Chunk Block)) (hne : chunks ≠ []) :
    streamRootOutput compress pairCV key mode chunks hne =
      treeRootOutput compress pairCV key mode chunks hne := by
  cases chunks with
  | nil => exact absurd rfl hne
  | cons c rest =>
    simpa only [streamRootOutput, treeRootOutput, expectedStack_nil, List.length_nil,
      List.nil_append] using streamLoop_eq_subtreeOutput compress pairCV key mode rest [] c

/-- **Streaming-vs-Recursive Equivalence (root digest level)**: for every non-empty chunk list,
`streamRoot` equals `treeRoot` identically. -/
theorem streamRoot_eq_treeRoot {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (chunks : List (Chunk Block)) (hne : chunks ≠ []) :
    streamRoot compress pairCV key mode chunks hne =
      treeRoot compress pairCV key mode chunks hne :=
  congrArg (Output.rootChainingValue compress)
    (streamRootOutput_eq_treeRootOutput compress pairCV key mode chunks hne)

/-! ### Cross-mode and structural flag domain separation ([C2SPBLAKE3], Section 2.4) -/

/-- Structural-flag decomposition of `subtreeOutput`: its `flags` take the form `s ||| mode.flag`
where `s` has `ROOT` clear and mode bits `0x70` clear. -/
private theorem subtreeOutput_flags_parts {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base : ℕ) (chunks : List (Chunk Block)) (hne : chunks ≠ []) :
    ∃ s : BitVec 32,
      (subtreeOutput compress pairCV key mode base chunks hne).flags = s ||| mode.flag ∧
      s &&& 0x70#32 = 0#32 ∧
      s &&& flagRoot = 0#32 := by
  match chunks, hne with
  | [], hne => exact absurd rfl hne
  | [c], _ =>
    refine ⟨if c.rest.isEmpty then flagChunkStart ||| flagChunkEnd else flagChunkEnd,
      by simp only [subtreeOutput_singleton, chunkOutput_flags], ?_, ?_⟩
    · cases c.rest.isEmpty <;> decide
    · cases c.rest.isEmpty <;> decide
  | c₁ :: c₂ :: rest, _ =>
    refine ⟨flagParent, ?_, by decide, by decide⟩
    simp only [subtreeOutput, List.length_cons, subtreeOutputFuel, parentOutput_flags]

/-- No non-root `Output` node (chunk or internal parent) sets the `ROOT` flag. -/
theorem subtreeOutput_flags_and_root {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key : CV) (mode : Mode) (base : ℕ) (chunks : List (Chunk Block)) (hne : chunks ≠ []) :
    (subtreeOutput compress pairCV key mode base chunks hne).flags &&& flagRoot = 0#32 := by
  obtain ⟨s, hs, _, hroot⟩ := subtreeOutput_flags_parts compress pairCV key mode base chunks hne
  have hm : mode.flag &&& flagRoot = 0#32 := by cases mode <;> decide
  rw [hs, BitVec.and_or_distrib_right, hroot, hm, BitVec.zero_or]

/-- **Root-vs-Non-Root Domain Separation**: every root compression call (`toRootInput`) carries
flags strictly distinct from any non-root compression call whose `ROOT` bit is clear (including all
chunk blocks and all non-root parent nodes across every mode). -/
theorem rootInput_flags_ne_nonRoot {CV Block : Type*}
    (out : Output CV Block) (t : ℕ) {nonRootFlags : BitVec 32}
    (hclear : nonRootFlags &&& flagRoot = 0#32) :
    (out.toRootInput t).flags ≠ nonRootFlags := by
  intro h
  have h1 := congrArg (fun x => (x &&& flagRoot).getLsbD 3) h
  have hzero : (0#32 : BitVec 32).getLsbD 3 = false := by decide
  have hbit : ((out.flags ||| flagRoot) &&& flagRoot).getLsbD 3 = true := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have hf : flagRoot.getLsbD 3 = true := by decide
    simp only [hf, Bool.or_true, Bool.and_true]
  simp only [Output.toRootInput_flags, hclear, hzero] at h1
  exact Bool.noConfusion (hbit.symm.trans h1)

/-- **Cross-Mode Domain Separation**: root compression calls for distinct BLAKE3 modes carry
strictly distinct `flags`, regardless of key, chunk list, or XOF output counter. -/
theorem rootInput_flags_ne_of_mode_ne {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key₁ key₂ : CV) {mode₁ mode₂ : Mode} (hneMode : mode₁ ≠ mode₂)
    (chunks₁ : List (Chunk Block)) (hne₁ : chunks₁ ≠ [])
    (chunks₂ : List (Chunk Block)) (hne₂ : chunks₂ ≠ []) (t₁ t₂ : ℕ) :
    ((treeRootOutput compress pairCV key₁ mode₁ chunks₁ hne₁).toRootInput t₁).flags ≠
      ((treeRootOutput compress pairCV key₂ mode₂ chunks₂ hne₂).toRootInput t₂).flags := by
  obtain ⟨s₁, hs₁, hm₁, _⟩ :=
    subtreeOutput_flags_parts compress pairCV key₁ mode₁ 0 chunks₁ hne₁
  obtain ⟨s₂, hs₂, hm₂, _⟩ :=
    subtreeOutput_flags_parts compress pairCV key₂ mode₂ 0 chunks₂ hne₂
  intro heq
  simp only [treeRootOutput, Output.toRootInput_flags, hs₁, hs₂] at heq
  have hre (s : BitVec 32) (m : Mode) :
      (s ||| m.flag) ||| flagRoot = (s ||| flagRoot) ||| m.flag := by
    rw [BitVec.or_assoc, BitVec.or_comm m.flag flagRoot, ← BitVec.or_assoc]
  rw [hre s₁ mode₁, hre s₂ mode₂] at heq
  have hrf : flagRoot &&& 0x70#32 = 0#32 := by decide
  have ⟨heqMode, _⟩ := flags_mode_eq_of_or_eq
    (by rw [BitVec.and_or_distrib_right, hm₁, hrf, BitVec.zero_or])
    (by rw [BitVec.and_or_distrib_right, hm₂, hrf, BitVec.zero_or]) heq
  exact hneMode heqMode

/-- **Parent-vs-Chunk Domain Separation**: a parent `Output` node never shares `flags` with a
chunk `Output` node (nor after setting `ROOT`). -/
theorem parentOutput_flags_ne_chunkOutput_flags {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key₁ key₂ : CV) (mode₁ mode₂ : Mode) (leftCV rightCV : CV)
    (chunkIdx : ℕ) (chunk : Chunk Block) (extra : BitVec 32)
    (hextra : extra &&& flagParent = 0#32) :
    (parentOutput pairCV key₁ mode₁ leftCV rightCV).flags ||| extra ≠
      (chunkOutput compress key₂ chunkIdx mode₂ chunk).flags ||| extra := by
  intro h
  have h1 := congrArg (· &&& flagParent) h
  rw [parentOutput_flags, chunkOutput_flags] at h1
  have hm₁ : mode₁.flag &&& flagParent = 0#32 := by cases mode₁ <;> decide
  have hm₂ : mode₂.flag &&& flagParent = 0#32 := by cases mode₂ <;> decide
  have hc : (if chunk.rest.isEmpty then flagChunkStart ||| flagChunkEnd else flagChunkEnd) &&&
      flagParent = 0#32 := by cases chunk.rest.isEmpty <;> decide
  simp only [BitVec.and_or_distrib_right, BitVec.and_self, hm₁, hm₂, hc, hextra,
    BitVec.or_zero] at h1
  exact absurd h1 (by decide)

/-! ### Explicit deterministic CRHF collision extraction -/

/-- Reverse-chronological compression-input trace of a chunk's tail blocks. -/
@[expose] def chunkTraceTail {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (chunkIdx endCounter : ℕ) (mode : Mode) (endFlags : BitVec 32) :
    CV → BlockInput Block → List (BlockInput Block) → List (CompressInput CV Block) →
      List (CompressInput CV Block)
  | cv, cur, [], acc => ⟨cv, cur.block, endCounter, cur.blockLen, endFlags⟩ :: acc
  | cv, cur, next :: more, acc =>
    let inp : CompressInput CV Block := ⟨cv, cur.block, chunkIdx, cur.blockLen, mode.flag⟩
    chunkTraceTail compress chunkIdx endCounter mode endFlags (compress inp) next more (inp :: acc)

/-- Reverse-chronological trace of all compression inputs evaluated for `chunk` at
`(key, chunkIdx, mode, isRoot)`. Head is the final compression input (with counter `0` and `ROOT`
set when `isRoot = true`); last element is block 0. -/
@[expose] def chunkTrace {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (key : CV) (chunkIdx : ℕ) (mode : Mode) (isRoot : Bool) (chunk : Chunk Block) :
    List (CompressInput CV Block) :=
  let endCounter := if isRoot then 0 else chunkIdx
  let endFlags := flagChunkEnd ||| mode.flag ||| (if isRoot then flagRoot else 0#32)
  match chunk.rest with
  | [] =>
    [⟨key, chunk.first.block, endCounter, chunk.first.blockLen, flagChunkStart ||| endFlags⟩]
  | next :: more =>
    let inp₀ : CompressInput CV Block :=
      ⟨key, chunk.first.block, chunkIdx, chunk.first.blockLen, flagChunkStart ||| mode.flag⟩
    chunkTraceTail compress chunkIdx endCounter mode endFlags (compress inp₀) next more [inp₀]

private theorem chunkTraceTail_head? {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (chunkIdx : ℕ) (mode : Mode) (isRoot : Bool)
    (cv : CV) (cur : BlockInput Block) (rest : List (BlockInput Block))
    (acc : List (CompressInput CV Block)) :
    (chunkTraceTail compress chunkIdx (if isRoot then 0 else chunkIdx) mode
      (flagChunkEnd ||| mode.flag ||| (if isRoot then flagRoot else 0#32))
      cv cur rest acc).head? =
    some (let out := chunkTail compress chunkIdx mode cv cur rest
      if isRoot then out.toRootInput 0 else out.toInput) := by
  induction rest generalizing cv cur acc with
  | nil => cases isRoot <;> simp [chunkTraceTail, chunkTail, Output.toInput, Output.toRootInput]
  | cons next more ih => exact ih _ next _

private theorem chunkTrace_head? {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (key : CV) (chunkIdx : ℕ) (mode : Mode)
    (isRoot : Bool) (chunk : Chunk Block) :
    (chunkTrace compress key chunkIdx mode isRoot chunk).head? =
      some (let out := chunkOutput compress key chunkIdx mode chunk
        if isRoot then out.toRootInput 0 else out.toInput) := by
  cases hrest : chunk.rest with
  | nil =>
    cases isRoot <;>
      simp [chunkTrace, chunkOutput, hrest, Output.toInput, Output.toRootInput, BitVec.or_assoc]
  | cons next more =>
    simpa only [chunkTrace, chunkOutput, hrest] using
      chunkTraceTail_head? compress chunkIdx mode isRoot _ next more _

private def TraceValid {CV Block : Type*} (compress : CompressInput CV Block → CV)
    (key : CV) (blocks : List (BlockInput Block)) : List (CompressInput CV Block) → Prop
  | [] => False
  | [inp] =>
    inp.cv = key ∧
    inp.flags &&& flagChunkStart = flagChunkStart ∧
    blocks = [⟨inp.block, inp.blockLen⟩]
  | inp :: prev :: rest =>
    inp.cv = compress prev ∧
    inp.flags &&& flagChunkStart = 0#32 ∧
    ∃ bs, blocks = bs ++ [⟨inp.block, inp.blockLen⟩] ∧ TraceValid compress key bs (prev :: rest)

private theorem chunkTraceTail_valid {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (key : CV) (chunkIdx : ℕ) (mode : Mode)
    (isRoot : Bool) (cur : BlockInput Block) (rest : List (BlockInput Block))
    (bs : List (BlockInput Block)) (prev : CompressInput CV Block)
    (acc : List (CompressInput CV Block))
    (hacc : TraceValid compress key bs (prev :: acc)) :
    TraceValid compress key (bs ++ cur :: rest)
      (chunkTraceTail compress chunkIdx (if isRoot then 0 else chunkIdx) mode
        (flagChunkEnd ||| mode.flag ||| (if isRoot then flagRoot else 0#32))
        (compress prev) cur rest (prev :: acc)) := by
  induction rest generalizing cur bs prev acc with
  | nil =>
    have hclear : (flagChunkEnd ||| mode.flag ||| (if isRoot then flagRoot else 0#32)) &&&
        flagChunkStart = 0#32 := by
      cases mode <;> cases isRoot <;> decide
    exact ⟨rfl, hclear, bs, rfl, hacc⟩
  | cons next more ih =>
    have hclear : mode.flag &&& flagChunkStart = 0#32 := by cases mode <;> decide
    have hstep : TraceValid compress key (bs ++ [cur])
        (⟨compress prev, cur.block, chunkIdx, cur.blockLen, mode.flag⟩ :: prev :: acc) :=
      ⟨rfl, hclear, bs, rfl, hacc⟩
    simpa only [chunkTraceTail, List.append_assoc, List.singleton_append] using
      ih next (bs ++ [cur]) _ _ hstep

private theorem chunkTrace_valid {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (key : CV) (chunkIdx : ℕ) (mode : Mode)
    (isRoot : Bool) (chunk : Chunk Block) :
    TraceValid compress key (chunk.first :: chunk.rest)
      (chunkTrace compress key chunkIdx mode isRoot chunk) := by
  cases hrest : chunk.rest with
  | nil =>
    have hset : (flagChunkStart |||
        (flagChunkEnd ||| mode.flag ||| (if isRoot then flagRoot else 0#32))) &&&
        flagChunkStart = flagChunkStart := by
      cases mode <;> cases isRoot <;> decide
    simp only [chunkTrace, hrest, TraceValid]
    exact ⟨trivial, hset, trivial⟩
  | cons next more =>
    have hset : (flagChunkStart ||| mode.flag) &&& flagChunkStart = flagChunkStart := by
      cases mode <;> decide
    have h0 : TraceValid compress key [chunk.first]
        [⟨key, chunk.first.block, chunkIdx, chunk.first.blockLen,
          flagChunkStart ||| mode.flag⟩] := ⟨rfl, hset, rfl⟩
    simpa only [chunkTrace, hrest, List.singleton_append] using
      chunkTraceTail_valid compress key chunkIdx mode isRoot next more [chunk.first] _ [] h0

private theorem zip_find?_spec {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV)
    {key₁ key₂ : CV} {bs₁ bs₂ : List (BlockInput Block)}
    {t₁ t₂ : List (CompressInput CV Block)}
    (hv₁ : TraceValid compress key₁ bs₁ t₁) (hv₂ : TraceValid compress key₂ bs₂ t₂)
    (hhead : ∀ a b, t₁.head? = some a → t₂.head? = some b → compress a = compress b)
    (hne : (key₁, bs₁) ≠ (key₂, bs₂)) :
    ∃ p, (t₁.zip t₂).find? (fun p => decide (p.1 ≠ p.2)) = some p ∧
      p.1 ≠ p.2 ∧ compress p.1 = compress p.2 := by
  induction t₁ generalizing bs₁ t₂ bs₂ with
  | nil => exact False.elim hv₁
  | cons a₁ rest₁ ih =>
    cases t₂ with
    | nil => exact False.elim hv₂
    | cons a₂ rest₂ =>
      by_cases hdiff : a₁ ≠ a₂
      · exact ⟨(a₁, a₂), by simp only [List.zip_cons_cons, List.find?_cons, decide_eq_true hdiff],
          hdiff, hhead a₁ a₂ rfl rfl⟩
      · obtain rfl : a₁ = a₂ := Classical.not_not.mp hdiff
        simp only [List.zip_cons_cons, List.find?_cons, ne_eq, not_true_eq_false, decide_false]
        cases rest₁ with
        | nil =>
          cases rest₂ with
          | nil =>
            obtain ⟨hk₁, _, hbs₁⟩ := hv₁
            obtain ⟨hk₂, _, hbs₂⟩ := hv₂
            exact absurd (Prod.ext (hk₁.symm.trans hk₂) (hbs₁.trans hbs₂.symm)) hne
          | cons _ _ => exact absurd (hv₁.2.1.symm.trans hv₂.2.1) (by decide)
        | cons _ _ =>
          cases rest₂ with
          | nil => exact absurd (hv₁.2.1.symm.trans hv₂.2.1) (by decide)
          | cons _ _ =>
            obtain ⟨hcv₁, _, bs₁', hbs₁, hv₁'⟩ := hv₁
            obtain ⟨hcv₂, _, bs₂', hbs₂, hv₂'⟩ := hv₂
            refine ih hv₁' hv₂' (fun x y hx hy => ?_) ?_
            · cases hx
              cases hy
              exact hcv₁.symm.trans hcv₂
            · intro heq
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact hne (Prod.ext rfl (hbs₁.trans hbs₂.symm))

/-- Extract a `compress` collision from two distinct `(key, chunk)` pairs colliding at
`chunkIdx` (for either non-root or root chunk evaluation). -/
@[expose] def extractChunkCollision {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV)
    (key₁ key₂ : CV) (chunkIdx : ℕ) (mode : Mode) (isRoot : Bool)
    (c₁ c₂ : Chunk Block) : CompressInput CV Block × CompressInput CV Block :=
  let t₁ := chunkTrace compress key₁ chunkIdx mode isRoot c₁
  let t₂ := chunkTrace compress key₂ chunkIdx mode isRoot c₂
  match (t₁.zip t₂).find? (fun p => decide (p.1 ≠ p.2)) with
  | some p => p
  | none =>
    let out₁ := chunkOutput compress key₁ chunkIdx mode c₁
    let out₂ := chunkOutput compress key₂ chunkIdx mode c₂
    if isRoot then (out₁.toRootInput 0, out₂.toRootInput 0)
    else (out₁.toInput, out₂.toInput)

/-- **Chunk-Level CRHF Collision Extraction**: any two distinct `(key, chunk)` pairs colliding at
`chunkIdx` explicitly yield a pair of distinct `CompressInput`s colliding under `compress`. -/
theorem extractChunkCollision_spec {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV)
    {key₁ key₂ : CV} {chunkIdx : ℕ} {mode : Mode} {isRoot : Bool}
    {c₁ c₂ : Chunk Block}
    (hne : (key₁, c₁) ≠ (key₂, c₂))
    (hcol :
      compress (let out := chunkOutput compress key₁ chunkIdx mode c₁
        if isRoot then out.toRootInput 0 else out.toInput) =
      compress (let out := chunkOutput compress key₂ chunkIdx mode c₂
        if isRoot then out.toRootInput 0 else out.toInput)) :
    let p := extractChunkCollision compress key₁ key₂ chunkIdx mode isRoot c₁ c₂
    p.1 ≠ p.2 ∧ compress p.1 = compress p.2 := by
  have hne_bs : (key₁, c₁.first :: c₁.rest) ≠ (key₂, c₂.first :: c₂.rest) := by
    intro h
    obtain ⟨rfl, hbs⟩ := Prod.mk.inj h
    obtain ⟨hf, hr⟩ := List.cons.inj hbs
    cases c₁
    cases c₂
    simp only at hf hr
    subst hf
    subst hr
    exact hne rfl
  obtain ⟨p, hfind, hpne, hpcol⟩ :=
    zip_find?_spec compress
      (chunkTrace_valid compress key₁ chunkIdx mode isRoot c₁)
      (chunkTrace_valid compress key₂ chunkIdx mode isRoot c₂)
      (fun a b ha hb => by
        rw [chunkTrace_head?] at ha hb
        cases ha
        cases hb
        exact hcol)
      hne_bs
  simpa only [extractChunkCollision, hfind] using And.intro hpne hpcol

/-- Fuel-indexed recursive subtree collision extractor for same-mode colliding BLAKE3 subtrees. -/
@[expose] def extractSubtreeCollisionFuel {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key₁ key₂ : CV) (mode : Mode) :
    (fuel : ℕ) → ℕ → Bool →
    (chunks₁ : List (Chunk Block)) → chunks₁ ≠ [] →
    (chunks₂ : List (Chunk Block)) → chunks₂ ≠ [] →
    chunks₁.length + chunks₂.length ≤ fuel →
    CompressInput CV Block × CompressInput CV Block
  | _, _, _, [], h, _, _, _ => absurd rfl h
  | _, _, _, _, _, [], h, _ => absurd rfl h
  | _, base, isRoot, [c₁], _, [c₂], _, _ =>
    extractChunkCollision compress key₁ key₂ base mode isRoot c₁ c₂
  | _, base, isRoot, [c₁], _, c₂₁ :: c₂₂ :: r₂, _, _ =>
    let out₁ := chunkOutput compress key₁ base mode c₁
    let out₂ := subtreeOutput compress pairCV key₂ mode base (c₂₁ :: c₂₂ :: r₂)
      (List.cons_ne_nil _ _)
    if isRoot then (out₁.toRootInput 0, out₂.toRootInput 0) else (out₁.toInput, out₂.toInput)
  | _, base, isRoot, c₁₁ :: c₁₂ :: r₁, _, [c₂], _, _ =>
    let out₁ := subtreeOutput compress pairCV key₁ mode base (c₁₁ :: c₁₂ :: r₁)
      (List.cons_ne_nil _ _)
    let out₂ := chunkOutput compress key₂ base mode c₂
    if isRoot then (out₁.toRootInput 0, out₂.toRootInput 0) else (out₁.toInput, out₂.toInput)
  | 0, _, _, _ :: _ :: _, _, _ :: _ :: _, _, hle => absurd hle (by simp)
  | fuel + 1, base, isRoot, c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _, hle =>
    let cs₁ := c₁₁ :: c₁₂ :: r₁
    let cs₂ := c₂₁ :: c₂₂ :: r₂
    let k₁ := largestPowerOfTwoLt cs₁.length
    let k₂ := largestPowerOfTwoLt cs₂.length
    have hsum : cs₁.length + cs₂.length ≤ fuel + 1 := hle
    have hk₁_pos : 0 < k₁ := largestPowerOfTwoLt_pos (by simp [cs₁])
    have hk₂_pos : 0 < k₂ := largestPowerOfTwoLt_pos (by simp [cs₂])
    have hk₁_lt : k₁ < cs₁.length := largestPowerOfTwoLt_lt (by simp [cs₁])
    have hk₂_lt : k₂ < cs₂.length := largestPowerOfTwoLt_lt (by simp [cs₂])
    let l₁ := cs₁.take k₁
    let rt₁ := cs₁.drop k₁
    let l₂ := cs₂.take k₂
    let rt₂ := cs₂.drop k₂
    have hl₁_ne : l₁ ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [l₁, List.length_take, List.length_nil] at this
      omega
    have hl₂_ne : l₂ ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [l₂, List.length_take, List.length_nil] at this
      omega
    have hr₁_ne : rt₁ ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [rt₁, List.length_drop, List.length_nil] at this
      omega
    have hr₂_ne : rt₂ ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [rt₂, List.length_drop, List.length_nil] at this
      omega
    let out₁ := subtreeOutput compress pairCV key₁ mode base cs₁ (List.cons_ne_nil _ _)
    let out₂ := subtreeOutput compress pairCV key₂ mode base cs₂ (List.cons_ne_nil _ _)
    let in₁ := if isRoot then out₁.toRootInput 0 else out₁.toInput
    let in₂ := if isRoot then out₂.toRootInput 0 else out₂.toInput
    if in₁ ≠ in₂ then (in₁, in₂)
    else if l₁ ≠ l₂ then
      have hl_le : l₁.length + l₂.length ≤ fuel := by
        simp only [l₁, l₂, List.length_take]
        omega
      extractSubtreeCollisionFuel compress pairCV key₁ key₂ mode fuel base false
        l₁ hl₁_ne l₂ hl₂_ne hl_le
    else
      have hr_le : rt₁.length + rt₂.length ≤ fuel := by
        simp only [rt₁, rt₂, List.length_drop]
        omega
      extractSubtreeCollisionFuel compress pairCV key₁ key₂ mode fuel (base + k₁) false
        rt₁ hr₁_ne rt₂ hr₂_ne hr_le

private theorem leaf_vs_parent_input_ne {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key₁ key₂ : CV) (mode : Mode) (base : ℕ) (isRoot : Bool)
    (c c₁ c₂ : Chunk Block) (r : List (Chunk Block)) :
    let out₁ := chunkOutput compress key₁ base mode c
    let out₂ := subtreeOutput compress pairCV key₂ mode base (c₁ :: c₂ :: r) (List.cons_ne_nil _ _)
    (if isRoot then out₁.toRootInput 0 else out₁.toInput) ≠
      (if isRoot then out₂.toRootInput 0 else out₂.toInput) := by
  dsimp only
  intro heq
  have hflags := congrArg CompressInput.flags heq
  have hout₂ : (subtreeOutput compress pairCV key₂ mode base (c₁ :: c₂ :: r)
      (List.cons_ne_nil _ _)).flags = flagParent ||| mode.flag := by
    simp only [subtreeOutput, List.length_cons, subtreeOutputFuel, parentOutput_flags]
  cases isRoot with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Output.toInput_flags, hout₂] at hflags
    have hneq := parentOutput_flags_ne_chunkOutput_flags compress pairCV key₂ key₁ mode mode
      key₁ key₁ base c 0#32 (by decide)
    simp only [parentOutput_flags, BitVec.or_zero] at hneq
    exact hneq hflags.symm
  | true =>
    simp only [↓reduceIte, Output.toRootInput_flags, hout₂] at hflags
    have hneq := parentOutput_flags_ne_chunkOutput_flags compress pairCV key₂ key₁ mode mode
      key₁ key₁ base c flagRoot (by decide)
    simp only [parentOutput_flags] at hneq
    exact hneq hflags.symm

private theorem take_largestPowerOfTwoLt_ne_nil {α : Type*} {xs : List α} (h : 2 ≤ xs.length) :
    xs.take (largestPowerOfTwoLt xs.length) ≠ [] := by
  have hpos := largestPowerOfTwoLt_pos h
  intro heq
  have := congrArg List.length heq
  simp only [List.length_take, List.length_nil] at this
  omega

private theorem drop_largestPowerOfTwoLt_ne_nil {α : Type*} {xs : List α} (h : 2 ≤ xs.length) :
    xs.drop (largestPowerOfTwoLt xs.length) ≠ [] := by
  have hlt := largestPowerOfTwoLt_lt (by omega : 1 ≤ xs.length)
  intro heq
  have := congrArg List.length heq
  simp only [List.length_drop, List.length_nil] at this
  omega

/-- Extract key equality and both child chaining-value equalities from matching parent compression
inputs of two multi-chunk subtrees. -/
private theorem parent_input_eq_children {CV Block : Type*}
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (hpair : ∀ i₁ i₂ j₁ j₂,
      pairCV (compress i₁) (compress i₂) = pairCV (compress j₁) (compress j₂) →
        compress i₁ = compress j₁ ∧ compress i₂ = compress j₂)
    {key₁ key₂ : CV} {mode : Mode} {base : ℕ} {isRoot : Bool}
    {cs₁ cs₂ : List (Chunk Block)} (hge₁ : 2 ≤ cs₁.length) (hge₂ : 2 ≤ cs₂.length)
    (hne₁ : cs₁ ≠ []) (hne₂ : cs₂ ≠ [])
    (hl₁ : cs₁.take (largestPowerOfTwoLt cs₁.length) ≠ [])
    (hr₁ : cs₁.drop (largestPowerOfTwoLt cs₁.length) ≠ [])
    (hl₂ : cs₂.take (largestPowerOfTwoLt cs₂.length) ≠ [])
    (hr₂ : cs₂.drop (largestPowerOfTwoLt cs₂.length) ≠ [])
    (hin :
      (let out₁ := subtreeOutput compress pairCV key₁ mode base cs₁ hne₁
       if isRoot then out₁.toRootInput 0 else out₁.toInput) =
      (let out₂ := subtreeOutput compress pairCV key₂ mode base cs₂ hne₂
       if isRoot then out₂.toRootInput 0 else out₂.toInput)) :
    key₁ = key₂ ∧
    (subtreeOutput compress pairCV key₁ mode base
        (cs₁.take (largestPowerOfTwoLt cs₁.length)) hl₁).chainingValue compress =
      (subtreeOutput compress pairCV key₂ mode base
        (cs₂.take (largestPowerOfTwoLt cs₂.length)) hl₂).chainingValue compress ∧
    (subtreeOutput compress pairCV key₁ mode (base + largestPowerOfTwoLt cs₁.length)
        (cs₁.drop (largestPowerOfTwoLt cs₁.length)) hr₁).chainingValue compress =
      (subtreeOutput compress pairCV key₂ mode (base + largestPowerOfTwoLt cs₂.length)
        (cs₂.drop (largestPowerOfTwoLt cs₂.length)) hr₂).chainingValue compress := by
  dsimp only at hin
  rw [subtreeOutput_of_two_le _ _ _ _ _ hge₁ hne₁ hl₁ hr₁,
      subtreeOutput_of_two_le _ _ _ _ _ hge₂ hne₂ hl₂ hr₂] at hin
  have hcv := congrArg CompressInput.cv hin
  have hblk := congrArg CompressInput.block hin
  cases isRoot with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, parentOutput, Output.toInput] at hcv hblk
    obtain ⟨hl, hr⟩ := hpair _ _ _ _ hblk
    exact ⟨hcv, hl, hr⟩
  | true =>
    simp only [↓reduceIte, parentOutput, Output.toRootInput] at hcv hblk
    obtain ⟨hl, hr⟩ := hpair _ _ _ _ hblk
    exact ⟨hcv, hl, hr⟩

private theorem right_split_ne_of_left_eq {α : Type*} {cs₁ cs₂ : List α}
    (h₁ : 1 ≤ cs₁.length) (h₂ : 1 ≤ cs₂.length) (hne : cs₁ ≠ cs₂)
    (hl : cs₁.take (largestPowerOfTwoLt cs₁.length) = cs₂.take (largestPowerOfTwoLt cs₂.length)) :
    largestPowerOfTwoLt cs₁.length = largestPowerOfTwoLt cs₂.length ∧
      cs₁.drop (largestPowerOfTwoLt cs₁.length) ≠ cs₂.drop (largestPowerOfTwoLt cs₂.length) := by
  have hk₁ := largestPowerOfTwoLt_lt h₁
  have hk₂ := largestPowerOfTwoLt_lt h₂
  have hk : largestPowerOfTwoLt cs₁.length = largestPowerOfTwoLt cs₂.length := by
    have := congrArg List.length hl
    simp only [List.length_take] at this
    omega
  refine ⟨hk, fun hr => hne ?_⟩
  rw [← List.take_append_drop (largestPowerOfTwoLt cs₁.length) cs₁,
      ← List.take_append_drop (largestPowerOfTwoLt cs₂.length) cs₂]
  exact congrArg₂ (· ++ ·) hl hr

private theorem extractSubtreeCollisionFuel_spec {CV Block : Type*}
    [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (hpair : ∀ i₁ i₂ j₁ j₂,
      pairCV (compress i₁) (compress i₂) = pairCV (compress j₁) (compress j₂) →
        compress i₁ = compress j₁ ∧ compress i₂ = compress j₂)
    (key₁ key₂ : CV) (mode : Mode) (fuel : ℕ) :
    ∀ (base : ℕ) (isRoot : Bool)
      (chunks₁ : List (Chunk Block)) (hne₁ : chunks₁ ≠ [])
      (chunks₂ : List (Chunk Block)) (hne₂ : chunks₂ ≠ [])
      (hle : chunks₁.length + chunks₂.length ≤ fuel),
      (key₁, chunks₁) ≠ (key₂, chunks₂) →
      compress (let out := subtreeOutput compress pairCV key₁ mode base chunks₁ hne₁
        if isRoot then out.toRootInput 0 else out.toInput) =
      compress (let out := subtreeOutput compress pairCV key₂ mode base chunks₂ hne₂
        if isRoot then out.toRootInput 0 else out.toInput) →
      let p := extractSubtreeCollisionFuel compress pairCV key₁ key₂ mode fuel base isRoot
        chunks₁ hne₁ chunks₂ hne₂ hle
      p.1 ≠ p.2 ∧ compress p.1 = compress p.2 := by
  induction fuel with
  | zero =>
    intro _ _ chunks₁ hne₁ _ _ hle
    exact absurd (List.length_pos_of_ne_nil hne₁) (by omega)
  | succ fuel ih =>
    intro base isRoot chunks₁ hne₁ chunks₂ hne₂ hle hne hcol
    match chunks₁, hne₁, chunks₂, hne₂ with
    | [], h, _, _ | _, _, [], h => exact absurd rfl h
    | [c₁], _, [c₂], _ =>
      exact extractChunkCollision_spec compress
        (fun h => hne (Prod.ext (Prod.mk.inj h).1 (congrArg (· :: []) (Prod.mk.inj h).2))) hcol
    | [c₁], _, c₂₁ :: c₂₂ :: r₂, _ =>
      have h := leaf_vs_parent_input_ne compress pairCV key₁ key₂ mode base isRoot c₁ c₂₁ c₂₂ r₂
      cases isRoot <;> simpa only [extractSubtreeCollisionFuel, subtreeOutput_singleton,
        Bool.false_eq_true, ↓reduceIte] using And.intro h hcol
    | c₁₁ :: c₁₂ :: r₁, _, [c₂], _ =>
      have h := (leaf_vs_parent_input_ne compress pairCV key₂ key₁ mode base isRoot
        c₂ c₁₁ c₁₂ r₁).symm
      cases isRoot <;> simpa only [extractSubtreeCollisionFuel, subtreeOutput_singleton,
        Bool.false_eq_true, ↓reduceIte] using And.intro h hcol
    | c₁₁ :: c₁₂ :: r₁, _, c₂₁ :: c₂₂ :: r₂, _ =>
      dsimp only [extractSubtreeCollisionFuel]
      by_cases hin :
          (if isRoot then (subtreeOutput compress pairCV key₁ mode base (c₁₁ :: c₁₂ :: r₁)
              (List.cons_ne_nil _ _)).toRootInput 0
            else (subtreeOutput compress pairCV key₁ mode base (c₁₁ :: c₁₂ :: r₁)
              (List.cons_ne_nil _ _)).toInput) ≠
          (if isRoot then (subtreeOutput compress pairCV key₂ mode base (c₂₁ :: c₂₂ :: r₂)
              (List.cons_ne_nil _ _)).toRootInput 0
            else (subtreeOutput compress pairCV key₂ mode base (c₂₁ :: c₂₂ :: r₂)
              (List.cons_ne_nil _ _)).toInput)
      · simp only [eq_true hin, ↓reduceIte]
        exact ⟨trivial, hcol⟩
      · simp only [eq_false hin, ↓reduceIte]
        obtain ⟨hkey_eq, hleft_cv, hright_cv⟩ := parent_input_eq_children compress pairCV hpair
          (by simp) (by simp) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (take_largestPowerOfTwoLt_ne_nil (by simp)) (drop_largestPowerOfTwoLt_ne_nil (by simp))
          (take_largestPowerOfTwoLt_ne_nil (by simp)) (drop_largestPowerOfTwoLt_ne_nil (by simp))
          (Classical.not_not.mp hin)
        by_cases hl :
            (c₁₁ :: c₁₂ :: r₁).take (largestPowerOfTwoLt (c₁₁ :: c₁₂ :: r₁).length) ≠
              (c₂₁ :: c₂₂ :: r₂).take (largestPowerOfTwoLt (c₂₁ :: c₂₂ :: r₂).length)
        · simp only [eq_true hl, ↓reduceIte]
          exact ih base false _ _ _ _ _ (fun h => hl (Prod.mk.inj h).2) hleft_cv
        · simp only [eq_false hl, ↓reduceIte]
          obtain ⟨hk_eq, hrt_ne⟩ := right_split_ne_of_left_eq (by simp) (by simp)
            (fun hcs => hne (Prod.ext hkey_eq hcs)) (Classical.not_not.mp hl)
          exact ih (base + largestPowerOfTwoLt (c₁₁ :: c₁₂ :: r₁).length) false _ _ _ _ _
            (fun h => hrt_ne (Prod.mk.inj h).2)
            (by simpa only [hk_eq, Bool.false_eq_true, ↓reduceIte, Output.chainingValue_eq]
              using hright_cv)

/-- Deterministically extract a `compress` collision from two colliding BLAKE3 tree roots
`(key₁, mode₁, chunks₁)` and `(key₂, mode₂, chunks₂)`. -/
@[expose] def extractTreeCollision {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (key₁ : CV) (mode₁ : Mode) (chunks₁ : List (Chunk Block)) (hne₁ : chunks₁ ≠ [])
    (key₂ : CV) (mode₂ : Mode) (chunks₂ : List (Chunk Block)) (hne₂ : chunks₂ ≠ []) :
    CompressInput CV Block × CompressInput CV Block :=
  if mode₁ = mode₂ then
    extractSubtreeCollisionFuel compress pairCV key₁ key₂ mode₁
      (chunks₁.length + chunks₂.length) 0 true chunks₁ hne₁ chunks₂ hne₂ le_rfl
  else
    ((treeRootOutput compress pairCV key₁ mode₁ chunks₁ hne₁).toRootInput 0,
     (treeRootOutput compress pairCV key₂ mode₂ chunks₂ hne₂).toRootInput 0)

/-- **Deterministic CRHF Collision Extraction for BLAKE3 Tree Mode**: given parent pairing
`pairCV` injective on pairs of `compress` outputs (instantiating [C2SPBLAKE3] Section 4.3.1
raw chaining-value concatenation on fixed-length compression outputs and subsuming global
`Function.Injective (Function.uncurry pairCV)`), any two distinct `(key, mode, chunks)` triples
that produce the same `treeRoot` digest explicitly yield a pair `(in₁, in₂)` of distinct
`CompressInput`s colliding under `compress`. -/
theorem extractTreeCollision_spec {CV Block : Type*} [DecidableEq CV] [DecidableEq Block]
    (compress : CompressInput CV Block → CV) (pairCV : CV → CV → Block)
    (hpair : ∀ i₁ i₂ j₁ j₂,
      pairCV (compress i₁) (compress i₂) = pairCV (compress j₁) (compress j₂) →
        compress i₁ = compress j₁ ∧ compress i₂ = compress j₂)
    {key₁ key₂ : CV} {mode₁ mode₂ : Mode}
    {chunks₁ : List (Chunk Block)} {hne₁ : chunks₁ ≠ []}
    {chunks₂ : List (Chunk Block)} {hne₂ : chunks₂ ≠ []}
    (hne : (key₁, mode₁, chunks₁) ≠ (key₂, mode₂, chunks₂))
    (hcol : treeRoot compress pairCV key₁ mode₁ chunks₁ hne₁ =
      treeRoot compress pairCV key₂ mode₂ chunks₂ hne₂) :
    let p := extractTreeCollision compress pairCV key₁ mode₁ chunks₁ hne₁ key₂ mode₂ chunks₂ hne₂
    p.1 ≠ p.2 ∧ compress p.1 = compress p.2 := by
  unfold extractTreeCollision
  split_ifs with hm
  · subst hm
    exact extractSubtreeCollisionFuel_spec compress pairCV hpair key₁ key₂ mode₁
      (chunks₁.length + chunks₂.length) 0 true chunks₁ hne₁ chunks₂ hne₂ le_rfl
      (fun h => hne (Prod.ext (Prod.mk.inj h).1 (Prod.ext rfl (Prod.mk.inj h).2))) hcol
  · exact ⟨fun heq => rootInput_flags_ne_of_mode_ne compress pairCV key₁ key₂ hm
      chunks₁ hne₁ chunks₂ hne₂ 0 0 (congrArg CompressInput.flags heq), hcol⟩

/-! ### Concrete executable witnesses (`n = 1, 2, 3, 5, 6` chunks, domain separation, extraction) -/

private def toyPair (a b : ℕ) : ℕ × ℕ := (a, b)

private def toyCompress (inp : CompressInput ℕ (ℕ × ℕ)) : ℕ :=
  (inp.cv * 3 + inp.block.1 * 5 + inp.block.2 * 7 + inp.counter * 11 +
    inp.blockLen * 13 + inp.flags.toNat * 17) % 251

private def toyChunk (a b : ℕ) : Chunk (ℕ × ℕ) :=
  ⟨⟨(a, b), 64⟩, []⟩

private def toyMultiChunk (a b c d : ℕ) : Chunk (ℕ × ℕ) :=
  ⟨⟨(a, b), 64⟩, [⟨(c, d), 12⟩]⟩

private example :
    let c0 := toyChunk 1 2
    let c1 := toyMultiChunk 3 4 5 6
    let c2 := toyChunk 7 8
    let c3 := toyChunk 9 10
    let c4 := toyMultiChunk 11 12 13 14
    let c5 := toyChunk 15 16
    streamRootOutput toyCompress toyPair 42 .hash [c0] (List.cons_ne_nil _ _) =
      treeRootOutput toyCompress toyPair 42 .hash [c0] (List.cons_ne_nil _ _) ∧
    streamRootOutput toyCompress toyPair 42 .keyedHash [c0, c1] (List.cons_ne_nil _ _) =
      treeRootOutput toyCompress toyPair 42 .keyedHash [c0, c1] (List.cons_ne_nil _ _) ∧
    streamRootOutput toyCompress toyPair 42 .deriveKeyContext [c0, c1, c2]
        (List.cons_ne_nil _ _) =
      treeRootOutput toyCompress toyPair 42 .deriveKeyContext [c0, c1, c2]
        (List.cons_ne_nil _ _) ∧
    streamRootOutput toyCompress toyPair 42 .deriveKeyMaterial [c0, c1, c2, c3, c4]
        (List.cons_ne_nil _ _) =
      treeRootOutput toyCompress toyPair 42 .deriveKeyMaterial [c0, c1, c2, c3, c4]
        (List.cons_ne_nil _ _) ∧
    streamRootOutput toyCompress toyPair 42 .hash [c0, c1, c2, c3, c4, c5]
        (List.cons_ne_nil _ _) =
      treeRootOutput toyCompress toyPair 42 .hash [c0, c1, c2, c3, c4, c5]
        (List.cons_ne_nil _ _) := by
  decide

private example :
    let emptyChunk : Chunk (ℕ × ℕ) := ⟨⟨(0, 0), 0⟩, []⟩
    let c0 := toyChunk 1 2
    let c1 := toyChunk 3 4
    streamRootOutput toyCompress toyPair 0 .hash [emptyChunk] (List.cons_ne_nil _ _) =
      treeRootOutput toyCompress toyPair 0 .hash [emptyChunk] (List.cons_ne_nil _ _) ∧
    ((treeRootOutput toyCompress toyPair 0 .hash [emptyChunk]
      (List.cons_ne_nil _ _)).toRootInput 0).blockLen = 0 ∧
    ((treeRootOutput toyCompress toyPair 0 .hash [emptyChunk]
      (List.cons_ne_nil _ _)).toRootInput 0).flags = 0x0b#32 ∧
    ((treeRootOutput toyCompress toyPair 0 .keyedHash [c0, c1]
      (List.cons_ne_nil _ _)).toRootInput 0).flags = 0x1c#32 ∧
    let constCompress : CompressInput ℕ (ℕ × ℕ) → ℕ := fun _ => 7
    let p := extractTreeCollision constCompress toyPair 0 .hash [c0, c1] (List.cons_ne_nil _ _)
      0 .hash [c0, toyChunk 99 100] (List.cons_ne_nil _ _)
    let q := extractTreeCollision constCompress toyPair 0 .hash [emptyChunk] (List.cons_ne_nil _ _)
      0 .keyedHash [emptyChunk] (List.cons_ne_nil _ _)
    p.1 ≠ p.2 ∧ constCompress p.1 = constCompress p.2 ∧
    q.1 ≠ q.2 ∧ constCompress q.1 = constCompress q.2 := by
  decide

end Cslib.Crypto.Protocols.Hash.Blake3Tree
