/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Hash.Blake3Tree

/-!
# Official BLAKE3 test vectors against `Cslib.Crypto.Protocols.Hash.Blake3Tree`

Kernel-checked conformance suite instantiating the canonical BLAKE3 tree-hashing mode in
`CslibFrontier/Crypto/Protocols/Hash/Blake3Tree.lean` (`Mode`, `CompressInput`, `BlockInput`,
`Chunk`, `Output`, `chunkOutput`, `parentOutput`, `subtreeOutputFuel`, `treeRootOutput`,
`treeRoot`, `streamRoot`, `Output.chainingValue`, `Output.rootChainingValue`, `Output.toRootInput`,
and the exact flag constants `flagChunkStart`, `flagChunkEnd`, `flagParent`, `flagRoot`,
`flagKeyedHash`, `flagDeriveKeyContext`, `flagDeriveKeyMaterial`) with the full 7-round BLAKE3
compression function ([C2SPBLAKE3], Sections 2.1–2.4, 3.1, and 4.1–4.4).

Existing inline examples in `Blake3Tree.lean` exercise tree-vs-stream equivalence only on a toy
modular compression function (`toyCompress`). This file adds zero-duplication official test-vector
coverage against the published `BLAKE3-team/BLAKE3` `test_vectors.json` suite (standard input
pattern `i % 251`, keyed-hash key `"whats the Elvish word for friend"`, derive-key context
`"BLAKE3 2019-12-27 16:29:52 test vectors context"`), plus spec-derived tamper and cross-mode
separation checks:

1. **Official `test_vectors.json` standard hash mode (`Mode.hash`):** 32-byte digests for
   `input_len ∈ {0, 1, 2, 3, 63, 64, 65, 1024, 1025, 2048, 2049}`, covering the empty-message
   single-block case, the 1-block boundary (`64`), multi-block `chunkTail` (`65`), full 16-block
   single chunk (`1024`), 2-chunk parent node (`1025`, `2048`), and the 3-chunk unbalanced
   left-complete binary tree (`2049`, exercising `largestPowerOfTwoLt 3 = 2` on both `treeRoot` and
   `streamRoot`).
2. **Official `test_vectors.json` keyed-hash mode (`Mode.keyedHash`):** 32-byte digests for
   `input_len ∈ {0, 1, 65, 1025}`.
3. **Official `test_vectors.json` derive-key mode (`Mode.deriveKeyContext` ->
   `Mode.deriveKeyMaterial`):** context-key derivation followed by 32-byte material digests for
   `input_len ∈ {0, 1, 65, 1025}`.
4. **Official `test_vectors.json` XOF output & spec-derived tamper boundaries:** 128-byte XOF
   expansion across output block counters `0` and `1` on `Output.toRootInput` for `input_len = 0`
   (64 bytes per counter), plus 1-bit input, 1-bit key, and four-mode separation witnesses.

All theorems are proved purely in the Lean kernel (`decide` / `decide +kernel`, zero
`native_decide`, zero `sorry`, default `maxHeartbeats`).
-/

-- Private test module: verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.Blake3Vectors

open Cslib.Crypto.Protocols.Hash.Blake3Tree

/-! ### Pure-Lean 7-round BLAKE3 compression function ([C2SPBLAKE3], Sections 2.1–3.1) -/

private def mask32 (x : ℕ) : ℕ := x &&& 0xffffffff

private def rotr32 (x n : ℕ) : ℕ :=
  ((x >>> n) ||| (x <<< (32 - n))) &&& 0xffffffff

/-- BLAKE3 initial vector `IV[0..7]` ([C2SPBLAKE3], Section 2.1). -/
private def blake3IV : List ℕ :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- BLAKE3 quarter-round `G` operating on masked 32-bit naturals ([C2SPBLAKE3], Section 2.2). -/
private def blake3G (a b c d mx my : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a := mask32 (a + b + mx)
  let d := rotr32 (d ^^^ a) 16
  let c := mask32 (c + d)
  let b := rotr32 (b ^^^ c) 12
  let a := mask32 (a + b + my)
  let d := rotr32 (d ^^^ a) 8
  let c := mask32 (c + d)
  let b := rotr32 (b ^^^ c) 7
  (a, b, c, d)

/-- 16-word internal state of the BLAKE3 compression permutation. -/
private structure State16 where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  v8 : ℕ
  v9 : ℕ
  v10 : ℕ
  v11 : ℕ
  v12 : ℕ
  v13 : ℕ
  v14 : ℕ
  v15 : ℕ

/-- One full BLAKE3 round (4 column quarter-rounds + 4 diagonal quarter-rounds,
[C2SPBLAKE3], Section 2.2). -/
private def blake3Round (st : State16)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : ℕ) : State16 :=
  let (v0, v4, v8, v12) := blake3G st.v0 st.v4 st.v8 st.v12 m0 m1
  let (v1, v5, v9, v13) := blake3G st.v1 st.v5 st.v9 st.v13 m2 m3
  let (v2, v6, v10, v14) := blake3G st.v2 st.v6 st.v10 st.v14 m4 m5
  let (v3, v7, v11, v15) := blake3G st.v3 st.v7 st.v11 st.v15 m6 m7
  let (v0, v5, v10, v15) := blake3G v0 v5 v10 v15 m8 m9
  let (v1, v6, v11, v12) := blake3G v1 v6 v11 v12 m10 m11
  let (v2, v7, v8, v13) := blake3G v2 v7 v8 v13 m12 m13
  let (v3, v4, v9, v14) := blake3G v3 v4 v9 v14 m14 m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

/-- Seven BLAKE3 rounds with the Section 2.3 message-word permutation
`[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]` applied between rounds. -/
private def blake3Rounds : ℕ → State16 →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → State16
  | 0, st, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => st
  | r + 1, st, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15 =>
    let st' := blake3Round st m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    blake3Rounds r st' m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8

/-- Full 16-word (64-byte) BLAKE3 compression output (`compress` of [C2SPBLAKE3], Section 3.1),
accepting canonical `Blake3Tree.CompressInput` directly. -/
private def blake3CompressFull (inp : CompressInput (List ℕ) (List ℕ)) : List ℕ :=
  match inp.cv, inp.block with
  | [h0, h1, h2, h3, h4, h5, h6, h7],
    [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15] =>
    let st0 : State16 :=
      ⟨h0, h1, h2, h3, h4, h5, h6, h7,
       0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
       mask32 inp.counter, mask32 (inp.counter >>> 32),
       mask32 inp.blockLen, inp.flags.toNat⟩
    let st := blake3Rounds 7 st0 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    [st.v0 ^^^ st.v8, st.v1 ^^^ st.v9, st.v2 ^^^ st.v10, st.v3 ^^^ st.v11,
     st.v4 ^^^ st.v12, st.v5 ^^^ st.v13, st.v6 ^^^ st.v14, st.v7 ^^^ st.v15,
     st.v8 ^^^ h0, st.v9 ^^^ h1, st.v10 ^^^ h2, st.v11 ^^^ h3,
     st.v12 ^^^ h4, st.v13 ^^^ h5, st.v14 ^^^ h6, st.v15 ^^^ h7]
  | _, _ => []

/-- Truncated 8-word (32-byte) chaining-value compression function instantiating `Blake3Tree`. -/
private def blake3Compress (inp : CompressInput (List ℕ) (List ℕ)) : List ℕ :=
  (blake3CompressFull inp).take 8

/-- Raw chaining-value concatenation `leftCV || rightCV` ([C2SPBLAKE3], Section 4.3.1). -/
private def blake3PairCV (leftCV rightCV : List ℕ) : List ℕ :=
  leftCV ++ rightCV

/-- Serialize a list of 32-bit words to little-endian bytes (`0..255`). -/
private def wordsToBytesLE : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    (w &&& 0xff) :: ((w >>> 8) &&& 0xff) :: ((w >>> 16) &&& 0xff) :: ((w >>> 24) &&& 0xff) ::
      wordsToBytesLE ws

/-! ### Official `test_vectors.json` input constructors, key, and derive-key context -/

/-- Byte `idx` of the official BLAKE3 test-vector pattern (`i % 251`), zero-padded past `endIdx`. -/
private def patByte (idx endIdx : ℕ) : ℕ :=
  if idx < endIdx then idx % 251 else 0

/-- One 64-byte zero-padded block starting at global offset `start` with `len ≤ 64` data bytes
from the official `i % 251` test-vector stream. -/
private def patBlock (start len : ℕ) : BlockInput (List ℕ) :=
  let endIdx := start + len
  let word (j : ℕ) : ℕ :=
    let base := start + 4 * j
    patByte base endIdx ||| (patByte (base + 1) endIdx <<< 8) |||
      (patByte (base + 2) endIdx <<< 16) ||| (patByte (base + 3) endIdx <<< 24)
  ⟨(List.range 16).map word, len⟩

/-- Split `rem` bytes starting at `start` into subsequent 64-byte `BlockInput`s (fuel `fuel`). -/
private def patRestBlocks : ℕ → ℕ → ℕ → List (BlockInput (List ℕ))
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | fuel + 1, start, rem =>
    let take := min 64 rem
    patBlock start take :: patRestBlocks fuel (start + take) (rem - take)

/-- Construct a BLAKE3 `Chunk` of `len ≤ 1024` bytes from the official `i % 251` stream starting
at byte offset `chunkIdx * 1024`. -/
private def patChunk (chunkIdx len : ℕ) : Chunk (List ℕ) :=
  let start := chunkIdx * 1024
  let firstLen := min 64 len
  ⟨patBlock start firstLen, patRestBlocks 15 (start + firstLen) (len - firstLen)⟩

/-- Official `test_vectors.json` 32-byte keyed-hash key
`"whats the Elvish word for friend"` as 8 little-endian 32-bit words. -/
private def officialKeyWords : List ℕ :=
  [0x74616877, 0x68742073, 0x6c452065, 0x68736976,
   0x726f7720, 0x6f662064, 0x72662072, 0x646e6569]

/-- Official `test_vectors.json` 47-byte derive-key context chunk
`"BLAKE3 2019-12-27 16:29:52 test vectors context"`. -/
private def officialContextChunk : Chunk (List ℕ) :=
  ⟨⟨[0x4b414c42, 0x32203345, 0x2d393130, 0x322d3231,
     0x36312037, 0x3a39323a, 0x74203235, 0x20747365,
     0x74636576, 0x2073726f, 0x746e6f63, 0x00747865,
     0x00000000, 0x00000000, 0x00000000, 0x00000000], 47⟩, []⟩

/-- Derived 8-word context key for `"BLAKE3 2019-12-27 16:29:52 test vectors context"`. -/
private def officialContextKeyWords : List ℕ :=
  [0xdf278e8e, 0xbf30917b, 0x0771ed47, 0x222ee100,
   0x0e388a39, 0xc1e00ffb, 0x20919033, 0x869a61f8]

/-! ### Structural 2-chunk and 3-chunk reduction helpers + cached 16-block chunk CVs -/

private theorem treeRoot_two (key : List ℕ) (mode : Mode) (c0 c1 : Chunk (List ℕ)) :
    treeRoot blake3Compress blake3PairCV key mode [c0, c1] (List.cons_ne_nil _ _) =
      (parentOutput blake3PairCV key mode
        ((chunkOutput blake3Compress key 0 mode c0).chainingValue blake3Compress)
        ((chunkOutput blake3Compress key 1 mode c1).chainingValue blake3Compress)).rootChainingValue
        blake3Compress := by
  have hk : Cslib.Crypto.largestPowerOfTwoLt ([c0, c1].length) = 1 := by
    simp only [List.length_cons, List.length_nil]
    decide
  rw [treeRoot, treeRootOutput,
    subtreeOutput_of_two_le _ _ _ _ _ (by simp) _
      (by simp only [hk, List.take_succ_cons, List.take_zero]; exact List.cons_ne_nil _ _)
      (by simp only [hk, List.drop_succ_cons, List.drop_zero]; exact List.cons_ne_nil _ _)]
  simp only [hk, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    Nat.zero_add, subtreeOutput_singleton]

private theorem treeRoot_three (key : List ℕ) (mode : Mode) (c0 c1 c2 : Chunk (List ℕ)) :
    treeRoot blake3Compress blake3PairCV key mode [c0, c1, c2] (List.cons_ne_nil _ _) =
      (parentOutput blake3PairCV key mode
        ((parentOutput blake3PairCV key mode
          ((chunkOutput blake3Compress key 0 mode c0).chainingValue blake3Compress)
          ((chunkOutput blake3Compress key 1 mode c1).chainingValue blake3Compress)).chainingValue
          blake3Compress)
        ((chunkOutput blake3Compress key 2 mode c2).chainingValue blake3Compress)).rootChainingValue
        blake3Compress := by
  have hk3 : Cslib.Crypto.largestPowerOfTwoLt ([c0, c1, c2].length) = 2 := by
    simp only [List.length_cons, List.length_nil]
    decide
  have hk2 : Cslib.Crypto.largestPowerOfTwoLt ([c0, c1].length) = 1 := by
    simp only [List.length_cons, List.length_nil]
    decide
  rw [treeRoot, treeRootOutput,
    subtreeOutput_of_two_le _ _ _ _ _ (by simp) _
      (by simp only [hk3, List.take_succ_cons, List.take_zero]; exact List.cons_ne_nil _ _)
      (by simp only [hk3, List.drop_succ_cons, List.drop_zero]; exact List.cons_ne_nil _ _)]
  simp only [hk3, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    Nat.zero_add, subtreeOutput_singleton]
  rw [subtreeOutput_of_two_le _ _ _ _ _ (by simp) _
      (by simp only [hk2, List.take_succ_cons, List.take_zero]; exact List.cons_ne_nil _ _)
      (by simp only [hk2, List.drop_succ_cons, List.drop_zero]; exact List.cons_ne_nil _ _)]
  simp only [hk2, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    Nat.zero_add, subtreeOutput_singleton]

private def hashChunk0PreRootCV : List ℕ :=
  [0x546790ca, 0x5fa57420, 0x8ea8b134, 0xe042de3f,
   0x73f76256, 0x090228c3, 0xb00cf0c1, 0xcafe32e8]

private def hashChunk0CV : List ℕ :=
  [0x44659e5c, 0xd193e311, 0x10c7bef4, 0x56bcd5cc,
   0x7d17ab69, 0xb60e0a61, 0xe9fefc91, 0xb1e8b42f]

private def hashChunk1CV : List ℕ :=
  [0xb8231f5b, 0xa2680339, 0x919550c1, 0xb7d18903,
   0xa652eb16, 0x0a4dd3df, 0xa2226aa6, 0xa71c761b]

private def keyedChunk0CV : List ℕ :=
  [0x56682573, 0x8371f81d, 0x101fb695, 0xe63c4bf3,
   0xdf8438e2, 0xe7f095f8, 0xd485553a, 0xdce56df0]

private def deriveChunk0CV : List ℕ :=
  [0x2df74de2, 0xe5eb5049, 0x5e7c71e0, 0xf68550a3,
   0x588f182b, 0xb8cc4ec4, 0x8989806c, 0xb3261f00]

/-- Cached pre-root `Output` of the 16-block chunk 0 in `Mode.hash` (reused by `1024`, `1025`,
`2048`, and `2049`). -/
private theorem hash_chunk0_output :
    chunkOutput blake3Compress blake3IV 0 .hash (patChunk 0 1024) =
      ⟨hashChunk0PreRootCV, (patBlock 960 64).block, 0, 64, flagChunkEnd ||| Mode.hash.flag⟩ := by
  decide +kernel

/-- Cached non-root chaining value of full chunk 0 in `Mode.hash`. -/
private theorem hash_chunk0_cv :
    (chunkOutput blake3Compress blake3IV 0 .hash (patChunk 0 1024)).chainingValue blake3Compress =
      hashChunk0CV := by
  rw [hash_chunk0_output]
  decide +kernel

/-- Cached non-root chaining value of full chunk 1 in `Mode.hash`. -/
private theorem hash_chunk1_cv :
    (chunkOutput blake3Compress blake3IV 1 .hash (patChunk 1 1024)).chainingValue blake3Compress =
      hashChunk1CV := by
  decide +kernel

/-- Cached non-root chaining value of full chunk 0 in `Mode.keyedHash`. -/
private theorem keyed_chunk0_cv :
    (chunkOutput blake3Compress officialKeyWords 0 .keyedHash (patChunk 0 1024)).chainingValue
        blake3Compress = keyedChunk0CV := by
  decide +kernel

/-- Cached non-root chaining value of full chunk 0 in `Mode.deriveKeyMaterial`. -/
private theorem derive_chunk0_cv :
    (chunkOutput blake3Compress officialContextKeyWords 0 .deriveKeyMaterial
        (patChunk 0 1024)).chainingValue blake3Compress = deriveChunk0CV := by
  decide +kernel

/-! ### 1. Official `test_vectors.json`: standard hash mode (`Mode.hash`) -/

/-- Official BLAKE3 `test_vectors.json` (`Mode.hash`): 32-byte digests for single-block inputs
`input_len ∈ {0, 1, 2, 3, 63, 64}` directly through `Blake3Tree.treeRoot`. -/
theorem blake3_hash_single_block_vectors :
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 0] (List.cons_ne_nil _ _)) =
      [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
       0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
       0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
       0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 1] (List.cons_ne_nil _ _)) =
      [0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1,
       0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0, 0x36, 0x73,
       0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1,
       0x51, 0x02, 0x25, 0xd0, 0xf5, 0x92, 0xe2, 0x13] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 2] (List.cons_ne_nil _ _)) =
      [0x7b, 0x70, 0x15, 0xbb, 0x92, 0xcf, 0x0b, 0x31,
       0x80, 0x37, 0x70, 0x2a, 0x6c, 0xdd, 0x81, 0xde,
       0xe4, 0x12, 0x24, 0xf7, 0x34, 0x68, 0x4c, 0x2c,
       0x12, 0x2c, 0xd6, 0x35, 0x9c, 0xb1, 0xee, 0x63] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 3] (List.cons_ne_nil _ _)) =
      [0xe1, 0xbe, 0x4d, 0x7a, 0x8a, 0xb5, 0x56, 0x0a,
       0xa4, 0x19, 0x9e, 0xea, 0x33, 0x98, 0x49, 0xba,
       0x8e, 0x29, 0x3d, 0x55, 0xca, 0x0a, 0x81, 0x00,
       0x67, 0x26, 0xd1, 0x84, 0x51, 0x9e, 0x64, 0x7f] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 63] (List.cons_ne_nil _ _)) =
      [0xe9, 0xbc, 0x37, 0xa5, 0x94, 0xda, 0xad, 0x83,
       0xbe, 0x94, 0x70, 0xdf, 0x7f, 0x7b, 0x37, 0x98,
       0x29, 0x7c, 0x3d, 0x83, 0x4c, 0xe8, 0x0b, 0xa8,
       0x5d, 0x6e, 0x20, 0x76, 0x27, 0xb7, 0xdb, 0x7b] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 64] (List.cons_ne_nil _ _)) =
      [0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4,
       0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f, 0x46, 0xe2,
       0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d,
       0x1f, 0x4c, 0x6d, 0xc7, 0xf2, 0x51, 0x1b, 0x98] := by
  decide +kernel

/-- Official BLAKE3 `test_vectors.json` (`Mode.hash`): 2-block chunk (`input_len = 65`, exercising
`chunkTail`) and full 16-block single chunk (`input_len = 1024`). -/
theorem blake3_hash_multiblock_chunk_vectors :
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 65] (List.cons_ne_nil _ _)) =
      [0xde, 0x1e, 0x5f, 0xa0, 0xbe, 0x70, 0xdf, 0x6d,
       0x2b, 0xe8, 0xff, 0xfd, 0x0e, 0x99, 0xce, 0xaa,
       0x8e, 0xb6, 0xe8, 0xc9, 0x3a, 0x63, 0xf2, 0xd8,
       0xd1, 0xc3, 0x0e, 0xcb, 0x6b, 0x26, 0x3d, 0xee] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 1024] (List.cons_ne_nil _ _)) =
      [0x42, 0x21, 0x47, 0x39, 0xf0, 0x95, 0xa4, 0x06,
       0xf3, 0xfc, 0x83, 0xde, 0xb8, 0x89, 0x74, 0x4a,
       0xc0, 0x0d, 0xf8, 0x31, 0xc1, 0x0d, 0xaa, 0x55,
       0x18, 0x9b, 0x5d, 0x12, 0x1c, 0x85, 0x5a, 0xf7] := by
  refine ⟨by decide +kernel, ?_⟩
  rw [treeRoot, treeRootOutput, subtreeOutput_singleton, hash_chunk0_output]
  decide +kernel

/-- Official BLAKE3 `test_vectors.json` (`Mode.hash`): 2-chunk trees (`input_len = 1025` and
`2048`) exercising `parentOutput` and `subtreeOutputFuel`. -/
theorem blake3_hash_two_chunk_vectors :
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 1024, patChunk 1 1] (List.cons_ne_nil _ _)) =
      [0xd0, 0x02, 0x78, 0xae, 0x47, 0xeb, 0x27, 0xb3,
       0x4f, 0xae, 0xcf, 0x67, 0xb4, 0xfe, 0x26, 0x3f,
       0x82, 0xd5, 0x41, 0x29, 0x16, 0xc1, 0xff, 0xd9,
       0x7c, 0x8c, 0xb7, 0xfb, 0x81, 0x4b, 0x84, 0x44] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        [patChunk 0 1024, patChunk 1 1024] (List.cons_ne_nil _ _)) =
      [0xe7, 0x76, 0xb6, 0x02, 0x8c, 0x7c, 0xd2, 0x2a,
       0x4d, 0x0b, 0xa1, 0x82, 0xa8, 0xbf, 0x62, 0x20,
       0x5d, 0x2e, 0xf5, 0x76, 0x46, 0x7e, 0x83, 0x8e,
       0xd6, 0xf2, 0x52, 0x9b, 0x85, 0xfb, 0xa2, 0x4a] := by
  constructor
  · rw [treeRoot_two, hash_chunk0_cv]
    decide +kernel
  · rw [treeRoot_two, hash_chunk0_cv, hash_chunk1_cv]
    decide +kernel

/-- Official BLAKE3 `test_vectors.json` (`Mode.hash`): 3-chunk unbalanced left-complete binary tree
(`input_len = 2049`, exercising `largestPowerOfTwoLt 3 = 2`) verified on both recursive `treeRoot`
and incremental CV-stack `streamRoot`. -/
theorem blake3_hash_three_chunk_2049_vector :
    let chunks := [patChunk 0 1024, patChunk 1 1024, patChunk 2 1]
    let expected : List ℕ :=
      [0x5f, 0x4d, 0x72, 0xf4, 0x0d, 0x7a, 0x5f, 0x82,
       0xb1, 0x5c, 0xa2, 0xb2, 0xe4, 0x4b, 0x1d, 0xe3,
       0xc2, 0xef, 0x86, 0xc4, 0x26, 0xc9, 0x5c, 0x1a,
       0xf0, 0xb6, 0x87, 0x95, 0x22, 0x56, 0x30, 0x30]
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV blake3IV .hash
        chunks (List.cons_ne_nil _ _)) = expected ∧
    wordsToBytesLE (streamRoot blake3Compress blake3PairCV blake3IV .hash
        chunks (List.cons_ne_nil _ _)) = expected := by
  dsimp only
  constructor
  · rw [treeRoot_three, hash_chunk0_cv, hash_chunk1_cv]
    decide +kernel
  · simp only [streamRoot, streamRootOutput, streamLoop, Nat.zero_add, hash_chunk0_cv,
      hash_chunk1_cv]
    dsimp only [mergeWhileEven]
    decide +kernel

/-! ### 2. Official `test_vectors.json`: keyed-hash mode (`Mode.keyedHash`) -/

/-- Official BLAKE3 `test_vectors.json` (`Mode.keyedHash`, key
`"whats the Elvish word for friend"`): 32-byte digests for `input_len ∈ {0, 1, 65, 1025}`. -/
theorem blake3_keyed_hash_vectors :
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV officialKeyWords .keyedHash
        [patChunk 0 0] (List.cons_ne_nil _ _)) =
      [0x92, 0xb2, 0xb7, 0x56, 0x04, 0xed, 0x3c, 0x76,
       0x1f, 0x9d, 0x6f, 0x62, 0x39, 0x2c, 0x8a, 0x92,
       0x27, 0xad, 0x0e, 0xa3, 0xf0, 0x95, 0x73, 0xe7,
       0x83, 0xf1, 0x49, 0x8a, 0x4e, 0xd6, 0x0d, 0x26] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV officialKeyWords .keyedHash
        [patChunk 0 1] (List.cons_ne_nil _ _)) =
      [0x6d, 0x78, 0x78, 0xdf, 0xff, 0x2f, 0x48, 0x56,
       0x35, 0xd3, 0x90, 0x13, 0x27, 0x8a, 0xe1, 0x4f,
       0x14, 0x54, 0xb8, 0xc0, 0xa3, 0xa2, 0xd3, 0x4b,
       0xc1, 0xab, 0x38, 0x22, 0x8a, 0x80, 0xc9, 0x5b] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV officialKeyWords .keyedHash
        [patChunk 0 65] (List.cons_ne_nil _ _)) =
      [0xc0, 0xa4, 0xed, 0xef, 0xa2, 0xd2, 0xac, 0xcb,
       0x92, 0x77, 0xc3, 0x71, 0xac, 0x12, 0xfc, 0xdb,
       0xb5, 0x29, 0x88, 0xa8, 0x6e, 0xdc, 0x54, 0xf0,
       0x71, 0x6e, 0x15, 0x91, 0xb4, 0x32, 0x6e, 0x72] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV officialKeyWords .keyedHash
        [patChunk 0 1024, patChunk 1 1] (List.cons_ne_nil _ _)) =
      [0x35, 0x7d, 0xc5, 0x5d, 0xe0, 0xc7, 0xe3, 0x82,
       0xc9, 0x00, 0xfd, 0x6e, 0x32, 0x0a, 0xcc, 0x04,
       0x14, 0x6b, 0xe0, 0x1d, 0xb6, 0xa8, 0xce, 0x72,
       0x10, 0xb7, 0x18, 0x9b, 0xd6, 0x64, 0xea, 0x69] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [treeRoot_two, keyed_chunk0_cv]
  decide +kernel

/-! ### 3. Official `test_vectors.json`: derive-key mode (`deriveKeyContext` -> `deriveKeyMaterial`)
-/

/-- Official BLAKE3 `test_vectors.json` (`Mode.deriveKeyContext` -> `Mode.deriveKeyMaterial`,
context `"BLAKE3 2019-12-27 16:29:52 test vectors context"`): exact context-key derivation and
32-byte derived-key digests for `input_len ∈ {0, 1, 65, 1025}`. -/
theorem blake3_derive_key_vectors :
    let ctxKey := treeRoot blake3Compress blake3PairCV blake3IV .deriveKeyContext
      [officialContextChunk] (List.cons_ne_nil _ _)
    ctxKey = officialContextKeyWords ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV ctxKey .deriveKeyMaterial
        [patChunk 0 0] (List.cons_ne_nil _ _)) =
      [0x2c, 0xc3, 0x97, 0x83, 0xc2, 0x23, 0x15, 0x4f,
       0xea, 0x8d, 0xfb, 0x7c, 0x1b, 0x16, 0x60, 0xf2,
       0xac, 0x2d, 0xcb, 0xd1, 0xc1, 0xde, 0x82, 0x77,
       0xb0, 0xb0, 0xdd, 0x39, 0xb7, 0xe5, 0x0d, 0x7d] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV ctxKey .deriveKeyMaterial
        [patChunk 0 1] (List.cons_ne_nil _ _)) =
      [0xb3, 0xe2, 0xe3, 0x40, 0xa1, 0x17, 0xa4, 0x99,
       0xc6, 0xcf, 0x23, 0x98, 0xa1, 0x9e, 0xe0, 0xd2,
       0x9c, 0xca, 0x2b, 0xb7, 0x40, 0x4c, 0x73, 0x06,
       0x33, 0x82, 0x69, 0x3b, 0xf6, 0x6c, 0xb0, 0x6c] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV ctxKey .deriveKeyMaterial
        [patChunk 0 65] (List.cons_ne_nil _ _)) =
      [0x51, 0xfd, 0x05, 0xc3, 0xc1, 0xcf, 0xbc, 0x8e,
       0xd6, 0x7d, 0x13, 0x9a, 0xd7, 0x6f, 0x5c, 0xf8,
       0x23, 0x6c, 0xd2, 0xac, 0xd2, 0x66, 0x27, 0xa3,
       0x0c, 0x10, 0x4d, 0xfd, 0x9d, 0x3f, 0xf8, 0xa8] ∧
    wordsToBytesLE (treeRoot blake3Compress blake3PairCV ctxKey .deriveKeyMaterial
        [patChunk 0 1024, patChunk 1 1] (List.cons_ne_nil _ _)) =
      [0xef, 0xfa, 0xa2, 0x45, 0xf0, 0x65, 0xfb, 0xf8,
       0x2a, 0xc1, 0x86, 0x83, 0x9a, 0x24, 0x97, 0x07,
       0xc3, 0xbd, 0xdf, 0x6d, 0x3f, 0xdd, 0xa2, 0x2d,
       0x1b, 0x95, 0xa3, 0xc9, 0x70, 0x37, 0x9b, 0xcb] := by
  have hctx : treeRoot blake3Compress blake3PairCV blake3IV .deriveKeyContext
      [officialContextChunk] (List.cons_ne_nil _ _) = officialContextKeyWords := by
    decide +kernel
  refine ⟨hctx, ?_, ?_, ?_, ?_⟩
  · rw [hctx]; decide +kernel
  · rw [hctx]; decide +kernel
  · rw [hctx]; decide +kernel
  · rw [hctx, treeRoot_two, derive_chunk0_cv]
    decide +kernel

/-! ### 4. Official `test_vectors.json` XOF blocks & spec-derived tamper sensitivity -/

/-- Official BLAKE3 `test_vectors.json` XOF output for `input_len = 0`: full 64-byte root blocks
at output block counters `0` (`bytes 0..63`) and `1` (`bytes 64..127`) via
`Output.toRootInput`, exercising the `ROOT` flag (`flagRoot`) and XOF counter progression. -/
theorem blake3_xof_empty_counter0_counter1_vectors :
    let out := treeRootOutput blake3Compress blake3PairCV blake3IV .hash
      [patChunk 0 0] (List.cons_ne_nil _ _)
    (out.toRootInput 0).flags = (flagChunkStart ||| flagChunkEnd ||| flagRoot) ∧
    (out.toRootInput 1).counter = 1 ∧
    wordsToBytesLE (blake3CompressFull (out.toRootInput 0)) =
      [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
       0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
       0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
       0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62,
       0xe0, 0x0f, 0x03, 0xe7, 0xb6, 0x9a, 0xf2, 0x6b,
       0x7f, 0xaa, 0xf0, 0x9f, 0xcd, 0x33, 0x30, 0x50,
       0x33, 0x8d, 0xdf, 0xe0, 0x85, 0xb8, 0xcc, 0x86,
       0x9c, 0xa9, 0x8b, 0x20, 0x6c, 0x08, 0x24, 0x3a] ∧
    wordsToBytesLE (blake3CompressFull (out.toRootInput 1)) =
      [0x26, 0xf5, 0x48, 0x77, 0x89, 0xe8, 0xf6, 0x60,
       0xaf, 0xe6, 0xc9, 0x9e, 0xf9, 0xe0, 0xc5, 0x2b,
       0x92, 0xe7, 0x39, 0x30, 0x24, 0xa8, 0x04, 0x59,
       0xcf, 0x91, 0xf4, 0x76, 0xf9, 0xff, 0xdb, 0xda,
       0x70, 0x01, 0xc2, 0x2e, 0x15, 0x9b, 0x40, 0x26,
       0x31, 0xf2, 0x77, 0xca, 0x96, 0xf2, 0xde, 0xfd,
       0xf1, 0x07, 0x82, 0x82, 0x31, 0x4e, 0x76, 0x36,
       0x99, 0xa3, 0x1c, 0x53, 0x63, 0x16, 0x54, 0x21] := by
  decide +kernel

/-- Spec-derived tamper sensitivity and concrete cross-mode separation:
1. Flipping 1 bit in a 1-byte message (`0x00` -> `0x01`) changes the `Mode.hash` digest.
2. Flipping 1 bit in the keyed-hash key (word 0 LSB) changes the `Mode.keyedHash` digest.
3. Evaluating identical `(blake3IV, patChunk 0 0)` across all four modes (`Mode.hash`,
   `Mode.keyedHash`, `Mode.deriveKeyContext`, `Mode.deriveKeyMaterial`) yields pairwise-distinct
   digests. -/
theorem blake3_tamper_and_mode_separation_boundaries :
    let flippedOneByte : Chunk (List ℕ) :=
      ⟨⟨1 :: List.replicate 15 0, 1⟩, []⟩
    let flippedKey : List ℕ :=
      match officialKeyWords with
      | w :: ws => (w ^^^ 1) :: ws
      | [] => []
    let dHash := treeRoot blake3Compress blake3PairCV blake3IV .hash
      [patChunk 0 0] (List.cons_ne_nil _ _)
    let dKeyed := treeRoot blake3Compress blake3PairCV blake3IV .keyedHash
      [patChunk 0 0] (List.cons_ne_nil _ _)
    let dCtx := treeRoot blake3Compress blake3PairCV blake3IV .deriveKeyContext
      [patChunk 0 0] (List.cons_ne_nil _ _)
    let dMat := treeRoot blake3Compress blake3PairCV blake3IV .deriveKeyMaterial
      [patChunk 0 0] (List.cons_ne_nil _ _)
    treeRoot blake3Compress blake3PairCV blake3IV .hash [patChunk 0 1] (List.cons_ne_nil _ _) ≠
      treeRoot blake3Compress blake3PairCV blake3IV .hash [flippedOneByte] (List.cons_ne_nil _ _) ∧
    treeRoot blake3Compress blake3PairCV officialKeyWords .keyedHash
        [patChunk 0 0] (List.cons_ne_nil _ _) ≠
      treeRoot blake3Compress blake3PairCV flippedKey .keyedHash
        [patChunk 0 0] (List.cons_ne_nil _ _) ∧
    dHash ≠ dKeyed ∧ dHash ≠ dCtx ∧ dHash ≠ dMat ∧
    dKeyed ≠ dCtx ∧ dKeyed ≠ dMat ∧ dCtx ≠ dMat := by
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.Blake3Vectors
