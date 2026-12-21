/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Argon2.Spec

/-!
# RFC 9106 Argon2 Internal Checkpoints and Side-Channel Access-Trace Test Suite

Kernel-verified conformance tests (`decide` / `decide +kernel`) invoking the canonical Argon2
definitions in `CslibFrontier.Crypto.Protocols.Argon2.Spec` directly (zero local redefinitions,
zero `native_decide`, zero `sorry`, default `maxHeartbeats`).

This suite complements `CslibFrontierTests.Crypto.Argon2` with zero overlap:
`CslibFrontierTests.Crypto.Argon2` verifies RFC 7693 `BLAKE2b`, the RFC 9106 Sections 5.1–5.3
vectors (`m = 32, t = 3, p = 4, T = 32` with non-empty secret and associated data), a single
2-pass `Argon2i` trace-equality check without `argon2DataIndependentTrace` or `Argon2d`/`Argon2id`
contrast, and `argon2iMemoryDAG` edge checks. This module adds exclusively non-overlapping
coverage from [BiryukovDinuKhovratovich2021] (RFC 9106, Sections 3.1–3.6):

1. **Spec-derived low-level mixing checkpoints (RFC 9106 Sections 3.5–3.6):** exact kernel checks
   of `fBlaMka`, `gb`, `blake2bRoundP`, and full 128-word (1024-byte) `compressG` on non-trivial
   non-zero blocks (plus concrete non-zero `compressG` symmetry).
2. **Spec-derived initial-block and reference-indexing checkpoints (RFC 9106 Sections 3.2 & 3.4):**
   exact `initialHash`, `initialBlock` (`blockIdx = 0` vs `1`), all branches of `refAreaSize` and
   `refStartPos`, `mapIndices` (pass-0 slice-0 lane override, cross-lane/same-lane selection,
   non-uniform `j1` endpoints, and pass-1 wrap-around), and `nextAddresses` counter/variant
   separation.
3. **Concrete side-channel access-trace contrast (`argon2AccessTrace` vs
   `argon2DataIndependentTrace`):** on valid single-lane parameters (`p = 1, m = 8, t = 1, T = 32`,
   `v = 0x13`) with 1-bit-flipped passwords `"password"` vs `"passwore"`, proves:
   - `Argon2i` produces identical access traces equal to `argon2DataIndependentTrace` while
     producing distinct 32-byte tags;
   - `Argon2d` exhibits concrete data-dependent access-trace divergence;
   - `Argon2id` matches data-independent addressing on pass 0 slices 0–1 (also verified via
     `stepRefTarget` at `m = 12` for slice 0 `idx = 2`) and switches to data-dependent addressing
     with immediate access-event divergence on pass 0 slice 2.
4. **Complementary RFC 9106 end-to-end regimes** (every 32-byte tag independently cross-checked
   byte-for-byte against OpenSSL 3.6.5 `ARGON2D`/`ARGON2I`/`ARGON2ID` and an independent Python
   RFC 9106 reference, with `Argon2id` v0x13 also cross-checked against Python cryptography):
   - Empty secret and empty associated data (`K = []`, `X = []`) at `p = 1, m = 8, t = 1, T = 32`
     across all three variants (`Argon2d`, `Argon2i`, `Argon2id`);
   - Multi-pass `t = 2` XOR-overwrite pass (`p = 1, m = 8, t = 2, T = 32`), verifying both the
     exact tag and a direct concrete block-level witness that pass 1 XORs into the prior block
     rather than overwriting it;
   - Version separation `v = 0x10` vs `v = 0x13` (confirming `Argon2Params.Valid` rejects `0x10`
     while `initialHash` and `argon2` produce distinct digests/tags);
   - 1-bit salt and secret-key tamper separation and 1-byte associated-data tamper separation.
-/

-- This test module verifies the exported Argon2 API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC9106Argon2Trace

open Cslib.Crypto Cslib.Crypto.Protocols.Argon2

/-! ### Local test-fixture constructors and kernel-decidable structural projections -/

private def mkRow16 (f : ℕ → ℕ) (base : ℕ) : Row16 :=
  ⟨f base, f (base + 1), f (base + 2), f (base + 3),
   f (base + 4), f (base + 5), f (base + 6), f (base + 7),
   f (base + 8), f (base + 9), f (base + 10), f (base + 11),
   f (base + 12), f (base + 13), f (base + 14), f (base + 15)⟩

private def mkBlock (f : ℕ → ℕ) : Block :=
  ⟨mkRow16 f 0, mkRow16 f 16, mkRow16 f 32, mkRow16 f 48,
   mkRow16 f 64, mkRow16 f 80, mkRow16 f 96, mkRow16 f 112⟩

private def mkEvent (pass slice lane idx refLane refCol : ℕ) : AccessEvent :=
  ⟨pass, slice, lane, idx, ⟨refLane, refCol⟩⟩

private def quadTuple (q : NatQuad) : ℕ × ℕ × ℕ × ℕ :=
  (q.a, q.b, q.c, q.d)

private theorem quadTuple_inj {q₁ q₂ : NatQuad} (h : quadTuple q₁ = quadTuple q₂) : q₁ = q₂ := by
  cases q₁
  cases q₂
  simp only [quadTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private def rowWords (r : Row16) : List ℕ :=
  [r.w0, r.w1, r.w2, r.w3, r.w4, r.w5, r.w6, r.w7,
   r.w8, r.w9, r.w10, r.w11, r.w12, r.w13, r.w14, r.w15]

private theorem rowWords_inj {r₁ r₂ : Row16} (h : rowWords r₁ = rowWords r₂) : r₁ = r₂ := by
  cases r₁
  cases r₂
  simp only [rowWords, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private def blockWords (b : Block) : List (List ℕ) :=
  [rowWords b.r0, rowWords b.r1, rowWords b.r2, rowWords b.r3,
   rowWords b.r4, rowWords b.r5, rowWords b.r6, rowWords b.r7]

private theorem blockWords_inj {b₁ b₂ : Block} (h : blockWords b₁ = blockWords b₂) : b₁ = b₂ := by
  cases b₁
  cases b₂
  simp only [blockWords, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [rowWords_inj h0, rowWords_inj h1, rowWords_inj h2, rowWords_inj h3,
    rowWords_inj h4, rowWords_inj h5, rowWords_inj h6, rowWords_inj h7]

private def sampleBlockWords (b : Block) : ℕ × ℕ × ℕ :=
  (b.getWordNat 0, b.getWordNat 1, b.getWordNat 127)

private theorem block_ne_of_word0_ne {b₁ b₂ : Block} {w₁ w₂ : ℕ}
    (h₁ : b₁.getWordNat 0 = w₁) (h₂ : b₂.getWordNat 0 = w₂) (hne : w₁ ≠ w₂) : b₁ ≠ b₂ := by
  intro heq
  have h0 := congrArg (fun b => b.getWordNat 0) heq
  rw [h₁, h₂] at h0
  exact hne h0

private def refCoords (t : RefTarget) : ℕ × ℕ :=
  (t.lane, t.col)

private theorem refCoords_inj {t₁ t₂ : RefTarget} (h : refCoords t₁ = refCoords t₂) : t₁ = t₂ := by
  cases t₁
  cases t₂
  simp only [refCoords, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

private def accessCoords (e : AccessEvent) : List ℕ :=
  [e.pass, e.slice, e.lane, e.idx, e.target.lane, e.target.col]

private theorem accessCoords_inj {e₁ e₂ : AccessEvent}
    (h : accessCoords e₁ = accessCoords e₂) : e₁ = e₂ := by
  cases e₁ with | mk _ _ _ _ t₁ =>
  cases e₂ with | mk _ _ _ _ t₂ =>
  cases t₁
  cases t₂
  simp only [accessCoords, List.cons.injEq, and_true] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

private theorem trace_eq_of_map_accessCoords :
    ∀ {l₁ l₂ : List AccessEvent}, l₁.map accessCoords = l₂.map accessCoords → l₁ = l₂
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | a :: as, b :: bs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [accessCoords_inj h.1, trace_eq_of_map_accessCoords h.2]

private theorem traceSegmentLoop_length (params : Argon2Params) (pass slice lane : ℕ) :
    ∀ (rem idx : ℕ) (mem : Memory),
      (traceSegmentLoop params pass slice lane rem idx mem).2.length = rem
  | 0, _, _ => rfl
  | rem + 1, idx, mem => by
      simp only [traceSegmentLoop, List.length_cons, traceSegmentLoop_length]

private theorem argon2AccessTrace_of_m8 (params : Argon2Params)
    (hp : params.passes = 1) (hl : params.lanes = 1) (hs : params.segmentLength = 2)
    (inp : Argon2Input) :
    let seg1 := traceSegment params 0 1 0 (initMemory params inp)
    let seg2 := traceSegment params 0 2 0 seg1.1
    let seg3 := traceSegment params 0 3 0 seg2.1
    argon2AccessTrace params inp = seg1.2 ++ seg2.2 ++ seg3.2 := by
  have hs0 : segmentStartIdx 0 0 = 2 := rfl
  have h22 : 2 - 2 = 0 := rfl
  have hzero : ∀ pass slice lane idx mem,
      traceSegmentLoop params pass slice lane 0 idx mem = (mem, []) :=
    fun _ _ _ _ _ => rfl
  simp only [argon2AccessTrace, hp, tracePassesLoop, tracePass, hl, traceSliceLoop,
    traceSegment, hs, hs0, h22, hzero, List.nil_append, List.append_nil]

private theorem traceSegment_slice_pos_length (params : Argon2Params)
    (hs : params.segmentLength = 2) (slice : ℕ) (hstart : segmentStartIdx 0 slice = 0)
    (mem : Memory) : (traceSegment params 0 slice 0 mem).2.length = 2 := by
  simp only [traceSegment, traceSegmentLoop_length, hs, hstart]

private theorem argon2AccessTrace_take2_of_m8 (params : Argon2Params)
    (hp : params.passes = 1) (hl : params.lanes = 1) (hs : params.segmentLength = 2)
    (inp : Argon2Input) :
    (argon2AccessTrace params inp).take 2 =
      (traceSegment params 0 1 0 (initMemory params inp)).2 := by
  rw [argon2AccessTrace_of_m8 params hp hl hs inp]
  have hlen := traceSegment_slice_pos_length params hs 1 rfl (initMemory params inp)
  rw [List.append_assoc, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

private theorem argon2AccessTrace_take3_of_m8 (params : Argon2Params)
    (hp : params.passes = 1) (hl : params.lanes = 1) (hs : params.segmentLength = 2)
    (inp : Argon2Input) :
    let seg1 := traceSegment params 0 1 0 (initMemory params inp)
    (argon2AccessTrace params inp).take 3 =
      seg1.2 ++ ((traceSegment params 0 2 0 seg1.1).2).take 1 := by
  dsimp only
  rw [argon2AccessTrace_of_m8 params hp hl hs inp]
  set seg1 := traceSegment params 0 1 0 (initMemory params inp)
  have hlen1 : seg1.2.length = 2 :=
    traceSegment_slice_pos_length params hs 1 rfl (initMemory params inp)
  have hlen2 : (traceSegment params 0 2 0 seg1.1).2.length = 2 :=
    traceSegment_slice_pos_length params hs 2 rfl seg1.1
  have hle : 3 ≤ (seg1.2 ++ (traceSegment params 0 2 0 seg1.1).2).length := by
    rw [List.length_append, hlen1, hlen2]
    omega
  rw [List.take_append_of_le_length hle, List.take_append, hlen1,
    List.take_of_length_le (by omega)]

private def argon2TagAndTraceCoords (params : Argon2Params) (input : Argon2Input) :
    List Byte × List (List ℕ) :=
  let run := tracePassesLoop params params.passes 0 (initMemory params input)
  (hPrime params.tagLen (finalBlock params run.1).toBytes, run.2.map accessCoords)

private theorem argon2TagAndTraceCoords_eq (params : Argon2Params) (input : Argon2Input) :
    argon2TagAndTraceCoords params input =
      (argon2 params input, (argon2AccessTrace params input).map accessCoords) := by
  simp only [argon2TagAndTraceCoords, argon2, argon2AccessTrace, fillMemory_eq_trace]

private def pwd1 : List Byte := [0x70, 0x61, 0x73, 0x73, 0x77, 0x6f, 0x72, 0x64]
private def pwd2 : List Byte := [0x70, 0x61, 0x73, 0x73, 0x77, 0x6f, 0x72, 0x65]
private def salt1 : List Byte := [0x73, 0x61, 0x6c, 0x74, 0x73, 0x61, 0x6c, 0x74]
private def salt2 : List Byte := [0x73, 0x61, 0x6c, 0x74, 0x73, 0x61, 0x6c, 0x75]
private def sec1 : List Byte := [0x73, 0x65, 0x63, 0x72, 0x65, 0x74]
private def sec2 : List Byte := [0x73, 0x65, 0x63, 0x72, 0x65, 0x75]
private def ad1 : List Byte := [0x61, 0x73, 0x73, 0x6f, 0x63]
private def ad2 : List Byte := [0x61, 0x73, 0x73, 0x6f, 0x64]

private def inpPwd1 : Argon2Input := { password := pwd1, salt := salt1 }
private def inpPwd2 : Argon2Input := { password := pwd2, salt := salt1 }
private def inpSalt2 : Argon2Input := { password := pwd1, salt := salt2 }
private def inpSec1 : Argon2Input := { password := pwd1, salt := salt1, secret := sec1 }
private def inpSec2 : Argon2Input := { password := pwd1, salt := salt1, secret := sec2 }
private def inpAd1 : Argon2Input := { password := pwd1, salt := salt1, associatedData := ad1 }
private def inpAd2 : Argon2Input := { password := pwd1, salt := salt1, associatedData := ad2 }

private def params1d : Argon2Params :=
  { lanes := 1, tagLen := 32, memKiB := 8, passes := 1, variant := .argon2d }

private def params1i : Argon2Params :=
  { lanes := 1, tagLen := 32, memKiB := 8, passes := 1, variant := .argon2i }

private def params1id : Argon2Params :=
  { lanes := 1, tagLen := 32, memKiB := 8, passes := 1, variant := .argon2id }

private def params1idM12 : Argon2Params :=
  { lanes := 1, tagLen := 32, memKiB := 12, passes := 1, variant := .argon2id }

private def params1dT2 : Argon2Params :=
  { lanes := 1, tagLen := 32, memKiB := 8, passes := 2, variant := .argon2d }

private def params1dV10 : Argon2Params :=
  { lanes := 1, tagLen := 32, memKiB := 8, passes := 1, version := 0x10, variant := .argon2d }

private def paramsMulti : Argon2Params :=
  { lanes := 4, tagLen := 32, memKiB := 32, passes := 2, variant := .argon2id }

/-! ### 1. RFC 9106 Sections 3.5–3.6 low-level mixing checkpoints -/

private def sampleRowIn : Row16 :=
  mkRow16 (fun i => (0x0102030405060708 * (i + 1) + 0x1111111100000000 * i) % 0x10000000000000000)
    0

private def expectedRoundPOut : Row16 :=
  ⟨0xe9b22f22f4cb1748, 0x18159a76286eaff4, 0x96be0c0f8af92ec3, 0x5e3575bd6a26b42e,
   0x1b251d6322f2a653, 0x4049a949ee69b871, 0x930ab50404d2ca61, 0x3dbcf59ed28fd12a,
   0x068908ac32b498d9, 0xe99400a4e921013f, 0xe7e79f1f5294890c, 0x149ea0fbf31fa401,
   0x9fd977f3af393893, 0x80ed69f606faae6b, 0x4ca503167447448a, 0x8367f5ea497d7540⟩

private def blkX : Block :=
  mkBlock (fun i => Nat.xor (0x0101010101010101 * (i + 1)) (i * 0x200000000) % 0x10000000000000000)

private def blkY : Block :=
  mkBlock (fun i => (0x0f1e2d3c4b5a6978 * (i + 3) + 0x0000000100000007 * i) % 0x10000000000000000)

private def expectedCompressG : Block :=
  ⟨⟨0x49736fe44c3475c5, 0x48f33d4be983cced, 0x9bacb99fc46def1b, 0xee398ad4924d028f,
    0xe773e65dba5684ec, 0x3a43306d1759401f, 0xcc2194f555590a74, 0xc49d36384decf574,
    0xed888de087ec4ea1, 0x1127d609935436a9, 0xba0304836c9f0cde, 0x4719c89ae57bdfb2,
    0xd519088c48b4e272, 0xcb63d9fb52823812, 0x2d7b3f00ecf96f16, 0xd84d4e9ae8932ea3⟩,
   ⟨0x0ec04156d2439dff, 0x4140d242337f31d2, 0xb980af4325ef5c96, 0x4619aa787679f4b5,
    0x53f092ac67c56672, 0xfb8c53dc81b1c388, 0x260f8929813c88d2, 0x84ff602ae4d85915,
    0xe88d88c99a44e2ba, 0x77cf72721890b0fb, 0x905fbb4b97a265bc, 0xcb2c87a10f873055,
    0xc568f75c5b1f7fcb, 0x78a4e8c6d4531503, 0xa446bd174cae1794, 0xb58c45dfde85b5c7⟩,
   ⟨0xe827fda563bbeb28, 0x56069058a62459c8, 0x6335501bee5061bf, 0xdef8c074c5cea043,
    0x505f271778aee3f8, 0xa803abf36979e024, 0x02cc6a07ab92c893, 0xbf4f7e988c5fa61d,
    0x629ed8e689a9486b, 0xc27ecf4f307e22be, 0x929ff919d6bc0c28, 0x97582b3d34d4781e,
    0x835ea4343b6f74d7, 0xdede01f2422fbb4e, 0x3e94961b20fa7312, 0x9648cd1f452f449b⟩,
   ⟨0x07d7004c24775901, 0x4b02b27d6d120b0b, 0xf9bc5a03cbdcfefa, 0x9b44ab6074bcabbf,
    0x35d948937ae8588f, 0xbab4f3c449adbc68, 0x3e9630a4a53f54ce, 0xcd6e9c3766ab19ad,
    0x5f499414ee16f63e, 0x5bdb30f06c3eb704, 0xac7b1d324b68e5c1, 0xd3dd823be1535af9,
    0xa8ec90f95aaae5f1, 0xc9032f2fc23d92bf, 0xc1f4afb234632f30, 0x8c0f33e93449c450⟩,
   ⟨0x7dbb5e3e6d747fd1, 0x37142abf7ce609a6, 0x075653336375d84d, 0x9823934cdf42243d,
    0xce7c4eb74036bdce, 0xc0c1e6a55776d77d, 0x57cec7c2275b0738, 0x17269622c4fcc26c,
    0x899a5f2dbee5c7f3, 0x632d8d5f0a58d283, 0x211b774f93423eeb, 0x960fee660053fdda,
    0x96b74caae6a9192a, 0xac5aa5911acc28ba, 0x9ff43e711d90081c, 0xa5a79678b622c12c⟩,
   ⟨0x1647b82921c843b4, 0x0b61aefd6588998c, 0x4a2a92175b145727, 0x6a178db2a9b4619c,
    0x13c72fb1e92795fb, 0x78772bd361962929, 0xb95aeb4fec0d555d, 0x235e8861e9ba6d61,
    0xe1f72c9333b24840, 0xc2792283c52c8bc1, 0xbdf1a576f8c631c6, 0x0e435a1de1840e5b,
    0xb7cead98c20f2b91, 0xff3128ae2ca7255f, 0x07d1662fdc91907a, 0x0be0d4ffaea4a94d⟩,
   ⟨0xe3650d854734692a, 0x30b54de1cc00e592, 0x11a4f3b7b7a5ee51, 0x606042613ff90553,
    0x9f0860fe7b9c0f31, 0x445a1424bcee263c, 0xd435af61455ee5b6, 0x97a414bdf3ef93d8,
    0xfacea5482224ffb5, 0xd4bdb7f56580830a, 0x68698c2da6252e3f, 0x8d9ee543a8da09b5,
    0x0faee3f577466dad, 0x1ef0e10152333070, 0xff51b650d33b84bd, 0xc0bd4a5b8746706c⟩,
   ⟨0x1fd570e2add62dd5, 0x434f57656633113b, 0xff6894a301af232a, 0xeaedb6a3915d43e4,
    0x111a80b20cee41a9, 0xa9885075201c8874, 0x8b2bddaea55d8e6a, 0x5fd4f8b466f52bfb,
    0xbdb35fb94fc86c3e, 0xb5b64afb787cea7e, 0x47b70261210129aa, 0x05d5a2b81e872511,
    0x2911fa2050bf3576, 0xb152d1d7571b9256, 0x61d42cc26415262c, 0xcdb65fa3d9dbd3f3⟩⟩

/-- Spec-derived RFC 9106 Sections 3.5–3.6 checkpoints for `fBlaMka`, `gb`, `blake2bRoundP`, and
full 1024-byte `compressG` (including concrete non-zero symmetry `compressG X Y = compressG Y X`),
independently cross-checked against a Python RFC 9106 reference. -/
theorem rfc9106_blamka_gb_roundP_compressG_checkpoints :
    fBlaMka 0x0123456789abcdef 0xfedcba9876543210 = 0x7f44f06fcac319df ∧
    fBlaMka 0xffffffffffffffff 0xffffffffffffffff = 0xfffffffc00000000 ∧
    fBlaMka 0x0000000100000000 0x0000000200000000 = 0x0000000300000000 ∧
    gb 0x0123456789abcdef 0xfedcba9876543210 0x0f1e2d3c4b5a6978 0x8796a5b4c3d2e1f0 =
      ⟨0xcf91aecfafa873ea, 0x8eda3c2ee8387799, 0x55bdad4303820779, 0x2631c68056e0577a⟩ ∧
    blake2bRoundP sampleRowIn = expectedRoundPOut ∧
    compressG blkX blkY = expectedCompressG ∧
    compressG blkY blkX = expectedCompressG := by
  have h :
      fBlaMka 0x0123456789abcdef 0xfedcba9876543210 = 0x7f44f06fcac319df ∧
      fBlaMka 0xffffffffffffffff 0xffffffffffffffff = 0xfffffffc00000000 ∧
      fBlaMka 0x0000000100000000 0x0000000200000000 = 0x0000000300000000 ∧
      quadTuple
        (gb 0x0123456789abcdef 0xfedcba9876543210 0x0f1e2d3c4b5a6978 0x8796a5b4c3d2e1f0) =
        quadTuple
          ⟨0xcf91aecfafa873ea, 0x8eda3c2ee8387799, 0x55bdad4303820779, 0x2631c68056e0577a⟩ ∧
      rowWords (blake2bRoundP sampleRowIn) = rowWords expectedRoundPOut ∧
      blockWords (compressG blkX blkY) = blockWords expectedCompressG ∧
      blockWords (blockXor blkY blkX) = blockWords (blockXor blkX blkY) := by decide +kernel
  have hG : compressG blkX blkY = expectedCompressG := blockWords_inj h.2.2.2.2.2.1
  have hSym : compressG blkY blkX = expectedCompressG := by
    have hxor : blockXor blkY blkX = blockXor blkX blkY := blockWords_inj h.2.2.2.2.2.2
    rw [← hG]
    unfold compressG
    rw [hxor]
  exact ⟨h.1, h.2.1, h.2.2.1, quadTuple_inj h.2.2.2.1, rowWords_inj h.2.2.2.2.1, hG, hSym⟩

/-! ### 2. RFC 9106 Sections 3.2 & 3.4 initial blocks, indexing, and `nextAddresses` -/

private def h0Argon2id1 : List Byte := [
  0x25, 0x57, 0x01, 0x26, 0xf2, 0x0c, 0xfd, 0x17,
  0xa1, 0xd9, 0xd0, 0x75, 0x07, 0xab, 0x2e, 0xa6,
  0x60, 0xea, 0x40, 0x7f, 0x2c, 0x41, 0x9d, 0x3e,
  0x76, 0x3a, 0x9f, 0x49, 0xac, 0x35, 0xa3, 0x0b,
  0xdd, 0x20, 0x62, 0xee, 0xad, 0x81, 0xf4, 0xd5,
  0x15, 0x11, 0xc0, 0x01, 0x84, 0x05, 0x13, 0x04,
  0xc5, 0xed, 0x63, 0x03, 0xd2, 0xa8, 0x33, 0xe7,
  0xd5, 0xd2, 0x37, 0xa0, 0x94, 0x8b, 0x47, 0x9b
]

/-- Spec-derived RFC 9106 Section 3.2 `initialHash` and `initialBlock` checkpoints (`lane = 0`,
`blockIdx = 0` vs `1`), verifying exact 64-bit words and little-endian byte prefixes. -/
theorem rfc9106_initialBlock_checkpoints :
    initialHash params1id inpPwd1 = h0Argon2id1 ∧
    let b0 := initialBlock h0Argon2id1 0 0
    let b1 := initialBlock h0Argon2id1 0 1
    b0.getWordNat 0 = 0x4813830b794243c1 ∧
    b0.getWordNat 1 = 0x7017ee2b96826b5c ∧
    b0.getWordNat 63 = 0x0dbec5b36431455d ∧
    b0.getWordNat 127 = 0x6b9bda2d22ac868e ∧
    b0.toBytes.take 16 =
      [0xc1, 0x43, 0x42, 0x79, 0x0b, 0x83, 0x13, 0x48,
       0x5c, 0x6b, 0x82, 0x96, 0x2b, 0xee, 0x17, 0x70] ∧
    b1.getWordNat 0 = 0xdedfe4318c128d6b ∧
    b1.getWordNat 1 = 0x68aebb3070ac50ca ∧
    b1.getWordNat 63 = 0x8aa21d64ec035cfe ∧
    b1.getWordNat 127 = 0x49ee9266aa924d31 ∧
    b1.toBytes.take 16 =
      [0x6b, 0x8d, 0x12, 0x8c, 0x31, 0xe4, 0xdf, 0xde,
       0xca, 0x50, 0xac, 0x70, 0x30, 0xbb, 0xae, 0x68] ∧
    b0 ≠ b1 := by
  have hh0 : initialHash params1id inpPwd1 = h0Argon2id1 := by decide +kernel
  have hb0 :
      let b0 := initialBlock h0Argon2id1 0 0
      b0.getWordNat 0 = 0x4813830b794243c1 ∧
      b0.getWordNat 1 = 0x7017ee2b96826b5c ∧
      b0.getWordNat 63 = 0x0dbec5b36431455d ∧
      b0.getWordNat 127 = 0x6b9bda2d22ac868e ∧
      b0.toBytes.take 16 =
        [0xc1, 0x43, 0x42, 0x79, 0x0b, 0x83, 0x13, 0x48,
         0x5c, 0x6b, 0x82, 0x96, 0x2b, 0xee, 0x17, 0x70] := by decide +kernel
  have hb1 :
      let b1 := initialBlock h0Argon2id1 0 1
      b1.getWordNat 0 = 0xdedfe4318c128d6b ∧
      b1.getWordNat 1 = 0x68aebb3070ac50ca ∧
      b1.getWordNat 63 = 0x8aa21d64ec035cfe ∧
      b1.getWordNat 127 = 0x49ee9266aa924d31 ∧
      b1.toBytes.take 16 =
        [0x6b, 0x8d, 0x12, 0x8c, 0x31, 0xe4, 0xdf, 0xde,
         0xca, 0x50, 0xac, 0x70, 0x30, 0xbb, 0xae, 0x68] := by decide +kernel
  exact ⟨hh0, hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2.1, hb0.2.2.2.2,
    hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2,
    block_ne_of_word0_ne hb0.1 hb1.1 (by decide)⟩

/-- Spec-derived RFC 9106 Section 3.4 checkpoints for `refAreaSize` (all 8 branches), `refStartPos`
(pass 0 and pass 1 slices 0–3), `mapIndices` (lane override, cross-lane/same-lane, non-uniform
`j1` extremes, and pass-1 wrap-around), and `nextAddresses` counter/variant separation. -/
theorem rfc9106_indexing_and_nextAddresses_checkpoints :
    refAreaSize paramsMulti 0 0 true 2 = 1 ∧
    refAreaSize paramsMulti 0 1 true 0 = 1 ∧
    refAreaSize paramsMulti 0 1 true 1 = 2 ∧
    refAreaSize paramsMulti 0 1 false 0 = 1 ∧
    refAreaSize paramsMulti 0 1 false 1 = 2 ∧
    refAreaSize paramsMulti 1 2 true 1 = 6 ∧
    refAreaSize paramsMulti 1 2 false 0 = 5 ∧
    refAreaSize paramsMulti 1 2 false 1 = 6 ∧
    refStartPos paramsMulti 0 0 = 0 ∧
    refStartPos paramsMulti 0 2 = 0 ∧
    refStartPos paramsMulti 1 0 = 2 ∧
    refStartPos paramsMulti 1 1 = 4 ∧
    refStartPos paramsMulti 1 2 = 6 ∧
    refStartPos paramsMulti 1 3 = 0 ∧
    mapIndices paramsMulti 0 0 2 2 0 3 = ⟨2, 0⟩ ∧
    mapIndices paramsMulti 0 2 1 1 0 3 = ⟨3, 3⟩ ∧
    mapIndices paramsMulti 0 2 1 1 0xffffffff 3 = ⟨3, 0⟩ ∧
    mapIndices paramsMulti 0 2 1 1 0x80000000 5 = ⟨1, 2⟩ ∧
    mapIndices paramsMulti 1 1 0 1 0x12345678 2 = ⟨2, 1⟩ ∧
    mapIndices paramsMulti 1 3 3 0 0xabcdef01 7 = ⟨3, 2⟩ ∧
    (let naI1 := nextAddresses params1i 0 0 1 1
     let naI2 := nextAddresses params1i 0 0 1 2
     let naId1 := nextAddresses params1id 0 0 1 1
     naI1.getWordNat 0 = 0x9c07409abb95536c ∧
     naI1.getWordNat 1 = 0x4564000864d73c02 ∧
     naI1.getWordNat 127 = 0xd84068b8ad4fee10 ∧
     naI2.getWordNat 0 = 0x6aea985a5ccbe85f ∧
     naI2.getWordNat 1 = 0x8a67093cb20825d3 ∧
     naI2.getWordNat 127 = 0x14a632911adb007a ∧
     naId1.getWordNat 0 = 0x0f71e00bd5d76577 ∧
     naId1.getWordNat 1 = 0xc6894b6c4c5c25e7 ∧
     naId1.getWordNat 127 = 0x08902241461f30b6 ∧
     naI1 ≠ naI2 ∧ naI1 ≠ naId1) := by
  have hidx :
      refAreaSize paramsMulti 0 0 true 2 = 1 ∧
      refAreaSize paramsMulti 0 1 true 0 = 1 ∧
      refAreaSize paramsMulti 0 1 true 1 = 2 ∧
      refAreaSize paramsMulti 0 1 false 0 = 1 ∧
      refAreaSize paramsMulti 0 1 false 1 = 2 ∧
      refAreaSize paramsMulti 1 2 true 1 = 6 ∧
      refAreaSize paramsMulti 1 2 false 0 = 5 ∧
      refAreaSize paramsMulti 1 2 false 1 = 6 ∧
      refStartPos paramsMulti 0 0 = 0 ∧
      refStartPos paramsMulti 0 2 = 0 ∧
      refStartPos paramsMulti 1 0 = 2 ∧
      refStartPos paramsMulti 1 1 = 4 ∧
      refStartPos paramsMulti 1 2 = 6 ∧
      refStartPos paramsMulti 1 3 = 0 ∧
      refCoords (mapIndices paramsMulti 0 0 2 2 0 3) = refCoords ⟨2, 0⟩ ∧
      refCoords (mapIndices paramsMulti 0 2 1 1 0 3) = refCoords ⟨3, 3⟩ ∧
      refCoords (mapIndices paramsMulti 0 2 1 1 0xffffffff 3) = refCoords ⟨3, 0⟩ ∧
      refCoords (mapIndices paramsMulti 0 2 1 1 0x80000000 5) = refCoords ⟨1, 2⟩ ∧
      refCoords (mapIndices paramsMulti 1 1 0 1 0x12345678 2) = refCoords ⟨2, 1⟩ ∧
      refCoords (mapIndices paramsMulti 1 3 3 0 0xabcdef01 7) = refCoords ⟨3, 2⟩ := by
    decide +kernel
  have hnaI1 : sampleBlockWords (nextAddresses params1i 0 0 1 1) =
      (0x9c07409abb95536c, 0x4564000864d73c02, 0xd84068b8ad4fee10) := by decide +kernel
  have hnaI2 : sampleBlockWords (nextAddresses params1i 0 0 1 2) =
      (0x6aea985a5ccbe85f, 0x8a67093cb20825d3, 0x14a632911adb007a) := by decide +kernel
  have hnaId1 : sampleBlockWords (nextAddresses params1id 0 0 1 1) =
      (0x0f71e00bd5d76577, 0xc6894b6c4c5c25e7, 0x08902241461f30b6) := by decide +kernel
  simp only [sampleBlockWords, Prod.mk.injEq] at hnaI1 hnaI2 hnaId1
  exact ⟨hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2.1, hidx.2.2.2.2.1, hidx.2.2.2.2.2.1,
    hidx.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.2.1,
    hidx.2.2.2.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.2.2.2.2.1,
    hidx.2.2.2.2.2.2.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    refCoords_inj hidx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    refCoords_inj hidx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    refCoords_inj hidx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    refCoords_inj hidx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    refCoords_inj hidx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    refCoords_inj hidx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hnaI1.1, hnaI1.2.1, hnaI1.2.2, hnaI2.1, hnaI2.2.1, hnaI2.2.2,
    hnaId1.1, hnaId1.2.1, hnaId1.2.2,
    block_ne_of_word0_ne hnaI1.1 hnaI2.1 (by decide),
    block_ne_of_word0_ne hnaI1.1 hnaId1.1 (by decide)⟩

/-! ### 3. Concrete side-channel access-trace verification (`p = 1, m = 8, t = 1, T = 32`) -/

private def expectedTrace1i : List AccessEvent := [
  mkEvent 0 1 0 0 0 0, mkEvent 0 1 0 1 0 1,
  mkEvent 0 2 0 0 0 1, mkEvent 0 2 0 1 0 3,
  mkEvent 0 3 0 0 0 3, mkEvent 0 3 0 1 0 3
]

private def expectedTrace1dPwd1 : List AccessEvent := [
  mkEvent 0 1 0 0 0 0, mkEvent 0 1 0 1 0 0,
  mkEvent 0 2 0 0 0 2, mkEvent 0 2 0 1 0 1,
  mkEvent 0 3 0 0 0 1, mkEvent 0 3 0 1 0 5
]

private def expectedTrace1dPwd2Slice1 : List AccessEvent := [
  mkEvent 0 1 0 0 0 0, mkEvent 0 1 0 1 0 1
]

private def expectedTrace1idPwd1 : List AccessEvent := [
  mkEvent 0 1 0 0 0 0, mkEvent 0 1 0 1 0 1,
  mkEvent 0 2 0 0 0 2, mkEvent 0 2 0 1 0 2,
  mkEvent 0 3 0 0 0 0, mkEvent 0 3 0 1 0 4
]

private def expectedTrace1idPwd2Prefix : List AccessEvent := [
  mkEvent 0 1 0 0 0 0, mkEvent 0 1 0 1 0 1,
  mkEvent 0 2 0 0 0 1
]

private def tag1d : List Byte := [
  0x97, 0x10, 0x12, 0x3b, 0xcc, 0x9e, 0xff, 0x90,
  0x40, 0x68, 0x6d, 0x8b, 0xe8, 0x79, 0x91, 0xa2,
  0x26, 0xe8, 0x8a, 0x22, 0x42, 0x71, 0xef, 0x01,
  0x0c, 0x15, 0xbe, 0x30, 0x04, 0x74, 0x22, 0xa5
]

private def tag1iPwd1 : List Byte := [
  0xd2, 0xb3, 0xa6, 0x35, 0x82, 0x78, 0xa6, 0xe2,
  0x56, 0x60, 0x04, 0x83, 0x6c, 0x72, 0x98, 0x09,
  0x84, 0x25, 0x18, 0x93, 0x40, 0x16, 0x1a, 0x20,
  0x0f, 0x2d, 0x91, 0x52, 0xe9, 0xb1, 0xc4, 0x64
]

private def tag1iPwd2 : List Byte := [
  0xd0, 0x8a, 0xa3, 0x31, 0x96, 0x69, 0x25, 0x64,
  0xda, 0x9f, 0x13, 0xd6, 0xdf, 0x0a, 0x85, 0xcc,
  0x31, 0x30, 0x8e, 0x31, 0xb6, 0x1f, 0xed, 0x6a,
  0xc7, 0xbd, 0x91, 0x6b, 0x5d, 0xa6, 0x42, 0xd3
]

private def tag1idPwd1 : List Byte := [
  0x78, 0xf1, 0xd7, 0xea, 0xd7, 0xa9, 0x5d, 0x6b,
  0xac, 0x7f, 0xa6, 0xfa, 0x30, 0x7f, 0x53, 0x27,
  0xe4, 0x95, 0x1a, 0xd7, 0x9d, 0xdd, 0x1f, 0xc5,
  0xb4, 0x29, 0x31, 0xab, 0xf5, 0xf9, 0x51, 0x5a
]

/-- Concrete `Argon2i` side-channel data-independence check (`p = 1, m = 8, t = 1, T = 32`,
`K = []`, `X = []`): 1-bit-flipped passwords `"password"` and `"passwore"` produce identical
6-event `argon2AccessTrace`s equal to `argon2DataIndependentTrace`, while producing distinct
OpenSSL-verified 32-byte tags. -/
theorem rfc9106_argon2i_accessTrace_dataIndependent :
    params1i.Valid ∧
    argon2AccessTrace params1i inpPwd1 = expectedTrace1i ∧
    argon2AccessTrace params1i inpPwd1 = argon2AccessTrace params1i inpPwd2 ∧
    argon2AccessTrace params1i inpPwd1 = argon2DataIndependentTrace params1i ∧
    argon2 params1i inpPwd1 = tag1iPwd1 ∧
    argon2 params1i inpPwd2 = tag1iPwd2 ∧
    argon2 params1i inpPwd1 ≠ argon2 params1i inpPwd2 := by
  have hval : params1i.Valid := by decide
  have htraces :
      (argon2DataIndependentTrace params1i).map accessCoords = expectedTrace1i.map accessCoords ∧
      (argon2AccessTrace params1i inpPwd1).map accessCoords = expectedTrace1i.map accessCoords ∧
      (argon2AccessTrace params1i inpPwd2).map accessCoords = expectedTrace1i.map accessCoords := by
    decide +kernel
  have hdit : argon2DataIndependentTrace params1i = expectedTrace1i :=
    trace_eq_of_map_accessCoords htraces.1
  have htr1 : argon2AccessTrace params1i inpPwd1 = expectedTrace1i :=
    trace_eq_of_map_accessCoords htraces.2.1
  have htr2 : argon2AccessTrace params1i inpPwd2 = expectedTrace1i :=
    trace_eq_of_map_accessCoords htraces.2.2
  have htag1 : argon2 params1i inpPwd1 = tag1iPwd1 := by decide +kernel
  have htag2 : argon2 params1i inpPwd2 = tag1iPwd2 := by decide +kernel
  have hne : tag1iPwd1 ≠ tag1iPwd2 := by decide
  refine ⟨hval, htr1, htr1.trans htr2.symm, htr1.trans hdit.symm, htag1, htag2, ?_⟩
  rw [htag1, htag2]
  exact hne

/-- Concrete `Argon2d` data-dependent access-trace divergence (`p = 1, m = 8, t = 1, T = 32`,
`K = []`, `X = []`): `"password"` vs `"passwore"` immediately diverge on pass 0 slice 1 `idx = 1`
(accessing column `0` vs column `1`), alongside the OpenSSL-verified 32-byte `Argon2d` tag. -/
theorem rfc9106_argon2d_accessTrace_dataDependent :
    params1d.Valid ∧
    argon2AccessTrace params1d inpPwd1 = expectedTrace1dPwd1 ∧
    (argon2AccessTrace params1d inpPwd2).take 2 = expectedTrace1dPwd2Slice1 ∧
    argon2AccessTrace params1d inpPwd1 ≠ argon2AccessTrace params1d inpPwd2 ∧
    argon2 params1d inpPwd1 = tag1d := by
  have hval : params1d.Valid := by decide
  have h1 :
      argon2TagAndTraceCoords params1d inpPwd1 =
        (tag1d, expectedTrace1dPwd1.map accessCoords) := by decide +kernel
  rw [argon2TagAndTraceCoords_eq] at h1
  have htag : argon2 params1d inpPwd1 = tag1d := congrArg Prod.fst h1
  have htr1 : argon2AccessTrace params1d inpPwd1 = expectedTrace1dPwd1 :=
    trace_eq_of_map_accessCoords (congrArg Prod.snd h1)
  have htr2C :
      ((traceSegment params1d 0 1 0 (initMemory params1d inpPwd2)).2).map accessCoords =
        expectedTrace1dPwd2Slice1.map accessCoords := by decide +kernel
  have htr2 : (argon2AccessTrace params1d inpPwd2).take 2 = expectedTrace1dPwd2Slice1 := by
    rw [argon2AccessTrace_take2_of_m8 params1d rfl rfl rfl inpPwd2]
    exact trace_eq_of_map_accessCoords htr2C
  have hne :
      (expectedTrace1dPwd1.take 2).map accessCoords ≠
        expectedTrace1dPwd2Slice1.map accessCoords := by decide
  refine ⟨hval, htr1, htr2, ?_, htag⟩
  intro heq
  have htake := congrArg (List.take 2) heq
  rw [htr1, htr2] at htake
  exact hne (congrArg (List.map accessCoords) htake)

/-- Concrete `Argon2id` `isDataIndependent` flags and `m = 12` `stepRefTarget` transition check:
pass 0 slices 0–1 are data-independent (verified at slice 0 `idx = 2` where `blkX` and `blkY`
both resolve to `dataIndependentRefTarget = ⟨0, 0⟩`), while pass 0 slice 2 switches to
data-dependent addressing (`blkX ↦ ⟨0, 4⟩`, `blkY ↦ ⟨0, 1⟩`). -/
theorem rfc9106_argon2id_stepRefTarget_switch :
    params1idM12.Valid ∧
    isDataIndependent .argon2id 0 0 = true ∧
    isDataIndependent .argon2id 0 1 = true ∧
    isDataIndependent .argon2id 0 2 = false ∧
    isDataIndependent .argon2id 0 3 = false ∧
    isDataIndependent .argon2id 1 0 = false ∧
    stepRefTarget params1idM12 0 0 0 2 blkX = dataIndependentRefTarget params1idM12 0 0 0 2 ∧
    stepRefTarget params1idM12 0 0 0 2 blkY = dataIndependentRefTarget params1idM12 0 0 0 2 ∧
    dataIndependentRefTarget params1idM12 0 0 0 2 = ⟨0, 0⟩ ∧
    stepRefTarget params1idM12 0 2 0 0 blkX = ⟨0, 4⟩ ∧
    stepRefTarget params1idM12 0 2 0 0 blkY = ⟨0, 1⟩ := by
  have hflags :
      params1idM12.Valid ∧
      isDataIndependent .argon2id 0 0 = true ∧
      isDataIndependent .argon2id 0 1 = true ∧
      isDataIndependent .argon2id 0 2 = false ∧
      isDataIndependent .argon2id 0 3 = false ∧
      isDataIndependent .argon2id 1 0 = false := by decide
  have hm12 :
      refCoords (dataIndependentRefTarget params1idM12 0 0 0 2) = refCoords ⟨0, 0⟩ ∧
      refCoords (stepRefTarget params1idM12 0 2 0 0 blkX) = refCoords ⟨0, 4⟩ ∧
      refCoords (stepRefTarget params1idM12 0 2 0 0 blkY) = refCoords ⟨0, 1⟩ := by
    decide +kernel
  exact ⟨hflags.1, hflags.2.1, hflags.2.2.1, hflags.2.2.2.1, hflags.2.2.2.2.1, hflags.2.2.2.2.2,
    stepRefTarget_of_isDataIndependent hflags.2.1 blkX,
    stepRefTarget_of_isDataIndependent hflags.2.1 blkY,
    refCoords_inj hm12.1, refCoords_inj hm12.2.1, refCoords_inj hm12.2.2⟩

/-- Concrete `Argon2id` hybrid access-trace check (`p = 1, m = 8, t = 1, T = 32`, `K = []`,
`X = []`): the first-half trace (pass 0 slices 0–1) matches `argon2DataIndependentTrace` and
`Argon2i` identically across `"password"` and `"passwore"`, while pass 0 slice 2 `idx = 0`
immediately diverges (`col = 2` vs `col = 1`). Also verifies the OpenSSL/cryptography 32-byte tag
for `"password"`. -/
theorem rfc9106_argon2id_hybrid_trace_switch :
    params1id.Valid ∧
    argon2AccessTrace params1id inpPwd1 = expectedTrace1idPwd1 ∧
    (argon2AccessTrace params1id inpPwd2).take 3 = expectedTrace1idPwd2Prefix ∧
    (argon2AccessTrace params1id inpPwd1).take 2 = (argon2AccessTrace params1id inpPwd2).take 2 ∧
    (argon2AccessTrace params1id inpPwd1).take 2 = (argon2DataIndependentTrace params1id).take 2 ∧
    (argon2AccessTrace params1id inpPwd1).take 2 = (argon2AccessTrace params1i inpPwd1).take 2 ∧
    ((argon2AccessTrace params1id inpPwd1).drop 2).take 1 ≠
      ((argon2AccessTrace params1id inpPwd2).drop 2).take 1 ∧
    argon2 params1id inpPwd1 = tag1idPwd1 := by
  have hval : params1id.Valid := by decide
  have h1 :
      argon2TagAndTraceCoords params1id inpPwd1 =
        (tag1idPwd1, expectedTrace1idPwd1.map accessCoords) := by decide +kernel
  rw [argon2TagAndTraceCoords_eq] at h1
  have htag1 : argon2 params1id inpPwd1 = tag1idPwd1 := congrArg Prod.fst h1
  have htr1 : argon2AccessTrace params1id inpPwd1 = expectedTrace1idPwd1 :=
    trace_eq_of_map_accessCoords (congrArg Prod.snd h1)
  have htr2C :
      (let seg1 := traceSegment params1id 0 1 0 (initMemory params1id inpPwd2)
       (seg1.2 ++ ((traceSegment params1id 0 2 0 seg1.1).2).take 1).map accessCoords) =
        expectedTrace1idPwd2Prefix.map accessCoords := by decide +kernel
  have htr2 : (argon2AccessTrace params1id inpPwd2).take 3 = expectedTrace1idPwd2Prefix := by
    rw [argon2AccessTrace_take3_of_m8 params1id rfl rfl rfl inpPwd2]
    exact trace_eq_of_map_accessCoords htr2C
  have htr2_2 :
      (argon2AccessTrace params1id inpPwd2).take 2 = expectedTrace1idPwd2Prefix.take 2 := by
    have h := congrArg (List.take 2) htr2
    rw [List.take_take] at h
    exact h
  have hditC :
      ((argon2DataIndependentTrace params1id).take 2).map accessCoords =
        (expectedTrace1idPwd1.take 2).map accessCoords := by decide +kernel
  have hdit : (argon2DataIndependentTrace params1id).take 2 = expectedTrace1idPwd1.take 2 :=
    trace_eq_of_map_accessCoords hditC
  have htrI := rfc9106_argon2i_accessTrace_dataIndependent.2.1
  have hslice2Ne :
      ((expectedTrace1idPwd1.drop 2).take 1).map accessCoords ≠
        (expectedTrace1idPwd2Prefix.drop 2).map accessCoords := by decide
  refine ⟨hval, htr1, htr2, ?_, ?_, ?_, ?_, htag1⟩
  · rw [htr1, htr2_2]
    rfl
  · rw [htr1, hdit]
  · rw [htr1, htrI]
    rfl
  · intro heq
    have hdrop2 : ((argon2AccessTrace params1id inpPwd2).drop 2).take 1 =
        expectedTrace1idPwd2Prefix.drop 2 := by
      have h := congrArg (List.drop 2) htr2
      rw [List.drop_take] at h
      exact h
    rw [htr1, hdrop2] at heq
    exact hslice2Ne (congrArg (List.map accessCoords) heq)

/-! ### 4. Multi-pass `t = 2` XOR-overwrite, version `0x10` vs `0x13`, and tamper checks -/

private def tag1dT2 : List Byte := [
  0xd8, 0x6b, 0xe9, 0x45, 0x7e, 0xe2, 0xd6, 0x94,
  0xe5, 0x75, 0x21, 0x3a, 0x3c, 0x77, 0xe7, 0x8b,
  0xc3, 0xe5, 0x5c, 0x8f, 0x2c, 0xde, 0x3d, 0x21,
  0x29, 0x46, 0xa7, 0x1e, 0x4e, 0x24, 0x18, 0x9d
]

private def tag1dV10 : List Byte := [
  0x70, 0x4a, 0xa5, 0x7c, 0x30, 0x3b, 0x0d, 0xe2,
  0x6a, 0x7d, 0xb8, 0xf4, 0xe6, 0x25, 0x9f, 0xdd,
  0x06, 0xa4, 0xbf, 0x89, 0x50, 0x9e, 0x3a, 0x1a,
  0x9e, 0xf8, 0x29, 0xab, 0x6e, 0xa4, 0xf8, 0x3d
]

private def tag1dSalt2 : List Byte := [
  0x32, 0xff, 0x38, 0x1c, 0x77, 0x24, 0xf0, 0x47,
  0xca, 0xfc, 0x49, 0xff, 0x36, 0x36, 0xf1, 0x80,
  0x58, 0xe3, 0x9f, 0x2f, 0x89, 0x67, 0xfa, 0xe1,
  0x9a, 0xb2, 0x82, 0x86, 0x1c, 0x1c, 0x85, 0xef
]

/-- Multi-pass `t = 2` `Argon2d` verification (`p = 1, m = 8, t = 2, T = 32`, `K = []`, `X = []`):
matches the OpenSSL 3.6.5 32-byte tag (distinct from `t = 1`) and directly witnesses the RFC 9106
v0x13 XOR-overwrite rule at `(pass = 1, slice = 0, lane = 0, idx = 0)`, where `B[0][0]` becomes
`old ⊕ G(B[0][7], B[0][6])` rather than overwriting with `G(B[0][7], B[0][6])`. -/
theorem rfc9106_multipass_t2_xor_overwrite :
    params1dT2.Valid ∧
    argon2 params1dT2 inpPwd1 = tag1dT2 ∧
    argon2 params1dT2 inpPwd1 ≠ argon2 params1d inpPwd1 ∧
    let mem0 := fillPass params1dT2 0 (initMemory params1dT2 inpPwd1)
    let mem1 := fillSegment params1dT2 1 0 0 mem0
    let oldBlk0 := getBlock mem0 0 0
    let prevBlk := getBlock mem0 0 7
    let tgt := stepRefTarget params1dT2 1 0 0 0 prevBlk
    let comp := compressG prevBlk (getBlock mem0 tgt.lane tgt.col)
    let newBlk0 := getBlock mem1 0 0
    tgt = ⟨0, 6⟩ ∧
    oldBlk0.getWordNat 0 = 0xc90cf53fa26c7fa5 ∧
    comp.getWordNat 0 = 0xa0c22a18f8917e6a ∧
    newBlk0.getWordNat 0 = 0x69cedf275afd01cf ∧
    newBlk0 = blockXor oldBlk0 comp ∧
    newBlk0 ≠ comp := by
  have hval : params1dT2.Valid := by decide
  have hchk :
      (let mem0 := fillPass params1dT2 0 (initMemory params1dT2 inpPwd1)
       let mem1 := fillSegment params1dT2 1 0 0 mem0
       let oldBlk0 := getBlock mem0 0 0
       let prevBlk := getBlock mem0 0 7
       let tgt := stepRefTarget params1dT2 1 0 0 0 prevBlk
       let comp := compressG prevBlk (getBlock mem0 tgt.lane tgt.col)
       let newBlk0 := getBlock mem1 0 0
       let memFinal :=
         fillSegment params1dT2 1 3 0
           (fillSegment params1dT2 1 2 0
             (fillSegment params1dT2 1 1 0 mem1))
       let tag := hPrime params1dT2.tagLen (finalBlock params1dT2 memFinal).toBytes
       (tag, refCoords tgt, oldBlk0.getWordNat 0, comp.getWordNat 0, newBlk0.getWordNat 0,
         decide (blockWords newBlk0 = blockWords (blockXor oldBlk0 comp)))) =
        (tag1dT2, (0, 6), 0xc90cf53fa26c7fa5, 0xa0c22a18f8917e6a, 0x69cedf275afd01cf, true) := by
    decide +kernel
  have hmemFinal :
      fillMemory params1dT2 inpPwd1 =
        fillSegment params1dT2 1 3 0
          (fillSegment params1dT2 1 2 0
            (fillSegment params1dT2 1 1 0
              (fillSegment params1dT2 1 0 0
                (fillPass params1dT2 0 (initMemory params1dT2 inpPwd1))))) := by
    have hp : params1dT2.passes = 2 := rfl
    have hl : params1dT2.lanes = 1 := rfl
    simp only [fillMemory, hp, fillPassesLoop, fillPass, hl, fillSliceLoop, Nat.zero_add]
  dsimp only at hchk
  simp only [Prod.mk.injEq] at hchk
  rcases hchk with ⟨htag, htgt, hold0, hcomp0, hnew0, hxorB⟩
  have ht2 : argon2 params1dT2 inpPwd1 = tag1dT2 := by
    rw [argon2, hmemFinal]
    exact htag
  have hxor :
      let mem0 := fillPass params1dT2 0 (initMemory params1dT2 inpPwd1)
      let mem1 := fillSegment params1dT2 1 0 0 mem0
      let oldBlk0 := getBlock mem0 0 0
      let prevBlk := getBlock mem0 0 7
      let tgt := stepRefTarget params1dT2 1 0 0 0 prevBlk
      let comp := compressG prevBlk (getBlock mem0 tgt.lane tgt.col)
      let newBlk0 := getBlock mem1 0 0
      newBlk0 = blockXor oldBlk0 comp :=
    blockWords_inj (of_decide_eq_true hxorB)
  have ht1 := rfc9106_argon2d_accessTrace_dataDependent.2.2.2.2
  have hne : tag1dT2 ≠ tag1d := by decide
  refine ⟨hval, ht2, ?_, refCoords_inj htgt, hold0, hcomp0, hnew0, hxor,
    block_ne_of_word0_ne hnew0 hcomp0 (by decide)⟩
  rw [ht2, ht1]
  exact hne

/-- Version separation between `v = 0x10` and RFC 9106 `v = 0x13` (`p = 1, m = 8, t = 1, T = 32`):
`Argon2Params.Valid` rejects `v = 0x10`, while `initialHash` and `argon2` produce distinct outputs
matching OpenSSL 3.6.5 `ARGON2D` with `version = 0x10` vs `version = 0x13`. -/
theorem rfc9106_version_separation_v10_vs_v13 :
    ¬ params1dV10.Valid ∧
    initialHash params1dV10 inpPwd1 ≠ initialHash params1d inpPwd1 ∧
    argon2 params1dV10 inpPwd1 = tag1dV10 ∧
    argon2 params1dV10 inpPwd1 ≠ argon2 params1d inpPwd1 := by
  have hinv : ¬ params1dV10.Valid := by decide
  have hh0 : initialHash params1dV10 inpPwd1 ≠ initialHash params1d inpPwd1 := by decide +kernel
  have hv10 : argon2 params1dV10 inpPwd1 = tag1dV10 := by decide +kernel
  have hv13 := rfc9106_argon2d_accessTrace_dataDependent.2.2.2.2
  have hne : tag1dV10 ≠ tag1d := by decide
  refine ⟨hinv, hh0, hv10, ?_⟩
  rw [hv10, hv13]
  exact hne

/-- Concrete tamper separation on salt (`"saltsalt"` vs 1-bit flip `"saltsalu"`), secret key
(`[]` vs `"secret"` vs 1-bit flip `"secreu"`), and associated data (`[]` vs `"assoc"` vs 1-byte
tamper `"assod"`): verifies the full OpenSSL 3.6.5 32-byte `argon2` tag for a 1-bit salt flip
plus exact `initialHash` pre-hash separation across salt, secret key, and associated data. -/
theorem rfc9106_input_tamper_separation :
    argon2 params1d inpSalt2 = tag1dSalt2 ∧
    argon2 params1d inpSalt2 ≠ argon2 params1d inpPwd1 ∧
    initialHash params1d inpSalt2 ≠ initialHash params1d inpPwd1 ∧
    initialHash params1d inpSec1 ≠ initialHash params1d inpPwd1 ∧
    initialHash params1d inpSec1 ≠ initialHash params1d inpSec2 ∧
    initialHash params1d inpAd1 ≠ initialHash params1d inpPwd1 ∧
    initialHash params1d inpAd1 ≠ initialHash params1d inpAd2 := by
  have hbase := rfc9106_argon2d_accessTrace_dataDependent.2.2.2.2
  have hs2 : argon2 params1d inpSalt2 = tag1dSalt2 := by decide +kernel
  have hH0 :
      initialHash params1d inpSalt2 ≠ initialHash params1d inpPwd1 ∧
      initialHash params1d inpSec1 ≠ initialHash params1d inpPwd1 ∧
      initialHash params1d inpSec1 ≠ initialHash params1d inpSec2 ∧
      initialHash params1d inpAd1 ≠ initialHash params1d inpPwd1 ∧
      initialHash params1d inpAd1 ≠ initialHash params1d inpAd2 := by decide +kernel
  have hne : tag1dSalt2 ≠ tag1d := by decide
  refine ⟨hs2, ?_, hH0.1, hH0.2.1, hH0.2.2.1, hH0.2.2.2.1, hH0.2.2.2.2⟩
  rw [hs2, hbase]
  exact hne

end CslibFrontierTests.Crypto.Vectors.RFC9106Argon2Trace
