/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ByteString.Xor
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import CslibFrontier.Crypto.Protocols.Voting.SphinxOnion

/-!
# Kernel-verified Sphinx Onion Routing Test Vectors with Real `HMAC-SHA-256`

Pure-kernel (`decide` / `decide +kernel`, default `maxHeartbeats`) conformance test-vector suite
instantiating the canonical algebraic Sphinx onion routing definitions in
`CslibFrontier.Crypto.Protocols.Voting.SphinxOnion` (`SphinxSlot`, `SphinxHeader`, `SphinxPacket`,
`SphinxRoute`, `SphinxHopKey`, `shiftRight`, `shiftLeftPad`, `peelRouting`, `sphinxWrapHop`,
`sphinxPeelHop`, `extractHopSlot`, `verifyHopMac`, `wrapOnion`, `peelRoute`, `peelRouteSlots`,
`peelRouteVerifyMacs`) with:

* **Real FIPS 198-1 `Cslib.Crypto.HMAC.hmacSHA256`** (`macFn` authenticating the 4-byte big-endian
  header group element `α` concatenated with all `L` routing slots `(node ‖ nextMac)`),
* **Prime-order blinding group `ZMod 65537`** (`q = 2^16 + 1`, Fermat prime `F₄`) with non-trivial
  invertible per-hop blinding scalars `b₀ = 3`, `b₁ = 5`, `b₂ = 17` in `(ZMod 65537)ˣ`, and
* **Bitwise-XOR stream blinding (`XorBytes n`)** backed by canonical `Cslib.Crypto.xorFixedBytes`
  for 4-byte mix-node routing slots, 32-byte embedded next-hop MAC tags, and 16-byte payloads.

## Vector provenance

[DanezisGoldberg2009] does not publish a standalone hex test-vector appendix for algebraic Sphinx
headers instantiated with HMAC-SHA-256 and `ZMod 65537`. All vectors below are **spec-derived
Sphinx onion routing test vectors** ([DanezisGoldberg2009], Section 3; [NISTFIPS1981], Sections
2–4), with every intermediate blinded group element `α_i`, masked routing vector, 32-byte
HMAC-SHA-256 authentication tag, peeled payload, and recomputed tampered MAC tag independently
cross-checked byte-for-byte against Python `hmac` / `hashlib.sha256` prior to pure-kernel Lean
verification.

## Relationship to existing tests on `main`

`CslibFrontier.Crypto.Protocols.Voting.SphinxOnion` has **zero** dedicated test files under
`CslibFrontierTests/` on `main` (only two small inline `private example` sanity checks over
`ZMod 5` with a toy additive MAC `α + (r 0).node + (r 1).node` at the end of `SphinxOnion.lean`).
This suite introduces the first dedicated kernel-verified test-vector module for `SphinxOnion`,
exercising real 32-byte `Cslib.Crypto.HMAC.hmacSHA256` authentication, bitwise-XOR stream masking,
3-hop filler propagation, and 5 distinct adversarial tamper rejections with zero duplication.

## Coverage

1. **`shiftRight` / `shiftLeftPad` / `peelRouting` slot-shift invariants** on both `L = 3` and
   `L = 4` headers (exact slot placement, head insertion, tail drop, pad append, and
   `shiftLeftPad pad (shiftRight head r)` recovery).
2. **Real `HMAC-SHA-256` 3-hop `wrapOnion` and hop-by-hop `sphinxPeelHop` / `verifyHopMac`:**
   exact outer packet and intermediate hop-0, hop-1, and hop-2 blinded group elements `α_i`,
   masked routing slots (including Sphinx filler `padSlot` propagation), 32-byte `HMAC-SHA-256`
   header tags, masked payloads, `extractHopSlot` recovery (`"MIX0"`, `"MIX1"`, `"MIX2"`), and
   `verifyHopMac = true` at every hop.
3. **End-to-end 3-hop `peelRoute`, `peelRouteSlots`, and `peelRouteVerifyMacs`:** recovers the
   exact routing instructions `![hop0, hop1, hop2]`, final inner payload `"Sphinx-Vote-2026"`,
   initial group element `α_init = 8634`, destination header MAC, and `![true, true, true]`
   verification vector.
4. **Adversarial tamper and wrong-key rejection suite:**
   * 1-bit flip in hop-0 MAC tag (`verifyHopMac = false`,
     `peelRouteVerifyMacs = ![false, true, true]`),
   * 1-bit flip in group element `α₀` (`4660 → 4661`, breaking blinding at every hop and yielding
     `peelRouteVerifyMacs = ![false, false, false]`),
   * 1-bit flip in encrypted routing slot 1 `node` (fails hop-0 MAC and cascades into hop-1 slot 0,
     yielding `peelRouteVerifyMacs = ![false, false, true]`),
   * 1-bit flip in encrypted routing slot 1 `nextMac` (cascades across all three hops, yielding
     `peelRouteVerifyMacs = ![false, false, false]`),
   * Wrong hop key (`k₁` applied to hop 0 and 1-bit-flipped `macKey₀` at hop 0, both yielding
     `verifyHopMac = false`).
-/

-- This test module verifies the exported SphinxOnion & HMAC APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.SphinxOnionVectors

open Cslib.Crypto Cslib.Crypto.Protocols.Voting.SphinxOnion

/-! ### 1. Bitwise-XOR `AddCommGroup` on `FixedBytes n` and `HMAC-SHA-256` header MAC -/

/-- Fixed-length byte string equipped with componentwise bitwise XOR as its `AddCommGroup`
operation, modeling Sphinx's stream-cipher masking (`a ⊕ b`). -/
@[ext]
private structure XorBytes (n : ℕ) where
  bytes : FixedBytes n
deriving DecidableEq

private def ofBytes {n : ℕ} (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def mkXorBytes {n : ℕ} (xs : List Byte) : XorBytes n :=
  ⟨ofBytes xs⟩

private def mkKeyBytes (start : ℕ) : List Byte :=
  List.ofFn fun i : Fin 32 => Fin.ofNat 256 (start + i.val)

private def mkRamp {n : ℕ} (start : ℕ) : XorBytes n :=
  ⟨fun i => Fin.ofNat 256 (start + i.val)⟩

private def flipBit0 (b : Byte) : Byte :=
  ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩

private def flipXorByte0 {n : ℕ} (x : XorBytes n) : XorBytes n :=
  ⟨fun i => if i.val = 0 then flipBit0 (x.bytes i) else x.bytes i⟩

private instance {n : ℕ} : Zero (XorBytes n) :=
  ⟨⟨fun _ => 0⟩⟩

private instance {n : ℕ} : Add (XorBytes n) :=
  ⟨fun a b => ⟨xorFixedBytes a.bytes b.bytes⟩⟩

private instance {n : ℕ} : Neg (XorBytes n) :=
  ⟨fun a => a⟩

private instance {n : ℕ} : Sub (XorBytes n) :=
  ⟨fun a b => ⟨xorFixedBytes a.bytes b.bytes⟩⟩

private instance {n : ℕ} : AddCommGroup (XorBytes n) where
  add_assoc a b c := XorBytes.ext (xorFixedBytes_assoc a.bytes b.bytes c.bytes)
  zero_add a := XorBytes.ext (xorFixedBytes_zero_left a.bytes)
  add_zero a := XorBytes.ext (xorFixedBytes_zero_right a.bytes)
  add_comm a b := XorBytes.ext (xorFixedBytes_comm a.bytes b.bytes)
  neg_add_cancel a := XorBytes.ext (xorFixedBytes_self a.bytes)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

private abbrev SphinxQ : ℕ := 65537
private abbrev SphinxNode := XorBytes 4
private abbrev SphinxTag := XorBytes 32
private abbrev SphinxPayload := XorBytes 16
private abbrev SphinxSlotT := SphinxSlot SphinxNode SphinxTag

private def mkSlot (nodeStart macStart : ℕ) : SphinxSlotT :=
  ⟨mkRamp nodeStart, mkRamp macStart⟩

private def mkLiteralSlot (nodeBytes macBytes : List Byte) : SphinxSlotT :=
  ⟨mkXorBytes nodeBytes, mkXorBytes macBytes⟩

/-- Canonical big-endian byte serialization of a Sphinx header `(α, routingInfo)` fed into
`Cslib.Crypto.HMAC.hmacSHA256`: 4-byte big-endian encoding of `α.val` followed by all `L` routing
slots `(node ‖ nextMac)`. -/
private def serializeHeader {L : ℕ} (α : ZMod SphinxQ) (r : Fin L → SphinxSlotT) : List Byte :=
  [Fin.ofNat 256 (α.val / 16777216), Fin.ofNat 256 (α.val / 65536),
   Fin.ofNat 256 (α.val / 256), Fin.ofNat 256 α.val] ++
  (List.finRange L).flatMap fun j =>
    (r j).node.bytes.toList ++ (r j).nextMac.bytes.toList

/-- Real FIPS 198-1 `HMAC-SHA-256` Sphinx header authentication function invoking canonical
`Cslib.Crypto.HMAC.hmacSHA256`. -/
private def sphinxHmacMacFn {L : ℕ} (macKey : List Byte) (α : ZMod SphinxQ)
    (r : Fin L → SphinxSlotT) : SphinxTag :=
  ⟨HMAC.hmacSHA256 macKey (serializeHeader α r)⟩

private theorem fixedBytes_eq_of_toList {n : ℕ} {a b : FixedBytes n}
    (h : a.toList = b.toList) : a = b := by
  funext i
  have hi := congrArg (fun xs => xs.getD i.val 0) h
  simpa only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some] using hi

private theorem xorBytes_eq_of_toList {n : ℕ} {a b : XorBytes n}
    (h : a.bytes.toList = b.bytes.toList) : a = b :=
  XorBytes.ext (fixedBytes_eq_of_toList h)

private theorem toList_ofBytes {n : ℕ} (xs : List Byte) (hlen : xs.length = n) :
    (ofBytes (n := n) xs).toList = xs := by
  refine List.ext_getElem (by simp only [FixedBytes.length_toList, hlen]) fun i hi _ => ?_
  have hix : i < xs.length := by simpa only [FixedBytes.length_toList, hlen] using hi
  simp only [FixedBytes.toList, List.getElem_ofFn, ofBytes, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hix, Option.getD_some]

private theorem hmacSHA256_eq_ofBytes (key text expected : List Byte)
    (h : HMAC.hmacSHA256Bytes key text = expected) :
    HMAC.hmacSHA256 key text = ofBytes expected := by
  have hlen : expected.length = 32 := by
    rw [← h, HMAC.length_hmacSHA256Bytes]
  exact fixedBytes_eq_of_toList
    ((HMAC.hmacSHA256Bytes_eq_toList key text).symm.trans
      (h.trans (toList_ofBytes expected hlen).symm))

private theorem sphinxHmacMacFn_eq {L : ℕ} (macKey : List Byte) (α : ZMod SphinxQ)
    (r : Fin L → SphinxSlotT) (expected : List Byte)
    (h : HMAC.hmacSHA256Bytes macKey (serializeHeader α r) = expected) :
    sphinxHmacMacFn macKey α r = mkXorBytes expected :=
  XorBytes.ext (hmacSHA256_eq_ofBytes macKey (serializeHeader α r) expected h)

private theorem slot_eq_of_toList {a b : SphinxSlotT}
    (hn : a.node.bytes.toList = b.node.bytes.toList)
    (hm : a.nextMac.bytes.toList = b.nextMac.bytes.toList) : a = b :=
  SphinxSlot.ext (xorBytes_eq_of_toList hn) (xorBytes_eq_of_toList hm)

private theorem packet_eq_of_parts {L : ℕ}
    {p q : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L}
    (hα : p.header.groupElem = q.header.groupElem)
    (hr : ∀ j : Fin L,
      (p.header.routingInfo j).node.bytes.toList = (q.header.routingInfo j).node.bytes.toList ∧
      (p.header.routingInfo j).nextMac.bytes.toList = (q.header.routingInfo j).nextMac.bytes.toList)
    (hmac : p.header.mac = q.header.mac)
    (hpay : p.payload.bytes.toList = q.payload.bytes.toList) : p = q :=
  SphinxPacket.ext
    (SphinxHeader.ext hα (funext fun j => slot_eq_of_toList (hr j).1 (hr j).2) hmac)
    (xorBytes_eq_of_toList hpay)

private theorem sphinxWrapHop_eq_of_expected {L : ℕ}
    (key : SphinxHopKey SphinxQ L (List Byte) SphinxNode SphinxTag SphinxPayload)
    (slot : SphinxNode)
    (inner expected : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L)
    (hα : key.blinding⁻¹ • inner.header.groupElem = expected.header.groupElem)
    (hr : ∀ j : Fin L,
      ((shiftRight ⟨slot, inner.header.mac⟩ inner.header.routingInfo j +
          key.routeMask j).node.bytes.toList = (expected.header.routingInfo j).node.bytes.toList) ∧
      ((shiftRight ⟨slot, inner.header.mac⟩ inner.header.routingInfo j +
          key.routeMask j).nextMac.bytes.toList =
        (expected.header.routingInfo j).nextMac.bytes.toList))
    (hmac : HMAC.hmacSHA256Bytes key.macKey
      (serializeHeader expected.header.groupElem expected.header.routingInfo) =
      expected.header.mac.bytes.toList)
    (hpay : (inner.payload + key.payloadMask).bytes.toList = expected.payload.bytes.toList) :
    sphinxWrapHop sphinxHmacMacFn key slot inner = expected := by
  have hr_eq : (fun j => shiftRight ⟨slot, inner.header.mac⟩ inner.header.routingInfo j +
      key.routeMask j) = expected.header.routingInfo :=
    funext fun j => slot_eq_of_toList (hr j).1 (hr j).2
  refine SphinxPacket.ext (SphinxHeader.ext hα hr_eq ?_) (xorBytes_eq_of_toList hpay)
  dsimp only [sphinxWrapHop]
  rw [hα, hr_eq]
  have htag := sphinxHmacMacFn_eq key.macKey expected.header.groupElem expected.header.routingInfo
    expected.header.mac.bytes.toList hmac
  rw [htag]
  exact xorBytes_eq_of_toList (toList_ofBytes _ (FixedBytes.length_toList _))

private theorem verifyHopMac_eq_true_of_hmac {L : ℕ}
    (key : SphinxHopKey SphinxQ L (List Byte) SphinxNode SphinxTag SphinxPayload)
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L)
    (h : HMAC.hmacSHA256Bytes key.macKey
      (serializeHeader pkt.header.groupElem pkt.header.routingInfo) =
      pkt.header.mac.bytes.toList) :
    verifyHopMac sphinxHmacMacFn key pkt = true := by
  rw [verifyHopMac, sphinxHmacMacFn_eq _ _ _ _ h, decide_eq_true_eq]
  exact xorBytes_eq_of_toList (toList_ofBytes _ (FixedBytes.length_toList _)).symm

private theorem verifyHopMac_eq_false_of_hmac {L : ℕ}
    (key : SphinxHopKey SphinxQ L (List Byte) SphinxNode SphinxTag SphinxPayload)
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload L)
    (recomputed : List Byte)
    (h : HMAC.hmacSHA256Bytes key.macKey
      (serializeHeader pkt.header.groupElem pkt.header.routingInfo) = recomputed)
    (hne : pkt.header.mac.bytes.toList ≠ recomputed) :
    verifyHopMac sphinxHmacMacFn key pkt = false := by
  rw [verifyHopMac, sphinxHmacMacFn_eq _ _ _ recomputed h, decide_eq_false_iff_not]
  intro heq
  apply hne
  have hlen : recomputed.length = 32 := by rw [← h, HMAC.length_hmacSHA256Bytes]
  have hto := congrArg (fun x : SphinxTag => x.bytes.toList) heq
  simpa only [mkXorBytes, toList_ofBytes recomputed hlen] using hto

/-! ### 2. `shiftRight` and `shiftLeftPad` slot-shift invariants on `L = 3` and `L = 4` headers -/

/-- Concrete `L = 3` and `L = 4` slot-shift conformance check for `shiftRight` and `shiftLeftPad`
(head insertion, right shift, tail drop, left shift, pad append, and `shiftLeftPad ∘ shiftRight`
recovery of all leading `L - 1` slots). -/
theorem sphinx_shiftRight_shiftLeftPad_L3_L4 :
    let r3 : Fin 3 → ℕ := ![10, 20, 30]
    let r4 : Fin 4 → ℕ := ![100, 200, 300, 400]
    List.ofFn (shiftRight 99 r3) = [99, 10, 20] ∧
    List.ofFn (shiftLeftPad 77 r3) = [20, 30, 77] ∧
    List.ofFn (shiftLeftPad 77 (shiftRight 99 r3)) = [10, 20, 77] ∧
    List.ofFn (shiftRight 999 r4) = [999, 100, 200, 300] ∧
    List.ofFn (shiftLeftPad 777 r4) = [200, 300, 400, 777] ∧
    List.ofFn (shiftLeftPad 777 (shiftRight 999 r4)) = [100, 200, 300, 777] := by
  decide

/-! ### 3. Concrete 3-hop Sphinx route (`q = 65537`, `L = 3`) with real `HMAC-SHA-256` -/

private def unit3 : (ZMod SphinxQ)ˣ := ⟨3, 21846, by decide, by decide⟩
private def unit5 : (ZMod SphinxQ)ˣ := ⟨5, 26215, by decide, by decide⟩
private def unit17 : (ZMod SphinxQ)ˣ := ⟨17, 30841, by decide, by decide⟩

private def hopKey0 : SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload where
  blinding := unit3
  routeMask := ![mkSlot 0x10 0x20, mkSlot 0x14 0x40, mkSlot 0x18 0x60]
  padSlot := mkSlot 0xa0 0xb0
  macKey := mkKeyBytes 0x01
  payloadMask := mkRamp 0x31

private def hopKey1 : SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload where
  blinding := unit5
  routeMask := ![mkSlot 0x21 0x28, mkSlot 0x25 0x48, mkSlot 0x29 0x68]
  padSlot := mkSlot 0xa4 0xc0
  macKey := mkKeyBytes 0x41
  payloadMask := mkRamp 0x51

private def hopKey2 : SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload where
  blinding := unit17
  routeMask := ![mkSlot 0x32 0x30, mkSlot 0x36 0x50, mkSlot 0x3a 0x70]
  padSlot := mkSlot 0xa8 0xd0
  macKey := mkKeyBytes 0x81
  payloadMask := mkRamp 0x71

private def hopSlot0 : SphinxNode := mkXorBytes [0x4d, 0x49, 0x58, 0x30] -- "MIX0"
private def hopSlot1 : SphinxNode := mkXorBytes [0x4d, 0x49, 0x58, 0x31] -- "MIX1"
private def hopSlot2 : SphinxNode := mkXorBytes [0x4d, 0x49, 0x58, 0x32] -- "MIX2"

private def route3 :
    SphinxRoute SphinxNode
      (SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload) 3 where
  hops := ![hopSlot0, hopSlot1, hopSlot2]
  sharedKeys := ![hopKey0, hopKey1, hopKey2]

private def payloadPlain : SphinxPayload :=
  -- ASCII "Sphinx-Vote-2026"
  mkXorBytes [0x53, 0x70, 0x68, 0x69, 0x6e, 0x78, 0x2d, 0x56,
              0x6f, 0x74, 0x65, 0x2d, 0x32, 0x30, 0x32, 0x36]

private def initPkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 8634
      routingInfo := ![mkSlot 0xe0 0xf0, mkSlot 0xe4 0xf4, mkSlot 0xe8 0xf8]
      mac := mkRamp 0x90 }
  payload := payloadPlain

-- Expected hop-2 incoming packet (wrapped by hop 2 over filler-propagated `initPkt`)
private def hop2MacExpected : List Byte := [
  0x78, 0x97, 0x39, 0x7a, 0x76, 0xe8, 0x69, 0xb6,
  0x8f, 0xdb, 0xe2, 0xff, 0xb2, 0x1d, 0x2f, 0x50,
  0x01, 0xf7, 0x78, 0xab, 0xf1, 0x57, 0x32, 0xa9,
  0xc0, 0xb3, 0xb4, 0x95, 0xd8, 0x2c, 0x57, 0x9d
]

private def expectedPkt2 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 4363
      routingInfo :=
        ![mkLiteralSlot [0x7f, 0x7a, 0x6c, 0x07]
            [0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
             0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0, 0xa0,
             0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0,
             0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0, 0xe0],
          mkLiteralSlot [0x89, 0x8b, 0x89, 0x8f]
            [0xd8, 0xd8, 0xd8, 0xd8, 0xd8, 0xd8, 0xd8, 0xd8,
             0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8,
             0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8, 0xb8,
             0x48, 0x48, 0x48, 0x48, 0x48, 0x48, 0x48, 0x48],
          mkLiteralSlot [0xa4, 0xa5, 0xa6, 0xa7]
            [0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
             0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf,
             0xd0, 0xd1, 0xd2, 0xd3, 0xd4, 0xd5, 0xd6, 0xd7,
             0xd8, 0xd9, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xdf]]
      mac := mkXorBytes hop2MacExpected }
  payload := mkXorBytes
    [0x22, 0x02, 0x1b, 0x1d, 0x1b, 0x0e, 0x5a, 0x2e,
     0x16, 0x0e, 0x1e, 0x51, 0x4f, 0x4e, 0x4d, 0xb6]

-- Expected hop-1 incoming packet (wrapped by hop 1 over `expectedPkt2`)
private def hop1MacExpected : List Byte := [
  0x37, 0xd4, 0x40, 0xde, 0xb1, 0x6b, 0x29, 0x5b,
  0x86, 0x8d, 0x7d, 0xef, 0x0a, 0x1c, 0x29, 0x93,
  0x6a, 0x0f, 0xed, 0xde, 0x93, 0xbc, 0x3e, 0x4a,
  0xb6, 0x75, 0xef, 0xd6, 0xee, 0xcb, 0x15, 0x13
]

private def expectedPkt1 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 13980
      routingInfo :=
        ![mkLiteralSlot [0x6c, 0x6b, 0x7b, 0x15]
            [0x50, 0xbe, 0x13, 0x51, 0x5a, 0xc5, 0x47, 0x99,
             0xbf, 0xea, 0xd0, 0xcc, 0x86, 0x28, 0x19, 0x67,
             0x39, 0xce, 0x42, 0x90, 0xcd, 0x6a, 0x0c, 0x96,
             0x80, 0xf2, 0xf6, 0xd6, 0x9c, 0x69, 0x11, 0xda],
          mkLiteralSlot [0x5a, 0x5c, 0x4b, 0x2f]
            [0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee, 0xef,
             0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7,
             0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf,
             0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87],
          mkLiteralSlot [0xa0, 0xa1, 0xa2, 0xa3]
            [0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7,
             0xb8, 0xb9, 0xba, 0xbb, 0xbc, 0xbd, 0xbe, 0xbf,
             0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7,
             0xc8, 0xc9, 0xca, 0xcb, 0xcc, 0xcd, 0xce, 0xcf]]
      mac := mkXorBytes hop1MacExpected }
  payload := mkXorBytes
    [0x73, 0x50, 0x48, 0x49, 0x4e, 0x58, 0x0d, 0x76,
     0x4f, 0x54, 0x45, 0x0d, 0x12, 0x10, 0x12, 0xd6]

-- Expected outer hop-0 packet (`wrapOnion sphinxHmacMacFn route3 initPkt`)
private def hop0MacExpected : List Byte := [
  0x0c, 0x2a, 0x89, 0x16, 0x18, 0xa6, 0xcd, 0x1a,
  0x51, 0x73, 0x42, 0xfe, 0x40, 0xf0, 0x06, 0xd4,
  0xbf, 0x85, 0x10, 0x2a, 0x61, 0xf9, 0x3b, 0xdd,
  0xf2, 0x2b, 0x90, 0xa5, 0x10, 0x8d, 0xed, 0xaf
]

private def expectedPkt0 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 where
  header :=
    { groupElem := 4660
      routingInfo :=
        ![mkLiteralSlot [0x5d, 0x58, 0x4a, 0x23]
            [0x17, 0xf5, 0x62, 0xfd, 0x95, 0x4e, 0x0f, 0x7c,
             0xae, 0xa4, 0x57, 0xc4, 0x26, 0x31, 0x07, 0xbc,
             0x5a, 0x3e, 0xdf, 0xed, 0xa7, 0x89, 0x08, 0x7d,
             0x8e, 0x4c, 0xd5, 0xed, 0xd2, 0xf6, 0x2b, 0x2c],
          mkLiteralSlot [0x78, 0x7e, 0x6d, 0x02]
            [0x10, 0xff, 0x51, 0x12, 0x1e, 0x80, 0x01, 0xde,
             0xf7, 0xa3, 0x9a, 0x87, 0xca, 0x65, 0x57, 0x28,
             0x69, 0x9f, 0x10, 0xc3, 0x99, 0x3f, 0x5a, 0xc1,
             0xd8, 0xab, 0xac, 0x8d, 0xc0, 0x34, 0x4f, 0x85],
          mkLiteralSlot [0x42, 0x45, 0x51, 0x34]
            [0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88, 0x88,
             0x98, 0x98, 0x98, 0x98, 0x98, 0x98, 0x98, 0x98,
             0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8, 0xc8,
             0xf8, 0xf8, 0xf8, 0xf8, 0xf8, 0xf8, 0xf8, 0xf8]]
      mac := mkXorBytes hop0MacExpected }
  payload := mkXorBytes
    [0x42, 0x62, 0x7b, 0x7d, 0x7b, 0x6e, 0x3a, 0x4e,
     0x76, 0x6e, 0x7e, 0x31, 0x2f, 0x2e, 0x2d, 0x96]

private theorem hmac_hop2_eq :
    HMAC.hmacSHA256Bytes hopKey2.macKey
      (serializeHeader expectedPkt2.header.groupElem expectedPkt2.header.routingInfo) =
    expectedPkt2.header.mac.bytes.toList := by
  decide +kernel

private theorem hmac_hop1_eq :
    HMAC.hmacSHA256Bytes hopKey1.macKey
      (serializeHeader expectedPkt1.header.groupElem expectedPkt1.header.routingInfo) =
    expectedPkt1.header.mac.bytes.toList := by
  decide +kernel

private theorem hmac_hop0_eq :
    HMAC.hmacSHA256Bytes hopKey0.macKey
      (serializeHeader expectedPkt0.header.groupElem expectedPkt0.header.routingInfo) =
    expectedPkt0.header.mac.bytes.toList := by
  decide +kernel

/-- Spec-derived 3-hop Sphinx onion wrapping (`wrapOnion` with real `Cslib.Crypto.HMAC.hmacSHA256`,
prime-order blinding in `ZMod 65537`, and bitwise-XOR slot/payload masking): verifies exact
filler-propagated `sphinxWrapHop` outputs and 32-byte HMAC-SHA-256 tags at hops 2, 1, and 0. -/
theorem sphinx_wrapOnion_3hop_hmacSHA256_vector :
    wrapOnion sphinxHmacMacFn route3 initPkt = expectedPkt0 ∧
    expectedPkt0.header.mac.bytes.toList = hop0MacExpected ∧
    expectedPkt1.header.mac.bytes.toList = hop1MacExpected ∧
    expectedPkt2.header.mac.bytes.toList = hop2MacExpected := by
  let next1 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
    ⟨⟨initPkt.header.groupElem, peelRouting hopKey0 initPkt.header.routingInfo,
      initPkt.header.mac⟩, initPkt.payload⟩
  let next2 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
    ⟨⟨next1.header.groupElem, peelRouting hopKey1 next1.header.routingInfo,
      next1.header.mac⟩, next1.payload⟩
  let next3 : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
    ⟨⟨next2.header.groupElem, peelRouting hopKey2 next2.header.routingInfo,
      next2.header.mac⟩, next2.payload⟩
  have hw2 : sphinxWrapHop sphinxHmacMacFn hopKey2 hopSlot2 next3 = expectedPkt2 :=
    sphinxWrapHop_eq_of_expected hopKey2 hopSlot2 next3 expectedPkt2
      (by decide) (fun j => by fin_cases j <;> decide) hmac_hop2_eq (by decide)
  have hw1 : sphinxWrapHop sphinxHmacMacFn hopKey1 hopSlot1 expectedPkt2 = expectedPkt1 :=
    sphinxWrapHop_eq_of_expected hopKey1 hopSlot1 expectedPkt2 expectedPkt1
      (by decide) (fun j => by fin_cases j <;> decide) hmac_hop1_eq (by decide)
  have hw0 : sphinxWrapHop sphinxHmacMacFn hopKey0 hopSlot0 expectedPkt1 = expectedPkt0 :=
    sphinxWrapHop_eq_of_expected hopKey0 hopSlot0 expectedPkt1 expectedPkt0
      (by decide) (fun j => by fin_cases j <;> decide) hmac_hop0_eq (by decide)
  have hwrap : wrapOnion sphinxHmacMacFn route3 initPkt = expectedPkt0 := by
    change sphinxWrapHop sphinxHmacMacFn hopKey0 hopSlot0
      (sphinxWrapHop sphinxHmacMacFn hopKey1 hopSlot1
        (sphinxWrapHop sphinxHmacMacFn hopKey2 hopSlot2 next3)) = expectedPkt0
    rw [hw2, hw1, hw0]
  exact ⟨hwrap, by decide, by decide, by decide⟩

private theorem hL3 : 0 < 3 := by decide

private theorem ofFn_peelRouteVerifyMacs_route3
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3) :
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 pkt) =
      [verifyHopMac sphinxHmacMacFn hopKey0 pkt,
       verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 pkt),
       verifyHopMac sphinxHmacMacFn hopKey2
         (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt))] := by
  simp only [List.ofFn_succ, List.ofFn_zero, peelRouteVerifyMacs, routeTail, route3,
    Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero]
  rfl

private theorem ofFn_peelRouteSlots_route3
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3) :
    List.ofFn (peelRouteSlots hL3 route3 pkt) =
      [extractHopSlot hL3 hopKey0 pkt,
       extractHopSlot hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt),
       extractHopSlot hL3 hopKey2
         (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt))] := by
  simp only [List.ofFn_succ, List.ofFn_zero, peelRouteSlots, routeTail, route3,
    Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero]
  rfl

private theorem peelRoute_route3
    (pkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3) :
    peelRoute hL3 route3 pkt =
      sphinxPeelHop hL3 hopKey2
        (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 pkt)) := by
  simp only [peelRoute, routeTail, route3, Matrix.cons_val_zero]
  rfl

/-- Hop-by-hop `sphinxPeelHop`, `extractHopSlot`, and `verifyHopMac` verification across all three
hops (`0 → 1 → 2 → destination`), confirming exact intermediate packets, Sphinx `padSlot` filler
positions, and 32-byte `HMAC-SHA-256` acceptance at every hop. -/
theorem sphinx_peelHop_and_verifyHopMac_3hop_vector :
    let p1 := sphinxPeelHop hL3 hopKey0 expectedPkt0
    let p2 := sphinxPeelHop hL3 hopKey1 p1
    let p3 := sphinxPeelHop hL3 hopKey2 p2
    verifyHopMac sphinxHmacMacFn hopKey0 expectedPkt0 = true ∧
    extractHopSlot hL3 hopKey0 expectedPkt0 = hopSlot0 ∧
    p1 = expectedPkt1 ∧
    verifyHopMac sphinxHmacMacFn hopKey1 p1 = true ∧
    extractHopSlot hL3 hopKey1 p1 = hopSlot1 ∧
    p2 = expectedPkt2 ∧
    verifyHopMac sphinxHmacMacFn hopKey2 p2 = true ∧
    extractHopSlot hL3 hopKey2 p2 = hopSlot2 ∧
    p3.header.groupElem = initPkt.header.groupElem ∧
    p3.header.mac = initPkt.header.mac ∧
    p3.payload = payloadPlain := by
  have hp1 : sphinxPeelHop hL3 hopKey0 expectedPkt0 = expectedPkt1 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have hp2 : sphinxPeelHop hL3 hopKey1 expectedPkt1 = expectedPkt2 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have hv0 : verifyHopMac sphinxHmacMacFn hopKey0 expectedPkt0 = true :=
    verifyHopMac_eq_true_of_hmac hopKey0 expectedPkt0 hmac_hop0_eq
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt1 = true :=
    verifyHopMac_eq_true_of_hmac hopKey1 expectedPkt1 hmac_hop1_eq
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2 expectedPkt2 = true :=
    verifyHopMac_eq_true_of_hmac hopKey2 expectedPkt2 hmac_hop2_eq
  refine ⟨hv0, xorBytes_eq_of_toList (by decide), hp1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp1]; exact hv1
  · rw [hp1]; exact xorBytes_eq_of_toList (by decide)
  · rw [hp1]; exact hp2
  · rw [hp1, hp2]; exact hv2
  · rw [hp1, hp2]; exact xorBytes_eq_of_toList (by decide)
  · rw [hp1, hp2]; decide
  · rw [hp1, hp2]; exact xorBytes_eq_of_toList (by decide)
  · rw [hp1, hp2]; exact xorBytes_eq_of_toList (by decide)

/-- End-to-end 3-hop `peelRoute`, `peelRouteSlots`, and `peelRouteVerifyMacs` vector on
`wrapOnion sphinxHmacMacFn route3 initPkt`, recovering exact ordered routing slots
`![hopSlot0, hopSlot1, hopSlot2]`, final inner payload `"Sphinx-Vote-2026"`, initial group element
`8634`, destination MAC, and `![true, true, true]` across all three `HMAC-SHA-256` checks. -/
theorem sphinx_peelRoute_end_to_end_3hop_vector :
    let wrapped := wrapOnion sphinxHmacMacFn route3 initPkt
    (peelRoute hL3 route3 wrapped).payload = payloadPlain ∧
    (peelRoute hL3 route3 wrapped).header.groupElem = initPkt.header.groupElem ∧
    (peelRoute hL3 route3 wrapped).header.mac = initPkt.header.mac ∧
    List.ofFn (peelRouteSlots hL3 route3 wrapped) = [hopSlot0, hopSlot1, hopSlot2] ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 wrapped) = [true, true, true] := by
  have hw := sphinx_wrapOnion_3hop_hmacSHA256_vector.1
  have hpeel := sphinx_peelHop_and_verifyHopMac_3hop_vector
  have hslot0 : extractHopSlot hL3 hopKey0 expectedPkt0 = hopSlot0 := hpeel.2.1
  have hp1 : sphinxPeelHop hL3 hopKey0 expectedPkt0 = expectedPkt1 := hpeel.2.2.1
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt1 = true := by
    simpa only [hp1] using hpeel.2.2.2.1
  have hslot1 : extractHopSlot hL3 hopKey1 expectedPkt1 = hopSlot1 := by
    simpa only [hp1] using hpeel.2.2.2.2.1
  have hp2 : sphinxPeelHop hL3 hopKey1 expectedPkt1 = expectedPkt2 := by
    simpa only [hp1] using hpeel.2.2.2.2.2.1
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2 expectedPkt2 = true := by
    simpa only [hp1, hp2] using hpeel.2.2.2.2.2.2.1
  have hslot2 : extractHopSlot hL3 hopKey2 expectedPkt2 = hopSlot2 := by
    simpa only [hp1, hp2] using hpeel.2.2.2.2.2.2.2.1
  have hfinal := hpeel.2.2.2.2.2.2.2.2
  rw [hp1, hp2] at hfinal
  dsimp only
  rw [hw, peelRoute_route3, ofFn_peelRouteSlots_route3, ofFn_peelRouteVerifyMacs_route3,
    hp1, hp2, hslot0, hslot1, hslot2, hpeel.1, hv1, hv2]
  exact ⟨hfinal.2.2, hfinal.1, hfinal.2.1, rfl, rfl⟩

/-! ### 4. Adversarial tamper and wrong-key rejection suite -/

private def tamperedMacPkt : SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header := { expectedPkt0.header with mac := flipXorByte0 expectedPkt0.header.mac } }

private def tamperedAlphaPkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header := { expectedPkt0.header with groupElem := expectedPkt0.header.groupElem + 1 } }

private def tamperedSlot1NodePkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header :=
      { expectedPkt0.header with
        routingInfo := Function.update expectedPkt0.header.routingInfo 1
          ⟨flipXorByte0 (expectedPkt0.header.routingInfo 1).node,
           (expectedPkt0.header.routingInfo 1).nextMac⟩ } }

private def tamperedSlot1MacPkt :
    SphinxPacket (ZMod SphinxQ) SphinxSlotT SphinxTag SphinxPayload 3 :=
  { expectedPkt0 with
    header :=
      { expectedPkt0.header with
        routingInfo := Function.update expectedPkt0.header.routingInfo 1
          ⟨(expectedPkt0.header.routingInfo 1).node,
           flipXorByte0 (expectedPkt0.header.routingInfo 1).nextMac⟩ } }

private def flippedMacKey0 :
    SphinxHopKey SphinxQ 3 (List Byte) SphinxNode SphinxTag SphinxPayload :=
  { hopKey0 with
    macKey := match hopKey0.macKey with
      | b :: bs => flipBit0 b :: bs
      | [] => [] }

private def tamperedAlphaHop0Mac : List Byte := [
  0xac, 0xa9, 0x72, 0x0b, 0xe6, 0x0f, 0x22, 0x3a,
  0x89, 0x77, 0x19, 0xd0, 0x72, 0xe1, 0x32, 0xf0,
  0xe7, 0x35, 0x7f, 0xd5, 0xaa, 0xda, 0x1e, 0xce,
  0x37, 0xb5, 0x45, 0x28, 0xfd, 0xfb, 0xe4, 0x8a
]

private def tamperedAlphaHop1Mac : List Byte := [
  0x05, 0xc0, 0x75, 0xd3, 0x4f, 0x09, 0x22, 0xba,
  0xd2, 0x4d, 0x05, 0x59, 0x3a, 0x90, 0xcc, 0x11,
  0x5a, 0x27, 0xef, 0xf6, 0x8d, 0x0f, 0x8f, 0xfc,
  0x35, 0x06, 0x1b, 0x1e, 0xb6, 0x5a, 0x93, 0xb8
]

private def tamperedAlphaHop2Mac : List Byte := [
  0x91, 0x70, 0xf7, 0xd0, 0x6c, 0xbb, 0x58, 0xad,
  0xcb, 0xfb, 0xcb, 0xab, 0x1a, 0xe0, 0xf1, 0x69,
  0xd9, 0x54, 0xfb, 0x71, 0xbb, 0xab, 0x06, 0xe1,
  0x88, 0x29, 0xe8, 0x49, 0x13, 0x92, 0x8a, 0xc2
]

private def tamperedSlot1NodeHop0Mac : List Byte := [
  0x0f, 0x21, 0x73, 0x73, 0xd1, 0xbb, 0xd4, 0x2a,
  0x67, 0xf8, 0xa5, 0xa1, 0x7d, 0x70, 0xca, 0xb6,
  0xd5, 0x47, 0xa0, 0xa5, 0x38, 0x8b, 0x63, 0x64,
  0x27, 0x7b, 0x65, 0xb7, 0xbd, 0x30, 0x2c, 0x49
]

private def tamperedSlot1NodeHop1Mac : List Byte := [
  0x5a, 0x37, 0x8a, 0x08, 0x11, 0x3e, 0x22, 0xf3,
  0x47, 0xd9, 0x87, 0xc6, 0x93, 0x54, 0xa4, 0xf4,
  0x5a, 0xea, 0xae, 0x5d, 0xf3, 0xde, 0xd1, 0x30,
  0xba, 0x22, 0x7d, 0xcd, 0x3d, 0xcb, 0x83, 0xbb
]

private def tamperedSlot1MacHop0Mac : List Byte := [
  0x56, 0xee, 0x4c, 0xb9, 0x22, 0x01, 0x4e, 0x77,
  0xee, 0x52, 0x13, 0xdf, 0x99, 0x48, 0x07, 0x27,
  0x85, 0x71, 0xf2, 0x29, 0x77, 0x02, 0x2e, 0xac,
  0xd3, 0xea, 0x54, 0x02, 0x21, 0x1b, 0xbd, 0x74
]

private def tamperedSlot1MacHop1Mac : List Byte := [
  0x37, 0x93, 0x5d, 0x66, 0x82, 0x53, 0x94, 0x53,
  0xf1, 0xe0, 0x30, 0xea, 0xe6, 0x5f, 0x35, 0xd1,
  0x5a, 0x1e, 0x3c, 0x37, 0x8c, 0x28, 0x98, 0x7e,
  0xdc, 0xb8, 0xb0, 0x0a, 0xbb, 0xe5, 0x56, 0x35
]

private def wrongKey1Hop0Mac : List Byte := [
  0x99, 0x07, 0xc3, 0x4e, 0x3f, 0x5b, 0x86, 0x8f,
  0x2d, 0xd8, 0xc7, 0x57, 0x75, 0x63, 0x83, 0xd1,
  0xe8, 0x57, 0x6e, 0xcc, 0x19, 0x2a, 0x51, 0x35,
  0x5c, 0x3d, 0x05, 0xc9, 0xd3, 0xdd, 0xd3, 0x20
]

private def flippedKey0Hop0Mac : List Byte := [
  0x47, 0x9e, 0x94, 0x7e, 0x03, 0x1a, 0xca, 0x51,
  0x91, 0xfc, 0x6e, 0x6b, 0x43, 0x18, 0x3e, 0xe4,
  0x85, 0x37, 0x7d, 0x25, 0x8e, 0xb6, 0xaa, 0xd2,
  0xd2, 0xec, 0x6f, 0x30, 0xcb, 0x58, 0x95, 0x0b
]

/-- Adversarial tamper rejection (1): 1-bit flip in the hop-0 `HMAC-SHA-256` tag causes immediate
`verifyHopMac = false` at hop 0 and `peelRouteVerifyMacs = [false, true, true]`. -/
theorem sphinx_tamper_mac_bitflip_rejected :
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedMacPkt = false ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedMacPkt) =
      [false, true, true] := by
  have hv0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedMacPkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedMacPkt expectedPkt0.header.mac.bytes.toList
      hmac_hop0_eq (by decide)
  have hp1 : sphinxPeelHop hL3 hopKey0 tamperedMacPkt = expectedPkt1 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have hpeel := sphinx_peelHop_and_verifyHopMac_3hop_vector
  have hp1_orig : sphinxPeelHop hL3 hopKey0 expectedPkt0 = expectedPkt1 := hpeel.2.2.1
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt1 = true := by
    simpa only [hp1_orig] using hpeel.2.2.2.1
  have hp2 : sphinxPeelHop hL3 hopKey1 expectedPkt1 = expectedPkt2 := by
    simpa only [hp1_orig] using hpeel.2.2.2.2.2.1
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2 expectedPkt2 = true := by
    simpa only [hp1_orig, hp2] using hpeel.2.2.2.2.2.2.1
  refine ⟨hv0, ?_⟩
  rw [ofFn_peelRouteVerifyMacs_route3, hv0, hp1, hv1, hp2, hv2]

/-- Adversarial tamper rejection (2): 1-bit flip in the header group element `α₀` (`4660 → 4661`)
breaks scalar blinding across all three hops (`final α = 8889 ≠ 8634`) and fails `verifyHopMac` at
every hop (`peelRouteVerifyMacs = [false, false, false]`). -/
theorem sphinx_tamper_groupElem_bitflip_rejected :
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedAlphaPkt = false ∧
    (peelRoute hL3 route3 tamperedAlphaPkt).header.groupElem = (8889 : ZMod SphinxQ) ∧
    (peelRoute hL3 route3 tamperedAlphaPkt).header.groupElem ≠ initPkt.header.groupElem ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedAlphaPkt) =
      [false, false, false] := by
  have hv0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedAlphaPkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedAlphaPkt tamperedAlphaHop0Mac
      (by decide +kernel) (by decide)
  have hv1 : verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt) =
      false :=
    verifyHopMac_eq_false_of_hmac hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt)
      tamperedAlphaHop1Mac (by decide +kernel) (by decide)
  have hv2 : verifyHopMac sphinxHmacMacFn hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt)) = false :=
    verifyHopMac_eq_false_of_hmac hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedAlphaPkt))
      tamperedAlphaHop2Mac (by decide +kernel) (by decide)
  refine ⟨hv0, by rw [peelRoute_route3]; decide, by rw [peelRoute_route3]; decide, ?_⟩
  rw [ofFn_peelRouteVerifyMacs_route3, hv0, hv1, hv2]

/-- Adversarial tamper rejection (3): 1-bit flip in an encrypted routing slot (`routingInfo 1`)
rejects at hop 0 AND propagates through `sphinxPeelHop` to cause hop-1 `verifyHopMac = false`
(flipping `node` yields `[false, false, true]`; flipping `nextMac` cascades to all three hops
`[false, false, false]`). -/
theorem sphinx_tamper_routingSlot_cascades_to_hop1_rejected :
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1NodePkt = false ∧
    verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt) = false ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedSlot1NodePkt) =
      [false, false, true] ∧
    verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1MacPkt = false ∧
    verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt) = false ∧
    List.ofFn (peelRouteVerifyMacs hL3 sphinxHmacMacFn route3 tamperedSlot1MacPkt) =
      [false, false, false] := by
  have hs1p2 : sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt) =
      expectedPkt2 :=
    packet_eq_of_parts (by decide) (fun j => by fin_cases j <;> decide)
      (xorBytes_eq_of_toList (by decide)) (by decide)
  have ha0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1NodePkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedSlot1NodePkt tamperedSlot1NodeHop0Mac
      (by decide +kernel) (by decide)
  have ha1 : verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt) =
      false :=
    verifyHopMac_eq_false_of_hmac hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt)
      tamperedSlot1NodeHop1Mac (by decide +kernel) (by decide)
  have ha2 : verifyHopMac sphinxHmacMacFn hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1NodePkt)) = true := by
    rw [hs1p2]
    exact verifyHopMac_eq_true_of_hmac hopKey2 expectedPkt2 hmac_hop2_eq
  have hs2p2_hdr :
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)).header.groupElem =
        expectedPkt2.header.groupElem ∧
      (sphinxPeelHop hL3 hopKey1
          (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)).header.routingInfo =
        expectedPkt2.header.routingInfo :=
    ⟨by decide, funext fun j => slot_eq_of_toList (by fin_cases j <;> decide)
      (by fin_cases j <;> decide)⟩
  have hb0 : verifyHopMac sphinxHmacMacFn hopKey0 tamperedSlot1MacPkt = false :=
    verifyHopMac_eq_false_of_hmac hopKey0 tamperedSlot1MacPkt tamperedSlot1MacHop0Mac
      (by decide +kernel) (by decide)
  have hb1 : verifyHopMac sphinxHmacMacFn hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt) =
      false :=
    verifyHopMac_eq_false_of_hmac hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)
      tamperedSlot1MacHop1Mac (by decide +kernel) (by decide)
  have hb2 : verifyHopMac sphinxHmacMacFn hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt)) = false := by
    refine verifyHopMac_eq_false_of_hmac hopKey2
      (sphinxPeelHop hL3 hopKey1 (sphinxPeelHop hL3 hopKey0 tamperedSlot1MacPkt))
      expectedPkt2.header.mac.bytes.toList ?_ (by decide)
    rw [hs2p2_hdr.1, hs2p2_hdr.2]
    exact hmac_hop2_eq
  refine ⟨ha0, ha1, ?_, hb0, hb1, ?_⟩
  · rw [ofFn_peelRouteVerifyMacs_route3, ha0, ha1, ha2]
  · rw [ofFn_peelRouteVerifyMacs_route3, hb0, hb1, hb2]

/-- Adversarial tamper rejection (4): wrong hop key (`hopKey1` applied at hop 0, or a 1-bit flip
in `hopKey0.macKey`) fails `verifyHopMac`. -/
theorem sphinx_wrong_hop_key_rejected :
    verifyHopMac sphinxHmacMacFn hopKey1 expectedPkt0 = false ∧
    verifyHopMac sphinxHmacMacFn flippedMacKey0 expectedPkt0 = false :=
  ⟨verifyHopMac_eq_false_of_hmac hopKey1 expectedPkt0 wrongKey1Hop0Mac
      (by decide +kernel) (by decide),
   verifyHopMac_eq_false_of_hmac flippedMacKey0 expectedPkt0 flippedKey0Hop0Mac
      (by decide +kernel) (by decide)⟩

end CslibFrontierTests.Crypto.Vectors.SphinxOnionVectors
