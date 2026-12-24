/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Hash.SHA2
import CslibFrontier.Crypto.Protocols.Transparency.KeyTransparency

/-!
# Kernel-Verified Real SHA-256 Key Transparency Test Vectors

Pure-kernel (`decide` / `decide +kernel` / `rfl`, default `maxHeartbeats`, zero `native_decide`,
zero `sorry`) conformance test suite instantiating the canonical IETF Key Transparency model in
`CslibFrontier.Crypto.Protocols.Transparency.KeyTransparency` directly with canonical
`Cslib.Crypto.SHA2.sha256Bytes` (zero local redefinition of SHA-256 or Key Transparency).

## Vector provenance

IETF Key Transparency (`draft-ietf-keytrans-protocol`, locator not verified) does not publish a
standalone test-vector table for this clean-core `0x10`/`0x11`/`0x12` prefix-tree framing. All
32-byte SHA-256 empty-subtree hashes, prefix-tree roots, sibling paths, RFC 9162 ([RFC9162],
Section 2.1.3) epoch-log roots, lookup receipts, tamper rejections, and equivocation witnesses
below are **spec-derived real SHA-256 test vectors**, independently cross-checked byte-for-byte
in Python hashlib SHA-256 before kernel verification in Lean.

## Relationship to existing tests on `main`

This suite complements `CslibFrontierTests.Crypto.InternetTransparency` with zero overlap:
`InternetTransparency.lean` exercises `KeyTransparency.lean` only under a toy 3-byte polynomial
`testHash` and a 1-byte constant `constByteHash` over a 3-epoch depth-4 tree with `Unit` VRF keys
and proofs (`ktIdxA = 0101`, `ktIdxB = 0110`, `ktIdxAbsent = 1001`), alongside asymptotic
satisfiability and refutation witnesses. This suite instead instantiates every executable
definition with real 32-byte `SHA2.sha256Bytes`, distinct depth-3 and 4-epoch depth-4 prefix trees
(`0000`, `0001`, `1101`, `1000`), a deterministic SHA-256 VRF-style index/proof binding, exact
32-byte digest assertions, fine-grained tamper rejections, and concrete real-SHA-256
`isKTDirectoryEquivocation = true` detection.

## Coverage

1. **Domain-separated preimages and empty-subtree SHA-256 chain (`depth = 0..4`):**
   `ptEmptyLeafInput` (`0x10`), `ptLeafInput` (`0x11`), `ptLeafPreimage`, `ptNodeInput` (`0x12`),
   `ptNodeHash`, `ptEmptyAt`, and `ptRoot` on `.empty`.
2. **Depth-3 multi-key sparse prefix tree:** `ptInsert`, `ptLookup`, `ptRoot`, `ptProof`, and
   `verifyPrefixProof` across shared-prefix sibling splits (`010`/`011`), key rotation/update,
   non-inclusion (`none`), and six concrete tamper rejections.
3. **Depth-4 multi-epoch Key Transparency log (`epochs = 0, 1, 2, 3`):** SHA-256 VRF-style
   index/proof derivation, `ktEpochRoots`, RFC 9162 `ktLogRoot` across 1–4 epochs, inclusion and
   absence `ktBuildLookupReceipt` / `ktVerifyLookup` across key rotations, eight concrete receipt
   tamper rejections, and concrete `isKTDirectoryEquivocation = true` and
   `isVRFUniquenessBreak = true` detection contrasted against a unique VRF verifier.
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.KeyTransparencySha256

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Cslib.Crypto.Protocols.Transparency

/-! ### Canonical `SHA2.sha256Bytes` adapter and compact byte-list helpers -/

private def sha256UInt8 (xs : List UInt8) : List UInt8 :=
  (SHA2.sha256Bytes (xs.map fun b => ⟨b.toNat, b.toBitVec.isLt⟩)).map fun b => UInt8.ofNat b.val

private theorem length_sha256UInt8 (xs : List UInt8) : (sha256UInt8 xs).length = 32 := by
  simp only [sha256UInt8, List.length_map, SHA2.length_sha256Bytes]

private def d32 (n : ℕ) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((n >>> (8 * (31 - i))) % 256)

private def flipFirstUInt8 : List UInt8 → List UInt8
  | [] => []
  | b :: bs => (b ^^^ 0x01) :: bs

/-! ### Expected 32-byte SHA-256 fixtures (independently cross-checked in Python hashlib) -/

private def ptEmpty0Exp := d32 0xc555eab45d08845ae9f10d452a99bfcb06f74a50b988fe7e48dd323789b88ee3
private def ptEmpty1Exp := d32 0x953817e5334dc470c24bba9f3950a9d3196ed88d683cf6abe7da59aad1ee2dd2
private def ptEmpty2Exp := d32 0x75b898e3b6f613ba6f1a53a7e1c64f15efcfefe00b3956d1011b2e0729f1cdbd
private def ptEmpty3Exp := d32 0x727f12770e7c09fbcbba5612d93bbe3633807fc708b2711d3eccf614cce187ac
private def ptEmpty4Exp := d32 0xca4e9130f7021a9c6ddf4f57be16c7163175288cc64f6eb6e67ec1605ff5739b
private def val3A1 : List UInt8 :=
  [0x6b, 0x74, 0x2d, 0x64, 0x33, 0x2d, 0x6b, 0x65, 0x79, 0x2d, 0x61, 0x2d, 0x76, 0x31]
private def val3A2 : List UInt8 :=
  [0x6b, 0x74, 0x2d, 0x64, 0x33, 0x2d, 0x6b, 0x65, 0x79, 0x2d, 0x61, 0x2d, 0x76, 0x32]
private def val3B : List UInt8 :=
  [0x6b, 0x74, 0x2d, 0x64, 0x33, 0x2d, 0x6b, 0x65, 0x79, 0x2d, 0x62, 0x2d, 0x76, 0x31]
private def val3C : List UInt8 :=
  [0x6b, 0x74, 0x2d, 0x64, 0x33, 0x2d, 0x6b, 0x65, 0x79, 0x2d, 0x63, 0x2d, 0x76, 0x31]
private def h3A1 := d32 0xa692d5aab6f6f1639fd68175538fdd95aab3b951a59105ec0428a73a82f9a756
private def h3A2 := d32 0xb71b4296c773b9ac932d441f0ed286f5441e7f584980b364537b16d14d2d0e04
private def h3B := d32 0x787087c5eea528bd1021eb43002daceb5b352050b44831e8120e43d409270f6c
private def h3C := d32 0xf97f6e066f094d0836e25594080446ae98788e857045c5ab915088f2eb28c09a
private def n3_01_v1 := d32 0x5a037d419dc9f9d5ea057da7298d07acfe96a35cb9866da8b20cf9eb85a57f06
private def n3_01_v2 := d32 0xfb337f21bff32cc1b2cf79396f884e476ea766459f13e75486022eaac7da600e
private def n3_10 := d32 0x1526ac9c1ca822c7aae30b372557df46e0045154efc4289cc55b9f976493fc88
private def n3_0_v1 := d32 0xd30eada7c78882056c7d452864de16bd5ea1c4279994783631fb118fdb247153
private def n3_0_v2 := d32 0x2219e6d9d95b1128f9d77bd1e62a957ad79d5d821a10f085c7aaf342e7584139
private def n3_1 := d32 0x5c12985d3e97965f4dc7c9b796d62d5e197f014a8061c77963d377a87c86649c
private def r3_v1 := d32 0xc89ec3fe93291e0eadc5137f92105205a8f2c6a8f26db4a30ae3ed9d2b2d7b2f
private def r3_v2 := d32 0x139689f23f3d0966530f32d42d9324037578fa8d729cfb2615c59ffc476bfe80
private def labelDave : List UInt8 :=
  [0x64, 0x61, 0x76, 0x65, 0x40, 0x6b, 0x74, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65]
private def labelFrank : List UInt8 :=
  [0x66, 0x72, 0x61, 0x6e, 0x6b, 0x40, 0x6b, 0x74, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65]
private def labelErin : List UInt8 :=
  [0x65, 0x72, 0x69, 0x6e, 0x40, 0x6b, 0x74, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65]
private def labelGrace : List UInt8 :=
  [0x67, 0x72, 0x61, 0x63, 0x65, 0x40, 0x6b, 0x74, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65]
private def keyDaveV1 : List UInt8 :=
  [0x65, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39, 0x2d, 0x64, 0x61, 0x76, 0x65, 0x2d, 0x65, 0x70, 0x30]
private def keyDaveV2 : List UInt8 :=
  [0x65, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39, 0x2d, 0x64, 0x61, 0x76, 0x65, 0x2d, 0x65, 0x70, 0x32]
private def keyFrankV1 : List UInt8 :=
  [0x65, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39, 0x2d, 0x66, 0x72, 0x61, 0x6e, 0x6b, 0x2d, 0x65, 0x70,
   0x31]
private def keyFrankV2 : List UInt8 :=
  [0x65, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39, 0x2d, 0x66, 0x72, 0x61, 0x6e, 0x6b, 0x2d, 0x65, 0x70,
   0x33]
private def keyErinV1 : List UInt8 :=
  [0x65, 0x64, 0x32, 0x35, 0x35, 0x31, 0x39, 0x2d, 0x65, 0x72, 0x69, 0x6e, 0x2d, 0x65, 0x70, 0x32]
private def ktVrfPK := d32 0xee688858bb8ba2874499abf102f1eda24d915038047e61851b350cfd90fec81b
private def pfDaveExp := d32 0x05da606f7ff34ada65fd343b5e24ea29b54f8fce4df68da7099135ea444ba04e
private def pfFrankExp := d32 0x1e2df24c710466337cec446bddae4be41cbcde1c080dfb524e879c40ccf26795
private def pfErinExp := d32 0xdb090e06fbe3c5d5756f7ca54dc5acfdfc195c9ced3f69cec788193972590792
private def pfGraceExp := d32 0x89fe83f98d758c9cd177deeaea4626d6d3620c9448d9e9247753ec3f591f2616
private def hDave1 := d32 0x703c3da4a5553cb2fe0da4603480567900271d1e0ae291a24a0dadc8ad72288f
private def hDave2 := d32 0x8f0961521c7301f9f88d2f1f294bb2cc66ecdec20bbc14e74e3a9c40922f3843
private def hFrank1 := d32 0xcf14bb5871f241ee60ed47f0b4cbbed041001fc7211c145a2575f28d071d1c5e
private def hFrank2 := d32 0x5decab91e62702f48052c0b08d300f5f6b2b6ebf9e039c4c7dd130c20c235106
private def hErin1 := d32 0x283c3622457b05b9512259e3743e4379dff56018f7ee702920d8d24cf47b8300
private def n4_000_ep0 := d32 0x24b1ea5764923850179fa792593b5139d3e8d16da3ebea07bbc091981a69cdf8
private def n4_000_ep1 := d32 0x6ea49ca61fe7644539617ebe23c424fd8bb3217ba369b43473c870d6bd9a4861
private def n4_000_ep2 := d32 0xb9a5da3ee22c790b745e9384b0d0e7963b23c956560f7142221cce2dece9fe8e
private def n4_000_ep3 := d32 0x54c9d4788867846ab2102938e5f6b0bf736eeac96c1472bd4c8d920e018e8e5b
private def n4_00_ep0 := d32 0x66ef8633df16b8f2b55fdbcd066d114271d670dc3a72727b23e913f735100c16
private def n4_00_ep1 := d32 0x019547022151c598572fc08beb0670bfb39b53440c6da54ec5da1c1303fcfc4f
private def n4_00_ep2 := d32 0xdc9e7fd29830868c137a351105d3c4a71137158936fad9b6c1430652cf5a346d
private def n4_00_ep3 := d32 0xfffb74f3550c89626b6e60542feb70258397c7f0e8b64dd5a9560046eea2c2eb
private def n4_0_ep0 := d32 0x90b662ae9c3c5f3a218af7c0b9a935768940b0064895f963fe8b3b38b5eb2162
private def n4_0_ep1 := d32 0x091593533d063a685cc2d969ab9545240f862dc5428803d47630dc70351a69b5
private def n4_0_ep2 := d32 0x20f601cd48d0f30122cb5dd98f9f6d79d49dc8f248b5de17fbc9dc9295018768
private def n4_0_ep3 := d32 0x01918107a2273c2512df4dad545cde13e6f076dd447ffbd873054f72aaa69a5a
private def n4_110 := d32 0x5bd3d235dab668e39bdc944a2a16106b5382770ae12efd8052b4cc6018076831
private def n4_11 := d32 0x7eeb8f2e3b4bc1f121d73503e6c36f6a3a34654a052e39ef088b64411c7d5883
private def n4_1_ep2 := d32 0xad445191bd0f68c1cba503c52f4e4f150efe8d1006ff694f8231b4000fd5c34d
private def ep0RootExp := d32 0x18bba415a186ac4cf721a8684b3e211ed51f22fc429a4c0e3713bba7c2319333
private def ep1RootExp := d32 0x8ea2ed627c8213977c3b29c7b17543b49898a088de63976be5bf927dc0e64d23
private def ep2RootExp := d32 0xd7f09cba366d3c9ea8465db4d89952748446f3c1ec037f4b125cadf7ef962e20
private def ep3RootExp := d32 0xf4feecd88579c8b0043dd609fac9058ef431c423455bb5f3ce2f1fb5b05f3412
private def tlogEp0Exp := d32 0xfa8d71b9354194d20ec328b2cfa4f127b92ed43f1b84d08a2b31fd32ac89a1dd
private def tlogEp1Exp := d32 0x3900e537cc54efb3979923cbc254531686aecf929999acc3da8dd9938aa21319
private def tlogEp2Exp := d32 0xfae7ee91d1524a0bc13d52d3309543b2c5799e54abe3fbde6e47e20a15da1f26
private def tlogEp3Exp := d32 0xcadbc6036a37a76432d43af64a7c08036191187ace83e8d9507f49c2fc1750aa
private def logRoot2Exp := d32 0xd03610dacbbe52ba6931eb144c97c28cdb1528637b89c47958498149c28b207d
private def logRoot3Exp := d32 0x905cfb0d165d288e4e44da81bedd4db69ba022708ec3adc522d527577049769f
private def tlogEp23Exp := d32 0x5046201933feac7782c09817a4487f933ef26a0ec1f0f60a4b319bf7811a6a85
private def logRoot4Exp := d32 0xff72618fe3bcc2d39f31970693151b0adb2a5cffb819d2d3714258ad0d9adf98

/-! ### Deterministic SHA-256 VRF-style index/proof helper and non-unique equivocation VRF -/

private def sha256VRFProof (pk label : List UInt8) : List UInt8 :=
  sha256UInt8 (0x20 :: (pk ++ label))

private def byteTopBits (depth : ℕ) (b : UInt8) : List Bool :=
  (List.range depth).map fun i => ((b.toNat >>> (7 - i)) % 2 == 1)

private def sha256VRFIndex (depth : ℕ) (proof : List UInt8) : List Bool :=
  byteTopBits depth (proof.getD 0 0)

private def sha256VRFVerify (depth : ℕ) (pk label : List UInt8)
    (idx : List Bool) (proof : List UInt8) : Bool :=
  (proof == sha256VRFProof pk label) && (idx == sha256VRFIndex depth proof)

/-- Intentionally non-unique VRF verifier accepting Dave's, Frank's, or Grace's index/proof for
`labelDave`, demonstrating why VRF uniqueness is necessary for `KTDirectoryBinding` even under real
SHA-256. -/
private def equivocatingVRFVerify (pk label : List UInt8)
    (idx : List Bool) (proof : List UInt8) : Bool :=
  sha256VRFVerify 4 pk label idx proof ||
    (label == labelDave &&
      (sha256VRFVerify 4 pk labelFrank idx proof || sha256VRFVerify 4 pk labelGrace idx proof))

/-! ### Kernel-checked unique SHA-256 node evaluations (each digest computed once) -/

private theorem h_ptEmpty0 : sha256UInt8 ptEmptyLeafInput = ptEmpty0Exp := by decide +kernel
private theorem h_ptEmpty1 : ptNodeHash sha256UInt8 id ptEmpty0Exp ptEmpty0Exp = ptEmpty1Exp := by
  decide +kernel
private theorem h_ptEmpty2 : ptNodeHash sha256UInt8 id ptEmpty1Exp ptEmpty1Exp = ptEmpty2Exp := by
  decide +kernel
private theorem h_ptEmpty3 : ptNodeHash sha256UInt8 id ptEmpty2Exp ptEmpty2Exp = ptEmpty3Exp := by
  decide +kernel
private theorem h_ptEmpty4 : ptNodeHash sha256UInt8 id ptEmpty3Exp ptEmpty3Exp = ptEmpty4Exp := by
  decide +kernel
private theorem h_h3A1 : sha256UInt8 (ptLeafInput val3A1) = h3A1 := by decide +kernel
private theorem h_h3A2 : sha256UInt8 (ptLeafInput val3A2) = h3A2 := by decide +kernel
private theorem h_h3B : sha256UInt8 (ptLeafInput val3B) = h3B := by decide +kernel
private theorem h_h3C : sha256UInt8 (ptLeafInput val3C) = h3C := by decide +kernel
private theorem h_n3_01_v1 : ptNodeHash sha256UInt8 id h3A1 h3B = n3_01_v1 := by decide +kernel
private theorem h_n3_01_v2 : ptNodeHash sha256UInt8 id h3A2 h3B = n3_01_v2 := by decide +kernel
private theorem h_n3_10 : ptNodeHash sha256UInt8 id ptEmpty0Exp h3C = n3_10 := by decide +kernel
private theorem h_n3_0_v1 : ptNodeHash sha256UInt8 id ptEmpty1Exp n3_01_v1 = n3_0_v1 := by
  decide +kernel
private theorem h_n3_0_v2 : ptNodeHash sha256UInt8 id ptEmpty1Exp n3_01_v2 = n3_0_v2 := by
  decide +kernel
private theorem h_n3_1 : ptNodeHash sha256UInt8 id n3_10 ptEmpty1Exp = n3_1 := by decide +kernel
private theorem h_r3_v1 : ptNodeHash sha256UInt8 id n3_0_v1 n3_1 = r3_v1 := by decide +kernel
private theorem h_r3_v2 : ptNodeHash sha256UInt8 id n3_0_v2 n3_1 = r3_v2 := by decide +kernel
private theorem h_pfDave : sha256VRFProof ktVrfPK labelDave = pfDaveExp := by decide +kernel
private theorem h_pfFrank : sha256VRFProof ktVrfPK labelFrank = pfFrankExp := by decide +kernel
private theorem h_pfErin : sha256VRFProof ktVrfPK labelErin = pfErinExp := by decide +kernel
private theorem h_pfGrace : sha256VRFProof ktVrfPK labelGrace = pfGraceExp := by decide +kernel
private theorem h_hDave1 : sha256UInt8 (ptLeafInput keyDaveV1) = hDave1 := by decide +kernel
private theorem h_hDave2 : sha256UInt8 (ptLeafInput keyDaveV2) = hDave2 := by decide +kernel
private theorem h_hFrank1 : sha256UInt8 (ptLeafInput keyFrankV1) = hFrank1 := by decide +kernel
private theorem h_hFrank2 : sha256UInt8 (ptLeafInput keyFrankV2) = hFrank2 := by decide +kernel
private theorem h_hErin1 : sha256UInt8 (ptLeafInput keyErinV1) = hErin1 := by decide +kernel
private theorem h_n4_000_ep0 : ptNodeHash sha256UInt8 id hDave1 ptEmpty0Exp = n4_000_ep0 := by
  decide +kernel
private theorem h_n4_000_ep1 : ptNodeHash sha256UInt8 id hDave1 hFrank1 = n4_000_ep1 := by
  decide +kernel
private theorem h_n4_000_ep2 : ptNodeHash sha256UInt8 id hDave2 hFrank1 = n4_000_ep2 := by
  decide +kernel
private theorem h_n4_000_ep3 : ptNodeHash sha256UInt8 id hDave2 hFrank2 = n4_000_ep3 := by
  decide +kernel
private theorem h_n4_00_ep0 : ptNodeHash sha256UInt8 id n4_000_ep0 ptEmpty1Exp = n4_00_ep0 := by
  decide +kernel
private theorem h_n4_00_ep1 : ptNodeHash sha256UInt8 id n4_000_ep1 ptEmpty1Exp = n4_00_ep1 := by
  decide +kernel
private theorem h_n4_00_ep2 : ptNodeHash sha256UInt8 id n4_000_ep2 ptEmpty1Exp = n4_00_ep2 := by
  decide +kernel
private theorem h_n4_00_ep3 : ptNodeHash sha256UInt8 id n4_000_ep3 ptEmpty1Exp = n4_00_ep3 := by
  decide +kernel
private theorem h_n4_0_ep0 : ptNodeHash sha256UInt8 id n4_00_ep0 ptEmpty2Exp = n4_0_ep0 := by
  decide +kernel
private theorem h_n4_0_ep1 : ptNodeHash sha256UInt8 id n4_00_ep1 ptEmpty2Exp = n4_0_ep1 := by
  decide +kernel
private theorem h_n4_0_ep2 : ptNodeHash sha256UInt8 id n4_00_ep2 ptEmpty2Exp = n4_0_ep2 := by
  decide +kernel
private theorem h_n4_0_ep3 : ptNodeHash sha256UInt8 id n4_00_ep3 ptEmpty2Exp = n4_0_ep3 := by
  decide +kernel
private theorem h_n4_110 : ptNodeHash sha256UInt8 id ptEmpty0Exp hErin1 = n4_110 := by
  decide +kernel
private theorem h_n4_11 : ptNodeHash sha256UInt8 id n4_110 ptEmpty1Exp = n4_11 := by decide +kernel
private theorem h_n4_1_ep2 : ptNodeHash sha256UInt8 id ptEmpty2Exp n4_11 = n4_1_ep2 := by
  decide +kernel
private theorem h_ep0Root : ptNodeHash sha256UInt8 id n4_0_ep0 ptEmpty3Exp = ep0RootExp := by
  decide +kernel
private theorem h_ep1Root : ptNodeHash sha256UInt8 id n4_0_ep1 ptEmpty3Exp = ep1RootExp := by
  decide +kernel
private theorem h_ep2Root : ptNodeHash sha256UInt8 id n4_0_ep2 n4_1_ep2 = ep2RootExp := by
  decide +kernel
private theorem h_ep3Root : ptNodeHash sha256UInt8 id n4_0_ep3 n4_1_ep2 = ep3RootExp := by
  decide +kernel
private theorem h_tlogEp0 : leafHash sha256UInt8 ep0RootExp = tlogEp0Exp := by decide +kernel
private theorem h_tlogEp1 : leafHash sha256UInt8 ep1RootExp = tlogEp1Exp := by decide +kernel
private theorem h_tlogEp2 : leafHash sha256UInt8 ep2RootExp = tlogEp2Exp := by decide +kernel
private theorem h_tlogEp3 : leafHash sha256UInt8 ep3RootExp = tlogEp3Exp := by decide +kernel
private theorem h_logRoot2 : nodeHash sha256UInt8 id tlogEp0Exp tlogEp1Exp = logRoot2Exp := by
  decide +kernel
private theorem h_logRoot3 : nodeHash sha256UInt8 id logRoot2Exp tlogEp2Exp = logRoot3Exp := by
  decide +kernel
private theorem h_tlogEp23 : nodeHash sha256UInt8 id tlogEp2Exp tlogEp3Exp = tlogEp23Exp := by
  decide +kernel
private theorem h_logRoot4 : nodeHash sha256UInt8 id logRoot2Exp tlogEp23Exp = logRoot4Exp := by
  decide +kernel

private theorem ptFold3 (H : List UInt8 → List UInt8) (b0 b1 b2 : Bool)
    (leaf s0 s1 s2 : List UInt8) :
    ptFoldProof H id [b0, b1, b2] leaf [s0, s1, s2] =
      let n1 := if b2 then ptNodeHash H id s0 leaf else ptNodeHash H id leaf s0
      let n2 := if b1 then ptNodeHash H id s1 n1 else ptNodeHash H id n1 s1
      if b0 then ptNodeHash H id s2 n2 else ptNodeHash H id n2 s2 := rfl

private theorem ptFold4 (H : List UInt8 → List UInt8) (b0 b1 b2 b3 : Bool)
    (leaf s0 s1 s2 s3 : List UInt8) :
    ptFoldProof H id [b0, b1, b2, b3] leaf [s0, s1, s2, s3] =
      let n1 := if b3 then ptNodeHash H id s0 leaf else ptNodeHash H id leaf s0
      let n2 := if b2 then ptNodeHash H id s1 n1 else ptNodeHash H id n1 s1
      let n3 := if b1 then ptNodeHash H id s2 n2 else ptNodeHash H id n2 s2
      if b0 then ptNodeHash H id s3 n3 else ptNodeHash H id n3 s3 := rfl

private theorem verifyPrefix_of_fold {d : ℕ} {idx : List Bool} {res : Option (List UInt8)}
    {sibs : List (List UInt8)} {root : List UInt8} (h1 : idx.length = d) (h2 : sibs.length = d)
    (h3 : ptFoldProof sha256UInt8 id idx (sha256UInt8 (ptLeafPreimage res)) sibs = root) :
    verifyPrefixProof sha256UInt8 id d idx res sibs root = true := by
  simp only [verifyPrefixProof, h1, h2, h3, beq_self_eq_true, Bool.and_self]

private theorem verifyPrefix_false_of_fold {d : ℕ} {idx : List Bool} {res : Option (List UInt8)}
    {sibs : List (List UInt8)} {root got : List UInt8}
    (h3 : ptFoldProof sha256UInt8 id idx (sha256UInt8 (ptLeafPreimage res)) sibs = got)
    (hne : got ≠ root) :
    verifyPrefixProof sha256UInt8 id d idx res sibs root = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [verifyPrefixProof, h3, Bool.and_eq_true, beq_iff_eq] at h
  exact hne h.2

/-! ### 1. Domain-separated preimages and empty-subtree SHA-256 chain (`depth = 0..4`) -/

private theorem ptEmptyAt_eqs :
    ptEmptyAt sha256UInt8 id 0 = ptEmpty0Exp ∧
    ptEmptyAt sha256UInt8 id 1 = ptEmpty1Exp ∧
    ptEmptyAt sha256UInt8 id 2 = ptEmpty2Exp ∧
    ptEmptyAt sha256UInt8 id 3 = ptEmpty3Exp ∧
    ptEmptyAt sha256UInt8 id 4 = ptEmpty4Exp := by
  have h0 : ptEmptyAt sha256UInt8 id 0 = ptEmpty0Exp := h_ptEmpty0
  have h1 : ptEmptyAt sha256UInt8 id 1 = ptEmpty1Exp := by
    rw [ptEmptyAt, h0, h_ptEmpty1]
  have h2 : ptEmptyAt sha256UInt8 id 2 = ptEmpty2Exp := by
    rw [ptEmptyAt, h1, h_ptEmpty2]
  have h3 : ptEmptyAt sha256UInt8 id 3 = ptEmpty3Exp := by
    rw [ptEmptyAt, h2, h_ptEmpty3]
  have h4 : ptEmptyAt sha256UInt8 id 4 = ptEmpty4Exp := by
    rw [ptEmptyAt, h3, h_ptEmpty4]
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Domain-separated Key Transparency preimage framing (`0x10` empty leaf, `0x11` populated leaf,
`0x12` interior branch) and exact SHA-256 `ptEmptyAt` / `ptRoot .empty` chain across depths
`0, 1, 2, 3, 4`. -/
theorem kt_sha256_domain_tags_and_empty_chain :
    ptEmptyLeafInput = [0x10] ∧
    ptLeafInput [0xaa, 0xbb] = [0x11, 0xaa, 0xbb] ∧
    ptLeafPreimage none = ptEmptyLeafInput ∧
    ptLeafPreimage (some [0xaa, 0xbb]) = ptLeafInput [0xaa, 0xbb] ∧
    ptNodeInput id [0x01] [0x02] = [0x12, 0x01, 0x02] ∧
    ptEmptyLeafInput ≠ ptLeafInput [] ∧
    ptEmptyLeafInput ≠ ptNodeInput id [] [] ∧
    ptLeafInput [0x01, 0x02] ≠ ptNodeInput id [0x01] [0x02] ∧
    ptEmptyAt sha256UInt8 id 0 = ptEmpty0Exp ∧
    ptEmptyAt sha256UInt8 id 1 = ptEmpty1Exp ∧
    ptEmptyAt sha256UInt8 id 2 = ptEmpty2Exp ∧
    ptEmptyAt sha256UInt8 id 3 = ptEmpty3Exp ∧
    ptEmptyAt sha256UInt8 id 4 = ptEmpty4Exp ∧
    ptRoot sha256UInt8 id 0 .empty = ptEmpty0Exp ∧
    ptRoot sha256UInt8 id 4 .empty = ptEmpty4Exp :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide,
    ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1,
    ptEmptyAt_eqs.2.2.2.1, ptEmptyAt_eqs.2.2.2.2,
    ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.2.2.2⟩

/-! ### 2. Depth-3 multi-key sparse prefix tree: sibling split, update, proofs, and tamper checks -/

private abbrev idx3A : List Bool := [false, true, false]
private abbrev idx3B : List Bool := [false, true, true]
private abbrev idx3C : List Bool := [true, false, true]
private abbrev idx3Absent : List Bool := [true, true, false]

private abbrev tree3V1 : SparsePrefixTree :=
  ptInsert 3 (ptInsert 3 (ptInsert 3 .empty idx3A val3A1) idx3B val3B) idx3C val3C

private abbrev tree3V2 : SparsePrefixTree :=
  ptInsert 3 tree3V1 idx3A val3A2

/-- Depth-3 multi-key `ptInsert` / `ptLookup` / `ptRoot` / `ptProof` and `verifyPrefixProof = true`
across a shared-prefix sibling split (`010`/`011`), key rotation (`val3A1 → val3A2`), and
non-inclusion (`idx3Absent`). -/
theorem kt_sha256_depth3_tree_and_proofs :
    ptLookup 3 tree3V1 idx3A = some val3A1 ∧
    ptLookup 3 tree3V1 idx3B = some val3B ∧
    ptLookup 3 tree3V1 idx3C = some val3C ∧
    ptLookup 3 tree3V1 idx3Absent = none ∧
    ptLookup 3 tree3V2 idx3A = some val3A2 ∧
    ptLookup 3 tree3V2 idx3B = some val3B ∧
    ptLookup 3 tree3V2 idx3C = some val3C ∧
    ptLookup 3 tree3V2 idx3Absent = none ∧
    ptRoot sha256UInt8 id 3 tree3V1 = r3_v1 ∧
    ptRoot sha256UInt8 id 3 tree3V2 = r3_v2 ∧
    r3_v1 ≠ r3_v2 ∧
    ptProof sha256UInt8 id 3 tree3V1 idx3A = [h3B, ptEmpty1Exp, n3_1] ∧
    ptProof sha256UInt8 id 3 tree3V1 idx3B = [h3A1, ptEmpty1Exp, n3_1] ∧
    ptProof sha256UInt8 id 3 tree3V2 idx3A = [h3B, ptEmpty1Exp, n3_1] ∧
    ptProof sha256UInt8 id 3 tree3V2 idx3Absent = [ptEmpty0Exp, n3_10, n3_0_v2] ∧
    verifyPrefixProof sha256UInt8 id 3 idx3A (some val3A1) [h3B, ptEmpty1Exp, n3_1] r3_v1 = true ∧
    verifyPrefixProof sha256UInt8 id 3 idx3B (some val3B) [h3A1, ptEmpty1Exp, n3_1] r3_v1 = true ∧
    verifyPrefixProof sha256UInt8 id 3 idx3A (some val3A2) [h3B, ptEmpty1Exp, n3_1] r3_v2 = true ∧
    verifyPrefixProof sha256UInt8 id 3 idx3Absent none [ptEmpty0Exp, n3_10, n3_0_v2] r3_v2 =
      true := by
  have hroot1 : ptRoot sha256UInt8 id 3 tree3V1 = r3_v1 := by
    simp only [tree3V1, ptInsert, Bool.false_eq_true, ↓reduceIte, ptRoot,
      ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, h_h3A1, h_h3B, h_h3C,
      h_n3_01_v1, h_n3_10, h_n3_0_v1, h_n3_1, h_r3_v1]
  have hroot2 : ptRoot sha256UInt8 id 3 tree3V2 = r3_v2 := by
    simp only [tree3V2, tree3V1, ptInsert, Bool.false_eq_true, ↓reduceIte, ptRoot,
      ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, h_h3A2, h_h3B, h_h3C,
      h_n3_01_v2, h_n3_10, h_n3_0_v2, h_n3_1, h_r3_v2]
  have hpfA1 : ptProof sha256UInt8 id 3 tree3V1 idx3A = [h3B, ptEmpty1Exp, n3_1] := by
    simp only [tree3V1, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof, ptRoot,
      ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, h_h3B, h_h3C, h_n3_10, h_n3_1,
      List.nil_append, List.cons_append]
  have hpfB1 : ptProof sha256UInt8 id 3 tree3V1 idx3B = [h3A1, ptEmpty1Exp, n3_1] := by
    simp only [tree3V1, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof, ptRoot,
      ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, h_h3A1, h_h3C, h_n3_10, h_n3_1,
      List.nil_append, List.cons_append]
  have hpfA2 : ptProof sha256UInt8 id 3 tree3V2 idx3A = [h3B, ptEmpty1Exp, n3_1] := by
    simp only [tree3V2, tree3V1, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof, ptRoot,
      ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, h_h3B, h_h3C, h_n3_10, h_n3_1,
      List.nil_append, List.cons_append]
  have hpfAbs : ptProof sha256UInt8 id 3 tree3V2 idx3Absent = [ptEmpty0Exp, n3_10, n3_0_v2] := by
    simp only [tree3V2, tree3V1, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof, ptRoot,
      ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, h_h3A2, h_h3B, h_h3C, h_n3_01_v2, h_n3_10, h_n3_0_v2,
      List.nil_append, List.cons_append]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hroot1, hroot2, by decide,
    hpfA1, hpfB1, hpfA2, hpfAbs, ?_, ?_, ?_, ?_⟩
  · refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold3]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_h3A1, h_n3_01_v1, h_n3_0_v1, h_r3_v1]
  · refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold3]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_h3B, h_n3_01_v1, h_n3_0_v1, h_r3_v1]
  · refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold3]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_h3A2, h_n3_01_v2, h_n3_0_v2, h_r3_v2]
  · refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold3]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_ptEmpty0, h_ptEmpty1, h_n3_1, h_r3_v2]

/-- Concrete `verifyPrefixProof = false` tamper rejections on `tree3V2`: wrong/stale value, flipped
leaf-level sibling byte, presence claimed for absent leaf, absence claimed for present leaf, wrong
root, and truncated sibling path. -/
theorem kt_sha256_depth3_tamper_rejections :
    verifyPrefixProof sha256UInt8 id 3 idx3A (some val3A1) [h3B, ptEmpty1Exp, n3_1] r3_v2 = false ∧
    verifyPrefixProof sha256UInt8 id 3 idx3A (some val3A2)
      [flipFirstUInt8 h3B, ptEmpty1Exp, n3_1] r3_v2 = false ∧
    verifyPrefixProof sha256UInt8 id 3 idx3Absent (some val3A2)
      [ptEmpty0Exp, n3_10, n3_0_v2] r3_v2 = false ∧
    verifyPrefixProof sha256UInt8 id 3 idx3A none [h3B, ptEmpty1Exp, n3_1] r3_v2 = false ∧
    verifyPrefixProof sha256UInt8 id 3 idx3A (some val3A2)
      [h3B, ptEmpty1Exp, n3_1] (flipFirstUInt8 r3_v2) = false ∧
    verifyPrefixProof sha256UInt8 id 3 idx3A (some val3A2) [ptEmpty1Exp, n3_1] r3_v2 = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide⟩
  · refine verifyPrefix_false_of_fold (got := r3_v1) ?_ (by decide)
    rw [ptFold3]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_h3A1, h_n3_01_v1, h_n3_0_v1, h_r3_v1]
  · refine verifyPrefix_false_of_fold (got := r3_v2) ?_ (by decide)
    rw [ptFold3]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_h3A2, h_n3_01_v2, h_n3_0_v2, h_r3_v2]

/-! ### 3. Depth-4 multi-epoch Key Transparency log (`epochs = 0..3`), receipts, and equivocation -/

private abbrev idxDave : List Bool := [false, false, false, false]
private abbrev idxFrank : List Bool := [false, false, false, true]
private abbrev idxErin : List Bool := [true, true, false, true]
private abbrev idxGrace : List Bool := [true, false, false, false]

private abbrev ktEp0 : SparsePrefixTree := ptInsert 4 .empty idxDave keyDaveV1
private abbrev ktEp1 : SparsePrefixTree := ptInsert 4 ktEp0 idxFrank keyFrankV1
private abbrev ktEp2 : SparsePrefixTree :=
  ptInsert 4 (ptInsert 4 ktEp1 idxDave keyDaveV2) idxErin keyErinV1
private abbrev ktEp3 : SparsePrefixTree := ptInsert 4 ktEp2 idxFrank keyFrankV2
private abbrev ktEpochs : List SparsePrefixTree := [ktEp0, ktEp1, ktEp2, ktEp3]

private theorem ktEp0_root : ptRoot sha256UInt8 id 4 ktEp0 = ep0RootExp := by
  simp only [ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptRoot,
    ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, ptEmptyAt_eqs.2.2.2.1,
    h_hDave1, h_n4_000_ep0, h_n4_00_ep0, h_n4_0_ep0, h_ep0Root]

private theorem ktEp1_root : ptRoot sha256UInt8 id 4 ktEp1 = ep1RootExp := by
  simp only [ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptRoot,
    ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, ptEmptyAt_eqs.2.2.2.1,
    h_hDave1, h_hFrank1, h_n4_000_ep1, h_n4_00_ep1, h_n4_0_ep1, h_ep1Root]

private theorem ktEp2_root : ptRoot sha256UInt8 id 4 ktEp2 = ep2RootExp := by
  simp only [ktEp2, ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptRoot,
    ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1,
    h_hDave2, h_hFrank1, h_hErin1, h_n4_000_ep2, h_n4_00_ep2, h_n4_0_ep2,
    h_n4_110, h_n4_11, h_n4_1_ep2, h_ep2Root]

private theorem ktEp3_root : ptRoot sha256UInt8 id 4 ktEp3 = ep3RootExp := by
  simp only [ktEp3, ktEp2, ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptRoot,
    ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1,
    h_hDave2, h_hFrank2, h_hErin1, h_n4_000_ep3, h_n4_00_ep3, h_n4_0_ep3,
    h_n4_110, h_n4_11, h_n4_1_ep2, h_ep3Root]

private theorem ktEpochRoots_eq :
    ktEpochRoots sha256UInt8 id 4 ktEpochs = [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] := by
  simp only [ktEpochRoots, ktEpochs, List.map_cons, List.map_nil, id_eq,
    ktEp0_root, ktEp1_root, ktEp2_root, ktEp3_root]

private theorem mth_ep01 : mth sha256UInt8 id [ep0RootExp, ep1RootExp] = logRoot2Exp := by
  rw [mth_of_two_le sha256UInt8 id (by decide)]
  exact (congrArg₂ (nodeHash sha256UInt8 id) h_tlogEp0 h_tlogEp1).trans h_logRoot2

private theorem mth_ep23 : mth sha256UInt8 id [ep2RootExp, ep3RootExp] = tlogEp23Exp := by
  rw [mth_of_two_le sha256UInt8 id (by decide)]
  exact (congrArg₂ (nodeHash sha256UInt8 id) h_tlogEp2 h_tlogEp3).trans h_tlogEp23

private theorem ktLogRoot_ep4 : ktLogRoot sha256UInt8 id 4 ktEpochs = logRoot4Exp := by
  rw [ktLogRoot, ktEpochRoots_eq, mth_of_two_le sha256UInt8 id (by decide)]
  exact (congrArg₂ (nodeHash sha256UInt8 id) mth_ep01 mth_ep23).trans h_logRoot4

/-- Deterministic SHA-256 VRF-style index derivation, 4-epoch `ktEpochRoots`, and RFC 9162
`ktLogRoot` across epoch prefixes `1, 2, 3, 4` (including key rotation for Dave at epoch 2 and
Frank at epoch 3). -/
theorem kt_sha256_vrf_and_four_epoch_log :
    sha256VRFProof ktVrfPK labelDave = pfDaveExp ∧
    sha256VRFProof ktVrfPK labelFrank = pfFrankExp ∧
    sha256VRFProof ktVrfPK labelErin = pfErinExp ∧
    sha256VRFProof ktVrfPK labelGrace = pfGraceExp ∧
    sha256VRFIndex 4 pfDaveExp = idxDave ∧
    sha256VRFIndex 4 pfFrankExp = idxFrank ∧
    sha256VRFIndex 4 pfErinExp = idxErin ∧
    sha256VRFIndex 4 pfGraceExp = idxGrace ∧
    ktEpochRoots sha256UInt8 id 4 ktEpochs = [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] ∧
    ktLogRoot sha256UInt8 id 4 [ktEp0] = tlogEp0Exp ∧
    ktLogRoot sha256UInt8 id 4 [ktEp0, ktEp1] = logRoot2Exp ∧
    ktLogRoot sha256UInt8 id 4 [ktEp0, ktEp1, ktEp2] = logRoot3Exp ∧
    ktLogRoot sha256UInt8 id 4 ktEpochs = logRoot4Exp := by
  refine ⟨h_pfDave, h_pfFrank, h_pfErin, h_pfGrace, rfl, rfl, rfl, rfl, ktEpochRoots_eq,
    ?_, ?_, ?_, ktLogRoot_ep4⟩
  · simp only [ktLogRoot, ktEpochRoots, List.map_cons, List.map_nil, id_eq, ktEp0_root,
      mth_singleton, h_tlogEp0]
  · simp only [ktLogRoot, ktEpochRoots, List.map_cons, List.map_nil, id_eq, ktEp0_root, ktEp1_root]
    exact mth_ep01
  · simp only [ktLogRoot, ktEpochRoots, List.map_cons, List.map_nil, id_eq,
      ktEp0_root, ktEp1_root, ktEp2_root]
    rw [mth_of_two_le sha256UInt8 id (by decide)]
    exact (congrArg₂ (nodeHash sha256UInt8 id) mth_ep01 h_tlogEp2).trans h_logRoot3

private def rcptDaveEp0 : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxDave, pfDaveExp, ep0RootExp, [tlogEp1Exp, tlogEp23Exp],
    [ptEmpty0Exp, ptEmpty1Exp, ptEmpty2Exp, ptEmpty3Exp]⟩
private def rcptFrankEp0Abs : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxFrank, pfFrankExp, ep0RootExp, [tlogEp1Exp, tlogEp23Exp],
    [hDave1, ptEmpty1Exp, ptEmpty2Exp, ptEmpty3Exp]⟩
private def rcptFrankEp1 : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxFrank, pfFrankExp, ep1RootExp, [tlogEp0Exp, tlogEp23Exp],
    [hDave1, ptEmpty1Exp, ptEmpty2Exp, ptEmpty3Exp]⟩
private def rcptDaveEp2 : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxDave, pfDaveExp, ep2RootExp, [tlogEp3Exp, logRoot2Exp],
    [hFrank1, ptEmpty1Exp, ptEmpty2Exp, n4_1_ep2]⟩
private def rcptFrankEp2 : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxFrank, pfFrankExp, ep2RootExp, [tlogEp3Exp, logRoot2Exp],
    [hDave2, ptEmpty1Exp, ptEmpty2Exp, n4_1_ep2]⟩
private def rcptErinEp2 : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxErin, pfErinExp, ep2RootExp, [tlogEp3Exp, logRoot2Exp],
    [ptEmpty0Exp, ptEmpty1Exp, ptEmpty2Exp, n4_0_ep2]⟩
private def rcptGraceEp2Abs : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxGrace, pfGraceExp, ep2RootExp, [tlogEp3Exp, logRoot2Exp],
    [ptEmpty0Exp, ptEmpty1Exp, n4_11, n4_0_ep2]⟩
private def rcptFrankEp3 : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxFrank, pfFrankExp, ep3RootExp, [tlogEp2Exp, logRoot2Exp],
    [hDave2, ptEmpty1Exp, ptEmpty2Exp, n4_1_ep2]⟩
private def rcptGraceEp3Abs : KTLookupReceipt (List UInt8) (List UInt8) :=
  ⟨idxGrace, pfGraceExp, ep3RootExp, [tlogEp2Exp, logRoot2Exp],
    [ptEmpty0Exp, ptEmpty1Exp, n4_11, n4_0_ep3]⟩

private theorem incProof_ep0 :
    inclusionProof sha256UInt8 id [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] 0 =
      [tlogEp1Exp, tlogEp23Exp] := by
  change (inclusionProof sha256UInt8 id [ep0RootExp] 0 ++ [mth sha256UInt8 id [ep1RootExp]]) ++
    [mth sha256UInt8 id [ep2RootExp, ep3RootExp]] = _
  rw [mth_singleton, h_tlogEp1, mth_ep23]; rfl
private theorem incProof_ep1 :
    inclusionProof sha256UInt8 id [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] 1 =
      [tlogEp0Exp, tlogEp23Exp] := by
  change (inclusionProof sha256UInt8 id [ep1RootExp] 0 ++ [mth sha256UInt8 id [ep0RootExp]]) ++
    [mth sha256UInt8 id [ep2RootExp, ep3RootExp]] = _
  rw [mth_singleton, h_tlogEp0, mth_ep23]; rfl
private theorem incProof_ep2 :
    inclusionProof sha256UInt8 id [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] 2 =
      [tlogEp3Exp, logRoot2Exp] := by
  change (inclusionProof sha256UInt8 id [ep2RootExp] 0 ++ [mth sha256UInt8 id [ep3RootExp]]) ++
    [mth sha256UInt8 id [ep0RootExp, ep1RootExp]] = _
  rw [mth_singleton, h_tlogEp3, mth_ep01]; rfl
private theorem incProof_ep3 :
    inclusionProof sha256UInt8 id [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] 3 =
      [tlogEp2Exp, logRoot2Exp] := by
  change (inclusionProof sha256UInt8 id [ep3RootExp] 0 ++ [mth sha256UInt8 id [ep2RootExp]]) ++
    [mth sha256UInt8 id [ep0RootExp, ep1RootExp]] = _
  rw [mth_singleton, h_tlogEp2, mth_ep01]; rfl

private theorem verifyInc_ep {i : ℕ} (hi : i < 4) {p : List (List UInt8)}
    (hp : inclusionProof sha256UInt8 id [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] i = p) :
    verifyInclusion sha256UInt8 id i 4
      ([ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp][i]'hi) p logRoot4Exp = true := by
  have h := verifyInclusion_inclusionProof sha256UInt8 id ⟨32, length_sha256UInt8⟩
    [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] (index := i) hi
  rw [hp, show mth sha256UInt8 id [ep0RootExp, ep1RootExp, ep2RootExp, ep3RootExp] =
    logRoot4Exp from by rw [← ktEpochRoots_eq]; exact ktLogRoot_ep4] at h
  exact h

private theorem verifyInc_ep0 :
    verifyInclusion sha256UInt8 id 0 4 ep0RootExp [tlogEp1Exp, tlogEp23Exp] logRoot4Exp = true :=
  verifyInc_ep (i := 0) (by decide) incProof_ep0
private theorem verifyInc_ep1 :
    verifyInclusion sha256UInt8 id 1 4 ep1RootExp [tlogEp0Exp, tlogEp23Exp] logRoot4Exp = true :=
  verifyInc_ep (i := 1) (by decide) incProof_ep1
private theorem verifyInc_ep2 :
    verifyInclusion sha256UInt8 id 2 4 ep2RootExp [tlogEp3Exp, logRoot2Exp] logRoot4Exp = true :=
  verifyInc_ep (i := 2) (by decide) incProof_ep2
private theorem verifyInc_ep3 :
    verifyInclusion sha256UInt8 id 3 4 ep3RootExp [tlogEp2Exp, logRoot2Exp] logRoot4Exp = true :=
  verifyInc_ep (i := 3) (by decide) incProof_ep3

private theorem vrfVerify_dave :
    sha256VRFVerify 4 ktVrfPK labelDave idxDave pfDaveExp = true := by
  simp only [sha256VRFVerify, h_pfDave, beq_self_eq_true, Bool.true_and]; rfl
private theorem vrfVerify_frank :
    sha256VRFVerify 4 ktVrfPK labelFrank idxFrank pfFrankExp = true := by
  simp only [sha256VRFVerify, h_pfFrank, beq_self_eq_true, Bool.true_and]; rfl
private theorem vrfVerify_erin :
    sha256VRFVerify 4 ktVrfPK labelErin idxErin pfErinExp = true := by
  simp only [sha256VRFVerify, h_pfErin, beq_self_eq_true, Bool.true_and]; rfl
private theorem vrfVerify_grace :
    sha256VRFVerify 4 ktVrfPK labelGrace idxGrace pfGraceExp = true := by
  simp only [sha256VRFVerify, h_pfGrace, beq_self_eq_true, Bool.true_and]; rfl

private theorem prefixOk_daveEp2 :
    verifyPrefixProof sha256UInt8 id 4 idxDave (some keyDaveV2)
      [hFrank1, ptEmpty1Exp, ptEmpty2Exp, n4_1_ep2] ep2RootExp = true := by
  refine verifyPrefix_of_fold rfl rfl ?_
  rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
    h_hDave2, h_n4_000_ep2, h_n4_00_ep2, h_n4_0_ep2, h_ep2Root]

private theorem prefixOk_frankEp2 :
    verifyPrefixProof sha256UInt8 id 4 idxFrank (some keyFrankV1)
      [hDave2, ptEmpty1Exp, ptEmpty2Exp, n4_1_ep2] ep2RootExp = true := by
  refine verifyPrefix_of_fold rfl rfl ?_
  rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
    h_hFrank1, h_n4_000_ep2, h_n4_00_ep2, h_n4_0_ep2, h_ep2Root]

private theorem prefixOk_graceEp2 :
    verifyPrefixProof sha256UInt8 id 4 idxGrace none
      [ptEmpty0Exp, ptEmpty1Exp, n4_11, n4_0_ep2] ep2RootExp = true := by
  refine verifyPrefix_of_fold rfl rfl ?_
  rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
    h_ptEmpty0, h_ptEmpty1, h_ptEmpty2, h_n4_1_ep2, h_ep2Root]

/-- Exact `ktBuildLookupReceipt` construction across epochs `0, 1, 2, 3` for both inclusion
(including Dave's epoch-2 and Frank's epoch-3 key rotations) and non-inclusion receipts. -/
theorem kt_sha256_build_receipts :
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 0 idxDave pfDaveExp = rcptDaveEp0 ∧
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 0 idxFrank pfFrankExp = rcptFrankEp0Abs ∧
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 1 idxFrank pfFrankExp = rcptFrankEp1 ∧
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 2 idxDave pfDaveExp = rcptDaveEp2 ∧
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 2 idxErin pfErinExp = rcptErinEp2 ∧
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 2 idxGrace pfGraceExp = rcptGraceEp2Abs ∧
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 3 idxFrank pfFrankExp = rcptFrankEp3 ∧
    ktBuildLookupReceipt sha256UInt8 id 4 ktEpochs 3 idxGrace pfGraceExp = rcptGraceEp3Abs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep0, show ktEpochs.getD 0 .empty = ktEp0 from rfl, ktEp0_root]
    simp only [rcptDaveEp0, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof, ptRoot,
      ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, ptEmptyAt_eqs.2.2.2.1,
      List.nil_append, List.cons_append]
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep0, show ktEpochs.getD 0 .empty = ktEp0 from rfl, ktEp0_root]
    simp only [rcptFrankEp0Abs, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof, ptRoot,
      ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, ptEmptyAt_eqs.2.2.2.1, h_hDave1,
      List.nil_append, List.cons_append]
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep1, show ktEpochs.getD 1 .empty = ktEp1 from rfl, ktEp1_root]
    simp only [rcptFrankEp1, ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof,
      ptRoot, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, ptEmptyAt_eqs.2.2.2.1, h_hDave1,
      List.nil_append, List.cons_append]
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep2, show ktEpochs.getD 2 .empty = ktEp2 from rfl, ktEp2_root]
    simp only [rcptDaveEp2, ktEp2, ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof,
      ptRoot, ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, h_hFrank1, h_hErin1,
      h_n4_110, h_n4_11, h_n4_1_ep2, List.nil_append, List.cons_append]
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep2, show ktEpochs.getD 2 .empty = ktEp2 from rfl, ktEp2_root]
    simp only [rcptErinEp2, ktEp2, ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte, ptProof,
      ptRoot, ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, h_hDave2, h_hFrank1,
      h_n4_000_ep2, h_n4_00_ep2, h_n4_0_ep2, List.nil_append, List.cons_append]
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep2, show ktEpochs.getD 2 .empty = ktEp2 from rfl, ktEp2_root]
    simp only [rcptGraceEp2Abs, ktEp2, ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte,
      ptProof, ptRoot, ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, h_hDave2,
      h_hFrank1, h_hErin1, h_n4_000_ep2, h_n4_00_ep2, h_n4_0_ep2, h_n4_110, h_n4_11,
      List.nil_append, List.cons_append]
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep3, show ktEpochs.getD 3 .empty = ktEp3 from rfl, ktEp3_root]
    simp only [rcptFrankEp3, ktEp3, ktEp2, ktEp1, ktEp0, ptInsert, Bool.false_eq_true, ↓reduceIte,
      ptProof, ptRoot, ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1, h_hDave2, h_hErin1,
      h_n4_110, h_n4_11, h_n4_1_ep2, List.nil_append, List.cons_append]
  · dsimp only [ktBuildLookupReceipt]
    rw [ktEpochRoots_eq, incProof_ep3, show ktEpochs.getD 3 .empty = ktEp3 from rfl, ktEp3_root]
    simp only [rcptGraceEp3Abs, ktEp3, ktEp2, ktEp1, ktEp0, ptInsert, Bool.false_eq_true,
      ↓reduceIte, ptProof, ptRoot, ptEmptyAt_eqs.1, ptEmptyAt_eqs.2.1, ptEmptyAt_eqs.2.2.1,
      h_hDave2, h_hFrank2, h_hErin1, h_n4_000_ep3, h_n4_00_ep3, h_n4_0_ep3, h_n4_110, h_n4_11,
      List.nil_append, List.cons_append]

/-- Positive `ktVerifyLookup = true` verification across epochs `0, 1, 2, 3` for both inclusion
and non-inclusion (`none`) lookup receipts against the real SHA-256 `logRoot4Exp`. -/
theorem kt_sha256_verify_receipts :
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 0 4 logRoot4Exp
      (some keyDaveV1) rcptDaveEp0 = true ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelFrank 0 4 logRoot4Exp
      none rcptFrankEp0Abs = true ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelFrank 1 4 logRoot4Exp
      (some keyFrankV1) rcptFrankEp1 = true ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 2 4 logRoot4Exp
      (some keyDaveV2) rcptDaveEp2 = true ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelErin 2 4 logRoot4Exp
      (some keyErinV1) rcptErinEp2 = true ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelFrank 3 4 logRoot4Exp
      (some keyFrankV2) rcptFrankEp3 = true ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelGrace 3 4 logRoot4Exp
      none rcptGraceEp3Abs = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ktVerifyLookup, rcptDaveEp0, id_eq, vrfVerify_dave, verifyInc_ep0, Bool.true_and]
    refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_hDave1, h_n4_000_ep0, h_n4_00_ep0, h_n4_0_ep0, h_ep0Root]
  · simp only [ktVerifyLookup, rcptFrankEp0Abs, id_eq, vrfVerify_frank, verifyInc_ep0,
      Bool.true_and]
    refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_ptEmpty0, h_n4_000_ep0, h_n4_00_ep0, h_n4_0_ep0, h_ep0Root]
  · simp only [ktVerifyLookup, rcptFrankEp1, id_eq, vrfVerify_frank, verifyInc_ep1, Bool.true_and]
    refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_hFrank1, h_n4_000_ep1, h_n4_00_ep1, h_n4_0_ep1, h_ep1Root]
  · simp only [ktVerifyLookup, rcptDaveEp2, id_eq, vrfVerify_dave, verifyInc_ep2, Bool.true_and,
      prefixOk_daveEp2]
  · simp only [ktVerifyLookup, rcptErinEp2, id_eq, vrfVerify_erin, verifyInc_ep2, Bool.true_and]
    refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_hErin1, h_n4_110, h_n4_11, h_n4_1_ep2, h_ep2Root]
  · simp only [ktVerifyLookup, rcptFrankEp3, id_eq, vrfVerify_frank, verifyInc_ep3, Bool.true_and]
    refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_hFrank2, h_n4_000_ep3, h_n4_00_ep3, h_n4_0_ep3, h_ep3Root]
  · simp only [ktVerifyLookup, rcptGraceEp3Abs, id_eq, vrfVerify_grace, verifyInc_ep3,
      Bool.true_and]
    refine verifyPrefix_of_fold rfl rfl ?_
    rw [ptFold4]; simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_ptEmpty0, h_ptEmpty1, h_ptEmpty2, h_n4_1_ep2, h_ep3Root]

/-- Concrete `ktVerifyLookup = false` tamper rejections: wrong epoch (`1` vs `2`), stale epoch-0
key claimed at epoch 2, tampered RFC 9162 `epochLogProof`, tampered `prefixSiblings`, invalid
`vrfProof`, tampered `logRoot`, out-of-range epoch (`4` for `numEpochs = 4`), and presence claimed
for an absent label. -/
theorem kt_sha256_lookup_tamper_rejections :
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 1 4 logRoot4Exp
      (some keyDaveV2) rcptDaveEp2 = false ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 2 4 logRoot4Exp
      (some keyDaveV1) rcptDaveEp2 = false ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 2 4 logRoot4Exp
      (some keyDaveV2)
      { rcptDaveEp2 with epochLogProof := [flipFirstUInt8 tlogEp3Exp, logRoot2Exp] } = false ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 2 4 logRoot4Exp
      (some keyDaveV2)
      { rcptDaveEp2 with
          prefixSiblings := [flipFirstUInt8 hFrank1, ptEmpty1Exp, ptEmpty2Exp, n4_1_ep2] } =
      false ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 2 4 logRoot4Exp
      (some keyDaveV2) { rcptDaveEp2 with vrfProof := flipFirstUInt8 pfDaveExp } = false ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 2 4
      (flipFirstUInt8 logRoot4Exp) (some keyDaveV2) rcptDaveEp2 = false ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelDave 4 4 logRoot4Exp
      (some keyDaveV2) rcptDaveEp2 = false ∧
    ktVerifyLookup sha256UInt8 id 4 (sha256VRFVerify 4) ktVrfPK labelGrace 3 4 logRoot4Exp
      (some keyDaveV2) rcptGraceEp3Abs = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ktVerifyLookup, rcptDaveEp2, id_eq, vrfVerify_dave, Bool.true_and, prefixOk_daveEp2,
      Bool.and_true]
    decide +kernel
  · simp only [ktVerifyLookup, rcptDaveEp2, id_eq, vrfVerify_dave, verifyInc_ep2, Bool.true_and]
    rw [verifyPrefixProof, ptFold4]
    simp only [ptLeafPreimage, Bool.false_eq_true, ↓reduceIte,
      h_hDave1, h_n4_000_ep1, h_n4_00_ep1, h_n4_0_ep1]
    decide +kernel
  · simp only [ktVerifyLookup, rcptDaveEp2, id_eq, vrfVerify_dave, Bool.true_and, prefixOk_daveEp2,
      Bool.and_true]
    decide +kernel
  · simp only [ktVerifyLookup, rcptDaveEp2, id_eq, vrfVerify_dave, verifyInc_ep2, Bool.true_and]
    decide +kernel
  · simp only [ktVerifyLookup, rcptDaveEp2, sha256VRFVerify, h_pfDave]
    decide
  · simp only [ktVerifyLookup, rcptDaveEp2, id_eq, vrfVerify_dave, Bool.true_and, prefixOk_daveEp2,
      Bool.and_true]
    decide +kernel
  · simp only [ktVerifyLookup, rcptDaveEp2, id_eq, vrfVerify_dave, Bool.true_and, prefixOk_daveEp2,
      Bool.and_true]
    decide
  · simp only [ktVerifyLookup, rcptGraceEp3Abs, id_eq, vrfVerify_grace, verifyInc_ep3,
      Bool.true_and]
    decide +kernel

/-- Concrete real-SHA-256 `isKTDirectoryEquivocation = true` detection on two inconsistent epoch-2
receipts for `labelDave` under the non-unique `equivocatingVRFVerify` (covering both conflicting
key commitments `some keyDaveV2 ≠ some keyFrankV1` and inclusion-vs-absence
`some keyDaveV2 ≠ none`), together with `isVRFUniquenessBreak = true`, contrasted against strict
rejection (`= false`) under the unique `sha256VRFVerify 4` and when values agree. -/
theorem kt_sha256_directory_equivocation_detection :
    let validPK := fun pk : List UInt8 => pk == ktVrfPK
    let eqTwoKeys : KTDirectoryEquivocationOutput (List UInt8) (List UInt8) (List UInt8) :=
      ⟨ktVrfPK, labelDave, 2, 4, logRoot4Exp, some keyDaveV2, some keyFrankV1,
        rcptDaveEp2, rcptFrankEp2⟩
    let eqIncVsAbs : KTDirectoryEquivocationOutput (List UInt8) (List UInt8) (List UInt8) :=
      ⟨ktVrfPK, labelDave, 2, 4, logRoot4Exp, some keyDaveV2, none,
        rcptDaveEp2, rcptGraceEp2Abs⟩
    let eqSameVal : KTDirectoryEquivocationOutput (List UInt8) (List UInt8) (List UInt8) :=
      ⟨ktVrfPK, labelDave, 2, 4, logRoot4Exp, some keyDaveV2, some keyDaveV2,
        rcptDaveEp2, rcptDaveEp2⟩
    let vrfBreak : VRFUniquenessOutput (List UInt8) (List UInt8) :=
      ⟨ktVrfPK, labelDave, idxDave, pfDaveExp, idxFrank, pfFrankExp⟩
    isKTDirectoryEquivocation sha256UInt8 id 4 validPK equivocatingVRFVerify eqTwoKeys = true ∧
    isKTDirectoryEquivocation sha256UInt8 id 4 validPK equivocatingVRFVerify eqIncVsAbs = true ∧
    isVRFUniquenessBreak validPK equivocatingVRFVerify vrfBreak = true ∧
    isKTDirectoryEquivocation sha256UInt8 id 4 validPK (sha256VRFVerify 4) eqTwoKeys = false ∧
    isKTDirectoryEquivocation sha256UInt8 id 4 validPK (sha256VRFVerify 4) eqIncVsAbs = false ∧
    isVRFUniquenessBreak validPK (sha256VRFVerify 4) vrfBreak = false ∧
    isKTDirectoryEquivocation sha256UInt8 id 4 validPK equivocatingVRFVerify eqSameVal = false := by
  have heqD : equivocatingVRFVerify ktVrfPK labelDave idxDave pfDaveExp = true := by
    simp only [equivocatingVRFVerify, vrfVerify_dave, Bool.true_or]
  have heqF : equivocatingVRFVerify ktVrfPK labelDave idxFrank pfFrankExp = true := by
    simp only [equivocatingVRFVerify, beq_self_eq_true, vrfVerify_frank, Bool.true_or,
      Bool.true_and, Bool.or_true]
  have heqG : equivocatingVRFVerify ktVrfPK labelDave idxGrace pfGraceExp = true := by
    simp only [equivocatingVRFVerify, beq_self_eq_true, vrfVerify_grace, Bool.or_true,
      Bool.true_and]
  have hneqF : sha256VRFVerify 4 ktVrfPK labelDave idxFrank pfFrankExp = false := by
    simp only [sha256VRFVerify, h_pfDave]; decide
  have hneqG : sha256VRFVerify 4 ktVrfPK labelDave idxGrace pfGraceExp = false := by
    simp only [sha256VRFVerify, h_pfDave]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [isKTDirectoryEquivocation, ktVerifyLookup, rcptDaveEp2, rcptFrankEp2, id_eq,
      beq_self_eq_true, heqD, heqF, verifyInc_ep2, prefixOk_daveEp2, prefixOk_frankEp2,
      Bool.true_and, Bool.and_true]
    decide
  · simp only [isKTDirectoryEquivocation, ktVerifyLookup, rcptDaveEp2, rcptGraceEp2Abs, id_eq,
      beq_self_eq_true, heqD, heqG, verifyInc_ep2, prefixOk_daveEp2, prefixOk_graceEp2,
      Bool.true_and, Bool.and_true]
    decide
  · simp only [isVRFUniquenessBreak, beq_self_eq_true, heqD, heqF, Bool.true_and, Bool.and_true]
    decide
  · simp only [isKTDirectoryEquivocation, ktVerifyLookup, rcptDaveEp2, rcptFrankEp2, id_eq,
      beq_self_eq_true, hneqF, Bool.false_and, Bool.and_false]
  · simp only [isKTDirectoryEquivocation, ktVerifyLookup, rcptDaveEp2, rcptGraceEp2Abs, id_eq,
      beq_self_eq_true, hneqG, Bool.false_and, Bool.and_false]
  · simp only [isVRFUniquenessBreak, hneqF, Bool.and_false]
  · simp only [isKTDirectoryEquivocation, bne_self_eq_false, Bool.and_false, Bool.false_and]

end CslibFrontierTests.Crypto.Vectors.KeyTransparencySha256
