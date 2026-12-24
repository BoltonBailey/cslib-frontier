# Katz–Lindell (3rd ed., 2020) citation index

Primary source: Jonathan Katz and Yehuda Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC Press, 2020 (ISBN `9780815354369`; bibliography key `KatzLindell2020`).

Jonathan Katz contributed the original index in [PR #9675](https://github.com/cslib-community/cslib-frontier/pull/9675).

Snapshot verified against `origin/main` commit `0828a006e35f418d8cfa6cc93224c438e10be800` (`CslibFrontier/`, `CslibFrontierResults/`, and pinned upstream CSLib). Source inspection only; no Lean build was run.

## Scope and source attribution

- **Verified against primary TOC (`toc-preface-3rd.pdf`):** Chapter titles, section structure, and chapter page ranges across Chapters 1–15 and Appendices A–B were checked directly against the authors' 3rd-edition Table of Contents and Preface at [cs.umd.edu/~jkatz/imc/toc-preface-3rd.pdf](https://www.cs.umd.edu/~jkatz/imc/toc-preface-3rd.pdf).
- **Copied from existing repository `KatzLindell2020` citations (not independently checked against the closed-access full text):** Numbered item identifiers, titles, and item-level page locators in the tables below are compiled from existing `KatzLindell2020` citations in `CslibFrontier/` and `CslibFrontierResults/`. Because `toc-preface-3rd.pdf` does not contain numbered theorem statements, those item numbers and statements are **not** independently verified against the 3rd-edition body text.
- **Citation index:** The original index listed **94 numbered items** already cited in `cslib-frontier`, with section-level cross-references to [Boneh–Shoup (2023)](boneh-shoup-2023.md) or original papers. The [Books page](https://www.cslib.io/cslib-frontier/viz/textbooks.html#book=katz-lindell) makes the numbered items searchable. A book-wide coverage percentage would require an inventory that also includes items without Lean citations.

## Chapter 1: Introduction

Printed pp. 1–22 (TOC): motivation, classical ciphers, and principles of modern cryptography. Contains no indexed items here.

## Chapter 2: Perfectly Secret Encryption

Printed pp. 23–40 (TOC). `cslib-frontier` and upstream CSLib also cover the one-time pad, counting/predicate/independence characterizations of perfect secrecy, and Shannon's theorem (`∣K∣ ≥ ∣M∣`) under [Boneh–Shoup (2023)](boneh-shoup-2023.md) (Chapter 2) in [Characterization.lean](../CslibFrontier/Crypto/Protocols/PerfectSecrecy/Characterization.lean) and [ShannonCiphers.lean](../CslibFrontier/Crypto/Protocols/PerfectSecrecy/ShannonCiphers.lean).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Def. 2.3, Perfect indistinguishability | Definition | — | **Covered.** `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.CiphertextIndist` in upstream CSLib (`Crypto/Protocols/PerfectSecrecy/Defs.lean`), equivalent to `PerfectlySecret` via `perfectlySecret_iff_ciphertextIndist` and bridged to posterior secrecy in [Characterization.lean](../CslibFrontier/Crypto/Protocols/PerfectSecrecy/Characterization.lean) and [ShannonCiphers.lean](../CslibFrontier/Crypto/Protocols/PerfectSecrecy/ShannonCiphers.lean). |

## Chapter 3: Private-Key Encryption

Printed pp. 43–104 (TOC). In addition to the items below, `cslib-frontier` covers PRGs, Yao's next-bit theorem, parallel PRG composition, PRFs, PRPs, and CPA security from a PRF under [Boneh–Shoup (2023)](boneh-shoup-2023.md) (Chapters 3–5).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Def. 3.21, CPA-security | Definition | — | **Partial.** [PublicKeyCPA.lean](../CslibFrontier/Crypto/Computational/Encryption/PublicKeyCPA.lean) formalizes the *public-key* adaptation (`Cslib.Crypto.PKE.cpaOracleExperiment`, `Cslib.Crypto.Encryption.cpaOracleGameOn`, `Cslib.Crypto.Encryption.WordINDCPAOracle`) under the equal-length rule rather than the private-key CPA oracle game (see Def. 3.22 below for the private-key left-or-right block-mode form). |
| Def. 3.22, Multiple-encryption CPA-security (left-or-right) | Definition | — | **Covered.** `Cslib.Crypto.blockModeCpaExperiment` in [RandomFunctionHybrid.lean](../CslibFrontier/Crypto/Computational/Encryption/RandomFunctionHybrid.lean), `Cslib.Crypto.ctrCpaGame` in [CTRMode.lean](../CslibFrontier/Crypto/Computational/Encryption/CTRMode.lean), and `Cslib.Crypto.ofbCpaGame` in [OFBMode.lean](../CslibFrontier/Crypto/Computational/Encryption/OFBMode.lean). |
| Thm. 3.23, Single-message CPA-security implies multi-message CPA-security | Theorem | — | **Partial.** Proved in the public-key setting as `Cslib.Crypto.Encryption.INDCPAOn.wordINDCPAOracleOn` in [PublicKeyCPA.lean](../CslibFrontier/Crypto/Computational/Encryption/PublicKeyCPA.lean) (Prop. 12.3); cited in [OFBMode.lean](../CslibFrontier/Crypto/Computational/Encryption/OFBMode.lean) for symmetric left-or-right equivalence. |
| Thm. 3.33, CTR mode is CPA-secure for a PRF | Theorem | §3.6.3, p. 93 | **Covered.** `Cslib.Crypto.PseudorandomFunction.indcpa_ctrWordEncrypt` in [CTRMode/Uniform.lean](../CslibFrontier/Crypto/Computational/Encryption/CTRMode/Uniform.lean) (registered `ctr-mode-cpa` under [Boneh–Shoup (2023)](boneh-shoup-2023.md) Thm. 5.3; concrete finite-instance reduction steps `Cslib.Crypto.advantage_ctrCpaGame_ctrModCounter_le` and `Cslib.Crypto.advantage_ctrCpaGame_le` in [CTRMode.lean](../CslibFrontier/Crypto/Computational/Encryption/CTRMode.lean)), together with OFB-mode CPA security `Cslib.Crypto.PseudorandomFunction.indcpa_ofbWordEncrypt` in [OFBMode/Uniform.lean](../CslibFrontier/Crypto/Computational/Encryption/OFBMode/Uniform.lean) (§3.6.3, p. 92; registered `ofb-mode-cpa` under [Boneh–Shoup (2023)](boneh-shoup-2023.md) Ex. 5.15(b), concrete finite-instance step `Cslib.Crypto.advantage_ofbCpaGame_le` in [OFBMode.lean](../CslibFrontier/Crypto/Computational/Encryption/OFBMode.lean)). |
| Ex. 3.21, Linear XOR-keyed encryption | Exercise | — | **Covered.** `Cslib.Crypto.xorFunctionCipher` in [Modes.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/Modes.lean). |
| Ex. 3.25, Additive-IV two-block permutation mode | Exercise | — | **Covered.** `Cslib.Crypto.additiveModeCipher` and `Cslib.Crypto.additiveModeDistinguisher_spec` in [Modes.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/Modes.lean). |
| Ex. 3.28(a), Every PRF is a weak PRF | Exercise | — | **Covered.** `Cslib.Crypto.WeakPseudorandomFunction` and `Cslib.Crypto.PseudorandomFunction.weakPseudorandomFunction` in [WeakPRF.lean](../CslibFrontier/Crypto/Computational/WeakPRF.lean). |
| Ex. 3.28(b), A weak PRF need not be a PRF | Exercise | — | **Covered.** `Cslib.Crypto.PseudorandomFunction.exists_weak_not_pseudorandom` in [WeakPRF.lean](../CslibFrontier/Crypto/Computational/WeakPRF.lean). |
| Ex. 3.29, Single-bit flip and IV modification in CBC/OFB/CTR | Exercise | — | **Covered.** `Cslib.Crypto.maskBlockDecrypt_flipBit`, `Cslib.Crypto.maskBlockDecrypt_changeIV`, and `Cslib.Crypto.cbcBlockDecrypt_flipBit` in [Modes.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/Modes.lean). |
| Ex. 3.30, Dropped-block resynchronization (CBC) vs. desynchronization (OFB/CTR) | Exercise | — | **Covered.** `Cslib.Crypto.cbcBlockDecrypt_dropBlock` and `Cslib.Crypto.maskBlockDecrypt_dropBlock` in [Modes.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/Modes.lean). |
| Ex. 3.32, Overlapping-counter nonce-CTR keystream recovery | Exercise | — | **Covered.** `Cslib.Crypto.ctrEncryptBlocks_overlapping_nonce` and `Cslib.Crypto.advantage_overlappingStreamGame_eq` in [Modes.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/Modes.lean). |
| Ex. 3.33, Predictable-IV CBC CPA break | Exercise | — | **Covered.** `Cslib.Crypto.cbcPredictableIVQuery` and `Cslib.Crypto.advantage_cbcPredictableIVGame_eq_one` in [Modes.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/Modes.lean). |

## Chapter 4: Message Authentication Codes

Printed pp. 105–144 (TOC).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Const. 4.7, Blockwise variable-length MAC | Definition | — | **Covered.** `Cslib.Crypto.MACScheme.BlockwiseEUFCMA`, `Cslib.Crypto.MACScheme.blockwiseSign`, `Cslib.Crypto.MACScheme.blockwiseVerify`, and `Cslib.Crypto.BlockwiseMAC.fullEncoder` in [VariableLength.lean](../CslibFrontier/Crypto/Protocols/MAC/VariableLength.lean). |
| Thm. 4.8, Security of blockwise variable-length MAC | Theorem | — | **Covered.** `Cslib.Crypto.MACScheme.blockwiseGame_le` and `Cslib.Crypto.MACScheme.EUFCMA.blockwiseEUFCMA` in [VariableLength.lean](../CslibFrontier/Crypto/Protocols/MAC/VariableLength.lean). |
| Const. 4.9, Basic CBC-MAC chaining | Definition | §4.4 | **Covered.** `Cslib.Crypto.cbcMacBlocks` and `Cslib.Crypto.CBCPrefixFree` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Thm. 4.12, Prefix-free CBC-MAC is a secure PRF / MAC | Theorem | §4.4 | **Partial.** Uniform random-function step `Cslib.Crypto.abs_cbcUniformFunctionSuccess_sub_cbcIdealSuccess_le` and `Cslib.Crypto.CBCSmooth` are proved in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean); see also length-prepended CBC-MAC in [LengthPrependedCBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/LengthPrependedCBCMAC.lean). |
| Claim 4.13, Prefix-free CBC-MAC smoothness | Lemma | §4.4, p. 125 | **Covered.** Sharpened `q(q-1)ℓ² / (2 · 2ⁿ)` bound `Cslib.Crypto.cbcSmooth_of_prefixFree` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Def. 4.14, Difference-universal (Δ-universal) function family | Definition | — | **Covered.** `Cslib.Crypto.PolynomialEvaluation.isDeltaUniversalHash_hash` (via `IsDeltaUniversalHash`) in [PolynomialEvaluation.lean](../CslibFrontier/Crypto/Protocols/MAC/PolynomialEvaluation.lean). |
| Thm. 4.17, Polynomial-evaluation hash is ℓ/∣F∣-Δ-universal | Theorem | — | **Covered.** `Cslib.Crypto.PolynomialEvaluation.isDeltaUniversalHash_hash` in [PolynomialEvaluation.lean](../CslibFrontier/Crypto/Protocols/MAC/PolynomialEvaluation.lean) and GHASH equivalence `Cslib.Crypto.PolynomialEvaluation.hash_eq_ghash` in [GHASH.lean](../CslibFrontier/Crypto/Protocols/MAC/GHASH.lean). |
| Def. 4.19, Strongly universal (pairwise independent) hash family | Definition | §4.6 | **Covered.** `Cslib.Probability.IsPairwiseIndependentHash` in [Shift.lean](../CslibFrontier/Probability/PairwiseIndependentHash/Shift.lean). |
| Def. 4.23, ε-almost universal hash family | Definition | §4.6 | **Covered.** `Cslib.Probability.isPairwiseIndependentHash_add_of_dens_filter_sub_eq` in [Shift.lean](../CslibFrontier/Probability/PairwiseIndependentHash/Shift.lean) (at `ε = 1 / ∣Y∣`). |
| Ex. 4.9, Weak PRF with a forgeable zero-patched MAC | Exercise | — | **Covered.** `Cslib.Crypto.not_eufCma_prfMAC_zeroPatch` and `Cslib.Crypto.PseudorandomFunction.exists_weak_not_eufCma_prfMAC` in [WeakPRF.lean](../CslibFrontier/Crypto/Computational/WeakPRF.lean). |
| Ex. 4.13(a), Two-block-to-four-block CBC-MAC length-extension attack | Exercise | p. 142 | **Covered.** `Cslib.Crypto.cbcTwoToFourAttack` and `Cslib.Crypto.cbcTwoToFourAttack_valid` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Ex. 4.13(b), One-and-two-block-to-three-block CBC-MAC splicing attack | Exercise | p. 142 | **Covered.** `Cslib.Crypto.cbcToThreeAttack` and `Cslib.Crypto.cbcToThreeAttack_valid` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Ex. 4.14(a), Leaked-intermediate-tags CBC-MAC forgery | Exercise | p. 142 | **Covered.** `Cslib.Crypto.cbcLeakedTagsAttack` and `Cslib.Crypto.cbcLeakedTagsAttack_valid` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Ex. 4.14(b), Random-IV CBC-MAC forgery | Exercise | p. 142 | **Covered.** `Cslib.Crypto.cbcRandomIVAttack` and `Cslib.Crypto.cbcRandomIVAttack_valid` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Ex. 4.15, Append-length CBC-MAC forgery | Exercise | p. 142 | **Covered.** `Cslib.Crypto.cbcLengthSuffixAttack` and `Cslib.Crypto.cbcLengthSuffixAttack_valid` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Ex. 4.16, Zero-padded CBC-MAC forgery | Exercise | p. 142 | **Covered.** `Cslib.Crypto.zeroPadAttack` and `Cslib.Crypto.zeroPadAttack_valid` in [CBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/CBCMAC.lean). |
| Ex. 4.18, Length prepending is prefix-free | Exercise | p. 143 | **Covered.** `Cslib.Crypto.not_isPrefix_prependLength` in [LengthPrependedCBCMAC.lean](../CslibFrontier/Crypto/Primitives/BlockCipher/LengthPrependedCBCMAC.lean). |
| Ex. 4.22(a)–(c), Polynomial-evaluation coefficient layouts | Exercise | — | **Covered.** `Cslib.Crypto.PolynomialEvaluation.isDeltaUniversalHash_fixedTopHash`, `not_isDeltaUniversalHash_fixedTopHash`, `not_isDeltaUniversalHash_constantTermHash`, `isDeltaUniversalHash_ascendingHash`, and `not_isDeltaUniversalHash_ascendingHash` in [PolynomialEvaluation.lean](../CslibFrontier/Crypto/Protocols/MAC/PolynomialEvaluation.lean). |
| Ex. 4.26, Toeplitz hashing is pairwise independent | Exercise | §4.6 | **Covered.** `Cslib.Probability.isPairwiseIndependentHash_toeplitzHash` in [Toeplitz.lean](../CslibFrontier/Probability/PairwiseIndependentHash/Toeplitz.lean) and `Cslib.BitString.isPairwiseIndependentHash_toeplitzHash_bool` in [ToeplitzHash.lean](../CslibFrontier/Probability/BitString/ToeplitzHash.lean). |

## Chapter 5: CCA-Security and Authenticated Encryption

Printed pp. 145–166 (TOC).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Def. 5.2, Unforgeable encryption (`EncForge`) | Definition | §5.2, p. 151 | **Covered.** `Cslib.Crypto.SymmetricCipher.encForgeGame` and `Cslib.Crypto.SymmetricCipher.EncForge` in [EncForge.lean](../CslibFrontier/Crypto/Computational/Encryption/EncForge.lean). |
| Def. 5.4, Authenticated encryption (real/ideal AE) | Definition | §5.2.1, pp. 152–153 | **Covered.** `Cslib.Crypto.SymmetricCipher.aeRealOracle`, `Cslib.Crypto.SymmetricCipher.aeIdealOracle`, and `Cslib.Crypto.SymmetricCipher.RealIdealAE` in [RealIdealAE.lean](../CslibFrontier/Crypto/Computational/Encryption/RealIdealAE.lean). |
| Thm. 5.5, AE iff CCA-secure and unforgeable | Theorem | §5.2.1, p. 153 | **Covered.** Fixed-length left-or-right variant `Cslib.Crypto.SymmetricCipher.realIdealAE_iff_indcca_and_encForge` in [RealIdealAE.lean](../CslibFrontier/Crypto/Computational/Encryption/RealIdealAE.lean) (registered `kl-ae-iff-cca-encforge` in [Entries.lean](../CslibFrontierResults/Entries.lean)). |
| Ex. 5.4, Redundant-tag MAC breaks Encrypt-then-MAC AE/CCA | Exercise | p. 164 | **Covered.** `Cslib.Crypto.MACScheme.redundantTag`, `Cslib.Crypto.not_indcca_encryptThenMAC_redundantTag`, and `Cslib.Crypto.encryptThenMAC_redundantTag_counterexample` in [CompositionCounterexamples.lean](../CslibFrontier/Crypto/Computational/Encryption/CompositionCounterexamples.lean). |
| Ex. 5.5, Encrypt-then-MAC with EUF-CMA MAC satisfies `EncForge` | Exercise | p. 165 | **Covered.** `Cslib.Crypto.encForge_encryptThenMAC` and `Cslib.Crypto.succProbability_encForgeGame_encryptThenMAC_le` in [EncForge.lean](../CslibFrontier/Crypto/Computational/Encryption/EncForge.lean). |
| Ex. 5.8, Half-block PRP encryption scheme | Exercise | — | **Covered.** `Cslib.Crypto.BlockCipher.halfBlockCipher` in [HalfBlockPRP.lean](../CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP.lean) and CCA analysis in [HalfBlockPRP/CCA.lean](../CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP/CCA.lean). |
| Ex. 5.9, Half-block PRP scheme is not authenticated encryption | Exercise | — | **Covered.** `Cslib.Crypto.BlockCipher.not_realIdealAE_halfBlockCipher` in [HalfBlockPRP.lean](../CslibFrontier/Crypto/Computational/Encryption/HalfBlockPRP.lean). |
| Ex. 5.10, `tailFallback` cipher preserves IND-CPA and `EncForge` but fails CCA/AE | Exercise | p. 165 | **Covered.** `Cslib.Crypto.SymmetricCipher.tailFallback` and `Cslib.Crypto.SymmetricCipher.tailFallback_counterexample` in [CompositionCounterexamples.lean](../CslibFrontier/Crypto/Computational/Encryption/CompositionCounterexamples.lean). |

## Chapter 6: Hash Functions and Applications

Printed pp. 167–206 (TOC). `cslib-frontier` covers collision-resistant hash families ([CollisionResistant.lean](../CslibFrontier/Crypto/Computational/CollisionResistant.lean), §6.1), the Merkle–Damgård transform ([MerkleDamgard.lean](../CslibFrontier/Crypto/Computational/MerkleDamgard.lean), §6.2), Merkle trees, and the random-oracle model (§6.5) under [Boneh–Shoup (2023)](boneh-shoup-2023.md) (Chapter 8).

## Chapter 7: Practical Constructions of Symmetric-Key Primitives

Printed pp. 207–256 (TOC).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Prop. 7.3, Invertibility of substitution–permutation networks | Proposition | §7.2.1 | **Covered.** `Cslib.Crypto.SPN.spnNetworkEquiv` and `Cslib.Crypto.SPN.bijective_spnNetworkEquiv` in [FeistelNetworks.lean](../CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean). |
| Prop. 7.4, Invertibility of balanced Feistel networks | Proposition | §7.2.2 | **Partial.** [LubyRackoff.lean](../CslibFrontier/Crypto/Protocols/Cipher/LubyRackoff.lean) and [FeistelNetworks.lean](../CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean) prove bijectivity for single-round balanced Feistel (`Cslib.Crypto.LubyRackoff.feistelRoundEquiv`), 4-round balanced Feistel (`Cslib.Crypto.LubyRackoff.feistel4`), and general unbalanced Feistel networks (`Cslib.Crypto.LubyRackoff.unbalancedFeistelLeftEquiv`, `Cslib.Crypto.LubyRackoff.unbalancedFeistelRightEquiv`). |
| Thm. 7.5, Davies–Meyer collision resistance in the ideal-cipher model | Theorem | §7.3.1 | **Covered.** `Cslib.IdealCipher.daviesMeyer_collisionGame_mul_le` in [Compression.lean](../CslibFrontier/Crypto/Primitives/IdealCipher/Compression.lean). |
| Const. 7.6, Sponge construction (with `pad10*` padding) | Definition | §7.3.3 | **Covered.** `Cslib.Crypto.Sponge.hash`, `Cslib.Crypto.Sponge.absorb`, `Cslib.Crypto.Sponge.squeeze`, and `Cslib.Crypto.Sponge.hashBlocks` in [Sponge.lean](../CslibFrontier/Crypto/Primitives/Hash/Sponge.lean), alongside `Cslib.BitString.pad10star` in [Pad10Star.lean](../CslibFrontier/Foundations/Data/BitString/Pad10Star.lean). |
| Claim 7.8, Sponge collision bad-event decomposition | Lemma | §7.3.3 | **Covered.** `Cslib.Crypto.Sponge.ImageCollision`, `Cslib.Crypto.Sponge.ZeroCapacity`, and `Cslib.Crypto.Sponge.badEvent_of_out_eq` in [Sponge.lean](../CslibFrontier/Crypto/Primitives/Hash/Sponge.lean). |
| Ex. 7.10(a), Period-2 law for zero Feistel round functions | Exercise | — | **Covered.** `Cslib.Crypto.LubyRackoff.feistelNetwork_replicate_zero` in [FeistelNetworks.lean](../CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean). |
| Ex. 7.10(b), Period-3 law for identity Feistel round functions | Exercise | — | **Covered.** `Cslib.Crypto.LubyRackoff.feistelNetwork_replicate_id` and `Cslib.Crypto.LubyRackoff.feistelNetwork_replicate_three_id` in [FeistelNetworks.lean](../CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean). |
| Ex. 7.23(a), Collision attack on `h(k, x) = F_k(x)` | Exercise | §7.3.1 | **Covered.** `Cslib.Crypto.BlockCipherCompression.cipherOutput`, `Cslib.Crypto.BlockCipherCompression.cipherOutput_collision` in [BlockCipherCompression.lean](../CslibFrontier/Crypto/Primitives/Hash/BlockCipherCompression.lean), and `Cslib.IdealCipher.cipherOutputAdversary_wins` in [Compression.lean](../CslibFrontier/Crypto/Primitives/IdealCipher/Compression.lean). |
| Ex. 7.23(c), Collision attack on `h(k, x) = F_k(x) ⊕ k` | Exercise | §7.3.1 | **Covered.** `Cslib.Crypto.BlockCipherCompression.keyMasked` and `Cslib.Crypto.BlockCipherCompression.keyMasked_collision` in [BlockCipherCompression.lean](../CslibFrontier/Crypto/Primitives/Hash/BlockCipherCompression.lean). |
| Ex. 7.24, Fixed-point collision in Davies–Meyer | Exercise | §7.3.1 | **Covered.** `Cslib.Crypto.BlockCipherCompression.daviesMeyer_collision_of_fixedPoints` in [BlockCipherCompression.lean](../CslibFrontier/Crypto/Primitives/Hash/BlockCipherCompression.lean). |
| Ex. 7.26, Sponge collision when permutation splits across rate and capacity | Exercise | §7.3.3 | **Covered.** `Cslib.Crypto.Sponge.hash_prodCongr_collision` in [Sponge.lean](../CslibFrontier/Crypto/Primitives/Hash/Sponge.lean). |

## Chapter 8: Theoretical Constructions of Symmetric-Key Primitives

Printed pp. 261–302 (TOC). `cslib-frontier` also covers one-way functions, Goldreich–Levin hard-core predicates, PRGs from OWFs, GGM PRFs from PRGs, and 3-/4-round Luby–Rackoff strong PRPs ([LubyRackoff.lean](../CslibFrontier/Crypto/Computational/LubyRackoff.lean), §8.6).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Ex. 8.4, One-way function from collision-resistant hashing | Exercise | — | **Covered.** `Cslib.Crypto.CollisionResistantToOneWay.keyDigest`, `Cslib.Crypto.HashFamily.oneWay_keyDigest`, and `Cslib.Crypto.CompressionFamily.exists_oneWay` in [CollisionResistantToOneWay.lean](../CslibFrontier/Crypto/Computational/CollisionResistantToOneWay.lean). |
| Ex. 8.11, Collision attack on key-masked compression function | Exercise | — | **Partial.** `Cslib.IdealCipher.keyMaskedAdversary` in [CompressionVariants.lean](../CslibFrontier/Crypto/Primitives/IdealCipher/CompressionVariants.lean) (cross-referenced with [Boneh–Shoup (2023)](boneh-shoup-2023.md) Ex. 8.11). |
| Ex. 8.16, 2-round Feistel CPA distinguisher | Exercise | — | **Covered.** `Cslib.Crypto.LubyRackoff.feistel2CPAAttack` and `Cslib.Crypto.LubyRackoff.le_advantage_feistel2CPAAttack_idealPermGame` in [FeistelNetworks.lean](../CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean). |
| Ex. 8.17, 3-round Feistel CCA distinguisher | Exercise | — | **Covered.** `Cslib.Crypto.LubyRackoff.le_advantage_feistel3CCAAttack_idealStrongGame_of_two_le_card` in [FeistelNetworks.lean](../CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean). |
| Ex. 8.18, 3-round repeated-key Feistel CPA distinguisher | Exercise | — | **Covered.** `Cslib.Crypto.LubyRackoff.feistel3RepeatedKeyCPAAttack` and `Cslib.Crypto.LubyRackoff.le_advantage_feistel3RepeatedKeyCPAAttack_idealPermGame` in [FeistelNetworks.lean](../CslibFrontier/Crypto/Protocols/Cipher/FeistelNetworks.lean). |

## Chapter 9: Number Theory and Cryptographic Hardness Assumptions

Printed pp. 305–364 (TOC).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Thm. 9.32, Density of `n`-bit primes | Theorem | — | **Covered.** `Nat.two_pow_sub_one_le_three_mul_card_primes` in [PrimeDensity.lean](../CslibFrontier/Foundations/NumberTheory/PrimeDensity.lean) and used in `Cslib.Crypto.inv_three_mul_le_toOuterMeasure_primeCandidate_prime` in [ModulusGeneration.lean](../CslibFrontier/Crypto/Computational/ModulusGeneration.lean). |
| Thm. 9.33, Miller–Rabin primality test error bound | Theorem | §9.2.2 | **Covered.** `Cslib.Crypto.eval_millerRabinTest_of_prime` and `Cslib.Crypto.eval_millerRabinTest_le_of_not_prime` (with `isPPTOn_millerRabinRound`) in [MillerRabin.lean](../CslibFrontier/Crypto/Computational/MillerRabin.lean). |
| Def. 9.45, Factoring assumption | Definition | §9.2.3 | **Covered.** `Cslib.Crypto.ModulusFactoringHard` in [Factoring.lean](../CslibFrontier/Crypto/Computational/Factoring.lean) and `Cslib.Crypto.FactoringHard` in [RabinFactoring.lean](../CslibFrontier/Crypto/Computational/RabinFactoring.lean). |
| Thm. 9.49, Computing `φ(N)` is polynomial-time equivalent to factoring `N` | Theorem | §9.2.5 | **Covered.** `Cslib.Crypto.totientHard_iff_modulusFactoringHard` in [RSAAttacks.lean](../CslibFrontier/Crypto/Computational/RSAAttacks.lean). |
| Thm. 9.50, Computing RSA private exponent `d` is as hard as factoring `N` | Theorem | §9.2.5 | **Partial.** Forward reductions `RSAOneWay → RSAKeyRecoveryHard → TotientHard ↔ ModulusFactoringHard` and deterministic `(N, e, d)`-factoring lemmas are proved in [RSAAttacks.lean](../CslibFrontier/Crypto/Computational/RSAAttacks.lean); the probabilistic `ModulusFactoringHard → RSAKeyRecoveryHard` reduction is not formalized. |
| Thm. 9.72, Hasse's bound for elliptic curves over `𝔽_p` | Theorem | §9.3.4, p. 351 | **Covered.** `WeierstrassCurve.hasse_bound_zmod` in [Hasse.lean](../CslibFrontier/Foundations/AlgebraicGeometry/EllipticCurve/Hasse.lean). |
| Const. 9.78, Discrete-logarithm collision-resistant hash function | Definition | §9.4.2, p. 358 | **Partial.** `Cslib.Crypto.PrimeOrderGroupFamily.groupHash` with fair-coin key generation `groupHashKeyGenProb` / `groupHashGenProb` / `groupHashSetupProb` (and ideal-sampling step `groupHashSetup`) in [GroupHash.lean](../CslibFrontier/Crypto/Computational/DiscreteLog/GroupHash.lean); fixed digest width, compression, and an efficient group-parameter generator `setup` remain separate packaging obligations. |
| Thm. 9.79, `groupHash` is collision-resistant under discrete log | Theorem | §9.4.2, pp. 358–359 | **Partial.** Fair-coin encoded collision-resistance endpoint `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.collisionResistantForOn_groupHash_setupProb` and concrete `1 / 2 ^ n` reduction `succProbability_collisionGameFor_groupHash_setupProb_le_discreteLogGame` (via the ideal-sampling reduction step `succProbability_collisionGameFor_groupHash_le_discreteLogGame`) in [GroupHash.lean](../CslibFrontier/Crypto/Computational/DiscreteLog/GroupHash.lean); fixed digest width, compression, and an efficient group-parameter generator `setup` remain separate packaging obligations. |
| Const. 9.81, Multi-generator discrete-logarithm vector hash | Definition | — | **Partial.** Algebraic core `Cslib.Crypto.PrimeOrderGroupFamily.multiGeneratorHash` and extraction lemma in [GroupHash.lean](../CslibFrontier/Crypto/Computational/DiscreteLog/GroupHash.lean). |
| Ex. 9.28(a), Collision extraction for multi-generator DL vector hash | Exercise | p. 363 | **Partial.** Algebraic extraction step `Cslib.Crypto.PrimeOrderGroupFamily.multiGeneratorHash_extract_of_eq` in [GroupHash.lean](../CslibFrontier/Crypto/Computational/DiscreteLog/GroupHash.lean). |

## Chapter 10: Algorithms for Factoring and Computing Discrete Logarithms

Printed pp. 365–384 (TOC). `cslib-frontier` covers Floyd cycle-detection persistence for Pollard's rho (§10.1.2, Algorithm 10.2, pp. 368–369) in [PollardRho.lean](../CslibFrontier/Crypto/Computational/Factoring/PollardRho.lean), and the Pohlig–Hellman subgroup reduction and CRT recombination (§10.2.1, pp. 374–375) in [PohligHellman.lean](../CslibFrontier/Crypto/Computational/DiscreteLog/PohligHellman.lean) and [ChineseRemainder.lean](../CslibFrontier/Foundations/Data/Nat/ChineseRemainder.lean).

## Chapter 11: Key Management and the Public-Key Revolution

Printed pp. 385–400 (TOC).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Def. 11.1, Key-exchange security against passive eavesdroppers | Definition | §11.3, p. 392 | **Covered.** `Cslib.Crypto.KeyExchange.EavSecureBits` in [KeyExchange.lean](../CslibFrontier/Crypto/Computational/KeyExchange.lean) is the uniform `n`-bit specialization of the passive hidden-bit experiment; `EavSecureForTarget` generalizes the ideal key to an arbitrary target law. The source assumes honestly generated keys that agree, with efficient generation. Lean states agreement separately and quantifies over uniform strict-PPT distinguishers on encoded views; its difference-of-acceptance-probabilities advantage differs by a factor of two from the source's success bias. |
| Const. 11.2, Diffie–Hellman key-exchange protocol | Definition | §11.3, pp. 392–393 | **Covered.** `Cslib.Crypto.PrimeOrderGroupFamily.dhKeyExchangeProb` and `dhKeyExchange` in [KeyExchange.lean](../CslibFrontier/Crypto/Computational/KeyExchange.lean). |
| Thm. 11.3, Diffie–Hellman key exchange is eavesdropper-secure under DDH | Theorem | §11.3, p. 394 | **Covered.** `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhKeyExchangeProb_eavSecure` in [KeyExchange.lean](../CslibFrontier/Crypto/Computational/KeyExchange.lean). |
| Ex. 11.3, Man-in-the-middle attack on unauthenticated Diffie–Hellman | Exercise | p. 399 | **Covered.** `Cslib.Crypto.PrimeOrderGroupFamily.DHMitmOutcome` and `dhMitmExecution` in [KeyExchange.lean](../CslibFrontier/Crypto/Computational/KeyExchange.lean). |
| Ex. 11.4, Insecure three-message XOR key exchange | Exercise | p. 400 | **Covered.** `Cslib.Crypto.KeyExchange.xorKeyExchange`, `xorKeyExchange_correct`, and `not_eavSecureBits_xorKeyExchange` in [KeyExchange.lean](../CslibFrontier/Crypto/Computational/KeyExchange.lean). |

## Chapter 12: Public-Key Encryption

Printed pp. 401–462 (TOC). `cslib-frontier` also covers KEM–DEM hybrid encryption (§12.3), ElGamal encryption (§12.4.1), and plain RSA pitfalls (§12.5.1) under [Boneh–Shoup (2023)](boneh-shoup-2023.md) (Chapters 11–12).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Prop. 12.3, Single-encryption PKE CPA-security implies multi-encryption CPA-security | Proposition | §12.2.1, p. 406 | **Covered.** `Cslib.Crypto.Encryption.INDCPAOn.wordINDCPAOracleOn`, `Cslib.Crypto.Encryption.WordINDCPA.wordINDCPAOracle`, and `Cslib.Crypto.PKE.cpaOracleExperiment_eq_cpaExperiment` in [PublicKeyCPA.lean](../CslibFrontier/Crypto/Computational/Encryption/PublicKeyCPA.lean). |
| Thm. 12.6, Multi-bit public-key CPA security from single-bit encryption | Theorem | §12.2.2 | **Partial.** Single-challenge bitwise hybrid step `Cslib.Crypto.Encryption.INDCPA.wordINDCPA_bitwiseEncrypt` in [Bitwise.lean](../CslibFrontier/Crypto/Computational/Encryption/Bitwise.lean); full multi-encryption oracle endpoint follows via `Cslib.Crypto.Encryption.WordINDCPA.wordINDCPAOracle` ([PublicKeyCPA.lean](../CslibFrontier/Crypto/Computational/Encryption/PublicKeyCPA.lean)). |
| Def. 12.13, ROM IND-CCA security for KEMs | Definition | p. 425 | **Covered.** `Cslib.Crypto.PrimeOrderGroupFamily.dhKEMCCAGame` in [GapCDH.lean](../CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH.lean) and `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMCCAWordGame` in [WordKEM.lean](../CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/WordKEM.lean). |
| Const. 12.19, Hashed Diffie–Hellman KEM in the random-oracle model | Definition | p. 431 | **Covered.** `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMEncapsWord` and `dhKEMDecapsWord` in [WordKEM.lean](../CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/WordKEM.lean). |
| Thm. 12.22, ROM IND-CCA security of DH-KEM under Gap-CDH | Theorem | §12.4.4, p. 435 | **Covered.** `Cslib.Crypto.DecodablePrimeOrderGroupFamily.GapCDH.dhKEMROMINDCCA` and `advantage_dhKEMCCAWordGame_le` in [Decodable.lean](../CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/Decodable.lean) (registered `katz-lindell-dhkem-rom-cca-theorem-12-22` in [DHKEM.lean](../CslibFrontierResults/Entries/DHKEM.lean)). |
| Const. 12.23, Subgroup-membership validation in DH-KEM decapsulation | Definition | pp. 435–436 | **Covered.** Explicit subgroup validation in `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMDecapsWord` and `dhKEMDecapsFunctionOracle` in [WordKEM.lean](../CslibFrontier/Crypto/Computational/DiffieHellman/GapCDH/WordKEM.lean). |
| Thm. 12.31, Hard-coreness of the RSA least significant bit | Theorem | §12.5.3, pp. 443–445 | **Partial.** Keyed game `rsaLSBGame` and noiseless doubling inversion `Cslib.Crypto.RSAOneWay.not_frequently_alwaysCorrect_lsbPredictor` in [RSALeastSignificantBit.lean](../CslibFrontier/Crypto/Computational/RSALeastSignificantBit.lean); noisy-predictor Goldreich–Levin reconstruction for RSA LSB is not formalized. |

## Chapter 13: Digital Signature Schemes

Printed pp. 463–498 (TOC). `cslib-frontier` also covers Schnorr identification/signatures and the Forking Lemma (§13.5.2) under [Boneh–Shoup (2023)](boneh-shoup-2023.md) (Chapter 19).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Const. 13.3, Hash-and-sign paradigm | Definition | §13.3, p. 468 | **Covered.** `Cslib.Crypto.HashAndSign.scheme` in [HashAndSign.lean](../CslibFrontier/Crypto/Computational/HashAndSign.lean). |
| Thm. 13.4, Hash-and-sign with EUF-CMA signatures and CRHF is EUF-CMA | Theorem | §13.3, p. 468 | **Covered.** `Cslib.Crypto.SignatureScheme.EUFCMA.wordEUFCMA_hashAndSign`, `wordEUFCMA_of_hashFamily`, and `wordEUFCMA_merkleDamgard` in [HashAndSign.lean](../CslibFrontier/Crypto/Computational/HashAndSign.lean). |

## Chapter 14: Post-Quantum Cryptography

Printed pp. 499–524 (TOC).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Lem. 14.13, One-time signatures from collision-resistant hashing / one-way functions | Lemma | — | **Partial.** [CollisionResistantToOneWay.lean](../CslibFrontier/Crypto/Computational/CollisionResistantToOneWay.lean) obtains stateless EUF-CMA signatures from CRHFs via Rompel's theorem (`Cslib.Crypto.HashFamily.exists_wordEUFCMA`); a standalone one-time signature construction under this citation is not instantiated separately. |
| Thm. 14.16, Stateless EUF-CMA signatures from collision-resistant hashing | Theorem | — | **Covered.** `Cslib.Crypto.HashFamily.exists_wordEUFCMA` and `Cslib.Crypto.CompressionFamily.exists_wordEUFCMA` in [CollisionResistantToOneWay.lean](../CslibFrontier/Crypto/Computational/CollisionResistantToOneWay.lean). |

## Chapter 15: Advanced Topics in Public-Key Encryption

Printed pp. 525–570 (TOC). `cslib-frontier` also covers Shamir secret sharing (§15.3.1) in [Shamir/Linear.lean](../CslibFrontier/Crypto/Protocols/SecretSharing/Shamir/Linear.lean), quadratic residuosity (§15.4.1–15.4.3) in [QuadraticResiduosity.lean](../CslibFrontier/Crypto/Computational/QuadraticResiduosity.lean), and Rabin one-wayness (§15.5.2) in [RabinFactoring.lean](../CslibFrontier/Crypto/Computational/RabinFactoring.lean).

| Item | Kind | Locator (from repo citations) | Disposition & Lean Mapping |
|---|---|---|---|
| Prop. 15.6, Structure of `(ℤ/N²ℤ)* ≅ ℤ_N × (ℤ/Nℤ)*` | Proposition | — | **Covered.** Combined in `Cslib.Crypto.Paillier.unitsEquiv` (`Claim 15.7`–`Claim 15.9`) in [Paillier/Algebra.lean](../CslibFrontier/Crypto/Computational/Paillier/Algebra.lean). |
| Claim 15.7, `gcd(N, φ(N)) = 1` for equal-length odd primes `p ≠ q` | Lemma | — | **Covered.** `Cslib.Crypto.BalancedModulus.Desc.coprime_totient` in [CompositeResiduosity.lean](../CslibFrontier/Crypto/Computational/CompositeResiduosity.lean) and `Cslib.Crypto.Paillier.coprime_totient` in [Paillier/Algebra.lean](../CslibFrontier/Crypto/Computational/Paillier/Algebra.lean). |
| Claim 15.8, Order of `(1 + N)` in `ℤ/N²ℤ` (`(1 + N)^a = 1 + a N`) | Lemma | — | **Covered.** `ZMod.one_add_natCast_pow`, `one_add_natCast_pow_self`, and `orderOf_one_add_natCast` in [ZMod/Basic.lean](../CslibFrontier/Foundations/Data/ZMod/Basic.lean). |
| Claim 15.9, Isomorphism `ℤ_N × (ℤ/Nℤ)* ≃* (ℤ/N²ℤ)*` | Lemma | — | **Covered.** `Cslib.Crypto.Paillier.unitsEquiv` and `coe_unitsEquiv_ofAdd` in [Paillier/Algebra.lean](../CslibFrontier/Crypto/Computational/Paillier/Algebra.lean). |
| Def. 15.10, Decisional Composite Residuosity (DCR) assumption | Definition | — | **Covered.** `Cslib.Crypto.DCR` in [CompositeResiduosity.lean](../CslibFrontier/Crypto/Computational/CompositeResiduosity.lean) and finite experiments in [CompositeResiduosity/Finite.lean](../CslibFrontier/Crypto/Computational/CompositeResiduosity/Finite.lean). |
| Const. 15.11, Paillier encryption scheme | Definition | — | **Covered.** `Cslib.Crypto.Paillier.keyGen`, `encrypt`, `decrypt`, and `decrypt_encrypt` in [Paillier.lean](../CslibFrontier/Crypto/Computational/Paillier.lean). |
| Thm. 15.13, Paillier encryption is IND-CPA under DCR | Theorem | — | **Covered.** `Cslib.Crypto.Paillier.DCR.indcpaOn_paillier` in [Paillier/Security.lean](../CslibFrontier/Crypto/Computational/Paillier/Security.lean). |
| Def. 15.14, Homomorphic encryption | Definition | — | **Partial.** Decryption preservation `Cslib.Crypto.Paillier.decrypt_addCiphertexts` ([Paillier.lean](../CslibFrontier/Crypto/Computational/Paillier.lean)) and exact uniform-unit distribution `Cslib.Crypto.eval_paillierEncrypt_mul_paillierEncrypt` ([Paillier/Finite.lean](../CslibFrontier/Crypto/Computational/Paillier/Finite.lean)) are proved, plus statistical closeness `closeTo_addCiphertexts_encrypt` for word samplers in [Paillier/Statistical.lean](../CslibFrontier/Crypto/Computational/Paillier/Statistical.lean) (where the exact distributional clause fails for the approximate sampler); Goldwasser–Micali XOR homomorphism is in [GoldwasserMicali.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali.lean). |
| Const. 15.28, Goldwasser–Micali encryption scheme | Definition | §15.4.4 | **Covered.** Blum-modulus variant in [GoldwasserMicali.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali.lean) (`keyGen`, `encrypt`, `decrypt`, `decrypt_encrypt`) and general distinct-odd-prime variant parameterized by a modulus generator in [TextbookKeyGen.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali/TextbookKeyGen.lean). |
| Thm. 15.29, Goldwasser–Micali is IND-CPA under Quadratic Residuosity | Theorem | §15.4.4 | **Covered.** `Cslib.Crypto.GoldwasserMicali.indcpa_blumGoldwasserMicali` in [GoldwasserMicali.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali.lean) and `indcpa_textbookGoldwasserMicali` / `wordINDCPA_textbookGoldwasserMicali` in [TextbookKeyGen.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali/TextbookKeyGen.lean). |
| Ex. 15.11, Goldwasser–Micali XOR homomorphism and CCA malleability | Exercise | p. 568 | **Covered.** `Cslib.Crypto.GoldwasserMicali.idealEncrypt_mulCiphertexts_eq` in [GoldwasserMicali.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali.lean) and `not_indcca2_goldwasserMicali` in [GoldwasserMicali/Malleability.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali/Malleability.lean). |
| Ex. 15.12, Multi-bit Goldwasser–Micali encryption | Exercise | §15.4.4 | **Partial.** Word-level bitwise IND-CPA step `Cslib.Crypto.GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali` in [TextbookKeyGen.lean](../CslibFrontier/Crypto/Computational/GoldwasserMicali/TextbookKeyGen.lean). |

## Appendix A: Mathematical Background

Printed pp. 575–586 (TOC). Birthday problem bounds (§A.4) are covered under [Boneh–Shoup (2023)](boneh-shoup-2023.md) (Appendix B) and [Chiesa–Yogev (2024)](chiesa-yogev-2024.md) (Chapter 1).

## Appendix B: Basic Algorithmic Number Theory

Printed pp. 587–602 (TOC). Modular arithmetic, extended GCD, modular exponentiation, and uniform group sampling are formalized in `CslibFrontier/Foundations/` and `CslibFrontier/Crypto/Computational/`.
