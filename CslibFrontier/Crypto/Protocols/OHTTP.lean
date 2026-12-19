/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OHTTP.Spec
public import CslibFrontier.Crypto.Protocols.OHTTP.Chunked
public import CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity
public import CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled
public import CslibFrontier.Crypto.Protocols.OHTTP.BindingCore
public import CslibFrontier.Crypto.Protocols.OHTTP.Binding
public import CslibFrontier.Crypto.Protocols.OHTTP.ChunkedCPA
public import CslibFrontier.Crypto.Protocols.OHTTP.ChunkedSecurity

/-!
# Oblivious HTTP (RFC 9458) and Chunked OHTTP

Umbrella module re-exporting the specification, streaming chunk framing, security reductions, and
defensive missing-check counterexamples for **Oblivious HTTP** (M. Thomson and C. A. Wood, IETF
RFC 9458, January 2024; locator not verified) and **Chunked Oblivious HTTP Messages**
(T. Pauly and M. Thomson, `draft-ietf-ohai-chunked-ohttp`; locator not verified):

* `CslibFrontier.Crypto.Protocols.OHTTP.Spec`: RFC 9458 7-byte header serialization and
  prefix-free injectivity, domain-separated request/response labels, RFC 9180 `Context.Export` and
  RFC 5869 `HKDF-SHA256`/`HKDF-SHA512` adapters, response key/nonce derivation from
  `salt = enc || response_nonce`, and end-to-end honest-run round-trip theorems.
* `CslibFrontier.Crypto.Protocols.OHTTP.Chunked`: `draft-ietf-ohai-chunked-ohttp` counter-XOR
  nonces (`aead_nonce ⊕ I2OSP(i, Nn)`), finality AAD (`""` vs `"final"`), `AEAD.ChunkConfig`
  instantiation, sequential `HPKEContext.seal` equivalence, concrete single-stream INT-CTXT /
  IND-CPA reductions, and byte-level defensive truncation counterexample when `"final"` AAD is
  omitted.
* `CslibFrontier.Crypto.Protocols.OHTTP.RelaySecurity`: modular Relay-Obliviousness from HPKE Base
  IND-CCA2 + response AEAD CPA, two-client Relay Unlinkability, information-theoretic Target
  Anonymity, and defensive leaked-`clientId` counterexample.
* `CslibFrontier.Crypto.Protocols.OHTTP.RelayCoupled`: full six-hop coupled RFC 9458
  Relay-Obliviousness reduction composing KEM IND-CCA, Phase-1 guessing, combined HPKE+Exporter
  KDF PRF, response HKDF PRF, request AEAD IND-CCA, and response AEAD CPA with direct PPT /
  oracle-PPT certificates.
* `CslibFrontier.Crypto.Protocols.OHTTP.BindingCore`: shared Request-Response Binding records and
  tight five-hop concrete full-stack Request-Response Binding reduction with direct PPT /
  oracle-PPT certificates.
* `CslibFrontier.Crypto.Protocols.OHTTP.Binding`: asymptotic response-layer binding from
  `PseudorandomFunctionOn` + `NonceCipher.CiphertextIntegrity` and defensive missing-`enc`-in-salt
  cross-request splicing counterexample.
* `CslibFrontier.Crypto.Protocols.OHTTP.ChunkedCPA`: word-level counter-XOR nonce & finality-AAD
  framing bridged to byte-level `chunkNonceTotal`, plus asymptotic streaming OAE2 confidentiality
  from `NonceCipher.INDCPAAD`.
* `CslibFrontier.Crypto.Protocols.OHTTP.ChunkedSecurity`: word-level asymptotic streaming OAE2
  ciphertext integrity and prefix/final-chunk truncation immunity from `NonceCipher.AEAD`, and
  word-level PPT truncation counterexample when `"final"` AAD is omitted.
-/
