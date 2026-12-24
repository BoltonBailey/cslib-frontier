/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Encoding

/-!
# PQ-PAKE Protocol Specifications and Functional Correctness

Formalization of the cryptographic component interfaces and all four post-quantum and hybrid PAKE
protocols in the CFRG PQ-PAKE draft (`chris-wood/draft-pqpake`, `draft-vos-cfrg-pqpake.md`, commit
`b07674277361f96b5be278a5f7de30f053f5d5e4`) over `List Cslib.Crypto.Byte`, together with
deterministic functional correctness and authentication failure theorems:

1. **Cryptographic dependencies (§4, §5):** `KDFSpec`, `KSFSpec`, `transcriptHash` (`TH`),
   `KEMSpec`, `BUASkemSpec` (splittable binary UPK-ANO-KEM), and `SymmetricPAKEInterface`
   (opaque Stage-1 symmetric PAKE interface matching the §5/§7 combiner boundary).
2. **`OQUAKE` (§6):** Two-message post-quantum symmetric PAKE via a 2-round Feistel network over
   `BUASkemSpec`, proving Feistel inversion, honest-run agreement, and silent random-key fallback.
3. **`CPaceOQUAKE` (§7):** Three-message generic sequential combiner feeding an opaque Stage-1
   `SymmetricPAKEInterface`'s key and transcript hash into `OQUAKE`, proving honest-run agreement.
4. **`PAKE-to-aPAKE` (`PC`), `OQUAKE+`, and `CPaceOQUAKE+` (§8):** Offline verifier derivation,
   OTP-encrypted KEM password confirmation, 3-message `OQUAKE+` (§8.2), and 5-message generic
   `CPaceOQUAKE+` combiner (§8.3) over an opaque Stage-1 `SymmetricPAKEInterface`, proving
   honest-run correctness and explicit `AuthenticationError` (`none`) rejection on decapsulation
   failure or mismatched confirmation tags.

## Scope

This module formalizes deterministic protocol transitions (parameterized by explicit randomness
arguments matching Appendix E), honest-run correctness, Feistel inversion, and failure-handling
semantics. Protocol transitions operate on decoded message structures (`OquakeInitMsg`,
`OquakeRespMsg`, `PCChallengeMsg`, `OquakePlusRespMsg`, `CPaceOquakeRespMsg`); `oquakeInit`,
`oquakeRespond`, `genVerifier`, `pcChallenge`, and `pcRespond` validate fixed randomness,
blinding, and XOR-masked message field lengths directly (returning `none` on length mismatch
instead of silently truncating via `xorBytes`), while callers receiving untrusted wire bytes should
still validate full message framing via the `decode*` parsers in
`CslibFrontier.Crypto.Protocols.PAKE.PQPAKE.Encoding`.

`CPaceOQUAKE` and `CPaceOQUAKE+` are formalized here as generic sequential combiners over an opaque
Stage-1 `SymmetricPAKEInterface`: `CPaceOquakePlusConfig.dst_eq` enforces shared `DST` between
Stage-2 `OQUAKE` and `PC` only, and `SymmetricPAKEInterface` does not bind Stage-1 parameters.
Concrete Appendix B CPace instantiation—binding Stage-1 CPace's channel identifier
`CI = DST || secret_context` to the outermost `DST` and its transcript hash `TH` to the outermost
`DST` and `PAKE-KDF` per §9—and computational/UC security reductions are left open and tracked
separately under `#18075`.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.PQPAKE.KDFSpec`, `Cslib.Crypto.Protocols.PAKE.PQPAKE.KSFSpec`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.transcriptHash`, `Cslib.Crypto.Protocols.PAKE.PQPAKE.KEMSpec`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.KEMSpec.IsPerfectlyCorrect`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.BUASkemSpec`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.BUASkemSpec.IsPerfectlyCorrect`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.SymmetricPAKEInterface`: abstract cryptographic components.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.OquakeConfig`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.OquakeState`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakeEffectivePRS`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakeTPad`, `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakeSPad`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakeInit`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakeRespond`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakeFinish`: `OQUAKE` (§6).
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.CPaceOquakeConfig`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakeInit`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakeRespond`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakeInitiatorFinish`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakeResponderFinish`: `CPaceOQUAKE` (§7).
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.PCConfig`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.genVerifierMaterial`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.deriveKEMSeed`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.genVerifier`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.pcChallenge`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.pcRespond`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.pcVerify`: `PAKE-to-aPAKE` (`PC`, §8.1).
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.OquakePlusConfig`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakePlusInit`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakePlusRespond`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakePlusFinish`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakePlusVerify`: `OQUAKE+` (§8.2).
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.CPaceOquakePlusConfig`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakePlusInit`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakePlusRespond`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakePlusInitiatorContinue`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakePlusResponderContinue`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakePlusInitiatorFinish`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakePlusResponderFinish`: `CPaceOQUAKE+` (§8.3).

## Main results

* `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquake_feistel_invert`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquake_honest_correctness`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquake_finish_decaps_error_returns_fallback`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquake_finish_wrong_confirm_returns_fallback`: `OQUAKE`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquake_honest_correctness`: `CPaceOQUAKE`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.pc_honest_correctness`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.pc_respond_decaps_error_returns_none`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.pc_respond_rejects_wrong_client_confirm`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.pc_verify_rejects_wrong_server_confirm`: `PC`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.oquakePlus_honest_correctness`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.cpaceOquakePlus_honest_correctness`: `OQUAKE+` /
  `CPaceOQUAKE+`.

## References

* J. Vos, S. Jarecki, and C. A. Wood, *Hybrid Post-Quantum Password Authenticated Key Exchange*,
  IRTF CFRG draft `draft-vos-cfrg-pqpake.md` (`chris-wood/draft-pqpake`, commit
  `b07674277361f96b5be278a5f7de30f053f5d5e4`), Sections 4–9 and Appendix E (concrete Appendix B
  CPace instantiation and its §9 Stage-1 `DST`/`PAKE-KDF` binding are left open under `#18075`).
* Background academic works cited by the draft (locators not verified): `TEMPO` (Arriaga, Barbosa,
  Jarecki), `VJWYMS25` (Vos et al.), `HR24` (Hesse, Rosenberg), `LL24` (Lyu, Liu), `LLH24`
  (Lyu, Liu, Han), and `Gu24` (Gu).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.PQPAKE

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF.RFC9497.Wire

/-! ### Abstract cryptographic component interfaces (§4, §5) -/

/-- Key Derivation Function (KDF) interface (§4.3 of `draft-vos-cfrg-pqpake.md`). -/
structure KDFSpec where
  /-- Fixed output length `Nx` in bytes of `extract`. -/
  nx : ℕ
  /-- `KDF.Extract(salt, ikm)` returning an `nx`-byte pseudorandom key. -/
  extract : List Byte → List Byte → List Byte
  /-- `KDF.Expand(prk, info, L)` returning `L` bytes of output keying material. -/
  expand : List Byte → List Byte → ℕ → List Byte
  /-- `extract` always produces `nx` bytes. -/
  extract_length : ∀ salt ikm, (extract salt ikm).length = nx
  /-- `expand` always produces the requested `L` bytes. -/
  expand_length : ∀ prk info L, (expand prk info L).length = L

attribute [simp, scoped grind =] KDFSpec.extract_length KDFSpec.expand_length

/-- Key Stretching Function (KSF) interface (§4.4 of `draft-vos-cfrg-pqpake.md`). -/
structure KSFSpec where
  /-- `KSF.Stretch(msg, salt, L)` returning `L` bytes. -/
  stretch : List Byte → List Byte → ℕ → List Byte
  /-- `stretch` always produces the requested `L` bytes. -/
  stretch_length : ∀ msg salt L, (stretch msg salt L).length = L

attribute [simp, scoped grind =] KSFSpec.stretch_length

/-- Transcript hash `TH(label, f_1, ..., f_n) = KDF.Extract(DST || "TH-" || label,
lv_encode(f_1) || ... || lv_encode(f_n))` (§5 of `draft-vos-cfrg-pqpake.md`), returning `none` if
any field exceeds `65535` bytes. -/
@[expose] def transcriptHash (kdf : KDFSpec) (dst : List Byte) (label : String)
    (fields : List (List Byte)) : Option (List Byte) :=
  (frameFields fields).map fun framed =>
    kdf.extract (dst ++ asciiBytes "TH-" ++ asciiBytes label) framed

/-- `transcriptHash` succeeds if and only if every field has length strictly below `65536`. -/
@[simp, scoped grind =] theorem transcriptHash_isSome_iff {kdf : KDFSpec} {dst : List Byte}
    {label : String} {fields : List (List Byte)} :
    (transcriptHash kdf dst label fields).isSome ↔ ∀ f ∈ fields, f.length < 65536 := by
  simp only [transcriptHash, Option.isSome_map, frameFields_isSome_iff]

/-- Every successful `transcriptHash` output has exact length `kdf.nx`. -/
theorem transcriptHash_length {kdf : KDFSpec} {dst : List Byte} {label : String}
    {fields : List (List Byte)} {th : List Byte}
    (h : transcriptHash kdf dst label fields = some th) :
    th.length = kdf.nx := by
  obtain ⟨framed, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact kdf.extract_length _ _

/-- Seed-derived Key Encapsulation Mechanism (KEM) interface used in password confirmation (§4.1
of `draft-vos-cfrg-pqpake.md`). -/
structure KEMSpec where
  /-- Explicit randomness type consumed by `encaps`. -/
  EncRand : Type
  /-- Required seed byte length `Nseed`. -/
  nSeed : ℕ
  /-- Ciphertext byte length `Nct`. -/
  nCt : ℕ
  /-- Public-key byte length `Npk`. -/
  nPk : ℕ
  /-- `DeriveKeyPair(seed) -> (sk, pk)`. -/
  deriveKeyPair : List Byte → List Byte × List Byte
  /-- `Encaps(pk, r) -> Option (k, ct)`, returning `none` on `EncapsError`. -/
  encaps : List Byte → EncRand → Option (List Byte × List Byte)
  /-- `Decaps(ct, sk) -> Option k`, returning `none` on `DecapsError`. -/
  decaps : List Byte → List Byte → Option (List Byte)
  /-- Derived public keys from an `nSeed`-byte seed have length `nPk`. -/
  deriveKeyPair_pk_length : ∀ seed, seed.length = nSeed → (deriveKeyPair seed).2.length = nPk
  /-- Every ciphertext produced by `encaps` has length `nCt`. -/
  encaps_ct_length : ∀ pk r k ct, encaps pk r = some (k, ct) → ct.length = nCt

/-- Perfect (`δ = 0`) correctness predicate for `KEMSpec`: encapsulation succeeds on every honestly
derived public key and decapsulation recovers the identical shared secret. Real lattice KEMs such
as FIPS 203 ML-KEM have nonzero decryption failure probability `δ ≤ 2⁻¹³⁸` (Appendix A.2–A.3) and
instantiate `KEMSpec` without inhabiting `IsPerfectlyCorrect`. -/
@[expose] def KEMSpec.IsPerfectlyCorrect (kem : KEMSpec) : Prop :=
  ∀ seed r, seed.length = kem.nSeed →
    ∃ k ct, kem.encaps (kem.deriveKeyPair seed).2 r = some (k, ct) ∧
      kem.decaps ct (kem.deriveKeyPair seed).1 = some k

/-- Splittable binary UPK-ANO-KEM (`BUA-sKEM`) interface used by `OQUAKE` (§4.2 of
`draft-vos-cfrg-pqpake.md`). -/
structure BUASkemSpec where
  /-- Explicit randomness type consumed by `keyGen`. -/
  KeyGenRand : Type
  /-- Explicit randomness type consumed by `encaps`. -/
  EncRand : Type
  /-- Uniform public-key length `Npk` in bytes. -/
  nPk : ℕ
  /-- Secret-dependent split public-key length `Nt` in bytes. -/
  nUt : ℕ
  /-- Public seed length `Nrho` in bytes. -/
  nRho : ℕ
  /-- Ciphertext length `Nct` in bytes. -/
  nCt : ℕ
  /-- Split parts partition the public key length (`Nt + Nrho = Npk`). -/
  nUt_add_nRho : nUt + nRho = nPk
  /-- `KeyGen(r) -> (sk, pk)`. -/
  keyGen : KeyGenRand → List Byte × List Byte
  /-- `Split(pk) -> (ut, rho)`. -/
  split : List Byte → List Byte × List Byte
  /-- `Combine(ut, rho) -> pk`. -/
  combine : List Byte → List Byte → List Byte
  /-- Binary `Encaps(pk, r) -> (k, ct)` defined on every `nPk`-byte public key. -/
  encaps : List Byte → EncRand → List Byte × List Byte
  /-- `Decaps(ct, sk) -> Option k`, returning `none` on `DecapsError`. -/
  decaps : List Byte → List Byte → Option (List Byte)
  /-- Generated public keys have length `nPk`. -/
  keyGen_pk_length : ∀ r, (keyGen r).2.length = nPk
  /-- `split` outputs `ut` of length `nUt` on any `nPk`-byte public key. -/
  split_ut_length : ∀ pk, pk.length = nPk → (split pk).1.length = nUt
  /-- `split` outputs `rho` of length `nRho` on any `nPk`-byte public key. -/
  split_rho_length : ∀ pk, pk.length = nPk → (split pk).2.length = nRho
  /-- `combine` outputs an `nPk`-byte public key from `nUt`-byte `ut` and `nRho`-byte `rho`. -/
  combine_length : ∀ ut rho, ut.length = nUt → rho.length = nRho → (combine ut rho).length = nPk
  /-- `Combine` is a left inverse of `Split` on `nPk`-byte public keys. -/
  combine_split : ∀ pk, pk.length = nPk → combine (split pk).1 (split pk).2 = pk
  /-- `Split` is a left inverse of `Combine` on well-sized `(ut, rho)` pairs. -/
  split_combine : ∀ ut rho, ut.length = nUt → rho.length = nRho → split (combine ut rho) = (ut, rho)
  /-- Ciphertexts produced from `nPk`-byte public keys have length `nCt`. -/
  encaps_ct_length : ∀ pk r, pk.length = nPk → (encaps pk r).2.length = nCt

/-- Perfect (`δ = 0`) correctness predicate for `BUASkemSpec`. Real ML-BUA-sKEM instances have
nonzero decryption failure probability `δ ≤ 2⁻¹³⁸` (Appendix A.2) and instantiate `BUASkemSpec`
without inhabiting `IsPerfectlyCorrect`. -/
@[expose] def BUASkemSpec.IsPerfectlyCorrect (bua : BUASkemSpec) : Prop :=
  ∀ kgRand encRand,
    bua.decaps (bua.encaps (bua.keyGen kgRand).2 encRand).2 (bua.keyGen kgRand).1 =
      some (bua.encaps (bua.keyGen kgRand).2 encRand).1

/-- Shared `(key, th)` output returned when a PAKE or aPAKE party completes a session. -/
structure SessionOutput where
  /-- Established session key (`Nkey` bytes for `OQUAKE`, `CPaceOQUAKE`, `OQUAKE+`, and
  `CPaceOQUAKE+`; `nKey` bytes for a Stage-1 `SymmetricPAKEInterface`). -/
  key : List Byte
  /-- Transcript hash (`KDF.Nx` bytes for `OQUAKE`, `CPaceOQUAKE`, `OQUAKE+`, and `CPaceOQUAKE+`;
  Stage-1 `SymmetricPAKEInterface` outputs use `nTh` bytes). -/
  th : List Byte
  deriving DecidableEq, Repr

/-- Opaque Stage-1 symmetric PAKE responder output `(key, msg, th)` (§5, §7). -/
structure Stage1RespOutput where
  /-- Stage-1 established session key (`SK1` / `ISK`). -/
  key : List Byte
  /-- Stage-1 responder message (`Yb`). -/
  msg : List Byte
  /-- Stage-1 transcript hash (`th1`). -/
  th : List Byte
  deriving DecidableEq, Repr

/-- Opaque Stage-1 symmetric PAKE interface plugged into the generic `CPaceOQUAKE` combiner (§5 and
§7 of `draft-vos-cfrg-pqpake.md`). Abstracts Stage-1 message exchange, output lengths, and
honest-run agreement without binding the concrete Appendix B CPace wrapper or enforcing the §9
obligation that Stage 1 share the outermost `DST` and `PAKE-KDF`. -/
structure SymmetricPAKEInterface where
  /-- Opaque initiator state retained between `init` and `finish`. -/
  InitState : Type
  /-- Explicit randomness type consumed by `init`. -/
  InitRand : Type
  /-- Explicit randomness type consumed by `respond`. -/
  RespRand : Type
  /-- Byte length of Stage-1 transcript hash `th1`. -/
  nTh : ℕ
  /-- Byte length of Stage-1 session key `key1`. -/
  nKey : ℕ
  /-- `Init(PRS, public_context, secret_context, r) -> (state, msg1)`. -/
  init : List Byte → List Byte → Option (List Byte) → InitRand → InitState × List Byte
  /-- `Respond(PRS, public_context, secret_context, msg1, r) -> Option Stage1RespOutput`,
  returning `none` on protocol error (such as `CPaceError`). -/
  respond : List Byte → List Byte → Option (List Byte) → List Byte → RespRand →
    Option Stage1RespOutput
  /-- `Finish(state, public_context, msg2) -> Option SessionOutput`, returning `none` on error. -/
  finish : InitState → List Byte → List Byte → Option SessionOutput
  /-- Successful `respond` outputs have exact lengths `nKey` and `nTh`. -/
  respond_lengths : ∀ prs pubCtx secCtx msg1 r out,
    respond prs pubCtx secCtx msg1 r = some out → out.key.length = nKey ∧ out.th.length = nTh
  /-- Honest-run agreement: whenever `respond` succeeds on the initiator's message with matching
  `(prs, pubCtx, secCtx)`, `finish` succeeds with the identical `(key, th)`. -/
  honestCorrectness : ∀ prs pubCtx secCtx rInit rResp out,
    respond prs pubCtx secCtx (init prs pubCtx secCtx rInit).2 rResp = some out →
      finish (init prs pubCtx secCtx rInit).1 pubCtx out.msg = some { key := out.key, th := out.th }

/-! ### Protocol 1: `OQUAKE` (§6) -/

/-- Configuration parameters for `OQUAKE` (§6 and §9.1–§9.2 of `draft-vos-cfrg-pqpake.md`). -/
structure OquakeConfig where
  /-- Underlying splittable binary UPK-ANO-KEM (`BUA-sKEM`). -/
  bua : BUASkemSpec
  /-- Key derivation function (`PAKE-KDF`). -/
  kdf : KDFSpec
  /-- Domain separation tag `DST` of the outermost configuration (32 bytes in §9 configurations). -/
  dst : List Byte
  /-- Feistel randomness length `Nr` in bytes (recommended `64`, §9.1). -/
  nR : ℕ := 64
  /-- Key-confirmation tag length `Nkc` in bytes (recommended `32`, §9.1). -/
  nKc : ℕ := 32
  /-- Session key length `Nkey` in bytes (recommended `32`, §9.1). -/
  nKey : ℕ := 32

/-- Opaque initiator state returned by `OQUAKE.Init` (§6.1 of `draft-vos-cfrg-pqpake.md`). -/
structure OquakeState where
  /-- Effective password-related string `effective_PRS` (`Nkey` bytes). -/
  effectivePRS : List Byte
  /-- Ephemeral BUA-sKEM decapsulation key `sk`. -/
  sk : List Byte
  /-- Ephemeral BUA-sKEM uniform public key `pk`. -/
  pk : List Byte
  /-- Public seed component `rho` of `pk`. -/
  rho : List Byte
  /-- Masked Feistel randomness `s`. -/
  s : List Byte
  /-- Masked secret-dependent public-key half `T`. -/
  t : List Byte
  /-- Encoded public context `public_context`. -/
  publicContext : List Byte
  deriving DecidableEq, Repr

/-- Output of `OQUAKE.Respond`: responder message, session key, and transcript hash (§6.2). -/
structure OquakeRespOutput where
  /-- Responder protocol message `(ct, confirm)`. -/
  msg : OquakeRespMsg
  /-- Responder session key (`Nkey` bytes). -/
  key : List Byte
  /-- Transcript hash (`KDF.Nx` bytes). -/
  th : List Byte
  deriving DecidableEq, Repr

/-- Derive `effective_PRS` from `(PRS, public_context, secret_context)` (§6.1–§6.2 of
`draft-vos-cfrg-pqpake.md`), returning `none` if any input exceeds `65535` bytes. -/
@[expose] def oquakeEffectivePRS (cfg : OquakeConfig) (prs publicContext : List Byte)
    (secretContext : Option (List Byte)) : Option (List Byte) := do
  let input ← frameFields [prs, publicContext, secretContext.getD []]
  let prk := cfg.kdf.extract (cfg.dst ++ asciiBytes "OQUAKE-context") input
  some (cfg.kdf.expand prk (cfg.dst ++ asciiBytes "effective_PRS") cfg.nKey)

/-- First Feistel round mask `T_pad = KDF.Expand(KDF.Extract(effective_PRS, DST || "OQUAKE" ||
rho || r), DST || "T_pad", BUA-sKEM.Nt)` (§6.1–§6.2). -/
@[expose] def oquakeTPad (cfg : OquakeConfig) (effectivePRS rho r : List Byte) : List Byte :=
  let prk := cfg.kdf.extract effectivePRS (cfg.dst ++ asciiBytes "OQUAKE" ++ rho ++ r)
  cfg.kdf.expand prk (cfg.dst ++ asciiBytes "T_pad") cfg.bua.nUt

/-- Second Feistel round mask `s_pad = KDF.Expand(KDF.Extract(effective_PRS, DST || "OQUAKE" ||
rho || T), DST || "s_pad", Nr)` (§6.1–§6.2). -/
@[expose] def oquakeSPad (cfg : OquakeConfig) (effectivePRS rho t : List Byte) : List Byte :=
  let prk := cfg.kdf.extract effectivePRS (cfg.dst ++ asciiBytes "OQUAKE" ++ rho ++ t)
  cfg.kdf.expand prk (cfg.dst ++ asciiBytes "s_pad") cfg.nR

/-- `oquakeTPad` always has exact length `cfg.bua.nUt`. -/
@[simp, scoped grind =] theorem oquakeTPad_length (cfg : OquakeConfig)
    (effectivePRS rho r : List Byte) :
    (oquakeTPad cfg effectivePRS rho r).length = cfg.bua.nUt :=
  cfg.kdf.expand_length _ _ _

/-- `oquakeSPad` always has exact length `cfg.nR`. -/
@[simp, scoped grind =] theorem oquakeSPad_length (cfg : OquakeConfig)
    (effectivePRS rho t : List Byte) :
    (oquakeSPad cfg effectivePRS rho t).length = cfg.nR :=
  cfg.kdf.expand_length _ _ _

/-- `OQUAKE.Init(PRS, public_context, secret_context)` (§6.1 of `draft-vos-cfrg-pqpake.md`),
parameterized by explicit key-generation randomness `kgRand` and `Nr`-byte Feistel randomness `r`.
Returns `none` if `r.length ≠ cfg.nR` or `oquakeEffectivePRS` fails on a `≥ 65536`-byte input. -/
@[expose] def oquakeInit (cfg : OquakeConfig) (prs publicContext : List Byte)
    (secretContext : Option (List Byte)) (kgRand : cfg.bua.KeyGenRand) (r : List Byte) :
    Option (OquakeState × OquakeInitMsg) :=
  if r.length = cfg.nR then do
    let effectivePRS ← oquakeEffectivePRS cfg prs publicContext secretContext
    let (sk, pk) := cfg.bua.keyGen kgRand
    let (ut, rho) := cfg.bua.split pk
    let t := xorBytes ut (oquakeTPad cfg effectivePRS rho r)
    let s := xorBytes r (oquakeSPad cfg effectivePRS rho t)
    some ({ effectivePRS, sk, pk, rho, s, t, publicContext }, { s, t, rho })
  else
    none

/-- `OQUAKE.Respond(PRS, public_context, secret_context, init_msg)` (§6.2 of
`draft-vos-cfrg-pqpake.md`), parameterized by encapsulation randomness `encRand`. Validates that
`initMsg` has exact `(Nr, Nt, Nrho)` field lengths before unmasking with `xorBytes`, and returns
`none` on field-length mismatch or if `oquakeEffectivePRS` or `transcriptHash` fails on a
`≥ 65536`-byte field. Callers receiving untrusted wire bytes should still decode via
`decodeOquakeInit`. -/
@[expose] def oquakeRespond (cfg : OquakeConfig) (prs publicContext : List Byte)
    (secretContext : Option (List Byte)) (initMsg : OquakeInitMsg)
    (encRand : cfg.bua.EncRand) : Option OquakeRespOutput :=
  if initMsg.s.length = cfg.nR ∧ initMsg.t.length = cfg.bua.nUt ∧
      initMsg.rho.length = cfg.bua.nRho then do
    let effectivePRS ← oquakeEffectivePRS cfg prs publicContext secretContext
    let r := xorBytes initMsg.s (oquakeSPad cfg effectivePRS initMsg.rho initMsg.t)
    let ut := xorBytes initMsg.t (oquakeTPad cfg effectivePRS initMsg.rho r)
    let pk := cfg.bua.combine ut initMsg.rho
    let (k, ct) := cfg.bua.encaps pk encRand
    let prk := cfg.kdf.extract effectivePRS
      (cfg.dst ++ asciiBytes "OQUAKE" ++ initMsg.s ++ initMsg.t ++ initMsg.rho ++ pk ++ ct ++ k)
    let confirm := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "confirm") cfg.nKc
    let key := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "key") cfg.nKey
    let th ← transcriptHash cfg.kdf cfg.dst "OQUAKE"
      [publicContext, initMsg.s, initMsg.t, initMsg.rho, ct, confirm]
    some { msg := { ct, confirm }, key, th }
  else
    none

/-- `OQUAKE.Finish(state, resp_msg)` (§6.3 of `draft-vos-cfrg-pqpake.md`), parameterized by the
fresh `Nkey`-byte `fallbackKey` (`random(Nkey)`) returned silently whenever decapsulation or key
confirmation fails. Callers receiving untrusted wire bytes must first validate fixed field lengths
via `decodeOquakeResp`. Returns `none` only if `TH` fails on a `≥ 65536`-byte field. -/
@[expose] def oquakeFinish (cfg : OquakeConfig) (st : OquakeState)
    (respMsg : OquakeRespMsg) (fallbackKey : List Byte) : Option SessionOutput := do
  let th ← transcriptHash cfg.kdf cfg.dst "OQUAKE"
    [st.publicContext, st.s, st.t, st.rho, respMsg.ct, respMsg.confirm]
  match cfg.bua.decaps respMsg.ct st.sk with
  | none => some { key := fallbackKey, th }
  | some k =>
    let prk := cfg.kdf.extract st.effectivePRS
      (cfg.dst ++ asciiBytes "OQUAKE" ++ st.s ++ st.t ++ st.rho ++ st.pk ++ respMsg.ct ++ k)
    let hExpected := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "confirm") cfg.nKc
    if respMsg.confirm = hExpected then
      some { key := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "key") cfg.nKey, th }
    else
      some { key := fallbackKey, th }

/-- Exact 2-round Feistel inversion in `OQUAKE` (§6.1–§6.2): masking `(ut, rho) = Split(pk)` with
`T_pad` and `s_pad` and unmasking in reverse order recovers `(r, ut, pk)` identically. -/
theorem oquake_feistel_invert (cfg : OquakeConfig) (ePRS pk r : List Byte)
    (hpk : pk.length = cfg.bua.nPk) (hr : r.length = cfg.nR) :
    let ut := (cfg.bua.split pk).1
    let rho := (cfg.bua.split pk).2
    let t := xorBytes ut (oquakeTPad cfg ePRS rho r)
    let s := xorBytes r (oquakeSPad cfg ePRS rho t)
    let r' := xorBytes s (oquakeSPad cfg ePRS rho t)
    let ut' := xorBytes t (oquakeTPad cfg ePRS rho r')
    r' = r ∧ ut' = ut ∧ cfg.bua.combine ut' rho = pk := by
  dsimp only
  have hr' := xorBytes_cancel_right (a := r)
    (b := oquakeSPad cfg ePRS (cfg.bua.split pk).2
      (xorBytes (cfg.bua.split pk).1 (oquakeTPad cfg ePRS (cfg.bua.split pk).2 r)))
    (by rw [hr, oquakeSPad_length])
  have hut' := xorBytes_cancel_right (a := (cfg.bua.split pk).1)
    (b := oquakeTPad cfg ePRS (cfg.bua.split pk).2 r)
    (by rw [cfg.bua.split_ut_length pk hpk, oquakeTPad_length])
  exact ⟨hr', hr'.symm ▸ hut', hr'.symm ▸ hut'.symm ▸ cfg.bua.combine_split pk hpk⟩

/-- Honest-run correctness of `OQUAKE` (§6): for matching `(prs, pubCtx, secCtx)` and non-failing
BUA-sKEM decapsulation `hDec` (discharged universally by `BUASkemSpec.IsPerfectlyCorrect`),
`oquakeFinish` agrees with `oquakeRespond` on `(key, th)` whenever `oquakeInit` and `oquakeRespond`
succeed. -/
theorem oquake_honest_correctness (cfg : OquakeConfig) (prs pubCtx : List Byte)
    (secCtx : Option (List Byte)) (kgRand : cfg.bua.KeyGenRand) (r : List Byte)
    (encRand : cfg.bua.EncRand) (fallbackKey : List Byte) (st : OquakeState)
    (initMsg : OquakeInitMsg) (resp : OquakeRespOutput)
    (hDec : cfg.bua.decaps (cfg.bua.encaps (cfg.bua.keyGen kgRand).2 encRand).2
      (cfg.bua.keyGen kgRand).1 = some (cfg.bua.encaps (cfg.bua.keyGen kgRand).2 encRand).1)
    (hInit : oquakeInit cfg prs pubCtx secCtx kgRand r = some (st, initMsg))
    (hResp : oquakeRespond cfg prs pubCtx secCtx initMsg encRand = some resp) :
    oquakeFinish cfg st resp.msg fallbackKey = some { key := resp.key, th := resp.th } := by
  simp only [oquakeInit] at hInit
  split at hInit
  · next hr =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hInit
    obtain ⟨ePRS, hePRS, rfl, rfl⟩ := hInit
    simp only [oquakeRespond] at hResp
    split at hResp
    · simp only [Option.bind_eq_bind, hePRS, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at hResp
      obtain ⟨th, hth, rfl⟩ := hResp
      obtain ⟨_, _, hpk_eq⟩ := oquake_feistel_invert cfg ePRS (cfg.bua.keyGen kgRand).2 r
        (cfg.bua.keyGen_pk_length kgRand) hr
      simp only [hpk_eq] at hth ⊢
      simp only [oquakeFinish, Option.bind_eq_bind, hth, Option.bind_some, hDec, ↓reduceIte]
    · cases hResp
  · cases hInit

/-- Silent fallback on decapsulation failure in `OQUAKE.Finish` (§6.3). -/
theorem oquake_finish_decaps_error_returns_fallback (cfg : OquakeConfig) (st : OquakeState)
    (respMsg : OquakeRespMsg) (fallbackKey th : List Byte)
    (hth : transcriptHash cfg.kdf cfg.dst "OQUAKE"
      [st.publicContext, st.s, st.t, st.rho, respMsg.ct, respMsg.confirm] = some th)
    (hdec : cfg.bua.decaps respMsg.ct st.sk = none) :
    oquakeFinish cfg st respMsg fallbackKey = some { key := fallbackKey, th } := by
  simp only [oquakeFinish, Option.bind_eq_bind, hth, Option.bind_some, hdec]

/-- Silent fallback on confirmation mismatch in `OQUAKE.Finish` (§6.3). -/
theorem oquake_finish_wrong_confirm_returns_fallback (cfg : OquakeConfig) (st : OquakeState)
    (respMsg : OquakeRespMsg) (fallbackKey th k : List Byte)
    (hth : transcriptHash cfg.kdf cfg.dst "OQUAKE"
      [st.publicContext, st.s, st.t, st.rho, respMsg.ct, respMsg.confirm] = some th)
    (hdec : cfg.bua.decaps respMsg.ct st.sk = some k)
    (hne : respMsg.confirm ≠ cfg.kdf.expand (cfg.kdf.extract st.effectivePRS
      (cfg.dst ++ asciiBytes "OQUAKE" ++ st.s ++ st.t ++ st.rho ++ st.pk ++ respMsg.ct ++ k))
      (cfg.dst ++ asciiBytes "confirm") cfg.nKc) :
    oquakeFinish cfg st respMsg fallbackKey = some { key := fallbackKey, th } := by
  simp only [oquakeFinish, Option.bind_eq_bind, hth, Option.bind_some, hdec, hne, ↓reduceIte]

/-! ### Protocol 2: `CPaceOQUAKE` (§7) -/

/-- Configuration parameters for the generic §7 sequential combiner `CPaceOQUAKE` over an opaque
Stage-1 `SymmetricPAKEInterface`. Here `oquake` supplies `DST` and `PAKE-KDF` for Stage 2 and the
§7 hybrid key derivation; binding a concrete Appendix B Stage-1 CPace instantiation to the
outermost `DST` and `PAKE-KDF` per §9 is left open. -/
structure CPaceOquakeConfig where
  /-- Opaque Stage-1 symmetric PAKE interface (instantiated by Appendix B CPace in §7/§9). -/
  stage1 : SymmetricPAKEInterface
  /-- Stage-2 `OQUAKE` configuration supplying `DST` and `PAKE-KDF` for Stage 2 and §7 key
  derivation. -/
  oquake : OquakeConfig

/-- Responder state retained between `CPaceOQUAKE.Respond` and `CPaceOQUAKE.ResponderFinish`
(§7.2 of `draft-vos-cfrg-pqpake.md`). -/
structure CPaceOquakeResponderState where
  /-- Stage-2 `OQUAKE` initiator state (`ctx2`). -/
  oquakeState : OquakeState
  /-- Stage-1 session key (`key1`). -/
  key1 : List Byte
  deriving DecidableEq, Repr

/-- Output of `CPaceOQUAKE.InitiatorFinish`: client key, `msg3`, and transcript hash (§7.3). -/
structure CPaceOquakeClientOutput where
  /-- Final hybrid session key `client_key` (`Nkey` bytes). -/
  key : List Byte
  /-- Third protocol message (`msg3`, an `OquakeRespMsg`). -/
  msg : OquakeRespMsg
  /-- Combined transcript hash `th2` (`KDF.Nx` bytes). -/
  th : List Byte
  deriving DecidableEq, Repr

/-- `CPaceOQUAKE.Init` (§7.1 of `draft-vos-cfrg-pqpake.md`): initiates Stage 1. -/
@[expose] def cpaceOquakeInit (cfg : CPaceOquakeConfig) (prs publicContext : List Byte)
    (secretContext : Option (List Byte)) (rInit : cfg.stage1.InitRand) :
    cfg.stage1.InitState × List Byte :=
  cfg.stage1.init prs publicContext secretContext rInit

/-- `CPaceOQUAKE.Respond` (§7.2 of `draft-vos-cfrg-pqpake.md`): responds to Stage 1 and initiates
Stage 2 (`OQUAKE`) with `public_context2 = EncodePublicContext(sid = th1)` and
`secret_context = key1`. -/
@[expose] def cpaceOquakeRespond (cfg : CPaceOquakeConfig) (prs publicContext : List Byte)
    (secretContext : Option (List Byte)) (ya : List Byte)
    (rStage1 : cfg.stage1.RespRand) (kgRand : cfg.oquake.bua.KeyGenRand) (rOquake : List Byte) :
    Option (CPaceOquakeResponderState × CPaceOquakeRespMsg) := do
  let s1 ← cfg.stage1.respond prs publicContext secretContext ya rStage1
  let pubCtx2 ← encodePublicContext { sid := s1.th }
  let (ctx2, oqInit) ← oquakeInit cfg.oquake prs pubCtx2 (some s1.key) kgRand rOquake
  some ({ oquakeState := ctx2, key1 := s1.key }, { yb := s1.msg, oquakeInit := oqInit })

/-- `CPaceOQUAKE.InitiatorFinish` (§7.3 of `draft-vos-cfrg-pqpake.md`): finishes Stage 1, responds
to Stage 2 (`OQUAKE`), and derives the final key via
`KDF.Expand(KDF.Extract(key2, DST || "CPaceOQUAKE" || th2 || key1), DST || "key", Nkey)`. The
unused `secret_context` parameter of the draft's pseudocode signature is omitted since Stage 1
already consumed it in `cpaceOquakeInit`. -/
@[expose] def cpaceOquakeInitiatorFinish (cfg : CPaceOquakeConfig) (prs publicContext : List Byte)
    (state : cfg.stage1.InitState) (respMsg : CPaceOquakeRespMsg)
    (encRand : cfg.oquake.bua.EncRand) : Option CPaceOquakeClientOutput := do
  let s1 ← cfg.stage1.finish state publicContext respMsg.yb
  let pubCtx2 ← encodePublicContext { sid := s1.th }
  let oq ← oquakeRespond cfg.oquake prs pubCtx2 (some s1.key) respMsg.oquakeInit encRand
  let prk := cfg.oquake.kdf.extract oq.key
    (cfg.oquake.dst ++ asciiBytes "CPaceOQUAKE" ++ oq.th ++ s1.key)
  let clientKey := cfg.oquake.kdf.expand prk (cfg.oquake.dst ++ asciiBytes "key") cfg.oquake.nKey
  some { key := clientKey, msg := oq.msg, th := oq.th }

/-- `CPaceOQUAKE.ResponderFinish` (§7.4 of `draft-vos-cfrg-pqpake.md`): finishes Stage 2 (`OQUAKE`)
and derives the combined session key identically to `cpaceOquakeInitiatorFinish`. -/
@[expose] def cpaceOquakeResponderFinish (cfg : CPaceOquakeConfig)
    (state : CPaceOquakeResponderState) (msg3 : OquakeRespMsg)
    (fallbackKey : List Byte) : Option SessionOutput := do
  let oq ← oquakeFinish cfg.oquake state.oquakeState msg3 fallbackKey
  let prk := cfg.oquake.kdf.extract oq.key
    (cfg.oquake.dst ++ asciiBytes "CPaceOQUAKE" ++ oq.th ++ state.key1)
  let serverKey := cfg.oquake.kdf.expand prk (cfg.oquake.dst ++ asciiBytes "key") cfg.oquake.nKey
  some { key := serverKey, th := oq.th }

/-- Honest-run correctness of `CPaceOQUAKE` (§7) under non-failing Stage-2 decapsulation `hDec`. -/
theorem cpaceOquake_honest_correctness (cfg : CPaceOquakeConfig) (prs pubCtx : List Byte)
    (secCtx : Option (List Byte)) (rInit : cfg.stage1.InitRand) (rStage1 : cfg.stage1.RespRand)
    (kgRand : cfg.oquake.bua.KeyGenRand) (rOquake : List Byte) (encRand : cfg.oquake.bua.EncRand)
    (fallbackKey : List Byte) (rState : CPaceOquakeResponderState) (msg2 : CPaceOquakeRespMsg)
    (clientOut : CPaceOquakeClientOutput)
    (hDec : cfg.oquake.bua.decaps (cfg.oquake.bua.encaps (cfg.oquake.bua.keyGen kgRand).2
      encRand).2 (cfg.oquake.bua.keyGen kgRand).1 =
      some (cfg.oquake.bua.encaps (cfg.oquake.bua.keyGen kgRand).2 encRand).1)
    (hResp : cpaceOquakeRespond cfg prs pubCtx secCtx
      (cpaceOquakeInit cfg prs pubCtx secCtx rInit).2 rStage1 kgRand rOquake = some (rState, msg2))
    (hIF : cpaceOquakeInitiatorFinish cfg prs pubCtx
      (cpaceOquakeInit cfg prs pubCtx secCtx rInit).1 msg2 encRand = some clientOut) :
    cpaceOquakeResponderFinish cfg rState clientOut.msg fallbackKey =
      some { key := clientOut.key, th := clientOut.th } := by
  simp only [cpaceOquakeInit] at hResp hIF
  simp only [cpaceOquakeRespond, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at hResp
  obtain ⟨s1, hs1, pubCtx2, hpub2, ⟨ctx2, oqInit⟩, hoqInit, rfl, rfl⟩ := hResp
  have hfinish := cfg.stage1.honestCorrectness prs pubCtx secCtx rInit rStage1 s1 hs1
  simp only [cpaceOquakeInitiatorFinish, Option.bind_eq_bind, hfinish, Option.bind_some, hpub2,
    Option.bind_eq_some_iff, Option.some.injEq] at hIF
  obtain ⟨oq, hoqResp, rfl⟩ := hIF
  have hoqFin := oquake_honest_correctness cfg.oquake prs pubCtx2 (some s1.key) kgRand rOquake
    encRand fallbackKey ctx2 oqInit oq hDec hoqInit hoqResp
  simp only [cpaceOquakeResponderFinish, Option.bind_eq_bind, hoqFin, Option.bind_some]

/-! ### Protocols 3 & 4: `PAKE-to-aPAKE` (`PC`), `OQUAKE+`, and `CPaceOQUAKE+` (§8) -/

/-- Configuration parameters for the `PAKE-to-aPAKE` transformation and password confirmation `PC`
(§8.1 and §9.3/§9.5 of `draft-vos-cfrg-pqpake.md`). -/
structure PCConfig where
  /-- Password-confirmation KEM (`KEM`). -/
  kem : KEMSpec
  /-- Password-confirmation KDF (`PC-KDF`). -/
  kdf : KDFSpec
  /-- Password-confirmation KSF (`PC-KSF`). -/
  ksf : KSFSpec
  /-- Domain separation tag `DST` of the outermost configuration (32 bytes in §9 configurations). -/
  dst : List Byte
  /-- First verifier component length `Nv` in bytes (recommended `32`, §9.1). -/
  nV : ℕ := 32
  /-- Key-confirmation tag length `Nkc` in bytes (recommended `32`, §9.1). -/
  nKc : ℕ := 32
  /-- Session key length `Nkey` in bytes (recommended `32`, §9.1). -/
  nKey : ℕ := 32

/-- Client-side verifier material `(v, seed)` returned by `GenVerifierMaterial` (§8.1.1.1). -/
structure VerifierMaterial where
  /-- First verifier component `v` (`Nv` bytes), used as inner symmetric PAKE `PRS`. -/
  v : List Byte
  /-- Password-derived KEM seed `seed` (`KEM.Nseed` bytes), retained only by the client. -/
  seed : List Byte
  deriving DecidableEq, Repr

/-- Server-stored client verifier `(v, pk, kem_blind)` returned by `GenVerifier` (§8.1.1.1). -/
structure Verifier where
  /-- First verifier component `v` (`Nv` bytes). -/
  v : List Byte
  /-- Registered KEM public key `pk` (`KEM.Npk` bytes). -/
  pk : List Byte
  /-- 32-byte secret blinding value `kem_blind`. -/
  kemBlind : List Byte
  deriving DecidableEq, Repr

/-- Opaque server state retained between `PC.Challenge` and `PC.Verify` (§8.1.2). -/
structure PCState where
  /-- Expected client response tag `server_confirm` (`Nkc` bytes). -/
  serverConfirm : List Byte
  /-- Candidate server session key `server_key` (`Nkey` bytes; released only by `pcVerify`). -/
  serverKey : List Byte
  /-- Final password-confirmation transcript hash `th_out` (`KDF.Nx` bytes). -/
  thOut : List Byte
  deriving DecidableEq, Repr

/-- Output of `PC.Respond`: client key, `server_confirm`, and transcript hash (§8.1.2). -/
structure PCRespondOutput where
  /-- Authenticated client session key `client_key` (`Nkey` bytes). -/
  clientKey : List Byte
  /-- Confirmation response `server_confirm` (`Nkc` bytes) sent to the server. -/
  serverConfirm : List Byte
  /-- Final transcript hash `th_out` (`KDF.Nx` bytes). -/
  th : List Byte
  deriving DecidableEq, Repr

/-- `GenVerifierMaterial(PRS, salt, U, S)` (§8.1.1.1 of `draft-vos-cfrg-pqpake.md`): stretches
`KDF.Extract(DST || "KSF", lv_encode(PRS) || lv_encode(U) || lv_encode(S))` into `Nv + KEM.Nseed`
bytes and splits `(v, seed)`. -/
@[expose] def genVerifierMaterial (cfg : PCConfig) (prs salt clientID serverID : List Byte) :
    Option VerifierMaterial := do
  let input ← frameFields [prs, clientID, serverID]
  let ksfInput := cfg.kdf.extract (cfg.dst ++ asciiBytes "KSF") input
  let material := cfg.ksf.stretch ksfInput salt (cfg.nV + cfg.kem.nSeed)
  some { v := material.take cfg.nV, seed := material.drop cfg.nV }

/-- Output lengths of `genVerifierMaterial`: `v.length = cfg.nV` and
`seed.length = cfg.kem.nSeed`. -/
theorem genVerifierMaterial_lengths {cfg : PCConfig} {prs salt clientID serverID : List Byte}
    {vm : VerifierMaterial}
    (h : genVerifierMaterial cfg prs salt clientID serverID = some vm) :
    vm.v.length = cfg.nV ∧ vm.seed.length = cfg.kem.nSeed := by
  simp only [genVerifierMaterial, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨input, _, rfl⟩ := h
  have hlen := cfg.ksf.stretch_length
    (cfg.kdf.extract (cfg.dst ++ asciiBytes "KSF") input) salt (cfg.nV + cfg.kem.nSeed)
  constructor
  · rw [List.length_take, hlen]
    omega
  · rw [List.length_drop, hlen]
    omega

/-- `DeriveKEMSeed(seed, kem_blind)` (§8.1.1.1 of `draft-vos-cfrg-pqpake.md`). -/
@[expose] def deriveKEMSeed (cfg : PCConfig) (seed kemBlind : List Byte) : List Byte :=
  let prk := cfg.kdf.extract seed (cfg.dst ++ asciiBytes "KEMSeed" ++ kemBlind)
  cfg.kdf.expand prk (cfg.dst ++ asciiBytes "kem_seed") cfg.kem.nSeed

/-- `deriveKEMSeed` always produces an output of exact length `cfg.kem.nSeed`. -/
@[simp, scoped grind =] theorem deriveKEMSeed_length (cfg : PCConfig) (seed kemBlind : List Byte) :
    (deriveKEMSeed cfg seed kemBlind).length = cfg.kem.nSeed :=
  cfg.kdf.expand_length _ _ _

/-- `GenVerifier(PRS, salt, U, S)` (§8.1.1.1 of `draft-vos-cfrg-pqpake.md`), parameterized by the
32-byte registration blinding value `kemBlind`. Returns `none` if `kemBlind.length ≠ 32` or
`genVerifierMaterial` fails on a `≥ 65536`-byte input. -/
@[expose] def genVerifier (cfg : PCConfig) (prs salt clientID serverID kemBlind : List Byte) :
    Option Verifier :=
  if kemBlind.length = 32 then do
    let vm ← genVerifierMaterial cfg prs salt clientID serverID
    let (_, pk) := cfg.kem.deriveKeyPair (deriveKEMSeed cfg vm.seed kemBlind)
    some { v := vm.v, pk, kemBlind }
  else
    none

/-- `PC.Challenge(SK, th, pk, kem_blind)` (§8.1.2 of `draft-vos-cfrg-pqpake.md`), parameterized by
the 32-byte `kemBlind` and KEM encapsulation randomness `encRand`. Returns `none` if
`kemBlind.length ≠ 32`, on `EncapsError`, or on `TH` framing overflow. -/
@[expose] def pcChallenge (cfg : PCConfig) (sk th pk kemBlind : List Byte)
    (encRand : cfg.kem.EncRand) : Option (PCState × PCChallengeMsg) :=
  if kemBlind.length = 32 then do
    let (k, c) ← cfg.kem.encaps pk encRand
    let otp := cfg.kdf.expand sk (cfg.dst ++ asciiBytes "OTP") (cfg.kem.nCt + 32)
    let encCt := xorBytes (c ++ kemBlind) otp
    let prk := cfg.kdf.extract sk (cfg.dst ++ asciiBytes "PC" ++ th ++ encCt ++ k)
    let clientConfirm := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "client_confirm") cfg.nKc
    let serverConfirm := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "server_confirm") cfg.nKc
    let serverKey := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "key") cfg.nKey
    let thOut ← transcriptHash cfg.kdf cfg.dst "PC" [th, encCt, clientConfirm, serverConfirm]
    some ({ serverConfirm, serverKey, thOut }, { encCt, clientConfirm })
  else
    none

/-- `PC.Respond(SK, th, seed, challenge)` (§8.1.2 of `draft-vos-cfrg-pqpake.md`). Validates that
`challenge.encCt.length = cfg.kem.nCt + 32` before unmasking with `xorBytes`, and returns `none` on
length mismatch, `DecapsError`, confirmation mismatch (`AuthenticationError`), or `TH` framing
overflow. Callers receiving untrusted wire bytes should still decode via `decodePCChallenge`. -/
@[expose] def pcRespond (cfg : PCConfig) (sk th seed : List Byte)
    (challenge : PCChallengeMsg) : Option PCRespondOutput :=
  if challenge.encCt.length = cfg.kem.nCt + 32 then do
    let otp := cfg.kdf.expand sk (cfg.dst ++ asciiBytes "OTP") (cfg.kem.nCt + 32)
    let cAndBlind := xorBytes challenge.encCt otp
    let c := cAndBlind.take cfg.kem.nCt
    let kemBlind := (cAndBlind.drop cfg.kem.nCt).take 32
    let (kemSk, _) := cfg.kem.deriveKeyPair (deriveKEMSeed cfg seed kemBlind)
    let k ← cfg.kem.decaps c kemSk
    let prk := cfg.kdf.extract sk (cfg.dst ++ asciiBytes "PC" ++ th ++ challenge.encCt ++ k)
    let clientConfirm := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "client_confirm") cfg.nKc
    if clientConfirm = challenge.clientConfirm then
      let serverConfirm := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "server_confirm") cfg.nKc
      let clientKey := cfg.kdf.expand prk (cfg.dst ++ asciiBytes "key") cfg.nKey
      let thOut ← transcriptHash cfg.kdf cfg.dst "PC"
        [th, challenge.encCt, clientConfirm, serverConfirm]
      some { clientKey, serverConfirm, th := thOut }
    else
      none
  else
    none

/-- `PC.Verify(state, server_confirm_target)` (§8.1.2 of `draft-vos-cfrg-pqpake.md`), returning
`none` (`AuthenticationError`) when `server_confirm_target ≠ state.serverConfirm`. -/
@[expose] def pcVerify (st : PCState) (serverConfirmTarget : List Byte) : Option SessionOutput :=
  if st.serverConfirm = serverConfirmTarget then
    some { key := st.serverKey, th := st.thOut }
  else
    none

/-- Honest-run correctness of password confirmation `PC` (§8.1.2): when `pk` is derived from
`(seed, kemBlind)`, KEM decapsulation succeeds on this run (`hDec`, discharged for all runs by
`KEMSpec.IsPerfectlyCorrect`), and `pcChallenge` succeeds, `pcRespond` recovers the server's
confirmation tag, session key, and transcript hash, and `pcVerify` accepts with `(key, th)`. -/
theorem pc_honest_correctness (cfg : PCConfig) (sk th seed kemBlind : List Byte)
    (encRand : cfg.kem.EncRand) (st : PCState) (challenge : PCChallengeMsg)
    (hDec : ∀ k c,
      cfg.kem.encaps (cfg.kem.deriveKeyPair (deriveKEMSeed cfg seed kemBlind)).2 encRand =
        some (k, c) →
      cfg.kem.decaps c (cfg.kem.deriveKeyPair (deriveKEMSeed cfg seed kemBlind)).1 = some k)
    (hChal : pcChallenge cfg sk th
      (cfg.kem.deriveKeyPair (deriveKEMSeed cfg seed kemBlind)).2 kemBlind encRand =
      some (st, challenge)) :
    pcRespond cfg sk th seed challenge =
      some { clientKey := st.serverKey, serverConfirm := st.serverConfirm, th := st.thOut } ∧
    pcVerify st st.serverConfirm = some { key := st.serverKey, th := st.thOut } := by
  simp only [pcChallenge] at hChal
  split at hChal
  · next hBlind =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hChal
    obtain ⟨⟨k, c⟩, henc, thOut, hthOut, rfl, rfl⟩ := hChal
    have hcLen : c.length = cfg.kem.nCt := cfg.kem.encaps_ct_length _ _ _ _ henc
    have hEncLen : (xorBytes (c ++ kemBlind)
        (cfg.kdf.expand sk (cfg.dst ++ asciiBytes "OTP") (cfg.kem.nCt + 32))).length =
        cfg.kem.nCt + 32 := by
      rw [xorBytes_length, List.length_append, hcLen, hBlind, cfg.kdf.expand_length, min_self]
    have hxor : xorBytes (xorBytes (c ++ kemBlind)
        (cfg.kdf.expand sk (cfg.dst ++ asciiBytes "OTP") (cfg.kem.nCt + 32)))
        (cfg.kdf.expand sk (cfg.dst ++ asciiBytes "OTP") (cfg.kem.nCt + 32)) = c ++ kemBlind :=
      xorBytes_cancel_right (by rw [List.length_append, hcLen, hBlind, cfg.kdf.expand_length])
    have htake : (c ++ kemBlind).take cfg.kem.nCt = c := by rw [← hcLen, List.take_left]
    have hdrop : ((c ++ kemBlind).drop cfg.kem.nCt).take 32 = kemBlind := by
      rw [← hcLen, List.drop_left, ← hBlind, List.take_length]
    have hdec := hDec k c henc
    refine ⟨?_, by simp only [pcVerify, ↓reduceIte]⟩
    simp only [pcRespond, hEncLen, ↓reduceIte, Option.bind_eq_bind, hxor, htake, hdrop, hdec,
      Option.bind_some, hthOut]
  · cases hChal

/-- `PC.Respond` raises `AuthenticationError` (`none`) when `KEM.Decaps` fails (§8.1.2). -/
theorem pc_respond_decaps_error_returns_none (cfg : PCConfig) (sk th seed : List Byte)
    (challenge : PCChallengeMsg)
    (hdec : let cAndBlind := xorBytes challenge.encCt
              (cfg.kdf.expand sk (cfg.dst ++ asciiBytes "OTP") (cfg.kem.nCt + 32))
            cfg.kem.decaps (cAndBlind.take cfg.kem.nCt)
              (cfg.kem.deriveKeyPair (deriveKEMSeed cfg seed
                ((cAndBlind.drop cfg.kem.nCt).take 32))).1 = none) :
    pcRespond cfg sk th seed challenge = none := by
  simp only [pcRespond]
  split
  · simp only [Option.bind_eq_bind, hdec, Option.bind_none]
  · rfl

/-- `PC.Respond` raises `AuthenticationError` (`none`) on a tampered `client_confirm` (§8.1.2). -/
theorem pc_respond_rejects_wrong_client_confirm (cfg : PCConfig) (sk th seed : List Byte)
    (challenge : PCChallengeMsg) (badConfirm : List Byte) (out : PCRespondOutput)
    (hGood : pcRespond cfg sk th seed challenge = some out)
    (hBad : badConfirm ≠ challenge.clientConfirm) :
    pcRespond cfg sk th seed { encCt := challenge.encCt, clientConfirm := badConfirm } = none := by
  simp only [pcRespond] at hGood ⊢
  split at hGood
  · next hLen =>
    simp only [hLen, ↓reduceIte]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hGood
    obtain ⟨k, hdec, hite⟩ := hGood
    split at hite
    · next hmatch =>
      have hne : cfg.kdf.expand (cfg.kdf.extract sk
          (cfg.dst ++ asciiBytes "PC" ++ th ++ challenge.encCt ++ k))
          (cfg.dst ++ asciiBytes "client_confirm") cfg.nKc ≠ badConfirm := hmatch ▸ hBad.symm
      simp only [Option.bind_eq_bind, hdec, Option.bind_some, hne, ↓reduceIte]
    · cases hite
  · cases hGood

/-- `PC.Verify` raises `AuthenticationError` (`none`) on a mismatched `server_confirm` (§8.1.2). -/
theorem pc_verify_rejects_wrong_server_confirm (st : PCState) (serverConfirmTarget : List Byte)
    (hne : serverConfirmTarget ≠ st.serverConfirm) : pcVerify st serverConfirmTarget = none := by
  simp only [pcVerify, hne.symm, ↓reduceIte]

/-! #### `OQUAKE+` (§8.2) -/

/-- Configuration parameters for the 3-message augmented PAKE `OQUAKE+` (§8.2 and §9.3). Enforces
the §9 single-outermost-DST and shared `Nkc`/`Nkey` invariants while allowing `PAKE-KDF` and
`PC-KDF` to be chosen independently. -/
structure OquakePlusConfig where
  /-- Inner symmetric `OQUAKE` configuration (`PAKE-KDF` and `BUA-sKEM`). -/
  oquake : OquakeConfig
  /-- Password-confirmation and verifier-derivation configuration (`PC-KDF`, `PC-KSF`, `KEM`). -/
  pc : PCConfig
  /-- Single outermost domain separation tag shared by `OQUAKE` and `PC` (§9). -/
  dst_eq : oquake.dst = pc.dst
  /-- Shared key-confirmation tag length `Nkc` (§9.1). -/
  nKc_eq : oquake.nKc = pc.nKc
  /-- Shared session key length `Nkey` (§9.1). -/
  nKey_eq : oquake.nKey = pc.nKey

/-- Client state retained between `OQUAKE+.Init` and `OQUAKE+.Finish` (§8.2.1). -/
structure OquakePlusInitState where
  /-- Inner `OQUAKE` initiator state. -/
  oquakeState : OquakeState
  /-- Client's KEM key-derivation seed (`KEM.Nseed` bytes). -/
  seed : List Byte
  deriving DecidableEq, Repr

/-- `OQUAKE+.Init` (§8.2.1): derives `(v, seed)` and initiates `OQUAKE` with `v`. -/
@[expose] def oquakePlusInit (cfg : OquakePlusConfig)
    (prs salt clientID serverID publicContext : List Byte) (secretContext : Option (List Byte))
    (kgRand : cfg.oquake.bua.KeyGenRand) (r : List Byte) :
    Option (OquakePlusInitState × OquakeInitMsg) := do
  let vm ← genVerifierMaterial cfg.pc prs salt clientID serverID
  let (ctx, msg) ← oquakeInit cfg.oquake vm.v publicContext secretContext kgRand r
  some ({ oquakeState := ctx, seed := vm.seed }, msg)

/-- `OQUAKE+.Respond` (§8.2.2): responds to `OQUAKE` with `v` and issues the `PC` challenge. -/
@[expose] def oquakePlusRespond (cfg : OquakePlusConfig)
    (v publicContext : List Byte) (secretContext : Option (List Byte))
    (initMsg : OquakeInitMsg) (pk kemBlind : List Byte)
    (buaEncRand : cfg.oquake.bua.EncRand) (kemEncRand : cfg.pc.kem.EncRand) :
    Option (PCState × OquakePlusRespMsg) := do
  let oq ← oquakeRespond cfg.oquake v publicContext secretContext initMsg buaEncRand
  let (pcState, challenge) ← pcChallenge cfg.pc oq.key oq.th pk kemBlind kemEncRand
  some (pcState, { oquakeResp := oq.msg, challenge })

/-- `OQUAKE+.Finish` (§8.2.3): finishes `OQUAKE` and answers `PC`, or `none` on auth failure. -/
@[expose] def oquakePlusFinish (cfg : OquakePlusConfig) (st : OquakePlusInitState)
    (respMsg : OquakePlusRespMsg) (fallbackKey : List Byte) : Option PCRespondOutput := do
  let oq ← oquakeFinish cfg.oquake st.oquakeState respMsg.oquakeResp fallbackKey
  pcRespond cfg.pc oq.key oq.th st.seed respMsg.challenge

/-- `OQUAKE+.Verify` (§8.2.4): verifies the client's `PC` response and releases `(key, th)`. -/
@[expose] def oquakePlusVerify (st : PCState) (response : List Byte) : Option SessionOutput :=
  pcVerify st response

/-- End-to-end 3-message honest-run correctness of `OQUAKE+` (§8.2) under non-failing BUA-sKEM /
KEM decapsulation on this run. -/
theorem oquakePlus_honest_correctness (cfg : OquakePlusConfig)
    (prs salt clientID serverID pubCtx kemBlind r fallbackKey : List Byte)
    (secCtx : Option (List Byte)) (kgRand : cfg.oquake.bua.KeyGenRand)
    (buaEncRand : cfg.oquake.bua.EncRand) (kemEncRand : cfg.pc.kem.EncRand) (ver : Verifier)
    (iState : OquakePlusInitState) (msg1 : OquakeInitMsg) (rState : PCState)
    (msg2 : OquakePlusRespMsg)
    (hBuaDec : cfg.oquake.bua.decaps (cfg.oquake.bua.encaps (cfg.oquake.bua.keyGen kgRand).2
      buaEncRand).2 (cfg.oquake.bua.keyGen kgRand).1 =
      some (cfg.oquake.bua.encaps (cfg.oquake.bua.keyGen kgRand).2 buaEncRand).1)
    (hKemDec : ∀ k c,
      cfg.pc.kem.encaps (cfg.pc.kem.deriveKeyPair
        (deriveKEMSeed cfg.pc iState.seed kemBlind)).2 kemEncRand = some (k, c) →
      cfg.pc.kem.decaps c
        (cfg.pc.kem.deriveKeyPair (deriveKEMSeed cfg.pc iState.seed kemBlind)).1 = some k)
    (hVer : genVerifier cfg.pc prs salt clientID serverID kemBlind = some ver)
    (hInit : oquakePlusInit cfg prs salt clientID serverID pubCtx secCtx kgRand r =
      some (iState, msg1))
    (hResp : oquakePlusRespond cfg ver.v pubCtx secCtx msg1 ver.pk ver.kemBlind
      buaEncRand kemEncRand = some (rState, msg2)) :
    ∃ out, oquakePlusFinish cfg iState msg2 fallbackKey = some out ∧
      oquakePlusVerify rState out.serverConfirm = some { key := out.clientKey, th := out.th } := by
  simp only [genVerifier] at hVer
  split at hVer
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hVer
    obtain ⟨vm, hvm, rfl⟩ := hVer
    simp only [oquakePlusInit, Option.bind_eq_bind, hvm, Option.bind_some, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at hInit
    obtain ⟨⟨oqState, oqMsg⟩, hoqInit, rfl, rfl⟩ := hInit
    simp only [oquakePlusRespond, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at hResp
    obtain ⟨oqResp, hoqResp, ⟨pcSt, chal⟩, hchal, rfl, rfl⟩ := hResp
    have hoqFin := oquake_honest_correctness cfg.oquake vm.v pubCtx secCtx kgRand r buaEncRand
      fallbackKey oqState oqMsg oqResp hBuaDec hoqInit hoqResp
    obtain ⟨hpcResp, hpcVer⟩ := pc_honest_correctness cfg.pc oqResp.key oqResp.th vm.seed kemBlind
      kemEncRand pcSt chal hKemDec hchal
    refine ⟨{ clientKey := pcSt.serverKey, serverConfirm := pcSt.serverConfirm, th := pcSt.thOut },
      ?_, hpcVer⟩
    simp only [oquakePlusFinish, Option.bind_eq_bind, hoqFin, Option.bind_some, hpcResp]
  · cases hVer

/-! #### `CPaceOQUAKE+` (§8.3) -/

/-- Configuration parameters for the 5-message generic `CPaceOQUAKE+` combiner (§8.3) over an
opaque Stage-1 `SymmetricPAKEInterface`. Enforces shared outermost `DST`, `Nkc`, and `Nkey`
between Stage-2 `OQUAKE` and `PC` only; concrete Appendix B Stage-1 CPace instantiation and its §9
outermost-`DST`/`PAKE-KDF` binding are left open. -/
structure CPaceOquakePlusConfig where
  /-- Inner generic `CPaceOQUAKE` combiner configuration. -/
  cpaceOquake : CPaceOquakeConfig
  /-- Password-confirmation and verifier-derivation configuration (`PC-KDF`, `PC-KSF`, `KEM`). -/
  pc : PCConfig
  /-- Domain separation tag shared between Stage-2 `OQUAKE` and `PC` (does not constrain opaque
  `cpaceOquake.stage1`). -/
  dst_eq : cpaceOquake.oquake.dst = pc.dst
  /-- Key-confirmation tag length `Nkc` shared between Stage-2 `OQUAKE` and `PC` (§9.1). -/
  nKc_eq : cpaceOquake.oquake.nKc = pc.nKc
  /-- Session key length `Nkey` shared between Stage-2 `OQUAKE` and `PC` (§9.1). -/
  nKey_eq : cpaceOquake.oquake.nKey = pc.nKey

/-- Client state retained between `CPaceOQUAKE+.Init` and `CPaceOQUAKE+.InitiatorContinue` (§8.3.1).
The unused `secret_context` field from the draft's state tuple is omitted since Stage 1 already
consumed it during `cpaceOquakeInit`. -/
structure CPaceOquakePlusInitState (cfg : CPaceOquakePlusConfig) where
  /-- Stage-1 initiator state (`ctx`). -/
  stage1State : cfg.cpaceOquake.stage1.InitState
  /-- First verifier component `v` (`Nv` bytes). -/
  v : List Byte
  /-- Client's KEM key-derivation seed (`KEM.Nseed` bytes). -/
  seed : List Byte
  /-- Encoded public context `public_context`. -/
  publicContext : List Byte

/-- Client state retained between `CPaceOQUAKE+.InitiatorContinue` and
`CPaceOQUAKE+.InitiatorFinish` (§8.3.3). -/
structure CPaceOquakePlusContinueState where
  /-- Inner `CPaceOQUAKE` session key `SK` (not to be released directly to applications). -/
  sk : List Byte
  /-- Inner `CPaceOQUAKE` transcript hash `th`. -/
  th : List Byte
  /-- Client's KEM key-derivation seed (`KEM.Nseed` bytes). -/
  seed : List Byte
  deriving DecidableEq, Repr

/-- `CPaceOQUAKE+.Init` (§8.3.1): derives `(v, seed)` and initiates `CPaceOQUAKE` with `v`. -/
@[expose] def cpaceOquakePlusInit (cfg : CPaceOquakePlusConfig)
    (prs salt clientID serverID publicContext : List Byte) (secretContext : Option (List Byte))
    (rInit : cfg.cpaceOquake.stage1.InitRand) :
    Option (CPaceOquakePlusInitState cfg × List Byte) := do
  let vm ← genVerifierMaterial cfg.pc prs salt clientID serverID
  let (ctx, msg1) := cpaceOquakeInit cfg.cpaceOquake vm.v publicContext secretContext rInit
  some ({ stage1State := ctx, v := vm.v, seed := vm.seed, publicContext }, msg1)

/-- `CPaceOQUAKE+.Respond` (§8.3.2): responds to `CPaceOQUAKE` using the verifier `v`. -/
@[expose] def cpaceOquakePlusRespond (cfg : CPaceOquakePlusConfig)
    (v publicContext : List Byte) (secretContext : Option (List Byte)) (msg1 : List Byte)
    (rStage1 : cfg.cpaceOquake.stage1.RespRand)
    (kgRand : cfg.cpaceOquake.oquake.bua.KeyGenRand) (rOquake : List Byte) :
    Option (CPaceOquakeResponderState × CPaceOquakeRespMsg) :=
  cpaceOquakeRespond cfg.cpaceOquake v publicContext secretContext msg1 rStage1 kgRand rOquake

/-- `CPaceOQUAKE+.InitiatorContinue` (§8.3.3): finishes `CPaceOQUAKE`, keeping `(SK, th, seed)`. -/
@[expose] def cpaceOquakePlusInitiatorContinue (cfg : CPaceOquakePlusConfig)
    (st : CPaceOquakePlusInitState cfg) (msg2 : CPaceOquakeRespMsg)
    (buaEncRand : cfg.cpaceOquake.oquake.bua.EncRand) :
    Option (CPaceOquakePlusContinueState × OquakeRespMsg) := do
  let out ← cpaceOquakeInitiatorFinish cfg.cpaceOquake st.v st.publicContext st.stage1State
    msg2 buaEncRand
  some ({ sk := out.key, th := out.th, seed := st.seed }, out.msg)

/-- `CPaceOQUAKE+.ResponderContinue` (§8.3.4): finishes `CPaceOQUAKE` and issues `msg4`. -/
@[expose] def cpaceOquakePlusResponderContinue (cfg : CPaceOquakePlusConfig)
    (st : CPaceOquakeResponderState) (msg3 : OquakeRespMsg)
    (pk kemBlind fallbackKey : List Byte) (kemEncRand : cfg.pc.kem.EncRand) :
    Option (PCState × PCChallengeMsg) := do
  let out ← cpaceOquakeResponderFinish cfg.cpaceOquake st msg3 fallbackKey
  pcChallenge cfg.pc out.key out.th pk kemBlind kemEncRand

/-- `CPaceOQUAKE+.InitiatorFinish` (§8.3.5): answers `msg4` via `PC.Respond` (`none` on error). -/
@[expose] def cpaceOquakePlusInitiatorFinish (cfg : CPaceOquakePlusConfig)
    (st : CPaceOquakePlusContinueState) (msg4 : PCChallengeMsg) : Option PCRespondOutput :=
  pcRespond cfg.pc st.sk st.th st.seed msg4

/-- `CPaceOQUAKE+.ResponderFinish` (§8.3.6): verifies `msg5` via `PC.Verify`. -/
@[expose] def cpaceOquakePlusResponderFinish (st : PCState) (msg5 : List Byte) :
    Option SessionOutput :=
  pcVerify st msg5

/-- End-to-end 5-message honest-run correctness of `CPaceOQUAKE+` (§8.3) under non-failing BUA-sKEM
/ KEM decapsulation on this run. -/
theorem cpaceOquakePlus_honest_correctness (cfg : CPaceOquakePlusConfig)
    (prs salt clientID serverID pubCtx kemBlind rOquake fallbackKey : List Byte)
    (secCtx : Option (List Byte)) (rInit : cfg.cpaceOquake.stage1.InitRand)
    (rStage1 : cfg.cpaceOquake.stage1.RespRand) (kgRand : cfg.cpaceOquake.oquake.bua.KeyGenRand)
    (buaEncRand : cfg.cpaceOquake.oquake.bua.EncRand) (kemEncRand : cfg.pc.kem.EncRand)
    (ver : Verifier) (iState1 : CPaceOquakePlusInitState cfg) (msg1 : List Byte)
    (rState1 : CPaceOquakeResponderState) (msg2 : CPaceOquakeRespMsg)
    (iState2 : CPaceOquakePlusContinueState) (msg3 : OquakeRespMsg) (rState2 : PCState)
    (msg4 : PCChallengeMsg)
    (hBuaDec : cfg.cpaceOquake.oquake.bua.decaps
      (cfg.cpaceOquake.oquake.bua.encaps (cfg.cpaceOquake.oquake.bua.keyGen kgRand).2
        buaEncRand).2 (cfg.cpaceOquake.oquake.bua.keyGen kgRand).1 =
      some (cfg.cpaceOquake.oquake.bua.encaps (cfg.cpaceOquake.oquake.bua.keyGen kgRand).2
        buaEncRand).1)
    (hKemDec : ∀ k c,
      cfg.pc.kem.encaps (cfg.pc.kem.deriveKeyPair
        (deriveKEMSeed cfg.pc iState1.seed kemBlind)).2 kemEncRand = some (k, c) →
      cfg.pc.kem.decaps c
        (cfg.pc.kem.deriveKeyPair (deriveKEMSeed cfg.pc iState1.seed kemBlind)).1 = some k)
    (hVer : genVerifier cfg.pc prs salt clientID serverID kemBlind = some ver)
    (hInit : cpaceOquakePlusInit cfg prs salt clientID serverID pubCtx secCtx rInit =
      some (iState1, msg1))
    (hResp : cpaceOquakePlusRespond cfg ver.v pubCtx secCtx msg1 rStage1 kgRand rOquake =
      some (rState1, msg2))
    (hIC : cpaceOquakePlusInitiatorContinue cfg iState1 msg2 buaEncRand = some (iState2, msg3))
    (hRC : cpaceOquakePlusResponderContinue cfg rState1 msg3 ver.pk ver.kemBlind fallbackKey
      kemEncRand = some (rState2, msg4)) :
    ∃ out, cpaceOquakePlusInitiatorFinish cfg iState2 msg4 = some out ∧
      cpaceOquakePlusResponderFinish rState2 out.serverConfirm =
        some { key := out.clientKey, th := out.th } := by
  simp only [genVerifier] at hVer
  split at hVer
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hVer
    obtain ⟨vm, hvm, rfl⟩ := hVer
    simp only [cpaceOquakePlusInit, Option.bind_eq_bind, hvm, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at hInit
    obtain ⟨rfl, rfl⟩ := hInit
    simp only [cpaceOquakePlusInitiatorContinue, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at hIC
    obtain ⟨coqOut, hcoqIF, rfl, rfl⟩ := hIC
    have hcoqRF := cpaceOquake_honest_correctness cfg.cpaceOquake vm.v pubCtx secCtx rInit rStage1
      kgRand rOquake buaEncRand fallbackKey rState1 msg2 coqOut hBuaDec hResp hcoqIF
    simp only [cpaceOquakePlusResponderContinue, Option.bind_eq_bind, hcoqRF,
      Option.bind_some] at hRC
    obtain ⟨hpcResp, hpcVer⟩ := pc_honest_correctness cfg.pc coqOut.key coqOut.th vm.seed kemBlind
      kemEncRand rState2 msg4 hKemDec hRC
    exact ⟨{ clientKey := rState2.serverKey, serverConfirm := rState2.serverConfirm,
             th := rState2.thOut }, hpcResp, hpcVer⟩
  · cases hVer

/-! ### Concrete 4-protocol execution, boundary, and wrong-password witnesses -/

section ConcreteWitnesses

private def toySum : ℕ → List Byte → ℕ
  | 0, _ | _, [] => 7
  | k + 1, b :: bs => toySum k bs * 2 + b.val + 1

private def toyFill (seed L : ℕ) : List Byte :=
  List.replicate L ⟨seed % 256, Nat.mod_lt _ (by decide)⟩

private def toyKDF : KDFSpec where
  nx := 4
  extract salt ikm := toyFill (if salt.length = 4
    then toySum 4 salt * 3 + toySum 4 (ikm.drop (ikm.length - 4))
    else toySum 8 ikm + salt.length) 4
  expand prk info L := toyFill (toySum 4 prk + info.length * 13) L
  extract_length _ _ := List.length_replicate
  expand_length _ _ _ := List.length_replicate

private def toyKSF : KSFSpec where
  stretch msg salt L := toyFill (toySum 4 msg + toySum 4 salt * 7) L
  stretch_length _ _ _ := List.length_replicate

private def toyPad : ℕ → List Byte → List Byte
  | 0, _ => []
  | n + 1, [] => 0 :: toyPad n []
  | n + 1, b :: bs => b :: toyPad n bs

private theorem toyPad_length (n : ℕ) (bs : List Byte) : (toyPad n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => cases bs <;> simp only [toyPad, List.length_cons, ih]

private def toyKEM : KEMSpec :=
  { EncRand := List Byte, nSeed := 4, nCt := 4, nPk := 4
    deriveKeyPair := fun seed => (seed, seed.map (xorByte 0x5a))
    encaps := fun pk r =>
      if pk.length = 4 then let ct := toyPad 4 r; some (xorBytes pk ct, ct) else none
    decaps := fun ct sk =>
      if ct.length = 4 ∧ sk.length = 4 then some (xorBytes (sk.map (xorByte 0x5a)) ct) else none
    deriveKeyPair_pk_length := fun _ hs => by simp only [List.length_map, hs]
    encaps_ct_length := fun _ _ _ _ h => by
      split at h
      · cases h
        exact toyPad_length _ _
      · cases h }

private def toyBUA : BUASkemSpec where
  KeyGenRand := List Byte
  EncRand := List Byte
  nPk := 6
  nUt := 4
  nRho := 2
  nCt := 4
  nUt_add_nRho := rfl
  keyGen kgRand := let sk := toyPad 6 kgRand; (sk, sk.map (xorByte 0x33))
  split pk := (pk.take 4, pk.drop 4)
  combine ut rho := ut ++ rho
  encaps pk r := let ct := toyPad 4 r; (xorBytes (pk.take 4) ct, ct)
  decaps ct sk :=
    if ct.length = 4 then some (xorBytes ((sk.map (xorByte 0x33)).take 4) ct) else none
  keyGen_pk_length _ := by simp only [List.length_map, toyPad_length]
  split_ut_length pk hpk := (List.length_take (i := 4)).trans (hpk ▸ rfl)
  split_rho_length pk hpk := (List.length_drop (i := 4)).trans (hpk ▸ rfl)
  combine_length ut rho hut hrho := List.length_append.trans (hut ▸ hrho ▸ rfl)
  combine_split pk _ := List.take_append_drop 4 pk
  split_combine ut rho hut _ :=
    Prod.ext (by rw [← hut, List.take_left]) (by rw [← hut, List.drop_left])
  encaps_ct_length _ _ _ := toyPad_length _ _

-- `toyKEM`/`toyBUA` inhabit `IsPerfectlyCorrect`; always-failing `encaps` does not; and both
-- `KEMSpec`/`BUASkemSpec` admit partially failing (`0 < δ < 1`) decaps instances (App. A.2–A.3).
private example : toyKEM.IsPerfectlyCorrect := by
  intro seed (r : List Byte) hseed
  dsimp only [toyKEM] at hseed ⊢
  refine ⟨xorBytes (seed.map (xorByte 0x5a)) (toyPad 4 r), toyPad 4 r, ?_, ?_⟩
  · simp only [List.length_map, hseed, ↓reduceIte]
  · simp only [toyPad_length, hseed, and_self, ↓reduceIte]

private example : toyBUA.IsPerfectlyCorrect := by
  intro kgRand (encRand : List Byte)
  dsimp only [toyBUA]
  simp only [toyPad_length, ↓reduceIte]

private example :
    ¬ ({ toyKEM with encaps := fun _ _ => none
                     encaps_ct_length := fun _ _ _ _ h => nomatch h }).IsPerfectlyCorrect := by
  intro h
  obtain ⟨_, _, henc, _⟩ := h [1, 2, 3, 4] [5, 6, 7, 8] rfl
  dsimp only at henc
  cases henc

private example :
    (∃ kem : KEMSpec, ¬ kem.IsPerfectlyCorrect ∧
      (kem.decaps [5, 6, 7, 8] [1, 2, 3, 4]).isSome) ∧
    (∃ bua : BUASkemSpec, ¬ bua.IsPerfectlyCorrect ∧
      (bua.decaps [5, 6, 7, 8] [1, 2, 3, 4, 5, 6]).isSome) := by
  refine ⟨⟨{ toyKEM with
      decaps := fun ct sk => if ct = [0, 0, 0, 0] then none else toyKEM.decaps ct sk },
      fun h => ?_, by decide⟩,
    ⟨{ toyBUA with
      decaps := fun ct sk => if ct = [0, 0, 0, 0] then none else toyBUA.decaps ct sk },
      fun h => ?_, by decide⟩⟩
  · obtain ⟨_, _, henc, hdec⟩ := h [1, 2, 3, 4] [0, 0, 0, 0] rfl
    dsimp only [toyKEM, toyPad] at henc hdec
    cases henc
    simp only [↓reduceIte] at hdec
    cases hdec
  · have h0 := h [1, 2, 3, 4, 5, 6] [0, 0, 0, 0]
    dsimp only [toyBUA, toyPad] at h0
    simp only [↓reduceIte] at h0
    cases h0

private structure ToyStage1State where
  prs : List Byte
  secCtx : Option (List Byte)
  msg1 : List Byte

-- Minimal opaque Stage-1 witness for the generic combiner contract (not an Appendix B CPace
-- instantiation and intentionally independent of outer `DST`/`PAKE-KDF` configuration).
private def toyStage1 : SymmetricPAKEInterface where
  InitState := ToyStage1State
  InitRand := List Byte
  RespRand := List Byte
  nTh := 4
  nKey := 4
  init prs _ secCtx rInit := ({ prs, secCtx, msg1 := rInit }, rInit)
  respond prs pubCtx secCtx msg1 rResp :=
    some { key := toyKDF.extract (prs ++ secCtx.getD []) (pubCtx ++ msg1 ++ rResp)
           msg := rResp, th := toyKDF.extract pubCtx (msg1 ++ rResp) }
  finish st pubCtx msg2 :=
    some { key := toyKDF.extract (st.prs ++ st.secCtx.getD []) (pubCtx ++ st.msg1 ++ msg2)
           th := toyKDF.extract pubCtx (st.msg1 ++ msg2) }
  respond_lengths _ _ _ _ _ _ h := by
    cases h
    exact ⟨toyKDF.extract_length _ _, toyKDF.extract_length _ _⟩
  honestCorrectness _ _ _ _ _ _ h := by
    cases h
    rfl

private def toyOquakeCfg : OquakeConfig :=
  { bua := toyBUA, kdf := toyKDF, dst := [0x01, 0x02], nR := 4, nKc := 4, nKey := 4 }
private def toyCPaceOquakeCfg : CPaceOquakeConfig := { stage1 := toyStage1, oquake := toyOquakeCfg }
private def toyPCCfg : PCConfig :=
  { kem := toyKEM, kdf := toyKDF, ksf := toyKSF, dst := [0x01, 0x02], nV := 4, nKc := 4, nKey := 4 }
private def toyOquakePlusCfg : OquakePlusConfig :=
  { oquake := toyOquakeCfg, pc := toyPCCfg, dst_eq := rfl, nKc_eq := rfl, nKey_eq := rfl }
private def toyCPaceOquakePlusCfg : CPaceOquakePlusConfig :=
  { cpaceOquake := toyCPaceOquakeCfg, pc := toyPCCfg, dst_eq := rfl, nKc_eq := rfl, nKey_eq := rfl }
private def toyPubCtx : List Byte :=
  (encodePublicContext { sid := [0x10], clientID := [0x20], serverID := [0x30] }).getD []
private def toyBlind : List Byte := List.replicate 32 0x42
private def toyKg : List Byte := [1, 2, 3, 4, 5, 6]
private def toyR : List Byte := [9, 8, 7, 6]
private def toyEnc : List Byte := [4, 3, 2, 1]
private def toyKEnc : List Byte := [5, 6, 7, 8]
private def toyFb : List Byte := [0xde, 0xad, 0xbe, 0xef]

-- Witness 1: `OQUAKE` honest agreement, non-constant Feistel pads, and tampered-confirm fallback.
private example :
    (do
      let (st, msg1) ← oquakeInit toyOquakeCfg [0xaa, 0xbb] toyPubCtx none toyKg toyR
      let (_, msg1') ← oquakeInit toyOquakeCfg [0xaa, 0xbc] toyPubCtx none toyKg toyR
      let resp ← oquakeRespond toyOquakeCfg [0xaa, 0xbb] toyPubCtx none msg1 toyEnc
      let fin ← oquakeFinish toyOquakeCfg st resp.msg toyFb
      let badMsg : OquakeRespMsg :=
        { ct := resp.msg.ct, confirm := xorBytes resp.msg.confirm [1, 0, 0, 0] }
      let badFin ← oquakeFinish toyOquakeCfg st badMsg toyFb
      some (fin.key == resp.key && fin.th == resp.th && msg1.t != msg1'.t &&
        badFin.key == toyFb)) = some true := by decide

-- Witness 2: `CPaceOQUAKE` honest agreement, tampered-confirm fallback, and wrong-password check.
private example :
    (do
      let (ctx1, msg1) := cpaceOquakeInit toyCPaceOquakeCfg [0xaa, 0xbb] toyPubCtx none [0x11, 0x22]
      let (rSt, msg2) ← cpaceOquakeRespond toyCPaceOquakeCfg [0xaa, 0xbb] toyPubCtx none msg1
        [0x33, 0x44] toyKg toyR
      let cOut ← cpaceOquakeInitiatorFinish toyCPaceOquakeCfg [0xaa, 0xbb] toyPubCtx ctx1 msg2
        toyEnc
      let sOut ← cpaceOquakeResponderFinish toyCPaceOquakeCfg rSt cOut.msg [0, 0, 0, 0]
      let badMsg3 : OquakeRespMsg :=
        { ct := cOut.msg.ct, confirm := xorBytes cOut.msg.confirm [1, 0, 0, 0] }
      let badOut ← cpaceOquakeResponderFinish toyCPaceOquakeCfg rSt badMsg3 toyFb
      let (wCtx1, wMsg1) :=
        cpaceOquakeInit toyCPaceOquakeCfg [0xaa, 0xbc] toyPubCtx none [0x11, 0x22]
      let (wRSt, wMsg2) ← cpaceOquakeRespond toyCPaceOquakeCfg [0xaa, 0xbb] toyPubCtx none wMsg1
        [0x33, 0x44] toyKg toyR
      let wCOut ← cpaceOquakeInitiatorFinish toyCPaceOquakeCfg [0xaa, 0xbc] toyPubCtx wCtx1 wMsg2
        toyEnc
      let wSOut ← cpaceOquakeResponderFinish toyCPaceOquakeCfg wRSt wCOut.msg toyFb
      some (sOut.key == cOut.key && sOut.th == cOut.th &&
        badOut.key != cOut.key && wSOut.key != wCOut.key)) = some true := by decide

-- Witness 3: `OQUAKE+` honest agreement, tamper rejection, and wrong-password rejection.
private example :
    (do
      let ver ← genVerifier toyPCCfg [0xaa, 0xbb] [0x55] [0x20] [0x30] toyBlind
      let (iSt, msg1) ← oquakePlusInit toyOquakePlusCfg [0xaa, 0xbb] [0x55] [0x20] [0x30]
        toyPubCtx none toyKg toyR
      let (rSt, msg2) ← oquakePlusRespond toyOquakePlusCfg ver.v toyPubCtx none msg1
        ver.pk ver.kemBlind toyEnc toyKEnc
      let cOut ← oquakePlusFinish toyOquakePlusCfg iSt msg2 [0, 0, 0, 0]
      let sOut ← oquakePlusVerify rSt cOut.serverConfirm
      let badMsg2 : OquakePlusRespMsg :=
        { oquakeResp := msg2.oquakeResp
          challenge := { encCt := msg2.challenge.encCt
                         clientConfirm := xorBytes msg2.challenge.clientConfirm [1, 0, 0, 0] } }
      let badClient := (oquakePlusFinish toyOquakePlusCfg iSt badMsg2 [0, 0, 0, 0]).isNone
      let badServer := (oquakePlusVerify rSt (xorBytes cOut.serverConfirm [1, 0, 0, 0])).isNone
      let (wSt, wMsg1) ← oquakePlusInit toyOquakePlusCfg [0xaa, 0xbc] [0x55] [0x20] [0x30]
        toyPubCtx none toyKg toyR
      let (_, wMsg2) ← oquakePlusRespond toyOquakePlusCfg ver.v toyPubCtx none wMsg1
        ver.pk ver.kemBlind toyEnc toyKEnc
      let wrongPwd := (oquakePlusFinish toyOquakePlusCfg wSt wMsg2 toyFb).isNone
      some (sOut.key == cOut.clientKey && sOut.th == cOut.th &&
        badClient && badServer && wrongPwd)) = some true := by decide

-- Witness 4: `CPaceOQUAKE+` 5-message honest agreement, tamper rejection, and wrong-password
-- rejection (matching Appendix E.5.3).
private example :
    (do
      let ver ← genVerifier toyPCCfg [0xaa, 0xbb] [0x55] [0x20] [0x30] toyBlind
      let (iSt1, msg1) ← cpaceOquakePlusInit toyCPaceOquakePlusCfg [0xaa, 0xbb] [0x55] [0x20] [0x30]
        toyPubCtx none [0x11, 0x22]
      let (rSt1, msg2) ← cpaceOquakePlusRespond toyCPaceOquakePlusCfg ver.v toyPubCtx none msg1
        [0x33, 0x44] toyKg toyR
      let (iSt2, msg3) ← cpaceOquakePlusInitiatorContinue toyCPaceOquakePlusCfg iSt1 msg2 toyEnc
      let (rSt2, msg4) ← cpaceOquakePlusResponderContinue toyCPaceOquakePlusCfg rSt1 msg3
        ver.pk ver.kemBlind [0, 0, 0, 0] toyKEnc
      let cOut ← cpaceOquakePlusInitiatorFinish toyCPaceOquakePlusCfg iSt2 msg4
      let sOut ← cpaceOquakePlusResponderFinish rSt2 cOut.serverConfirm
      let badMsg4 : PCChallengeMsg :=
        { encCt := msg4.encCt, clientConfirm := xorBytes msg4.clientConfirm [1, 0, 0, 0] }
      let badClient := (cpaceOquakePlusInitiatorFinish toyCPaceOquakePlusCfg iSt2 badMsg4).isNone
      let badServer :=
        (cpaceOquakePlusResponderFinish rSt2 (xorBytes cOut.serverConfirm [1, 0, 0, 0])).isNone
      let (wSt1, wMsg1) ← cpaceOquakePlusInit toyCPaceOquakePlusCfg [0xaa, 0xbc] [0x55] [0x20]
        [0x30] toyPubCtx none [0x11, 0x22]
      let (wR1, wMsg2) ← cpaceOquakePlusRespond toyCPaceOquakePlusCfg ver.v toyPubCtx none wMsg1
        [0x33, 0x44] toyKg toyR
      let (wSt2, wMsg3) ← cpaceOquakePlusInitiatorContinue toyCPaceOquakePlusCfg wSt1 wMsg2 toyEnc
      let (_, wMsg4) ← cpaceOquakePlusResponderContinue toyCPaceOquakePlusCfg wR1 wMsg3
        ver.pk ver.kemBlind toyFb toyKEnc
      let wrongPwd := (cpaceOquakePlusInitiatorFinish toyCPaceOquakePlusCfg wSt2 wMsg4).isNone
      some (sOut.key == cOut.clientKey && sOut.th == cOut.th &&
        badClient && badServer && wrongPwd)) = some true := by decide

-- Witness 5: Positive wire-round-trip agreement for exact lengths and negative length-mismatch
-- rejections before `xorBytes` across `oquakeInit`, `oquakeRespond`, `genVerifier`, `pcChallenge`,
-- and `pcRespond` (both short and overlong inputs return `none`).
private example :
    (do
      let (st, msg1) ← oquakeInit toyOquakeCfg [0xaa, 0xbb] toyPubCtx none toyKg toyR
      let w1 ← encodeOquakeInit toyOquakeCfg.nR toyOquakeCfg.bua.nUt toyOquakeCfg.bua.nRho msg1
      let msg1' ← decodeOquakeInit toyOquakeCfg.nR toyOquakeCfg.bua.nUt toyOquakeCfg.bua.nRho w1
      let resp ← oquakeRespond toyOquakeCfg [0xaa, 0xbb] toyPubCtx none msg1' toyEnc
      let fin ← oquakeFinish toyOquakeCfg st resp.msg toyFb
      let vm ← genVerifierMaterial toyPCCfg [0xaa, 0xbb] [0x55] [0x20] [0x30]
      let ver ← genVerifier toyPCCfg [0xaa, 0xbb] [0x55] [0x20] [0x30] toyBlind
      let (pcSt, chal) ← pcChallenge toyPCCfg [0x10, 0x20] [0x30, 0x40] ver.pk ver.kemBlind toyKEnc
      let wc ← encodePCChallenge toyPCCfg.kem.nCt toyPCCfg.nKc chal
      let chal' ← decodePCChallenge toyPCCfg.kem.nCt toyPCCfg.nKc wc
      let pcResp ← pcRespond toyPCCfg [0x10, 0x20] [0x30, 0x40] vm.seed chal'
      let pcVer ← pcVerify pcSt pcResp.serverConfirm
      some (msg1'.s == msg1.s && msg1'.t == msg1.t && msg1'.rho == msg1.rho &&
        fin.key == resp.key && fin.th == resp.th &&
        chal'.encCt == chal.encCt && chal'.clientConfirm == chal.clientConfirm &&
        pcVer.key == pcResp.clientKey && pcVer.th == pcResp.th &&
        (oquakeInit toyOquakeCfg [0xaa, 0xbb] toyPubCtx none toyKg (toyR.take 3)).isNone &&
        (oquakeInit toyOquakeCfg [0xaa, 0xbb] toyPubCtx none toyKg (toyR ++ [0])).isNone &&
        (oquakeRespond toyOquakeCfg [0xaa, 0xbb] toyPubCtx none
          { msg1 with s := msg1.s.take 3 } toyEnc).isNone &&
        (oquakeRespond toyOquakeCfg [0xaa, 0xbb] toyPubCtx none
          { msg1 with s := msg1.s ++ [0] } toyEnc).isNone &&
        (oquakeRespond toyOquakeCfg [0xaa, 0xbb] toyPubCtx none
          { msg1 with t := msg1.t.take 3 } toyEnc).isNone &&
        (oquakeRespond toyOquakeCfg [0xaa, 0xbb] toyPubCtx none
          { msg1 with rho := msg1.rho ++ [0] } toyEnc).isNone &&
        (genVerifier toyPCCfg [0xaa, 0xbb] [0x55] [0x20] [0x30] (toyBlind.take 31)).isNone &&
        (genVerifier toyPCCfg [0xaa, 0xbb] [0x55] [0x20] [0x30] (toyBlind ++ [0])).isNone &&
        (pcChallenge toyPCCfg [0x10, 0x20] [0x30, 0x40] ver.pk (toyBlind.take 31) toyKEnc).isNone &&
        (pcChallenge toyPCCfg [0x10, 0x20] [0x30, 0x40] ver.pk (toyBlind ++ [0]) toyKEnc).isNone &&
        (pcRespond toyPCCfg [0x10, 0x20] [0x30, 0x40] vm.seed
          { chal with encCt := chal.encCt.take 35 }).isNone &&
        (pcRespond toyPCCfg [0x10, 0x20] [0x30, 0x40] vm.seed
          { chal with encCt := chal.encCt ++ [0] }).isNone)) = some true := by decide

end ConcreteWitnesses

end Cslib.Crypto.Protocols.PAKE.PQPAKE
