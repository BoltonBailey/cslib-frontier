/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Abstract Dual-PRF KEM-Combiner Key Indistinguishability (Passive Single-Key Model)

This module formalizes passive single-key indistinguishability for a transcript-bound
post-quantum / classical hybrid KEM-combiner construction inspired by SSH hybrid key exchange
(`mlkem768x25519-sha256`, IETF RFC 10042, Sections 2.1-2.2, 2.3.3, 2.4, and 2.5;
`sntrup761x25519-sha512`, IETF RFC 9941, Section 3) and IETF RFC 4253, Section 7.2 key derivation.

## Model and scope

In a single-session passive transcript-bound handshake at security parameter `n`:
1. The client generates a post-quantum KEM keypair `(pqPk, pqSk) ← pqKeyGen n` and a classical
   KEM/DH keypair `(clPk, clSk) ← clKeyGen n` (modeling `C_INIT = C_PK2 ‖ C_PK1`).
2. The server encapsulates `n`-bit component shared secrets under both keys to obtain
   `(ssPQ, pqCt) ← pqEncaps n pqPk` and `(ssCL, clCt) ← clEncaps n clPk`
   (modeling `S_REPLY = S_CT2 ‖ S_PK1`).
3. Both sides combine the two `n`-bit shared secrets `K := combine ssPQ ssCL` into an `n`-bit
   combined key (modeling `K = HASH(K_PQ ‖ K_CL)`) and derive
   `sk := sessionKDF K (encHybridKexTranscript tr)` bound to the public transcript
   `tr = (context n, pqPk, clPk, pqCt, clCt)` (abstracting RFC 4253 Section 7.2 key derivation).

Security (`SSHHybridKexSecure`) requires `sk` to be computationally indistinguishable from a fresh
uniform `skLen n`-bit word given `tr` against every classical uniform strict-PPT distinguisher.

Under the fixed-width dual-PRF combiner assumption
(`PseudorandomFunctionOn (fun n q => q.length == n) id` in either `n`-bit input key, so left and
right combiner PRF assumptions are jointly satisfiable on a single fixed combiner) and PRF security
of `sessionKDF`:
* **Post-quantum leg** (`sshHybridKexSecure_of_pq`): secure whenever the PQ KEM satisfies
  `Encryption.KEMINDCPA` ([CramerShoup2003], Section 7.1.2, pp. 38-39), supported classical
  shared secrets have length `n`, and `combine` is a left PRF on `n`-bit queries.
* **Classical leg** (`sshHybridKexSecure_of_cl`): secure whenever the classical KEM satisfies
  `Encryption.KEMINDCPA`, supported PQ shared secrets have length `n`, and `combine` is a right PRF
  on `n`-bit queries.
* **Best-of-both-worlds hybrid** (`sshHybridKexSecure_bestOfBothWorlds`): secure if **either**
  leg holds (and in particular whenever `combine` is simultaneously a left and right fixed-width
  PRF and either KEM leg is `KEMINDCPA`).
* **DDH classical instantiation** (`sshHybridKexSecure_of_pq_or_ddh`): instantiates the classical
  leg with `PrimeOrderGroupFamily.elGamalKeyGenProb` / `hashedElGamalEncapsProb` (assuming `H`
  maps encoded group elements to `n`-bit keys), reducing classical security to
  `PrimeOrderGroupFamily.DDH` + `PrimeOrderGroupFamily.SecureKDF` via
  `PrimeOrderGroupFamily.DDH.kemINDCPA_hashedElGamalEncapsProb`.
* **Defensive negative witnesses**: `not_sshHybridKexSecure_constKdf` refutes security when the
  KDF outputs `0^(skLen n)` on `n`-bit combined keys (advantage `≥ 1/2`), and
  `not_sshHybridKexSecure_clOnlyCombiner` proves that a single-leg combiner omitting `ssPQ` fails
  with advantage `≥ 1/2` once the classical leg leaks its shared secret, even when the post-quantum
  KEM is completely ideal.

### Model deviations from RFC 10042 / RFC 9941 and RFC 4253 Section 7.2

* **Omitted `K`-dependent exchange hash `H`, signature `sig(K_S, H)`, and `session_id` exposure**:
  in SSH (`CslibFrontier.Crypto.Protocols.SSH.HybridKEX`), `SSH_MSG_KEX_HYBRID_REPLY` transmits the
  server's host-key signature `sig(K_S, H)` over the exchange hash
  `H = HASH(string(V_C) ‖ ... ‖ string(S_REPLY) ‖ string(K))`, which embeds the secret `K` and also
  serves as `session_id`. Here `sshHybridKexRealGame` withholds `H` and `sig(K_S, H)` from `D`
  (exposing only `(tr, sk)` with `tr` independent of `K`); if `H` or `sig(K_S, H)` were exposed,
  setting `sessionKDF := H` would fail immediately against passive signature verification.
* **Single derived key vs. six labeled keys `'A'`..`'F'`**: `sshHybridKexRealGame` derives one
  `skLen n`-bit key (`sshKexToSessionKDF` makes 1 query) rather than the six domain-separated
  RFC 4253 Section 7.2 transport keys `'A'`..`'F'` sharing `(K, H)`.
* **Equal `n`-bit shared secrets and combiner output (`id`)**: both KEM shared secrets and
  `combine` output `n` bits on `n`-bit inputs (`fun n q => q.length == n`), matching equal-width
  256-bit `mlkem768x25519-sha256` rather than RFC 9941 `sntrup761x25519-sha512`'s 32-byte to
  64-byte SHA-512 combiner expansion (and avoiding variable-length Merkle-Damgard length-extension
  issues on `HASH(K_PQ ‖ K_CL)`).
* **Encapsulation-only passive game with deterministic `context`**: `HybridKexScheme` omits
  `pqDecaps`/`clDecaps` agreement, RFC 10042 / RFC 9941 all-zero X25519 shared-secret rejection,
  host-key authentication, active adversaries, and adversary-chosen preambles (`context n` is
  fixed).
* **Classical `IsPPT` adversaries only**: `SSHHybridKexSecure` quantifies over classical uniform
  strict-PPT (`IsPPT encBool`) distinguishers, not quantum polynomial-time (QPT) adversaries.
* **Unbridged byte-level `HybridKEX.lean` and pre-hashed prime-order ElGamal**: this module does
  not import or bridge to byte-level `HybridKEX.lean`, and `sshHybridKexSecure_of_pq_or_ddh`
  pre-hashes a prime-order group element via `H` before `combine` rather than feeding raw
  cofactor-8 X25519 output directly into `HASH(K_PQ ‖ K_CL)`.

## Main definitions

* `Cslib.Crypto.Protocols.SSH.HybridKexTranscript`, `encHybridKexTranscript`,
  `HybridKexChallenge`, `encHybridKexChallenge`: canonical transcript and challenge encodings.
* `Cslib.Crypto.Protocols.SSH.HybridKexScheme`, `HybridKexScheme.Efficient`: abstract hybrid
  KEM-combiner protocol family and uniform strict-PPT efficiency bundle.
* `Cslib.Crypto.Protocols.SSH.sshHybridKexRealGame`, `sshHybridKexIdealGame`,
  `SSHHybridKexSecure`: passive single-key real/ideal games and classical strict-PPT security
  predicate.
* `Cslib.Crypto.Protocols.SSH.sshKexToPQKEM`, `sshKexToLeftCombPRF`, `sshKexToCLKEM`,
  `sshKexToRightCombPRF`, `sshKexToSessionKDF`: explicit certified reductions.
* `Cslib.Crypto.Protocols.SSH.sshHybridKexZeroKeyDistinguisher`,
  `sshHybridKexBrokenCLDistinguisher`: explicit defensive counterexample distinguishers.

## Main results

* `Cslib.Crypto.Protocols.SSH.isPPT_sshKexToPQKEM`, `isOraclePPT_sshKexToLeftCombPRF`,
  `isPPT_sshKexToCLKEM`, `isOraclePPT_sshKexToRightCombPRF`, `isOraclePPT_sshKexToSessionKDF`:
  uniform strict-PPT / oracle-PPT certificates for all five reductions.
* `Cslib.Crypto.Protocols.SSH.advantage_sshHybridKex_le_pq`, `advantage_sshHybridKex_le_cl`:
  concrete 3-hop game-hopping bounds for the PQ and classical legs on fixed-width `n`-bit secrets.
* `Cslib.Crypto.Protocols.SSH.sshHybridKexSecure_of_pq`, `sshHybridKexSecure_of_cl`,
  `Cslib.Crypto.Protocols.SSH.sshHybridKexSecure_bestOfBothWorlds`,
  `Cslib.Crypto.Protocols.SSH.sshHybridKexSecure_of_pq_or_ddh`:
  asymptotic passive single-key hybrid KEM-combiner security theorems.
* `Cslib.Crypto.Protocols.SSH.not_sshHybridKexSecure_constKdf`,
  `not_sshHybridKexSecure_clOnlyCombiner`: defensive negative witnesses.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 4.2 and Definitions 4.2 and 4.4 (pp. 132–133,
  139–141), Section 11.5.2, Theorem 11.5 (pp. 449–451).
* [R. Cramer and V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2, pp. 38–39.
* P. Kampanakis, D. Stebila, and T. Hansen, *Post-Quantum/Traditional Hybrid Key Exchange with
  the Module-Lattice-Based Key-Encapsulation Mechanism for Use in SSH*, IETF RFC 10042,
  August 2026, Sections 2.1-2.2, 2.3.3, 2.4, and 2.5.
* M. Friedl, J. Mojzis, and S. Josefsson, *Secure Shell (SSH) Key Exchange Method Using Hybrid
  Streamlined NTRU Prime sntrup761 and X25519 with SHA-512: sntrup761x25519-sha512*, IETF
  RFC 9941, April 2026, Section 3.
* T. Ylonen and C. Lonvick, *The Secure Shell (SSH) Transport Layer Protocol*, IETF RFC 4253,
  January 2006, Section 7.2.
-/

public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Transcript, challenge, and hybrid KEX scheme definitions -/

/-- Public SSH hybrid KEX handshake transcript binding the session preamble `context`
(`V_C, V_S, I_C, I_S, K_S`), the client init keys `(pqPk, clPk)` (`C_INIT`), and the server reply
encapsulations `(pqCt, clCt)` (`S_REPLY`). -/
structure HybridKexTranscript where
  /-- Encoded session preamble (`V_C, V_S, I_C, I_S, K_S`). -/
  context : List Bool
  /-- Client post-quantum KEM public key (`C_PK2`). -/
  pqPk : List Bool
  /-- Client classical KEM/DH public key (`C_PK1`). -/
  clPk : List Bool
  /-- Server post-quantum KEM ciphertext (`S_CT2`). -/
  pqCt : List Bool
  /-- Server classical KEM/DH ciphertext or ephemeral public key (`S_PK1`). -/
  clCt : List Bool
  deriving DecidableEq

/-- Canonical framed encoding of `HybridKexTranscript`. -/
enc_structure encHybridKexTranscript : HybridKexTranscript where
  context : encBits, pqPk : encBits, clPk : encBits, pqCt : encBits, clCt : encBits

/-- Challenge passed to an SSH hybrid KEX key-indistinguishability distinguisher: the public
handshake transcript paired with either the real derived session key or a uniform random key. -/
structure HybridKexChallenge where
  /-- Public handshake transcript. -/
  transcript : HybridKexTranscript
  /-- Challenge session key (real or uniformly random). -/
  sessionKey : List Bool
  deriving DecidableEq

/-- Canonical framed encoding of `HybridKexChallenge`. -/
enc_structure encHybridKexChallenge : HybridKexChallenge where
  transcript : encHybridKexTranscript, sessionKey : encBits

/-- Extracting the framed transcript prefix from `encHybridKexChallenge`. -/
@[scoped grind =]
theorem undelimit_encHybridKexChallenge (ch : HybridKexChallenge) :
    undelimit (encHybridKexChallenge ch) = encHybridKexTranscript ch.transcript := by
  simp only [encHybridKexChallenge_apply, encHybridKexChallengeFields, encProd_apply,
    undelimit_delimit_append]

/-- Extracting the session key suffix from `encHybridKexChallenge`. -/
@[scoped grind =]
theorem dropDelimited_encHybridKexChallenge (ch : HybridKexChallenge) :
    dropDelimited (encHybridKexChallenge ch) = ch.sessionKey := by
  simp only [encHybridKexChallenge_apply, encHybridKexChallengeFields, encProd_apply,
    encBits_apply, dropDelimited_delimit_append]

/-- Extracting the classical ciphertext (`clCt`) suffix from `encHybridKexTranscript`. -/
@[scoped grind =]
theorem dropDelimited_encHybridKexTranscript (tr : HybridKexTranscript) :
    dropDelimited (dropDelimited (dropDelimited (dropDelimited
      (encHybridKexTranscript tr)))) = tr.clCt := by
  simp only [encHybridKexTranscript_apply, encHybridKexTranscriptFields, encProd_apply,
    encBits_apply, dropDelimited_delimit_append]

/-- Abstract SSH transcript-bound PQ/classical hybrid KEX protocol family. -/
structure HybridKexScheme where
  /-- Post-quantum KEM key generation `(pqPk, pqSk)`. -/
  pqKeyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Post-quantum KEM encapsulation `(ssPQ, pqCt)`. -/
  pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)
  /-- Classical KEM/DH key generation `(clPk, clSk)`. -/
  clKeyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Classical KEM/DH encapsulation `(ssCL, clCt)`. -/
  clEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)
  /-- Dual-input shared-secret combiner `K = combine ssPQ ssCL`. -/
  combine : List Bool → List Bool → List Bool
  /-- Transcript-bound session key derivation `sk = sessionKDF K transcriptBits`. -/
  sessionKDF : List Bool → List Bool → List Bool
  /-- Deterministic session preamble schedule `(V_C, V_S, I_C, I_S, K_S)`. -/
  context : ℕ → List Bool
  /-- Bit-length schedule of the derived session key. -/
  skLen : ℕ → ℕ

/-- Uniform strict-PPT efficiency bundle for all components of a `HybridKexScheme`. -/
structure HybridKexScheme.Efficient (S : HybridKexScheme) : Prop where
  /-- Post-quantum key generation is uniform strict PPT. -/
  pqKeyGen : IsPPTOn encUnary (encProd encBits encBits) S.pqKeyGen
  /-- Post-quantum encapsulation is uniform strict PPT. -/
  pqEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => S.pqEncaps p.1 p.2)
  /-- Classical key generation is uniform strict PPT. -/
  clKeyGen : IsPPTOn encUnary (encProd encBits encBits) S.clKeyGen
  /-- Classical encapsulation is uniform strict PPT. -/
  clEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => S.clEncaps p.1 p.2)
  /-- Shared-secret combiner is computable in polynomial time. -/
  combine : ComputableInPolyTime (fun p : List Bool × List Bool => S.combine p.1 p.2)
    (encProd encBits encBits) encBits
  /-- Session KDF is computable in polynomial time. -/
  sessionKDF : ComputableInPolyTime (fun p : List Bool × List Bool => S.sessionKDF p.1 p.2)
    (encProd encBits encBits) encBits
  /-- Session preamble schedule is computable in polynomial time from unary `n`. -/
  context : ComputableInPolyTime S.context encUnary encBits
  /-- Session key length schedule is computable in polynomial time in unary. -/
  skLen : ComputableInPolyTime S.skLen encUnary encUnary

/-! ### 2. Real and ideal SSH hybrid KEX key-indistinguishability games -/

/-- Real SSH hybrid KEX experiment: run both KEM legs, combine `K = combine ssPQ ssCL`, derive
`sk = sessionKDF K (encHybridKexTranscript tr)`, and pass `(tr, sk)` to `D`. -/
@[expose] def sshHybridKexRealGame (S : HybridKexScheme) (D : Distinguisher) (n : ℕ) :
    ProbComp Bool := do
  let pqKeys ← S.pqKeyGen n
  let clKeys ← S.clKeyGen n
  let pqEnc ← S.pqEncaps n pqKeys.1
  let clEnc ← S.clEncaps n clKeys.1
  let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
  let combined := S.combine pqEnc.1 clEnc.1
  let sk := S.sessionKDF combined (encHybridKexTranscript tr)
  D n (encHybridKexChallenge ⟨tr, sk⟩)

/-- Ideal SSH hybrid KEX experiment: run both KEM legs to form the same public transcript `tr`,
replace the session key by a fresh uniform `S.skLen n`-bit word, and pass `(tr, sk)` to `D`. -/
@[expose] noncomputable def sshHybridKexIdealGame (S : HybridKexScheme) (D : Distinguisher)
    (n : ℕ) : ProbComp Bool := do
  let pqKeys ← S.pqKeyGen n
  let clKeys ← S.clKeyGen n
  let pqEnc ← S.pqEncaps n pqKeys.1
  let clEnc ← S.clEncaps n clKeys.1
  let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
  let sk ← BitString.sampleList (S.skLen n)
  D n (encHybridKexChallenge ⟨tr, sk⟩)

/-- Transcript-bound SSH hybrid KEX key indistinguishability against all uniform strict-PPT
distinguishers. -/
@[expose] def SSHHybridKexSecure (S : HybridKexScheme) : Prop :=
  Game.Indistinguishable
    (fun D n => ProbComp.eval (sshHybridKexRealGame S D n))
    (fun D n => ProbComp.eval (sshHybridKexIdealGame S D n))
    (IsPPT encBool)

/-! ### 3. Intermediate hybrid games and explicit certified reductions -/

/-- Intermediate hybrid 1 (PQ leg): replace `ssPQ` by an independent uniform `n`-bit key while
keeping `combine` and `sessionKDF` real. -/
private noncomputable def sshHybridKexMid1PQ (S : HybridKexScheme) (D : Distinguisher) (n : ℕ) :
    ProbComp Bool := do
  let pqKeys ← S.pqKeyGen n
  let clKeys ← S.clKeyGen n
  let pqEnc ← S.pqEncaps n pqKeys.1
  let clEnc ← S.clEncaps n clKeys.1
  let ssPQ ← BitString.sampleList n
  let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
  let combined := S.combine ssPQ clEnc.1
  let sk := S.sessionKDF combined (encHybridKexTranscript tr)
  D n (encHybridKexChallenge ⟨tr, sk⟩)

/-- Intermediate hybrid 1 (classical leg): replace `ssCL` by an independent uniform `n`-bit key
while keeping `combine` and `sessionKDF` real. -/
private noncomputable def sshHybridKexMid1CL (S : HybridKexScheme) (D : Distinguisher) (n : ℕ) :
    ProbComp Bool := do
  let pqKeys ← S.pqKeyGen n
  let clKeys ← S.clKeyGen n
  let pqEnc ← S.pqEncaps n pqKeys.1
  let clEnc ← S.clEncaps n clKeys.1
  let ssCL ← BitString.sampleList n
  let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
  let combined := S.combine pqEnc.1 ssCL
  let sk := S.sessionKDF combined (encHybridKexTranscript tr)
  D n (encHybridKexChallenge ⟨tr, sk⟩)

/-- Intermediate hybrid 2 (shared): replace the combined secret `K` by an independent uniform
`n`-bit word while keeping `sessionKDF` real. -/
private noncomputable def sshHybridKexMid2 (S : HybridKexScheme) (D : Distinguisher) (n : ℕ) :
    ProbComp Bool := do
  let pqKeys ← S.pqKeyGen n
  let clKeys ← S.clKeyGen n
  let pqEnc ← S.pqEncaps n pqKeys.1
  let clEnc ← S.clEncaps n clKeys.1
  let combined ← BitString.sampleList n
  let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
  let sk := S.sessionKDF combined (encHybridKexTranscript tr)
  D n (encHybridKexChallenge ⟨tr, sk⟩)

/-- Explicit KEM-IND-CPA reduction for the post-quantum leg: embeds the challenge `(pqPk, ssPQ,
pqCt)` from `encKEMChallenge`, runs the honest classical leg, combines and derives `sk`, and
invokes `D`. -/
@[expose] def sshKexToPQKEM (S : HybridKexScheme) (D : Distinguisher) : Distinguisher :=
  fun n chal => do
    let pqPk := undelimit chal
    let rest := dropDelimited chal
    let ssPQ := undelimit rest
    let pqCt := dropDelimited rest
    let clKeys ← S.clKeyGen n
    let clEnc ← S.clEncaps n clKeys.1
    let tr : HybridKexTranscript := ⟨S.context n, pqPk, clKeys.1, pqCt, clEnc.2⟩
    let combined := S.combine ssPQ clEnc.1
    let sk := S.sessionKDF combined (encHybridKexTranscript tr)
    D n (encHybridKexChallenge ⟨tr, sk⟩)

/-- Explicit KEM-IND-CPA reduction for the classical leg: embeds the challenge `(clPk, ssCL,
clCt)` from `encKEMChallenge`, runs the honest post-quantum leg, combines and derives `sk`, and
invokes `D`. -/
@[expose] def sshKexToCLKEM (S : HybridKexScheme) (D : Distinguisher) : Distinguisher :=
  fun n chal => do
    let clPk := undelimit chal
    let rest := dropDelimited chal
    let ssCL := undelimit rest
    let clCt := dropDelimited rest
    let pqKeys ← S.pqKeyGen n
    let pqEnc ← S.pqEncaps n pqKeys.1
    let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clPk, pqEnc.2, clCt⟩
    let combined := S.combine pqEnc.1 ssCL
    let sk := S.sessionKDF combined (encHybridKexTranscript tr)
    D n (encHybridKexChallenge ⟨tr, sk⟩)

/-- Explicit 1-query oracle-PPT reduction for the left combiner PRF (`combine ssPQ ·`): runs both
KEM legs, queries the PRF oracle on `clEnc.1`, derives `sk`, and invokes `D`. -/
@[expose] noncomputable def sshKexToLeftCombPRF (S : HybridKexScheme) (D : Distinguisher) :
    OracleDistinguisher :=
  fun n _ => do
    let pqKeys ← ProbOracleComp.sample (S.pqKeyGen n)
    let clKeys ← ProbOracleComp.sample (S.clKeyGen n)
    let pqEnc ← ProbOracleComp.sample (S.pqEncaps n pqKeys.1)
    let clEnc ← ProbOracleComp.sample (S.clEncaps n clKeys.1)
    let combined ← List.take n <$> ProbOracleComp.query ((), clEnc.1)
    let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
    let sk := S.sessionKDF combined (encHybridKexTranscript tr)
    ProbOracleComp.sample (D n (encHybridKexChallenge ⟨tr, sk⟩))

/-- Explicit 1-query oracle-PPT reduction for the right combiner PRF (`fun k q => combine q k`):
runs both KEM legs, queries the PRF oracle on `pqEnc.1`, derives `sk`, and invokes `D`. -/
@[expose] noncomputable def sshKexToRightCombPRF (S : HybridKexScheme) (D : Distinguisher) :
    OracleDistinguisher :=
  fun n _ => do
    let pqKeys ← ProbOracleComp.sample (S.pqKeyGen n)
    let clKeys ← ProbOracleComp.sample (S.clKeyGen n)
    let pqEnc ← ProbOracleComp.sample (S.pqEncaps n pqKeys.1)
    let clEnc ← ProbOracleComp.sample (S.clEncaps n clKeys.1)
    let combined ← List.take n <$> ProbOracleComp.query ((), pqEnc.1)
    let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
    let sk := S.sessionKDF combined (encHybridKexTranscript tr)
    ProbOracleComp.sample (D n (encHybridKexChallenge ⟨tr, sk⟩))

/-- Explicit 1-query oracle-PPT reduction for the transcript-bound session KDF: runs both KEM legs,
queries the KDF oracle on `encHybridKexTranscript tr`, and invokes `D`. -/
@[expose] noncomputable def sshKexToSessionKDF (S : HybridKexScheme) (D : Distinguisher) :
    OracleDistinguisher :=
  fun n _ => do
    let pqKeys ← ProbOracleComp.sample (S.pqKeyGen n)
    let clKeys ← ProbOracleComp.sample (S.clKeyGen n)
    let pqEnc ← ProbOracleComp.sample (S.pqEncaps n pqKeys.1)
    let clEnc ← ProbOracleComp.sample (S.clEncaps n clKeys.1)
    let tr : HybridKexTranscript := ⟨S.context n, pqKeys.1, clKeys.1, pqEnc.2, clEnc.2⟩
    let sk ← List.take (S.skLen n) <$> ProbOracleComp.query ((), encHybridKexTranscript tr)
    ProbOracleComp.sample (D n (encHybridKexChallenge ⟨tr, sk⟩))

/-! ### 4. Uniform strict-PPT / oracle-PPT certificates for all five reductions -/

/-- **Uniform strict-PPT certificate** for `sshKexToPQKEM`. -/
theorem isPPT_sshKexToPQKEM {S : HybridKexScheme} (hEff : S.Efficient)
    {D : Distinguisher} (hD : IsPPT encBool D) :
    IsPPT encBool (sshKexToPQKEM S D) := by
  have _ := hEff.clKeyGen
  have _ := hEff.clEncaps
  have _ := hEff.combine
  have _ := hEff.sessionKDF
  have _ := hEff.context
  realize_ppt [sshKexToPQKEM]

/-- **Uniform strict-PPT certificate** for `sshKexToCLKEM`. -/
theorem isPPT_sshKexToCLKEM {S : HybridKexScheme} (hEff : S.Efficient)
    {D : Distinguisher} (hD : IsPPT encBool D) :
    IsPPT encBool (sshKexToCLKEM S D) := by
  have _ := hEff.pqKeyGen
  have _ := hEff.pqEncaps
  have _ := hEff.combine
  have _ := hEff.sessionKDF
  have _ := hEff.context
  realize_ppt [sshKexToCLKEM]

/-- **Uniform strict oracle-PPT certificate** for `sshKexToLeftCombPRF`. -/
theorem isOraclePPT_sshKexToLeftCombPRF {S : HybridKexScheme} (hEff : S.Efficient)
    {D : Distinguisher} (hD : IsPPT encBool D) :
    IsOraclePPT encBool (sshKexToLeftCombPRF S D) := by
  have _ := hEff.pqKeyGen
  have _ := hEff.pqEncaps
  have _ := hEff.clKeyGen
  have _ := hEff.clEncaps
  have _ := hEff.sessionKDF
  have _ := hEff.context
  realize_ppt [sshKexToLeftCombPRF]

/-- **Uniform strict oracle-PPT certificate** for `sshKexToRightCombPRF`. -/
theorem isOraclePPT_sshKexToRightCombPRF {S : HybridKexScheme} (hEff : S.Efficient)
    {D : Distinguisher} (hD : IsPPT encBool D) :
    IsOraclePPT encBool (sshKexToRightCombPRF S D) := by
  have _ := hEff.pqKeyGen
  have _ := hEff.pqEncaps
  have _ := hEff.clKeyGen
  have _ := hEff.clEncaps
  have _ := hEff.sessionKDF
  have _ := hEff.context
  realize_ppt [sshKexToRightCombPRF]

/-- **Uniform strict oracle-PPT certificate** for `sshKexToSessionKDF`. -/
theorem isOraclePPT_sshKexToSessionKDF {S : HybridKexScheme} (hEff : S.Efficient)
    {D : Distinguisher} (hD : IsPPT encBool D) :
    IsOraclePPT encBool (sshKexToSessionKDF S D) := by
  have _ := hEff.pqKeyGen
  have _ := hEff.pqEncaps
  have _ := hEff.clKeyGen
  have _ := hEff.clEncaps
  have _ := hEff.context
  have _ := hEff.skLen
  realize_ppt [sshKexToSessionKDF]

/-! ### 5. Exact game-identity lemmas for each hop -/

private theorem eval_kemRealGame_sshKexToPQKEM (S : HybridKexScheme) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (kemRealGame S.pqKeyGen S.pqEncaps (sshKexToPQKEM S D) n) =
      ProbComp.eval (sshHybridKexRealGame S D n) := by
  simp only [kemRealGame, kemRealGameWith, sshKexToPQKEM, sshHybridKexRealGame,
    encKEMChallenge, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, pmf_norm]
  peel_binds
  rfl

private theorem eval_kemIdealGame_sshKexToPQKEM (S : HybridKexScheme) (D : Distinguisher)
    (n : ℕ) :
    ProbComp.eval (kemIdealGame id S.pqKeyGen S.pqEncaps (sshKexToPQKEM S D) n) =
      ProbComp.eval (sshHybridKexMid1PQ S D n) := by
  simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, sshKexToPQKEM, sshHybridKexMid1PQ,
    encKEMChallenge, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, id_eq, pmf_norm]
  peel_binds
  rfl

private theorem eval_kemRealGame_sshKexToCLKEM (S : HybridKexScheme) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (kemRealGame S.clKeyGen S.clEncaps (sshKexToCLKEM S D) n) =
      ProbComp.eval (sshHybridKexRealGame S D n) := by
  simp only [kemRealGame, kemRealGameWith, sshKexToCLKEM, sshHybridKexRealGame,
    encKEMChallenge, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, pmf_norm]
  peel_binds
  rfl

private theorem eval_kemIdealGame_sshKexToCLKEM (S : HybridKexScheme) (D : Distinguisher)
    (n : ℕ) :
    ProbComp.eval (kemIdealGame id S.clKeyGen S.clEncaps (sshKexToCLKEM S D) n) =
      ProbComp.eval (sshHybridKexMid1CL S D n) := by
  simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, sshKexToCLKEM, sshHybridKexMid1CL,
    encKEMChallenge, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, id_eq, pmf_norm]
  peel_binds
  rfl

private theorem take_prfOracleOn_eq_of_length {F : List Bool → List Bool → List Bool} {n : ℕ}
    {key q : List Bool} (hkey : key ∈ (BitString.uniformList n).support) (hq : q.length = n)
    (hLen : ∀ k x, x.length = k.length → (F k x).length = k.length) :
    (prfOracleOn (fun x => x.length == n) F key q).take n = F key q := by
  have hk : key.length = n := BitString.length_of_mem_support_uniformList hkey
  simp only [prfOracleOn, hq, beq_self_eq_true, ↓reduceIte]
  exact List.take_of_length_le (by rw [hLen key q (hq.trans hk.symm), hk])

private theorem bind_cachedDistOracle_nil_take_eq {n : ℕ} {q : List Bool}
    (hq : q.length = n) (cont : List Bool → PMF Bool) :
    (cachedDistOracle (fun x => x.length == n) (BitString.uniformList n) q []).bind
        (fun r => cont (r.1.take n)) =
      (BitString.uniformList n).bind cont := by
  simp only [cachedDistOracle, hq, beq_self_eq_true, ↓reduceIte, memoize, List.lookup_nil,
    pmf_norm]
  peel_binds
  rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList ‹_›).le]

private theorem eval_prfRealGameOn_leftComb (S : HybridKexScheme) (D : Distinguisher) (n : ℕ)
    (hclLen : ∀ keys ∈ (ProbComp.eval (S.clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.clEncaps n keys.1)).support, enc.1.length = n)
    (hLen : ∀ key q, q.length = key.length → (S.combine key q).length = key.length) :
    ProbComp.eval
        (prfRealGameOn (fun m q => q.length == m) S.combine (sshKexToLeftCombPRF S D) n) =
      ProbComp.eval (sshHybridKexMid1PQ S D n) := by
  simp only [prfRealGameOn, sshKexToLeftCombPRF, sshHybridKexMid1PQ, BitString.eval_sampleList,
    runWith_norm, pmf_norm]
  peel_binds
  rw [take_prfOracleOn_eq_of_length ‹_› (hclLen _ ‹_› _ ‹_›) hLen]

private theorem eval_prfIdealGameOn_leftComb (S : HybridKexScheme) (D : Distinguisher) (n : ℕ)
    (hclLen : ∀ keys ∈ (ProbComp.eval (S.clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.clEncaps n keys.1)).support, enc.1.length = n) :
    ProbComp.eval (prfIdealGameOn (fun m q => q.length == m) id (sshKexToLeftCombPRF S D) n) =
      ProbComp.eval (sshHybridKexMid2 S D n) := by
  simp only [prfIdealGameOn, sshKexToLeftCombPRF, sshHybridKexMid2, id_eq, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret_eq_runWith, runWith_norm, pmf_norm,
    eval_cachedSamplerOracle, BitString.eval_sampleList]
  peel_binds
  exact bind_cachedDistOracle_nil_take_eq (hclLen _ ‹_› _ ‹_›) fun c =>
    ProbComp.eval (D n (encHybridKexChallenge ⟨_, S.sessionKDF c _⟩))

private theorem eval_prfRealGameOn_rightComb (S : HybridKexScheme) (D : Distinguisher) (n : ℕ)
    (hpqLen : ∀ keys ∈ (ProbComp.eval (S.pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.pqEncaps n keys.1)).support, enc.1.length = n)
    (hLen : ∀ key q, q.length = key.length → (S.combine q key).length = key.length) :
    ProbComp.eval (prfRealGameOn (fun m q => q.length == m) (fun k q => S.combine q k)
        (sshKexToRightCombPRF S D) n) =
      ProbComp.eval (sshHybridKexMid1CL S D n) := by
  simp only [prfRealGameOn, sshKexToRightCombPRF, sshHybridKexMid1CL, BitString.eval_sampleList,
    runWith_norm, pmf_norm]
  peel_binds
  rw [take_prfOracleOn_eq_of_length ‹_› (hpqLen _ ‹_› _ ‹_›) hLen]

private theorem eval_prfIdealGameOn_rightComb (S : HybridKexScheme) (D : Distinguisher) (n : ℕ)
    (hpqLen : ∀ keys ∈ (ProbComp.eval (S.pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.pqEncaps n keys.1)).support, enc.1.length = n) :
    ProbComp.eval (prfIdealGameOn (fun m q => q.length == m) id (sshKexToRightCombPRF S D) n) =
      ProbComp.eval (sshHybridKexMid2 S D n) := by
  simp only [prfIdealGameOn, sshKexToRightCombPRF, sshHybridKexMid2, id_eq, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret_eq_runWith, runWith_norm, pmf_norm,
    eval_cachedSamplerOracle, BitString.eval_sampleList]
  peel_binds
  exact bind_cachedDistOracle_nil_take_eq (hpqLen _ ‹_› _ ‹_›) fun c =>
    ProbComp.eval (D n (encHybridKexChallenge ⟨_, S.sessionKDF c _⟩))

private theorem eval_prfRealGameOn_sessionKDF (S : HybridKexScheme) (D : Distinguisher) (n : ℕ)
    (hLen : ∀ key q, (S.sessionKDF key q).length = S.skLen key.length) :
    ProbComp.eval (prfRealGameOn (fun _ _ => true) S.sessionKDF (sshKexToSessionKDF S D) n) =
      ProbComp.eval (sshHybridKexMid2 S D n) := by
  simp only [prfRealGameOn, sshKexToSessionKDF, sshHybridKexMid2, prfOracleOn, ↓reduceIte,
    BitString.eval_sampleList, runWith_norm, pmf_norm]
  peel_binds
  have hkeyLen :=
    BitString.length_of_mem_support_uniformList ‹_ ∈ (BitString.uniformList n).support›
  rw [List.take_of_length_le (by rw [hLen, hkeyLen])]

private theorem eval_prfIdealGameOn_sessionKDF (S : HybridKexScheme) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn (fun _ _ => true) S.skLen (sshKexToSessionKDF S D) n) =
      ProbComp.eval (sshHybridKexIdealGame S D n) := by
  simp only [prfIdealGameOn, sshKexToSessionKDF, sshHybridKexIdealGame,
    ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith, runWith_norm, pmf_norm,
    eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, memoize, List.lookup_nil,
    BitString.eval_sampleList]
  peel_binds
  have hskLen :=
    BitString.length_of_mem_support_uniformList ‹_ ∈ (BitString.uniformList (S.skLen n)).support›
  rw [List.take_of_length_le hskLen.le]

/-! ### 6. Concrete 3-hop bounds and best-of-both-worlds asymptotic security -/

/-- **Concrete 3-hop security bound (post-quantum leg)**:
when supported classical encapsulations produce `n`-bit shared secrets, the passive single-key
hybrid KEX distinguishing advantage of `D` is bounded by the sum of the PQ KEM IND-CPA advantage
of `sshKexToPQKEM S D`, the fixed-width left combiner PRF advantage of `sshKexToLeftCombPRF S D`,
and the session KDF PRF advantage of `sshKexToSessionKDF S D`. -/
theorem advantage_sshHybridKex_le_pq (S : HybridKexScheme) (D : Distinguisher) (n : ℕ)
    (hclLen : ∀ keys ∈ (ProbComp.eval (S.clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.clEncaps n keys.1)).support, enc.1.length = n)
    (hCombLen : ∀ key q, q.length = key.length → (S.combine key q).length = key.length)
    (hKdfLen : ∀ key q, (S.sessionKDF key q).length = S.skLen key.length) :
    Game.advantage (ProbComp.eval (sshHybridKexRealGame S D n))
        (ProbComp.eval (sshHybridKexIdealGame S D n)) ≤
      Game.advantage
        (ProbComp.eval (kemRealGame S.pqKeyGen S.pqEncaps (sshKexToPQKEM S D) n))
        (ProbComp.eval (kemIdealGame id S.pqKeyGen S.pqEncaps (sshKexToPQKEM S D) n)) +
      Game.advantage
        (ProbComp.eval
          (prfRealGameOn (fun m q => q.length == m) S.combine (sshKexToLeftCombPRF S D) n))
        (ProbComp.eval
          (prfIdealGameOn (fun m q => q.length == m) id (sshKexToLeftCombPRF S D) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun _ _ => true) S.sessionKDF (sshKexToSessionKDF S D) n))
        (ProbComp.eval (prfIdealGameOn (fun _ _ => true) S.skLen (sshKexToSessionKDF S D) n)) := by
  rw [eval_kemRealGame_sshKexToPQKEM, eval_kemIdealGame_sshKexToPQKEM,
    eval_prfRealGameOn_leftComb S D n hclLen hCombLen, eval_prfIdealGameOn_leftComb S D n hclLen,
    eval_prfRealGameOn_sessionKDF S D n hKdfLen, eval_prfIdealGameOn_sessionKDF]
  game_trans [ProbComp.eval (sshHybridKexMid1PQ S D n), ProbComp.eval (sshHybridKexMid2 S D n)]
    using [le_rfl, le_rfl, le_rfl]

/-- **Concrete 3-hop security bound (classical leg)**:
when supported post-quantum encapsulations produce `n`-bit shared secrets, the passive single-key
hybrid KEX distinguishing advantage of `D` is bounded by the sum of the classical KEM IND-CPA
advantage of `sshKexToCLKEM S D`, the fixed-width right combiner PRF advantage of
`sshKexToRightCombPRF S D`, and the session KDF PRF advantage of `sshKexToSessionKDF S D`. -/
theorem advantage_sshHybridKex_le_cl (S : HybridKexScheme) (D : Distinguisher) (n : ℕ)
    (hpqLen : ∀ keys ∈ (ProbComp.eval (S.pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.pqEncaps n keys.1)).support, enc.1.length = n)
    (hCombLen : ∀ key q, q.length = key.length → (S.combine q key).length = key.length)
    (hKdfLen : ∀ key q, (S.sessionKDF key q).length = S.skLen key.length) :
    Game.advantage (ProbComp.eval (sshHybridKexRealGame S D n))
        (ProbComp.eval (sshHybridKexIdealGame S D n)) ≤
      Game.advantage
        (ProbComp.eval (kemRealGame S.clKeyGen S.clEncaps (sshKexToCLKEM S D) n))
        (ProbComp.eval (kemIdealGame id S.clKeyGen S.clEncaps (sshKexToCLKEM S D) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun m q => q.length == m) (fun k q => S.combine q k)
          (sshKexToRightCombPRF S D) n))
        (ProbComp.eval
          (prfIdealGameOn (fun m q => q.length == m) id (sshKexToRightCombPRF S D) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn (fun _ _ => true) S.sessionKDF (sshKexToSessionKDF S D) n))
        (ProbComp.eval (prfIdealGameOn (fun _ _ => true) S.skLen (sshKexToSessionKDF S D) n)) := by
  rw [eval_kemRealGame_sshKexToCLKEM, eval_kemIdealGame_sshKexToCLKEM,
    eval_prfRealGameOn_rightComb S D n hpqLen hCombLen, eval_prfIdealGameOn_rightComb S D n hpqLen,
    eval_prfRealGameOn_sessionKDF S D n hKdfLen, eval_prfIdealGameOn_sessionKDF]
  game_trans [ProbComp.eval (sshHybridKexMid1CL S D n), ProbComp.eval (sshHybridKexMid2 S D n)]
    using [le_rfl, le_rfl, le_rfl]

/-- **Passive single-key hybrid KEM-combiner security from the post-quantum leg**:
if the PQ KEM is `KEMINDCPA`, supported classical encapsulations output `n`-bit shared secrets,
the combiner is a left `PseudorandomFunctionOn (fun n q => q.length == n) id`, and `sessionKDF` is
a `PseudorandomFunctionOn`, then `S` satisfies `SSHHybridKexSecure` against classical strict-PPT
distinguishers. -/
theorem sshHybridKexSecure_of_pq {S : HybridKexScheme} (hEff : S.Efficient)
    (hclLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.clEncaps n keys.1)).support, enc.1.length = n)
    (hPQ : KEMINDCPA id S.pqKeyGen S.pqEncaps)
    (hComb : PseudorandomFunctionOn (fun n q => q.length == n) id S.combine)
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) S.skLen S.sessionKDF) :
    SSHHybridKexSecure S := by
  intro D hD
  have h1 := hPQ (sshKexToPQKEM S D) (isPPT_sshKexToPQKEM hEff hD)
  have h2 := hComb.secure (sshKexToLeftCombPRF S D) (isOraclePPT_sshKexToLeftCombPRF hEff hD)
  have h3 := hKdf.secure (sshKexToSessionKDF S D) (isOraclePPT_sshKexToSessionKDF hEff hD)
  negligible using fun n =>
    advantage_sshHybridKex_le_pq S D n (hclLen n)
      (fun k q hq => hComb.length_eq k q (beq_iff_eq.mpr hq))
      (fun k q => hKdf.length_eq k q rfl)

/-- **Passive single-key hybrid KEM-combiner security from the classical leg**:
if the classical KEM is `KEMINDCPA`, supported post-quantum encapsulations output `n`-bit shared
secrets, the combiner is a right `PseudorandomFunctionOn (fun n q => q.length == n) id`, and
`sessionKDF` is a `PseudorandomFunctionOn`, then `S` satisfies `SSHHybridKexSecure` against
classical strict-PPT distinguishers. -/
theorem sshHybridKexSecure_of_cl {S : HybridKexScheme} (hEff : S.Efficient)
    (hpqLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.pqEncaps n keys.1)).support, enc.1.length = n)
    (hCL : KEMINDCPA id S.clKeyGen S.clEncaps)
    (hComb : PseudorandomFunctionOn (fun n q => q.length == n) id (fun k q => S.combine q k))
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) S.skLen S.sessionKDF) :
    SSHHybridKexSecure S := by
  intro D hD
  have h1 := hCL (sshKexToCLKEM S D) (isPPT_sshKexToCLKEM hEff hD)
  have h2 := hComb.secure (sshKexToRightCombPRF S D) (isOraclePPT_sshKexToRightCombPRF hEff hD)
  have h3 := hKdf.secure (sshKexToSessionKDF S D) (isOraclePPT_sshKexToSessionKDF hEff hD)
  negligible using fun n =>
    advantage_sshHybridKex_le_cl S D n (hpqLen n)
      (fun k q hq => hComb.length_eq k q (beq_iff_eq.mpr hq))
      (fun k q => hKdf.length_eq k q rfl)

/-- **Best-of-both-worlds passive single-key hybrid KEM-combiner security**:
when both KEM legs output `n`-bit shared secrets on supported keys, `S` achieves
`SSHHybridKexSecure` against classical strict-PPT distinguishers whenever `sessionKDF` is a PRF and
**either** the post-quantum KEM + fixed-width left combiner PRF **or** the classical KEM +
fixed-width right combiner PRF holds. -/
theorem sshHybridKexSecure_bestOfBothWorlds {S : HybridKexScheme} (hEff : S.Efficient)
    (hpqLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.pqEncaps n keys.1)).support, enc.1.length = n)
    (hclLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.clEncaps n keys.1)).support, enc.1.length = n)
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) S.skLen S.sessionKDF)
    (hEither :
      (KEMINDCPA id S.pqKeyGen S.pqEncaps ∧
        PseudorandomFunctionOn (fun n q => q.length == n) id S.combine) ∨
      (KEMINDCPA id S.clKeyGen S.clEncaps ∧
        PseudorandomFunctionOn (fun n q => q.length == n) id (fun k q => S.combine q k))) :
    SSHHybridKexSecure S := by
  rcases hEither with ⟨hPQ, hComb⟩ | ⟨hCL, hComb⟩
  · exact sshHybridKexSecure_of_pq hEff hclLen hPQ hComb hKdf
  · exact sshHybridKexSecure_of_cl hEff hpqLen hCL hComb hKdf

/-- **DDH-instantiated passive single-key hybrid KEM-combiner security**:
instantiating the classical leg with hashed ElGamal over a prime-order group family `F`
(`F.elGamalKeyGenProb d`, `F.hashedElGamalEncapsProb H d`, where `H` maps encoded group elements to
`n`-bit keys) yields `SSHHybridKexSecure` against classical strict-PPT distinguishers whenever
**either** the post-quantum KEM + fixed-width left combiner PRF holds **or**
`F.DDH` + `F.SecureKDF` + fixed-width right combiner PRF holds (reusing
`PrimeOrderGroupFamily.DDH.kemINDCPA_hashedElGamalEncapsProb`). -/
theorem sshHybridKexSecure_of_pq_or_ddh
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {combine sessionKDF : List Bool → List Bool → List Bool}
    {context : ℕ → List Bool} {skLen : ℕ → ℕ}
    (hpqKeyGen : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hpqEncaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hpqLen : ∀ n, ∀ keys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (pqEncaps n keys.1)).support, enc.1.length = n)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hHLen : ∀ n (g : F.Carrier (d n)), (H (d n, F.encode (d n) g)).length = n)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hCtxP : ComputableInPolyTime context encUnary encBits)
    (hKdf : PseudorandomFunctionOn (fun _ _ => true) skLen sessionKDF)
    (hEither :
      (KEMINDCPA id pqKeyGen pqEncaps ∧
        PseudorandomFunctionOn (fun n q => q.length == n) id combine) ∨
      (F.DDH (fun n => PMF.pure (d n)) ∧
        F.SecureKDF (fun n => PMF.pure (d n)) H id ∧
        PseudorandomFunctionOn (fun n q => q.length == n) id (fun k q => combine q k))) :
    SSHHybridKexSecure
      { pqKeyGen := pqKeyGen
        pqEncaps := pqEncaps
        clKeyGen := F.elGamalKeyGenProb d
        clEncaps := F.hashedElGamalEncapsProb H d
        combine := combine
        sessionKDF := sessionKDF
        context := context
        skLen := skLen } := by
  let S : HybridKexScheme :=
    { pqKeyGen := pqKeyGen
      pqEncaps := pqEncaps
      clKeyGen := F.elGamalKeyGenProb d
      clEncaps := F.hashedElGamalEncapsProb H d
      combine := combine
      sessionKDF := sessionKDF
      context := context
      skLen := skLen }
  have hCombP : ComputableInPolyTime (fun p : List Bool × List Bool => combine p.1 p.2)
      (encProd encBits encBits) encBits := by
    rcases hEither with ⟨_, hComb⟩ | ⟨_, _, hComb⟩
    · exact hComb.polyTime
    · exact hComb.polyTime.comp
        ((ComputableInPolyTime.snd encBits encBits).prod
          (ComputableInPolyTime.fst encBits encBits))
  have hSkLenP : ComputableInPolyTime skLen encUnary encUnary :=
    prfOutLen_polyTime_of_query hKdf.polyTime (query := fun _ => []) (by realize_ppt) fun n => by
      simpa only [List.length_replicate] using hKdf.length_eq (List.replicate n false) [] rfl
  have hEff : S.Efficient :=
    { pqKeyGen := hpqKeyGen
      pqEncaps := hpqEncaps
      clKeyGen := F.isPPTOn_elGamalKeyGenProb hd
      clEncaps := F.isPPTOn_hashedElGamalEncapsProb hH hd
      combine := hCombP
      sessionKDF := hKdf.polyTime
      context := hCtxP
      skLen := hSkLenP }
  have hclLen : ∀ n, ∀ keys ∈ (ProbComp.eval (S.clKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (S.clEncaps n keys.1)).support, enc.1.length = n := by
    intro n keys hkeys enc henc
    simp only [S, PrimeOrderGroupFamily.elGamalKeyGenProb,
      PrimeOrderGroupFamily.hashedElGamalEncapsProb, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys henc
    obtain ⟨a, _, rfl⟩ := hkeys
    obtain ⟨b, _, rfl⟩ := henc
    simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append,
      PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode, F.smul_encode, hHLen]
  refine sshHybridKexSecure_bestOfBothWorlds hEff hpqLen hclLen hKdf ?_
  rcases hEither with ⟨hPQ, hComb⟩ | ⟨hDDH, hGroupKDF, hComb⟩
  · exact Or.inl ⟨hPQ, hComb⟩
  · exact Or.inr ⟨hDDH.kemINDCPA_hashedElGamalEncapsProb hGroupKDF hH, hComb⟩

/-! ### 7. Defensive counterexamples (negative witnesses) -/

/-- Explicit uniform strict-PPT distinguisher testing whether the challenge session key is the
all-zero `skLen n`-bit word. -/
@[expose] def sshHybridKexZeroKeyDistinguisher (skLen : ℕ → ℕ) : Distinguisher :=
  fun n chal => pure (dropDelimited chal == List.replicate (skLen n) false)

/-- **Uniform strict-PPT certificate** for `sshHybridKexZeroKeyDistinguisher`. -/
theorem isPPT_sshHybridKexZeroKeyDistinguisher {skLen : ℕ → ℕ}
    (hSkLen : ComputableInPolyTime skLen encUnary encUnary) :
    IsPPT encBool (sshHybridKexZeroKeyDistinguisher skLen) := by
  realize_ppt [sshHybridKexZeroKeyDistinguisher]

/-- Explicit uniform strict-PPT distinguisher against a broken single-leg combiner that ignores
`ssPQ` when the classical leg leaks its shared secret inside `clCt`: extracts `tr` and `clCt` from
`encHybridKexChallenge`, recomputes `sessionKDF clCt (encHybridKexTranscript tr)`, and compares
against `sessionKey`. -/
@[expose] def sshHybridKexBrokenCLDistinguisher
    (sessionKDF : List Bool → List Bool → List Bool) : Distinguisher :=
  fun _ chal =>
    let trBits := undelimit chal
    let sk := dropDelimited chal
    let clCt := dropDelimited (dropDelimited (dropDelimited (dropDelimited trBits)))
    pure (sk == sessionKDF clCt trBits)

/-- **Uniform strict-PPT certificate** for `sshHybridKexBrokenCLDistinguisher`. -/
theorem isPPT_sshHybridKexBrokenCLDistinguisher
    {sessionKDF : List Bool → List Bool → List Bool}
    (hKdf : ComputableInPolyTime (fun p : List Bool × List Bool => sessionKDF p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPT encBool (sshHybridKexBrokenCLDistinguisher sessionKDF) := by
  realize_ppt [sshHybridKexBrokenCLDistinguisher]

private theorem ideal_match_fixed_le_half {m : ℕ} (hm : 1 ≤ m) (target : List Bool) :
    ((BitString.uniformList m).bind fun sk => PMF.pure (sk == target)) true ≤
      (1 / 2 : ENNReal) := by
  change ((BitString.uniformList m).map fun sk => sk == target) true ≤ (1 / 2 : ENNReal)
  rw [PMF.map_apply, tsum_eq_single target]
  · simp only [beq_self_eq_true, ↓reduceIte]
    calc BitString.uniformList m target
        ≤ (1 : ENNReal) / 2 ^ m := BitString.uniformList_apply_le m target
      _ ≤ (1 : ENNReal) / 2 ^ 1 := by
          gcongr
          exact one_le_two
      _ = (1 / 2 : ENNReal) := by simp
  · intro sk hne
    simp [beq_eq_false_iff_ne.mpr hne]

private theorem half_le_advantage_of_one_and_le_half {g₁ g₂ : Game}
    (h1 : g₁ = PMF.pure true) (h2 : g₂ true ≤ (1 / 2 : ENNReal)) :
    (1 / 2 : ℝ≥0) ≤ Game.advantage g₁ g₂ := by
  have hsp1 : Game.succProbability g₁ = 1 := by
    rw [h1]
    exact Game.succProbability_pure_true
  have hsp2 : Game.succProbability g₂ ≤ 1 / 2 := by
    ennreal_to_nnreal [Game.succProbability] using h2
  have htri : Game.succProbability g₁ ≤ Game.succProbability g₂ + Game.advantage g₁ g₂ :=
    Game.succProbability_le_add_of_advantage_le le_rfl
  rw [hsp1] at htri
  have hfinal : (1 / 2 : ℝ) ≤ (Game.advantage g₁ g₂ : ℝ) := by
    cast_linarith [htri, hsp2]
  exact_mod_cast hfinal

/-- **Negative witness (constant/key-ignoring KDF)**:
if every supported combined key `(S.combine pqEnc.1 clEnc.1)` at parameter `n` is mapped by
`S.sessionKDF` to the all-zero `S.skLen n`-bit word (with `1 ≤ S.skLen n` and polynomial-time
`S.skLen`, permitting growing `skLen` schedules such as `skLen n = n + 1`), then
`sshHybridKexZeroKeyDistinguisher` achieves distinguishing advantage at least `1/2`, refuting
`SSHHybridKexSecure S`. -/
theorem not_sshHybridKexSecure_constKdf {S : HybridKexScheme}
    (hSkLen : ComputableInPolyTime S.skLen encUnary encUnary)
    (hPos : ∀ n, 1 ≤ S.skLen n)
    (hCombLen : ∀ n, ∀ pqKeys ∈ (ProbComp.eval (S.pqKeyGen n)).support,
      ∀ clKeys ∈ (ProbComp.eval (S.clKeyGen n)).support,
      ∀ pqEnc ∈ (ProbComp.eval (S.pqEncaps n pqKeys.1)).support,
      ∀ clEnc ∈ (ProbComp.eval (S.clEncaps n clKeys.1)).support,
      (S.combine pqEnc.1 clEnc.1).length = n)
    (hZero : ∀ n k tr, k.length = n → S.sessionKDF k tr = List.replicate (S.skLen n) false) :
    ¬ SSHHybridKexSecure S := by
  intro hSec
  have hNeg := hSec (sshHybridKexZeroKeyDistinguisher S.skLen)
    (isPPT_sshHybridKexZeroKeyDistinguisher hSkLen)
  refine not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_le hNeg fun n => ?_)
  refine half_le_advantage_of_one_and_le_half ?_ ?_
  · simp only [sshHybridKexRealGame, sshHybridKexZeroKeyDistinguisher,
      dropDelimited_encHybridKexChallenge, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pqKeys hpqK => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun clKeys hclK => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun pqEnc hpqE => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun clEnc hclE => ?_
    rw [hZero n _ _ (hCombLen n pqKeys hpqK clKeys hclK pqEnc hpqE clEnc hclE), beq_self_eq_true]
  · simp only [sshHybridKexIdealGame, sshHybridKexZeroKeyDistinguisher,
      dropDelimited_encHybridKexChallenge, BitString.eval_sampleList, pmf_norm]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    exact ideal_match_fixed_le_half (hPos n) (List.replicate (S.skLen n) false)

/-- **Defensive missing-leg counterexample (classical-only combiner under broken classical KEM)**:
if a flawed combiner drops the post-quantum shared secret (`S.combine _ ssCL = ssCL`) and the
classical KEM reveals `ssCL` in its ciphertext (`clEnc.1 = clEnc.2` on every supported output),
then `sshHybridKexBrokenCLDistinguisher S.sessionKDF` breaks `SSHHybridKexSecure S` with advantage
at least `1/2` regardless of how strong the post-quantum KEM is. -/
theorem not_sshHybridKexSecure_clOnlyCombiner {S : HybridKexScheme}
    (hKdfP : ComputableInPolyTime (fun p : List Bool × List Bool => S.sessionKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hPos : ∀ n, 1 ≤ S.skLen n)
    (hDropPQ : ∀ ssPQ ssCL, S.combine ssPQ ssCL = ssCL)
    (hClLeaks : ∀ n pk, ∀ enc ∈ (ProbComp.eval (S.clEncaps n pk)).support, enc.1 = enc.2) :
    ¬ SSHHybridKexSecure S := by
  intro hSec
  have hNeg := hSec (sshHybridKexBrokenCLDistinguisher S.sessionKDF)
    (isPPT_sshHybridKexBrokenCLDistinguisher hKdfP)
  refine not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_le hNeg fun n => ?_)
  refine half_le_advantage_of_one_and_le_half ?_ ?_
  · simp only [sshHybridKexRealGame, sshHybridKexBrokenCLDistinguisher,
      undelimit_encHybridKexChallenge, dropDelimited_encHybridKexChallenge,
      dropDelimited_encHybridKexTranscript, hDropPQ, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun clKeys _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun clEnc hcl => ?_
    rw [hClLeaks n clKeys.1 clEnc hcl, beq_self_eq_true]
  · simp only [sshHybridKexIdealGame, sshHybridKexBrokenCLDistinguisher,
      undelimit_encHybridKexChallenge, dropDelimited_encHybridKexChallenge,
      dropDelimited_encHybridKexTranscript, BitString.eval_sampleList, pmf_norm]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
    exact ideal_match_fixed_le_half (hPos n) _

end Cslib.Crypto.Protocols.SSH
