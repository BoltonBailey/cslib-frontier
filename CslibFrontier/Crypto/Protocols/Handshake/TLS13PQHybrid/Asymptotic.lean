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
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
import CslibFrontier.Crypto.Primitives.PRF.Finite
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform Asymptotic Best-of-Both-Worlds Security for TLS 1.3 PQ/T Hybrid Key Exchange

Uniform strict-PPT (`IsPPT encBool`) asymptotic Dual-PRF + transcript-hash hybrid key
indistinguishability for passive TLS 1.3 PQ/T hybrid key exchange (combining a post-quantum KEM
`(pqKeyGen, pqEncaps)` and a traditional KEM `(tradKeyGen, tradEncaps)`, fed into a Dual-PRF
`extract` stage and a transcript-hash-bound `expand` stage deriving client and server application
traffic secrets `(cTS, sTS)`):

* **PQ-secure leg (`tls13HybridWord_indistinguishable_of_pq`)**: key indistinguishability holds
  under `Encryption.KEMINDCPA id pqKeyGen pqEncaps`, left-slot
  `PseudorandomFunctionOver tradLen id extract`, and
  `PseudorandomFunctionOver (fun n => thLen n + 1) outLen expand`, even if the traditional KEM is
  completely broken or has fixed-width shared secrets (e.g., `tradLen = fun _ => 256`).
* **Traditional-secure leg (`tls13HybridWord_indistinguishable_of_trad`)**: key indistinguishability
  holds under `Encryption.KEMINDCPA id tradKeyGen tradEncaps`, right-slot
  `PseudorandomFunctionOver pqLen id (Function.swap extract)`, and
  `PseudorandomFunctionOver (fun n => thLen n + 1) outLen expand`, even if the PQ KEM is completely
  broken or has fixed-width shared secrets (e.g., `pqLen = fun _ => 256` for FIPS 203 ML-KEM).
* **Best-of-Both-Worlds (`tls13HybridWord_bestOfBothWorlds_indistinguishable`)**: disjunctive
  security whenever either leg holds, with independent shared-secret length schedules `pqLen` and
  `tradLen`.
* **Concrete ECDHE + PQ KEM instantiation (`tls13HybridWord_ecdhePQ_bestOfBothWorlds`)**: plugs in
  `PrimeOrderGroupFamily.elGamalKeyGenProb d` and `PrimeOrderGroupFamily.hashedElGamalEncapsProb H
  d` via `PrimeOrderGroupFamily.DDH.kemINDCPA_hashedElGamalEncapsProb`, proving uniform PPT hybrid
  key indistinguishability whenever either `(PQ KEM IND-CPA ∧ Left-Slot PRF)` or
  `(DDH ∧ SecureKDF ∧ Right-Slot PRF)` holds alongside `expand` PRF security. Fixed-curve group
  families (finite `F.Desc`, such as P-256 with constant `tradLen`) instantiate the PQ branch
  cleanly; the classical DDH branch requires a growing prime-order group family.

## Scope

Passive word-level key-indistinguishability model (no active MITM transcript rewriting or server
signing oracle; active 1-RTT MITM forward secrecy and transcript binding with `δ_pq`-correct PQ
KEMs are proved in `HybridKEX.lean`, with uniform parameterized-family strict-PPT reduction
certificates in `Efficiency.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridPublicTranscript`,
  `HybridWordChallenge`, `encHybridPublicTranscript`, `encHybridWordChallenge`: public transcript
  and distinguisher challenge layouts.
* `tls13HybridWordRealGame`, `tls13HybridWordIdealGame`: real and ideal hybrid traffic-key games.
* `hybridWordToPQKEM`, `hybridWordToDualPRFLeft`, `hybridWordToTradKEM`,
  `hybridWordToDualPRFRight`, `hybridWordToExpandPRF`: explicit uniform PPT / oracle-PPT reductions.

## Main results

* `isPPT_hybridWordToPQKEM`, `isOraclePPT_hybridWordToDualPRFLeft`, `isPPT_hybridWordToTradKEM`,
  `isOraclePPT_hybridWordToDualPRFRight`, `isOraclePPT_hybridWordToExpandPRF`: direct uniform
  strict-PPT and strict oracle-PPT certificates.
* `advantage_tls13HybridWord_le_pq`, `advantage_tls13HybridWord_le_trad`: concrete per-parameter
  advantage bounds.
* `tls13HybridWord_indistinguishable_of_pq`, `tls13HybridWord_indistinguishable_of_trad`,
  `tls13HybridWord_bestOfBothWorlds_indistinguishable`, `tls13HybridWord_ecdhePQ_bestOfBothWorlds`:
  uniform asymptotic best-of-both-worlds security theorems.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.2, 10.5, and 11.5.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
* Background standards (primary-source section locators not verified in this file):
  RFC 9954 (`draft-ietf-tls-hybrid-design`) and RFC 10024 (`draft-ietf-tls-ecdhe-mlkem`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-Level Transcript, Challenge Layout, and Hybrid Games -/

/-- Public word-level hybrid handshake transcript `(pqPK, tradPK, pqCT, tradCT)`. -/
structure HybridPublicTranscript where
  /-- Post-quantum KEM public key word. -/
  pqPK : List Bool
  /-- Traditional KEM public key word. -/
  tradPK : List Bool
  /-- Post-quantum KEM ciphertext word. -/
  pqCT : List Bool
  /-- Traditional KEM ciphertext word. -/
  tradCT : List Bool
  deriving DecidableEq

/-- Polynomial-time encoding of `HybridPublicTranscript`. -/
enc_structure encHybridPublicTranscript : HybridPublicTranscript where
  pqPK : encBits, tradPK : encBits, pqCT : encBits, tradCT : encBits

/-- Distinguisher input `(transcript, clientAppKey, serverAppKey)` for the asymptotic TLS 1.3
PQ/T hybrid key-indistinguishability game. -/
structure HybridWordChallenge where
  /-- Public hybrid handshake transcript. -/
  transcript : HybridPublicTranscript
  /-- Challenge client application traffic secret. -/
  clientAppKey : List Bool
  /-- Challenge server application traffic secret. -/
  serverAppKey : List Bool
  deriving DecidableEq

/-- Polynomial-time encoding of `HybridWordChallenge`. -/
enc_structure encHybridWordChallenge : HybridWordChallenge where
  transcript : encHybridPublicTranscript, clientAppKey : encBits, serverAppKey : encBits

/-- Real word-level TLS 1.3 PQ/T hybrid key-indistinguishability game: samples both KEMs, computes
`th = transcriptHash n (encHybridPublicTranscript tr)`, combines shared secrets via
`hs = extract ssPQ ssTrad`, derives `(cTS, sTS)` via domain-separated `expand hs (false :: th)`
and `expand hs (true :: th)`, and passes `(tr, cTS, sTS)` to `A`. -/
@[expose] def tls13HybridWordRealGame
    (pqKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (tradKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (transcriptHash : ℕ → List Bool → List Bool)
    (extract expand : List Bool → List Bool → List Bool)
    (A : Distinguisher) (n : ℕ) : ProbComp Bool := do
  let pqKeys ← pqKeyGen n
  let pqEnc ← pqEncaps n pqKeys.1
  let tradKeys ← tradKeyGen n
  let tradEnc ← tradEncaps n tradKeys.1
  let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
  let th := transcriptHash n (encHybridPublicTranscript tr)
  let hs := extract pqEnc.1 tradEnc.1
  let cTS := expand hs (false :: th)
  let sTS := expand hs (true :: th)
  A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩)

/-- Ideal word-level TLS 1.3 PQ/T hybrid key-indistinguishability game: replaces `(cTS, sTS)` with
two independent uniform `outLen n`-bit strings. -/
@[expose] noncomputable def tls13HybridWordIdealGame
    (pqKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (tradKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (outLen : ℕ → ℕ) (A : Distinguisher) (n : ℕ) : ProbComp Bool := do
  let pqKeys ← pqKeyGen n
  let pqEnc ← pqEncaps n pqKeys.1
  let tradKeys ← tradKeyGen n
  let tradEnc ← tradEncaps n tradKeys.1
  let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
  let cTS ← BitString.sampleList (outLen n)
  let sTS ← BitString.sampleList (outLen n)
  A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩)

/-! ### 2. Explicit Uniform Reductions and Direct PPT / Oracle-PPT Certificates -/

/-- **PQ-leg KEM IND-CPA reduction (`hybridWordToPQKEM`)**: embeds a word-level PQ KEM challenge
`(pqPK, ssPQ, pqCT)` and runs the traditional KEM, `extract`, and `expand` locally. -/
@[expose] def hybridWordToPQKEM
    (tradKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (transcriptHash : ℕ → List Bool → List Bool)
    (extract expand : List Bool → List Bool → List Bool)
    (A : Distinguisher) : Distinguisher :=
  fun n input => do
    let (pqPK, ssPQ, pqCT) := decKEMChallenge.decode input
    let tradKeys ← tradKeyGen n
    let tradEnc ← tradEncaps n tradKeys.1
    let tr : HybridPublicTranscript := ⟨pqPK, tradKeys.1, pqCT, tradEnc.2⟩
    let th := transcriptHash n (encHybridPublicTranscript tr)
    let hs := extract ssPQ tradEnc.1
    let cTS := expand hs (false :: th)
    let sTS := expand hs (true :: th)
    A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩)

/-- **Uniform strict-PPT certificate for `hybridWordToPQKEM`**. -/
theorem isPPT_hybridWordToPQKEM
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {extract expand : List Bool → List Bool → List Bool}
    {A : Distinguisher}
    (hTradKG : IsPPTOn encUnary (encProd encBits encBits) tradKeyGen)
    (hTradEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tradEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hExt : ComputableInPolyTime (fun p : List Bool × List Bool => extract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hExp : ComputableInPolyTime (fun p : List Bool × List Bool => expand p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsPPT encBool A) :
    IsPPT encBool (hybridWordToPQKEM tradKeyGen tradEncaps transcriptHash extract expand A) := by
  realize_ppt [hybridWordToPQKEM]

/-- **PQ-leg Left-Slot Dual-PRF reduction (`hybridWordToDualPRFLeft`)**: queries the left-keyed
`extract` oracle once at `ssTrad`, caps the reply at `n` bits, and derives `(cTS, sTS)` locally. -/
@[expose] def hybridWordToDualPRFLeft
    (pqKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (tradKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (transcriptHash : ℕ → List Bool → List Bool)
    (expand : List Bool → List Bool → List Bool)
    (A : Distinguisher) : OracleDistinguisher :=
  fun n _ => do
    let pqKeys ← ProbOracleComp.sample (pqKeyGen n)
    let pqEnc ← ProbOracleComp.sample (pqEncaps n pqKeys.1)
    let tradKeys ← ProbOracleComp.sample (tradKeyGen n)
    let tradEnc ← ProbOracleComp.sample (tradEncaps n tradKeys.1)
    let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
    let th := transcriptHash n (encHybridPublicTranscript tr)
    let hs ← List.take n <$> ProbOracleComp.query ((), tradEnc.1)
    let cTS := expand hs (false :: th)
    let sTS := expand hs (true :: th)
    ProbOracleComp.sample (A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩))

/-- **Uniform strict oracle-PPT certificate for `hybridWordToDualPRFLeft`**. -/
theorem isOraclePPT_hybridWordToDualPRFLeft
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {expand : List Bool → List Bool → List Bool}
    {A : Distinguisher}
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hTradKG : IsPPTOn encUnary (encProd encBits encBits) tradKeyGen)
    (hTradEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tradEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hExp : ComputableInPolyTime (fun p : List Bool × List Bool => expand p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsPPT encBool A) :
    IsOraclePPT encBool
      (hybridWordToDualPRFLeft pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash expand A) := by
  realize_ppt [hybridWordToDualPRFLeft]

/-- **Traditional-leg KEM IND-CPA reduction (`hybridWordToTradKEM`)**: embeds a word-level
traditional KEM challenge `(tradPK, ssTrad, tradCT)` and runs the PQ KEM, `extract`, and `expand`
locally. -/
@[expose] def hybridWordToTradKEM
    (pqKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (transcriptHash : ℕ → List Bool → List Bool)
    (extract expand : List Bool → List Bool → List Bool)
    (A : Distinguisher) : Distinguisher :=
  fun n input => do
    let (tradPK, ssTrad, tradCT) := decKEMChallenge.decode input
    let pqKeys ← pqKeyGen n
    let pqEnc ← pqEncaps n pqKeys.1
    let tr : HybridPublicTranscript := ⟨pqKeys.1, tradPK, pqEnc.2, tradCT⟩
    let th := transcriptHash n (encHybridPublicTranscript tr)
    let hs := extract pqEnc.1 ssTrad
    let cTS := expand hs (false :: th)
    let sTS := expand hs (true :: th)
    A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩)

/-- **Uniform strict-PPT certificate for `hybridWordToTradKEM`**. -/
theorem isPPT_hybridWordToTradKEM
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {extract expand : List Bool → List Bool → List Bool}
    {A : Distinguisher}
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hExt : ComputableInPolyTime (fun p : List Bool × List Bool => extract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hExp : ComputableInPolyTime (fun p : List Bool × List Bool => expand p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsPPT encBool A) :
    IsPPT encBool (hybridWordToTradKEM pqKeyGen pqEncaps transcriptHash extract expand A) := by
  realize_ppt [hybridWordToTradKEM]

/-- **Traditional-leg Right-Slot Dual-PRF reduction (`hybridWordToDualPRFRight`)**: queries the
right-keyed `Function.swap extract` oracle once at `ssPQ`, caps the reply at `n` bits, and derives
`(cTS, sTS)` locally. -/
@[expose] def hybridWordToDualPRFRight
    (pqKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (tradKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (transcriptHash : ℕ → List Bool → List Bool)
    (expand : List Bool → List Bool → List Bool)
    (A : Distinguisher) : OracleDistinguisher :=
  fun n _ => do
    let pqKeys ← ProbOracleComp.sample (pqKeyGen n)
    let pqEnc ← ProbOracleComp.sample (pqEncaps n pqKeys.1)
    let tradKeys ← ProbOracleComp.sample (tradKeyGen n)
    let tradEnc ← ProbOracleComp.sample (tradEncaps n tradKeys.1)
    let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
    let th := transcriptHash n (encHybridPublicTranscript tr)
    let hs ← List.take n <$> ProbOracleComp.query ((), pqEnc.1)
    let cTS := expand hs (false :: th)
    let sTS := expand hs (true :: th)
    ProbOracleComp.sample (A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩))

/-- **Uniform strict oracle-PPT certificate for `hybridWordToDualPRFRight`**. -/
theorem isOraclePPT_hybridWordToDualPRFRight
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {expand : List Bool → List Bool → List Bool}
    {A : Distinguisher}
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hTradKG : IsPPTOn encUnary (encProd encBits encBits) tradKeyGen)
    (hTradEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tradEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hExp : ComputableInPolyTime (fun p : List Bool × List Bool => expand p.1 p.2)
      (encProd encBits encBits) encBits)
    (hA : IsPPT encBool A) :
    IsOraclePPT encBool
      (hybridWordToDualPRFRight pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash expand A) := by
  realize_ppt [hybridWordToDualPRFRight]

/-- **Shared Expand-PRF reduction (`hybridWordToExpandPRF`)**: queries `expand` on the two
domain-separated transcript-hash inputs `false :: th` (client traffic secret) and `true :: th`
(server traffic secret), capping each reply at `outLen n` bits. -/
@[expose] def hybridWordToExpandPRF
    (pqKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (tradKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (transcriptHash : ℕ → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : Distinguisher) : OracleDistinguisher :=
  fun n _ => do
    let pqKeys ← ProbOracleComp.sample (pqKeyGen n)
    let pqEnc ← ProbOracleComp.sample (pqEncaps n pqKeys.1)
    let tradKeys ← ProbOracleComp.sample (tradKeyGen n)
    let tradEnc ← ProbOracleComp.sample (tradEncaps n tradKeys.1)
    let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
    let th := transcriptHash n (encHybridPublicTranscript tr)
    let cTS ← List.take (outLen n) <$> ProbOracleComp.query ((), false :: th)
    let sTS ← List.take (outLen n) <$> ProbOracleComp.query ((), true :: th)
    ProbOracleComp.sample (A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩))

/-- **Uniform strict oracle-PPT certificate for `hybridWordToExpandPRF`**. -/
theorem isOraclePPT_hybridWordToExpandPRF
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {A : Distinguisher}
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hTradKG : IsPPTOn encUnary (encProd encBits encBits) tradKeyGen)
    (hTradEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tradEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsPPT encBool A) :
    IsOraclePPT encBool
      (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash outLen A) := by
  realize_ppt [hybridWordToExpandPRF]

/-! ### 3. Ideal Random-Function Helpers and Concrete Per-Parameter Bounds -/

private theorem take_randomFunctionOracle {inW outW : ℕ}
    (table : BitString inW → BitString outW) {q : List Bool} (hq : q.length = inW) :
    (randomFunctionOracle inW table q).take outW = randomFunctionOracle inW table q := by
  simp only [randomFunctionOracle, hq, ↓reduceIte,
    List.take_of_length_le (by simp only [List.length_ofFn, le_rfl] :
      (List.ofFn (_ : BitString outW)).length ≤ outW)]

private theorem eval_uniform_table_one {inW outW : ℕ}
    (q : List Bool) (hq : q.length = inW) (cont : List Bool → ProbComp Bool) :
    (PMF.uniformOfFintype (BitString inW → BitString outW)).bind
      (fun table => ProbComp.eval (cont (randomFunctionOracle inW table q))) =
    (ProbComp.eval (BitString.sampleList outW)).bind fun v => ProbComp.eval (cont v) := by
  simp only [randomFunctionOracle, hq, ↓reduceIte, BitString.eval_sampleList, BitString.uniformList,
    PMF.bind_map]
  exact PRF.eval_ideal_one (BitString.ofList inW q) (fun v => cont (List.ofFn v))

private theorem eval_uniform_table_two {inW outW : ℕ}
    (q₁ q₂ : List Bool) (hq₁ : q₁.length = inW) (hq₂ : q₂.length = inW) (hne : q₁ ≠ q₂)
    (cont : List Bool → List Bool → ProbComp Bool) :
    (PMF.uniformOfFintype (BitString inW → BitString outW)).bind
      (fun table => ProbComp.eval
        (cont (randomFunctionOracle inW table q₁) (randomFunctionOracle inW table q₂))) =
    (ProbComp.eval (BitString.sampleList outW)).bind fun v₁ =>
      (ProbComp.eval (BitString.sampleList outW)).bind fun v₂ => ProbComp.eval (cont v₁ v₂) := by
  have hneBit : BitString.ofList inW q₁ ≠ BitString.ofList inW q₂ := fun heq =>
    hne (by simpa only [BitString.ofFn_ofList hq₁, BitString.ofFn_ofList hq₂] using
      congrArg List.ofFn heq)
  simp only [randomFunctionOracle, hq₁, hq₂, ↓reduceIte, BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_map]
  exact PRF.eval_ideal_two (BitString.ofList inW q₁) (BitString.ofList inW q₂) hneBit
    (fun v₁ v₂ => cont (List.ofFn v₁) (List.ofFn v₂))

private theorem eval_prfReal_expand_eq_ideal_dual
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {thLen outLen : ℕ → ℕ} {expand : List Bool → List Bool → List Bool}
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n)
    (hExpLen : ∀ k q, q.length = thLen k.length + 1 → (expand k q).length = outLen k.length)
    (A : Distinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGame (fun m => thLen m + 1) expand
      (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash outLen A) n) =
      (ProbComp.eval (pqKeyGen n)).bind fun pqKeys =>
        (ProbComp.eval (pqEncaps n pqKeys.1)).bind fun pqEnc =>
          (ProbComp.eval (tradKeyGen n)).bind fun tradKeys =>
            (ProbComp.eval (tradEncaps n tradKeys.1)).bind fun tradEnc =>
              (ProbComp.eval (BitString.sampleList n)).bind fun hs =>
                let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
                let th := transcriptHash n (encHybridPublicTranscript tr)
                ProbComp.eval (A n (encHybridWordChallenge
                  ⟨tr, expand hs (false :: th), expand hs (true :: th)⟩)) := by
  simp only [prfRealGame, hybridWordToExpandPRF, runWith_norm, pmf_norm]
  peel_binds hs pqKeys pqEnc tradKeys tradEnc
  have hhs : hs.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hs_mem)
  set tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
  set th := transcriptHash n (encHybridPublicTranscript tr)
  have hlen (b : Bool) : (b :: th).length = thLen n + 1 := by
    simp only [th, List.length_cons, hThLen]
  have hout (b : Bool) : (expand hs (b :: th)).length = outLen n := by
    simpa only [hhs] using hExpLen hs (b :: th) (by simpa only [hhs] using hlen b)
  simp only [prfOracle, hlen, ↓reduceIte,
    List.take_of_length_le (hout false).le, List.take_of_length_le (hout true).le]

private theorem eval_prfIdeal_expand_eq_idealGame
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {thLen outLen : ℕ → ℕ}
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n)
    (A : Distinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGame (fun m => thLen m + 1) outLen
      (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash outLen A) n) =
      ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
        outLen A n) := by
  simp only [prfIdealGame, hybridWordToExpandPRF, tls13HybridWordIdealGame,
    ProbComp.eval_uniform, runWith_norm, pmf_norm]
  peel_binds pqKeys pqEnc tradKeys tradEnc
  set tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
  set th := transcriptHash n (encHybridPublicTranscript tr)
  have hlen (b : Bool) : (b :: th).length = thLen n + 1 := by
    simp only [th, List.length_cons, hThLen]
  simp_rw [fun t => take_randomFunctionOracle t (hlen false),
    fun t => take_randomFunctionOracle t (hlen true)]
  exact eval_uniform_table_two (false :: th) (true :: th) (hlen false) (hlen true) (by simp)
    fun cTS sTS => A n (encHybridWordChallenge ⟨tr, cTS, sTS⟩)

private theorem advantage_tls13HybridWord_le_leg
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {inLen thLen outLen : ℕ → ℕ} {extract extractF expand : List Bool → List Bool → List Bool}
    {kemReal kemIdeal : Game}
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n)
    (hExtLen : ∀ k q, q.length = inLen k.length → (extractF k q).length = k.length)
    (hExpLen : ∀ k q, q.length = thLen k.length + 1 → (expand k q).length = outLen k.length)
    (A : Distinguisher) (n : ℕ)
    (qFn : (List Bool × List Bool) → (List Bool × List Bool) → List Bool)
    (hqLen : ∀ pqKeys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ pqEnc ∈ (ProbComp.eval (pqEncaps n pqKeys.1)).support,
        ∀ tradKeys ∈ (ProbComp.eval (tradKeyGen n)).support,
          ∀ tradEnc ∈ (ProbComp.eval (tradEncaps n tradKeys.1)).support,
            (qFn pqEnc tradEnc).length = inLen n)
    (hReal : ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
      transcriptHash extract expand A n) = kemReal)
    (hIdeal : kemIdeal =
      (ProbComp.eval (pqKeyGen n)).bind fun pqKeys =>
        (ProbComp.eval (pqEncaps n pqKeys.1)).bind fun pqEnc =>
          (ProbComp.eval (tradKeyGen n)).bind fun tradKeys =>
            (ProbComp.eval (tradEncaps n tradKeys.1)).bind fun tradEnc =>
              (ProbComp.eval (BitString.sampleList n)).bind fun k =>
                let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
                let th := transcriptHash n (encHybridPublicTranscript tr)
                let hs := extractF k (qFn pqEnc tradEnc)
                ProbComp.eval (A n (encHybridWordChallenge
                  ⟨tr, expand hs (false :: th), expand hs (true :: th)⟩))) :
    let dualAdv : OracleDistinguisher := fun m _ => do
      let pqKeys ← ProbOracleComp.sample (pqKeyGen m)
      let pqEnc ← ProbOracleComp.sample (pqEncaps m pqKeys.1)
      let tradKeys ← ProbOracleComp.sample (tradKeyGen m)
      let tradEnc ← ProbOracleComp.sample (tradEncaps m tradKeys.1)
      let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
      let th := transcriptHash m (encHybridPublicTranscript tr)
      let hs ← List.take m <$> ProbOracleComp.query ((), qFn pqEnc tradEnc)
      let cTS := expand hs (false :: th)
      let sTS := expand hs (true :: th)
      ProbOracleComp.sample (A m (encHybridWordChallenge ⟨tr, cTS, sTS⟩))
    Game.advantage
        (ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
          transcriptHash extract expand A n))
        (ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
          outLen A n)) ≤
      Game.advantage kemReal kemIdeal +
      Game.advantage (ProbComp.eval (prfRealGame inLen extractF dualAdv n))
        (ProbComp.eval (prfIdealGame inLen id dualAdv n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame (fun m => thLen m + 1) expand
          (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash outLen A) n))
        (ProbComp.eval (prfIdealGame (fun m => thLen m + 1) outLen
          (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash outLen A) n)) := by
  intro dualAdv
  have h1 : kemIdeal = ProbComp.eval (prfRealGame inLen extractF dualAdv n) := by
    rw [hIdeal]
    simp only [prfRealGame, dualAdv, runWith_norm, pmf_norm]
    peel_binds pqKeys pqEnc tradKeys tradEnc k
    have hk : k.length = n :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ k_mem)
    have hq : (qFn pqEnc tradEnc).length = inLen n :=
      hqLen pqKeys pqKeys_mem pqEnc pqEnc_mem tradKeys tradKeys_mem tradEnc tradEnc_mem
    have hout : (extractF k (qFn pqEnc tradEnc)).length = n := by
      simpa only [hk] using hExtLen k (qFn pqEnc tradEnc) (by rw [hq, hk])
    simp only [prfOracle, hq, ↓reduceIte, List.take_of_length_le hout.le]
  have h2 : ProbComp.eval (prfIdealGame inLen id dualAdv n) =
      ProbComp.eval (prfRealGame (fun m => thLen m + 1) expand
        (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
          transcriptHash outLen A) n) := by
    rw [eval_prfReal_expand_eq_ideal_dual hThLen hExpLen A n]
    simp only [prfIdealGame, dualAdv, id_eq, ProbComp.eval_uniform, runWith_norm, pmf_norm]
    peel_binds pqKeys pqEnc tradKeys tradEnc
    have hq : (qFn pqEnc tradEnc).length = inLen n :=
      hqLen pqKeys pqKeys_mem pqEnc pqEnc_mem tradKeys tradKeys_mem tradEnc tradEnc_mem
    simp_rw [fun t => take_randomFunctionOracle t hq]
    exact eval_uniform_table_one (qFn pqEnc tradEnc) hq fun hs =>
      let tr : HybridPublicTranscript := ⟨pqKeys.1, tradKeys.1, pqEnc.2, tradEnc.2⟩
      let th := transcriptHash n (encHybridPublicTranscript tr)
      A n (encHybridWordChallenge ⟨tr, expand hs (false :: th), expand hs (true :: th)⟩)
  rw [hReal, ← eval_prfIdeal_expand_eq_idealGame hThLen A n]
  game_trans [kemIdeal, ProbComp.eval (prfIdealGame inLen id dualAdv n)]
    using [le_rfl, (by rw [h1]), (by rw [h2])]

/-- **Concrete per-parameter PQ-leg advantage bound (`advantage_tls13HybridWord_le_pq`)**: bounds
word-level hybrid key-indistinguishability advantage by PQ KEM IND-CPA + Left-Slot Dual-PRF
`extract` + `expand` PRF, with no security assumption on the traditional KEM and an arbitrary
traditional shared-secret length schedule `tradLen`. -/
theorem advantage_tls13HybridWord_le_pq
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {tradLen thLen outLen : ℕ → ℕ} {extract expand : List Bool → List Bool → List Bool}
    (hTradLen : ∀ n, ∀ keys ∈ (ProbComp.eval (tradKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (tradEncaps n keys.1)).support, enc.1.length = tradLen n)
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n)
    (hExtLen : ∀ k q, q.length = tradLen k.length → (extract k q).length = k.length)
    (hExpLen : ∀ k q, q.length = thLen k.length + 1 → (expand k q).length = outLen k.length)
    (A : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
          transcriptHash extract expand A n))
        (ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
          outLen A n)) ≤
      Game.advantage
        (ProbComp.eval (kemRealGame pqKeyGen pqEncaps
          (hybridWordToPQKEM tradKeyGen tradEncaps transcriptHash extract expand A) n))
        (ProbComp.eval (kemIdealGame id pqKeyGen pqEncaps
          (hybridWordToPQKEM tradKeyGen tradEncaps transcriptHash extract expand A) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame tradLen extract
          (hybridWordToDualPRFLeft pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash expand A) n))
        (ProbComp.eval (prfIdealGame tradLen id
          (hybridWordToDualPRFLeft pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash expand A) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame (fun m => thLen m + 1) expand
          (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash outLen A) n))
        (ProbComp.eval (prfIdealGame (fun m => thLen m + 1) outLen
          (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash outLen A) n)) :=
  advantage_tls13HybridWord_le_leg hThLen hExtLen hExpLen A n (fun _ tradEnc => tradEnc.1)
    (fun _ _ _ _ tradKeys hTK tradEnc hTE => hTradLen n tradKeys hTK tradEnc hTE)
    (by simp only [tls13HybridWordRealGame, kemRealGame, kemRealGameWith, hybridWordToPQKEM,
      Decoder.decode_enc])
    (by
      simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, hybridWordToPQKEM,
        Decoder.decode_enc, id_eq, ProbComp.eval_bind]
      peel_binds pqKeys pqEnc
      pmf_swap)

/-- **Concrete per-parameter traditional-leg advantage bound**: bounds word-level hybrid
key-indistinguishability advantage by Traditional KEM IND-CPA + Right-Slot Dual-PRF
`Function.swap extract` + `expand` PRF, with no security assumption on the PQ KEM and an arbitrary
PQ shared-secret length schedule `pqLen` (e.g., constant `256` for FIPS 203 ML-KEM). -/
theorem advantage_tls13HybridWord_le_trad
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {pqLen thLen outLen : ℕ → ℕ} {extract expand : List Bool → List Bool → List Bool}
    (hPQLen : ∀ n, ∀ keys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (pqEncaps n keys.1)).support, enc.1.length = pqLen n)
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n)
    (hExtRLen : ∀ k q, q.length = pqLen k.length → (Function.swap extract k q).length = k.length)
    (hExpLen : ∀ k q, q.length = thLen k.length + 1 → (expand k q).length = outLen k.length)
    (A : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
          transcriptHash extract expand A n))
        (ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
          outLen A n)) ≤
      Game.advantage
        (ProbComp.eval (kemRealGame tradKeyGen tradEncaps
          (hybridWordToTradKEM pqKeyGen pqEncaps transcriptHash extract expand A) n))
        (ProbComp.eval (kemIdealGame id tradKeyGen tradEncaps
          (hybridWordToTradKEM pqKeyGen pqEncaps transcriptHash extract expand A) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame pqLen (Function.swap extract)
          (hybridWordToDualPRFRight pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash expand A) n))
        (ProbComp.eval (prfIdealGame pqLen id
          (hybridWordToDualPRFRight pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash expand A) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame (fun m => thLen m + 1) expand
          (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash outLen A) n))
        (ProbComp.eval (prfIdealGame (fun m => thLen m + 1) outLen
          (hybridWordToExpandPRF pqKeyGen pqEncaps tradKeyGen tradEncaps
            transcriptHash outLen A) n)) :=
  advantage_tls13HybridWord_le_leg hThLen hExtRLen hExpLen A n (fun pqEnc _ => pqEnc.1)
    (fun pqKeys hPK pqEnc hPE _ _ _ _ => hPQLen n pqKeys hPK pqEnc hPE)
    (by
      simp only [tls13HybridWordRealGame, kemRealGame, kemRealGameWith, hybridWordToTradKEM,
        Decoder.decode_enc, ProbComp.eval_bind]
      pmf_swap)
    (by
      simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, hybridWordToTradKEM,
        Decoder.decode_enc, id_eq, Function.swap, ProbComp.eval_bind]
      pmf_swap)

/-! ### 4. Uniform Asymptotic Best-of-Both-Worlds Security Theorems -/

/-- **PQ-leg asymptotic security (`tls13HybridWord_indistinguishable_of_pq`)**: uniform strict-PPT
key indistinguishability under PQ KEM IND-CPA, left-slot
`PseudorandomFunctionOver tradLen id extract`, and `expand` PRF security, with zero security
requirement on the traditional KEM and arbitrary traditional secret length schedule `tradLen`. -/
theorem tls13HybridWord_indistinguishable_of_pq
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {tradLen thLen outLen : ℕ → ℕ} {extract expand : List Bool → List Bool → List Bool}
    (hPQ : Encryption.KEMINDCPA id pqKeyGen pqEncaps)
    (hExt : PseudorandomFunctionOver tradLen id extract)
    (hExp : PseudorandomFunctionOver (fun n => thLen n + 1) outLen expand)
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hTradKG : IsPPTOn encUnary (encProd encBits encBits) tradKeyGen)
    (hTradEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tradEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary)
    (hTradLen : ∀ n, ∀ keys ∈ (ProbComp.eval (tradKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (tradEncaps n keys.1)).support, enc.1.length = tradLen n)
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash extract expand A n))
      (fun A n => ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
        outLen A n))
      (IsPPT encBool) := by
  intro A hA
  have h1 := hPQ _ (isPPT_hybridWordToPQKEM hTradKG hTradEnc hTh hExt.polyTime hExp.polyTime hA)
  have h2 := hExt.secure _ (isOraclePPT_hybridWordToDualPRFLeft hPQKG hPQEnc hTradKG hTradEnc hTh
    hExp.polyTime hA)
  have h3 := hExp.secure _ (isOraclePPT_hybridWordToExpandPRF hPQKG hPQEnc hTradKG hTradEnc hTh
    hOutLen hA)
  negligible using advantage_tls13HybridWord_le_pq hTradLen hThLen hExt.length_eq hExp.length_eq A

/-- **Traditional-leg asymptotic security (`tls13HybridWord_indistinguishable_of_trad`)**: uniform
strict-PPT key indistinguishability under Traditional KEM IND-CPA, right-slot
`PseudorandomFunctionOver pqLen id (Function.swap extract)`, and `expand` PRF security, with zero
security requirement on the PQ KEM and arbitrary PQ secret length schedule `pqLen` (e.g., constant
`256` for FIPS 203 ML-KEM). -/
theorem tls13HybridWord_indistinguishable_of_trad
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {pqLen thLen outLen : ℕ → ℕ} {extract expand : List Bool → List Bool → List Bool}
    (hTrad : Encryption.KEMINDCPA id tradKeyGen tradEncaps)
    (hExtR : PseudorandomFunctionOver pqLen id (Function.swap extract))
    (hExp : PseudorandomFunctionOver (fun n => thLen n + 1) outLen expand)
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hTradKG : IsPPTOn encUnary (encProd encBits encBits) tradKeyGen)
    (hTradEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tradEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary)
    (hPQLen : ∀ n, ∀ keys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (pqEncaps n keys.1)).support, enc.1.length = pqLen n)
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash extract expand A n))
      (fun A n => ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
        outLen A n))
      (IsPPT encBool) := by
  have hExtPoly : ComputableInPolyTime (fun p : List Bool × List Bool => extract p.1 p.2)
      (encProd encBits encBits) encBits :=
    hExtR.polyTime.comp
      (show ComputableInPolyTime (fun p : List Bool × List Bool => (p.2, p.1))
        (encProd encBits encBits) (encProd encBits encBits) by realize_ppt)
  intro A hA
  have h1 := hTrad _ (isPPT_hybridWordToTradKEM hPQKG hPQEnc hTh hExtPoly hExp.polyTime hA)
  have h2 := hExtR.secure _ (isOraclePPT_hybridWordToDualPRFRight hPQKG hPQEnc hTradKG hTradEnc hTh
    hExp.polyTime hA)
  have h3 := hExp.secure _ (isOraclePPT_hybridWordToExpandPRF hPQKG hPQEnc hTradKG hTradEnc hTh
    hOutLen hA)
  negligible using advantage_tls13HybridWord_le_trad hPQLen hThLen hExtR.length_eq hExp.length_eq A

/-- **Best-of-Both-Worlds asymptotic Dual-PRF + transcript-hash hybrid key indistinguishability**:
uniform strict-PPT security holds whenever **either** the PQ KEM is IND-CPA with left-slot
`extract` a `PseudorandomFunctionOver tradLen id` **or** the traditional KEM is IND-CPA with
right-slot `Function.swap extract` a `PseudorandomFunctionOver pqLen id` (alongside `expand` PRF
security). Decoupled `pqLen` and `tradLen` allow constant-width KEMs (such as 256-bit ML-KEM or
fixed-curve ECDHE) on the non-active branch without contradicting the security parameter. -/
theorem tls13HybridWord_bestOfBothWorlds_indistinguishable
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {tradKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {tradEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {pqLen tradLen thLen outLen : ℕ → ℕ} {extract expand : List Bool → List Bool → List Bool}
    (hEither :
      (Encryption.KEMINDCPA id pqKeyGen pqEncaps ∧
        PseudorandomFunctionOver tradLen id extract) ∨
      (Encryption.KEMINDCPA id tradKeyGen tradEncaps ∧
        PseudorandomFunctionOver pqLen id (Function.swap extract)))
    (hExp : PseudorandomFunctionOver (fun n => thLen n + 1) outLen expand)
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hTradKG : IsPPTOn encUnary (encProd encBits encBits) tradKeyGen)
    (hTradEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tradEncaps p.1 p.2))
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary)
    (hPQLen : ∀ n, ∀ keys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (pqEncaps n keys.1)).support, enc.1.length = pqLen n)
    (hTradLen : ∀ n, ∀ keys ∈ (ProbComp.eval (tradKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (tradEncaps n keys.1)).support, enc.1.length = tradLen n)
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
        transcriptHash extract expand A n))
      (fun A n => ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps tradKeyGen tradEncaps
        outLen A n))
      (IsPPT encBool) := by
  rcases hEither with ⟨hPQ, hExt⟩ | ⟨hTrad, hExtR⟩
  · exact tls13HybridWord_indistinguishable_of_pq hPQ hExt hExp hPQKG hPQEnc hTradKG hTradEnc hTh
      hOutLen hTradLen hThLen
  · exact tls13HybridWord_indistinguishable_of_trad hTrad hExtR hExp hPQKG hPQEnc hTradKG hTradEnc
      hTh hOutLen hPQLen hThLen

/-- **Concrete ECDHE (Hashed ElGamal) + PQ KEM Best-of-Both-Worlds instantiation**: instantiates
the traditional component with `PrimeOrderGroupFamily.elGamalKeyGenProb d` and
`PrimeOrderGroupFamily.hashedElGamalEncapsProb H d`, proving uniform strict-PPT hybrid key
indistinguishability whenever either `(PQ KEM IND-CPA ∧ Left-Slot PRF)` or
`(F.DDH ∧ F.SecureKDF ∧ Right-Slot PRF)` holds alongside `expand` PRF security. With independent
length schedules `pqLen` and `tradLen`, fixed finite-`Desc` curves (such as P-256 with constant
`tradLen = fun _ => 256`) instantiate the PQ branch cleanly, while constant-secret PQ KEMs (such
as 256-bit ML-KEM with `pqLen = fun _ => 256`) instantiate the classical branch over any growing
DDH group family. -/
theorem tls13HybridWord_ecdhePQ_bestOfBothWorlds
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {d : ℕ → F.Desc}
    {pqKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {pqEncaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {transcriptHash : ℕ → List Bool → List Bool}
    {pqLen tradLen thLen outLen : ℕ → ℕ} {extract expand : List Bool → List Bool → List Bool}
    (hEither :
      (Encryption.KEMINDCPA id pqKeyGen pqEncaps ∧
        PseudorandomFunctionOver tradLen id extract) ∨
      (F.DDH (fun n => PMF.pure (d n)) ∧ F.SecureKDF (fun n => PMF.pure (d n)) H id ∧
        PseudorandomFunctionOver pqLen id (Function.swap extract)))
    (hExp : PseudorandomFunctionOver (fun n => thLen n + 1) outLen expand)
    (hPQKG : IsPPTOn encUnary (encProd encBits encBits) pqKeyGen)
    (hPQEnc : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pqEncaps p.1 p.2))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hHLen : ∀ n w, (H (d n, w)).length = tradLen n)
    (hTh : ComputableInPolyTime (fun p : ℕ × List Bool => transcriptHash p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hOutLen : ComputableInPolyTime outLen encUnary encUnary)
    (hPQLen : ∀ n, ∀ keys ∈ (ProbComp.eval (pqKeyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (pqEncaps n keys.1)).support, enc.1.length = pqLen n)
    (hThLen : ∀ n tr, (transcriptHash n (encHybridPublicTranscript tr)).length = thLen n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (tls13HybridWordRealGame pqKeyGen pqEncaps
        (F.elGamalKeyGenProb d) (F.hashedElGamalEncapsProb H d)
        transcriptHash extract expand A n))
      (fun A n => ProbComp.eval (tls13HybridWordIdealGame pqKeyGen pqEncaps
        (F.elGamalKeyGenProb d) (F.hashedElGamalEncapsProb H d)
        outLen A n))
      (IsPPT encBool) := by
  have hTradLen : ∀ n, ∀ keys ∈ (ProbComp.eval (F.elGamalKeyGenProb d n)).support,
      ∀ enc ∈ (ProbComp.eval (F.hashedElGamalEncapsProb H d n keys.1)).support,
        enc.1.length = tradLen n := by
    intro n keys _ enc henc
    supp_cases henc [PrimeOrderGroupFamily.hashedElGamalEncapsProb] with ⟨_, _, rfl⟩
    exact hHLen n _
  exact tls13HybridWord_bestOfBothWorlds_indistinguishable
    (hEither.imp id fun ⟨hDDH, hKDF, hExtR⟩ => ⟨hDDH.kemINDCPA_hashedElGamalEncapsProb hKDF hH,
      hExtR⟩)
    hExp hPQKG hPQEnc (F.isPPTOn_elGamalKeyGenProb hd) (F.isPPTOn_hashedElGamalEncapsProb hH hd)
    hTh hOutLen hPQLen hTradLen hThLen

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
