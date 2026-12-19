/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Scheme
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-level BGLS VES: EUF-CMA unforgeability and no-adjudication opacity step

This module formalizes asymptotic security reductions for the word-level BGLS verifiably encrypted
signature (VES) scheme (`VerifiablyEncryptedSig.Scheme`) in the random-oracle model under the
existing co-Computational Diffie–Hellman assumption `PrimeOrderGroupFamily.CoCDH`
([BonehShoup2023], Attack Game 15.1 and Definition 15.3, p. 628), introducing **zero new hardness
assumptions**:

1. **Adaptive EUF-CMA unforgeability step (`VESUnforgeable`, `CoCDH.vesUnforgeable`):** an
   intermediate unforgeability step against uniform strict oracle-PPT forgers with adaptive access
   to three oracles — the random oracle `H`, VES-creation `CreateVES`, and target-key adjudication
   `Adjudicate` — showing that forging a valid VES on any message not queried to `CreateVES`
   succeeds with negligible probability. Proved by a direct, zero-loss uniform strict-oracle-PPT
   reduction (`vesToBlsForger`, `isOraclePPT_vesToBlsForger`) to native BLS EUF-CMA security
   (`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`). Structured after
   Boneh–Gentry–Lynn–Shacham (Section 4.1, Definition 4.1, p. 11; and Section 4, Theorem 4.4),
   **not** full registered BGLS Theorem 4.4 (full deviations-free Theorem 4.4 and primary-source
   bibliography and registry verification remain open under `#5293` and `#640`), with explicit
   deviations noted on `CoCDH.vesUnforgeable`: a stronger freshness guard
   (`!created.contains mStar`), deterministic `description` families inherited from
   `CoCDH.eufCma_blsNativeROMScheme`, and the Type-3 asymmetric key-pair formulation
   (`CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig`).
2. **No-adjudication opacity step (`VESOpaqueNoAdj`, `CoCDH.vesOpaqueNoAdj`):** an **intermediate
   step** toward BGLS chosen-VES opacity (Boneh–Gentry–Lynn–Shacham, Section 4.1, Definition 4.2,
   pp. 14–16, and Section 4, Theorem 4.5), **not** full BGLS Theorem 4.5. Adversaries
   (`VESOpacityNoAdjAdversary`) receive adaptive access to `H` and `CreateVES` (including queries
   to `CreateVES` on the target message `m*` itself) with **no adjudication oracle** `Adjudicate`,
   leaving full-adjudication opacity (whose reduction pays BGLS Theorem 4.5's `e(q_A + 1)` loss
   factor) open under `#5293`. For any setup law `setup : ℕ → PMF P.G₀.Desc` with polynomially
   bounded descriptor lengths, `vesOpacityNoAdjToCoCDHAdversary`
   (`isPPT_vesOpacityNoAdjToCoCDHAdversary`) achieves unit loss (tight in this restricted
   no-adjudication game) embedding `(u₀, u₁, v₀) = (a • g₀, a • g₁, b • g₀)` via `skS = a`,
   `skA = a + s`, `H(m) = v₀ + ρ_m • g₀`, and
   `CreateVES(m) = (ρ_m • u₀ + r' • pkA₁ - s • v₀, r' • g₀ - v₀)`.

## Main definitions

* `Cslib.Crypto.VerifiablyEncryptedSig.VESPublicInput`, `encVESPublicInput`: public input
  `(1ⁿ, d, pkS, pkA₁, pkA₂)` given to VES adversaries.
* `Cslib.Crypto.VerifiablyEncryptedSig.VESOracleOp`: the three oracle channels (`hash`,
  `createVES`, `adjudicate`) of the adaptive VES unforgeability game.
* `Cslib.Crypto.VerifiablyEncryptedSig.VESForger`, `VESForger.IsOraclePPT`, `vesUnforgeOracle`,
  `vesUnforgeGame`, `VESUnforgeable`: adaptive word-level VES unforgeability experiment.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesToBlsForger`: direct uniform oracle-PPT reduction from
  VES unforgeability to native BLS EUF-CMA.
* `Cslib.Crypto.VerifiablyEncryptedSig.VESOpacityNoAdjAdversary`,
  `VESOpacityNoAdjAdversary.IsOraclePPT`, `vesOpacityNoAdjOracle`,
  `vesOpacityNoAdjExperiment`, `vesOpacityNoAdjGame`, `VESOpaqueNoAdj`: no-adjudication
  chosen-VES opacity experiment (intermediate step without `Adjudicate`).
* `Cslib.Crypto.VerifiablyEncryptedSig.vesOpacityNoAdjToCoCDHAdversary`: uniform strict-PPT
  co-CDH reduction for the restricted no-adjudication opacity game.

## Main results

* `isOraclePPT_vesToBlsForger`, `succProbability_vesUnforgeGame_le_bls`, `CoCDH.vesUnforgeable`:
  adaptive VES unforgeability step under `P.G₀.CoCDH P.G₁` (`#5293` and `#640` track full
  deviations-free Theorem 4.4 and BGLS bibliography/registry verification).
* `isPPT_vesOpacityNoAdjToCoCDHAdversary`, `succProbability_vesOpacityNoAdjGame_le_coCdh`,
  `CoCDH.vesOpaqueNoAdj`: no-adjudication opacity step under `P.G₀.CoCDH P.G₁` (`#5293` tracks
  full-adjudication opacity).

## References

* D. Boneh, C. Gentry, B. Lynn, and H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003 (authors' full version `aggreg.pdf`, Section 4: Definition 4.1
  in Section 4.1, p. 11; Definition 4.2, pp. 14–16; and Theorems 4.4 and 4.5). No
  `references.bib` or `register_result` entry is added here (left open for primary-source BGLS
  bibliography and registry verification alongside `Pairing.BLSSecurity` under `#5293` and `#640`;
  see `VerifiablyEncryptedSig`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (pp. 627–629).
-/

public section

namespace Cslib.Crypto.VerifiablyEncryptedSig

open Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared public input and oracle channels -/

/-- Public input `(1ⁿ, d, pkS, pkA₁, pkA₂)` passed to word-level VES adversaries. -/
structure VESPublicInput (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description `d`. -/
  groupParameters : P.G₀.Desc
  /-- Encoded signer verification key `pkS ∈ G₁`. -/
  signerPK : List Bool
  /-- Encoded adjudicator `G₀` public key `pkA₁`. -/
  adjPK₁ : List Bool
  /-- Encoded adjudicator `G₁` public key `pkA₂`. -/
  adjPK₂ : List Bool

/-- Canonical framed encoding of `VESPublicInput`. -/
enc_structure encVESPublicInput (P : PairingGroupFamily) : VESPublicInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  signerPK : encBits,
  adjPK₁ : encBits,
  adjPK₂ : encBits

/-- The three oracle channels of the adaptive VES unforgeability game. -/
inductive VESOracleOp where
  /-- Random oracle `H : List Bool → G₀`. -/
  | hash
  /-- VES creation oracle `CreateVES(m)`. -/
  | createVES
  /-- Target-key adjudication oracle `Adjudicate(m, ves)`. -/
  | adjudicate
  deriving DecidableEq

/-- Constructive finite enumeration of `VESOracleOp`. -/
instance instFinEnumVESOracleOp : FinEnum VESOracleOp :=
  FinEnum.ofList [.hash, .createVES, .adjudicate] fun op => by cases op <;> simp

/-! ### Part 1: Adaptive EUF-CMA unforgeability of word-level VES -/

/-- An adaptive word-level VES forger receiving `(n, d, pkS, pkA₁, pkA₂)` with oracle access to
`hash`, `createVES`, and `adjudicate`, outputting a candidate `(message, ves)` pair. -/
abbrev VESForger (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → List Bool → List Bool → List Bool →
    FunctionOracleComp VESOracleOp (List Bool × List Bool)

/-- A VES forger is uniform strict oracle-PPT when one oracle-PPT program handles
`encVESPublicInput P`. -/
@[expose] def VESForger.IsOraclePPT {P : PairingGroupFamily} (A : VESForger P) : Prop :=
  IsOraclePPTOn (encVESPublicInput P) encWordPair
    (fun x => A x.secParam x.groupParameters x.signerPK x.adjPK₁ x.adjPK₂)

/-- Adjudication reply word for payload `payload` against digest word `hWord`: validates exact pair
framing `(m, ves)` and `vesVerifyWord`, returning `encWordPair ([true], σ)` on valid VES and `[]`
otherwise. -/
@[expose] def vesAdjudicateReplyWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkS pkA₂ skA hWord payload : List Bool) : List Bool :=
  let p := vesPairDecoder.decode payload
  if encWordPair p = payload ∧ vesVerifyWord P d pkS pkA₂ hWord p.2 = true then
    encWordPair ([true], vesAdjudicateWord P.toPairingGroupFamily d skA p.2)
  else
    []

/-- Stateful oracle for the adaptive VES unforgeability game, maintaining `(hashCache, created)`
where `hashCache` is the shared lazy random-oracle cache and `created` logs messages queried to
`createVES`. -/
@[expose] noncomputable def vesUnforgeOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (pkS skS pkA₁ pkA₂ skA : List Bool) :
    VESOracleOp × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool)) PMF (List Bool)
  | (.hash, m), (cache, created) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', created))
  | (.createVES, m), (cache, created) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      let ves ← ProbComp.eval (vesCreateWord P.toPairingGroupFamily n d skS pkA₁ (P.G₀.encode d h))
      return (ves, (cache', m :: created))
  | (.adjudicate, payload), (cache, created) => do
      let p := vesPairDecoder.decode payload
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) p.1 cache
      return (vesAdjudicateReplyWord P d pkS pkA₂ skA (P.G₀.encode d h) payload, (cache', created))

/-- The adaptive word-level VES unforgeability game in the random-oracle model: generates signer
and adjudicator keys, runs `A` with `hash`, `createVES`, and `adjudicate` oracles, and accepts when
the output `(mStar, vesStar)` verifies under the shared random oracle and `mStar` was never queried
to `createVES`. -/
@[expose] noncomputable def vesUnforgeGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (A : VESForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d := description n
  let (pkS, skS) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let ((pkA₁, pkA₂), skA) ← ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)
  let ((mStar, vesStar), (cache, created)) ←
    ProbOracleComp.runWith (vesUnforgeOracle P n d pkS skS pkA₁ pkA₂ skA)
      (A n d pkS pkA₁ pkA₂) ([], [])
  let (hStar, _) ← ROMSignature.oracle (P.G₀.Carrier d) mStar cache
  return vesVerifyWord P d pkS pkA₂ (P.G₀.encode d hStar) vesStar && !created.contains mStar

/-- Intermediate step toward adaptive EUF-CMA unforgeability of word-level Type-3 BGLS verifiably
encrypted signatures (not full BGLS Definition 4.1 / Theorem 4.4; tracked under `#5293` and `#640`):
every uniform strict oracle-PPT VES forger wins `vesUnforgeGame` with negligible probability.

Structured after Boneh–Gentry–Lynn–Shacham (full version `aggreg.pdf`, Section 4.1, Definition 4.1,
p. 11), strengthened in its freshness condition (`vesUnforgeGame` forbids only a prior `createVES`
query at `mStar`, whereas Definition 4.1 forbids querying either `S` or `A` at `M`), and over an
asymmetric Type-3 pairing family with a matched adjudicator public-key pair
(`VerifiablyEncryptedSig`). -/
@[expose] def VESUnforgeable (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] : Prop :=
  ∀ A : VESForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (vesUnforgeGame P description A n)

/-! ### Direct uniform oracle-PPT reduction: VES unforgeability → native BLS EUF-CMA -/

/-- Polynomial reply-length cap computed from `d` and bound constants `(cL, kL)`. -/
@[expose] def vesReplyCap (P : PairingGroupFamily) (cL kL : ℕ) (d : P.G₀.Desc) : ℕ :=
  cL * ((P.G₀.encDesc d).length + 1) ^ kL

/-- Caller context for the stateless open VES-to-BLS oracle adapter. -/
private structure VESToBLSCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  signerPK : List Bool
  adjPK₁ : List Bool
  adjPK₂ : List Bool
  adjSK : List Bool

private enc_structure encVESToBLSCaller (P : PairingGroupFamily) : VESToBLSCaller P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  signerPK : encBits,
  adjPK₁ : encBits,
  adjPK₂ : encBits,
  adjSK : encBits

/-- Stateless open handler simulating `VESOracleOp` queries using native BLS channels (`false` =
sign, `true` = hash) and the self-generated adjudicator key `caller.adjSK`. -/
private noncomputable def vesToBlsHandler (P : DecodablePairingGroupFamily) (cL kL : ℕ)
    (caller : VESToBLSCaller P.toPairingGroupFamily) :
    VESOracleOp × List Bool → FunctionOracleComp Bool (List Bool)
  | (.hash, m) =>
      List.take (vesReplyCap P.toPairingGroupFamily cL kL caller.groupParameters) <$>
        ProbOracleComp.query (true, m)
  | (.createVES, m) => do
      let d := caller.groupParameters
      let σWord ← List.take (vesReplyCap P.toPairingGroupFamily cL kL d) <$>
        ProbOracleComp.query (false, m)
      let r ← ProbOracleComp.sample (P.G₀.sampleExp caller.secParam d)
      let ω := P.G₀.add (d, σWord, P.G₀.smul (d, r, caller.adjPK₁))
      let μ := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
      return encWordPair (ω, μ)
  | (.adjudicate, payload) =>
      let p := vesPairDecoder.decode payload
      (fun hWord => vesAdjudicateReplyWord P caller.groupParameters caller.signerPK caller.adjPK₂
        caller.adjSK hWord payload) <$>
        (List.take (vesReplyCap P.toPairingGroupFamily cL kL caller.groupParameters) <$>
          ProbOracleComp.query (true, p.1))

/-- Direct uniform oracle-PPT reduction from VES unforgeability to native BLS EUF-CMA: generates
its own adjudicator key pair `(pkA₁, pkA₂, skA)`, simulates `hash`, `createVES`, and `adjudicate`
via the BLS signing and random oracles, and adjudicates the final forged VES using `skA`. -/
noncomputable def vesToBlsForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (cL kL : ℕ) (A : VESForger P.toPairingGroupFamily) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pkS => do
    let d := description n
    let ((pkA₁, pkA₂), skA) ← ProbOracleComp.sample (vesAdjKeyGenWord P.toPairingGroupFamily n d)
    let caller : VESToBLSCaller P.toPairingGroupFamily := ⟨n, d, pkS, pkA₁, pkA₂, skA⟩
    let msig ← OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (vesToBlsHandler P cL kL caller))
      (A n d pkS pkA₁ pkA₂)
    return (msig.1, vesAdjudicateWord P.toPairingGroupFamily d skA msig.2)

private theorem computableInPolyTime_vesReplyCap (P : PairingGroupFamily) (cL kL : ℕ) :
    ComputableInPolyTime (vesReplyCap P cL kL) P.G₀.encDesc encUnary := by
  realize_ppt [vesReplyCap]

private abbrev encVESToBLSReq (P : PairingGroupFamily) :=
  encProd (encVESToBLSCaller P) (encProd (encFinEnum VESOracleOp) encBits)

private theorem computableInPolyTime_vesAdjudicateReplyWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : (VESToBLSCaller P.toPairingGroupFamily × (VESOracleOp × List Bool)) × List Bool =>
        vesAdjudicateReplyWord P x.1.1.groupParameters x.1.1.signerPK x.1.1.adjPK₂ x.1.1.adjSK
          x.2 x.1.2.2)
      (encProd (encVESToBLSReq P.toPairingGroupFamily) encBits) encBits := by
  have _ := computableInPolyTime_vesVerifyWord P
  have _ := computableInPolyTime_vesAdjudicateWord P.toPairingGroupFamily
  have _ : ComputableInPolyTime encWordPair encWordPair encBits :=
    ComputableInPolyTime.id'.encoding_comp
  realize_ppt [vesAdjudicateReplyWord, encVESToBLSReq]

private theorem isOraclePPTOn_vesToBlsHandler (P : DecodablePairingGroupFamily) (cL kL : ℕ) :
    IsOraclePPTOn (encVESToBLSReq P.toPairingGroupFamily) encBits
      (fun p => vesToBlsHandler P cL kL p.1 p.2) := by
  have _ := computableInPolyTime_vesReplyCap P.toPairingGroupFamily cL kL
  have _ := computableInPolyTime_vesAdjudicateReplyWord P
  realize_oracle_ppt [vesToBlsHandler, encVESToBLSReq]

private theorem isOraclePPTOn_vesToBlsRun (P : DecodablePairingGroupFamily) (cL kL : ℕ)
    {A : VESForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPTOn (encVESToBLSCaller P.toPairingGroupFamily) encWordPair
      (fun caller => OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (vesToBlsHandler P cL kL caller))
        (A caller.secParam caller.groupParameters caller.signerPK caller.adjPK₁
          caller.adjPK₂)) := by
  dsimp only [VESForger.IsOraclePPT] at hA
  have _ := isOraclePPTOn_vesToBlsHandler P cL kL
  realize_oracle_ppt

/-- `vesToBlsForger` is uniform strict oracle-PPT whenever `description` is computable in
polynomial time from unary `n` and `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_vesToBlsForger (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (cL kL : ℕ) {A : VESForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPT encWordPair (vesToBlsForger P description cL kL A) := by
  have _ := isPPTOn_vesAdjKeyGenWord P.toPairingGroupFamily
  have _ := isOraclePPTOn_vesToBlsRun P cL kL hA
  have _ := computableInPolyTime_vesAdjudicateWord P.toPairingGroupFamily
  realize_ppt [vesToBlsForger]

private theorem vesToBls_step_sim (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {cL kL : ℕ}
    (hlen : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤
      vesReplyCap P.toPairingGroupFamily cL kL d)
    (α : ZMod (P.G₀.order d)) (pkA₁ pkA₂ skA : List Bool)
    (q : VESOracleOp × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d)) :
    let pkS := P.G₁.encode d (α • P.G₁.generator d)
    let skS := P.G₁.toFamily.encScalar d α
    let caller : VESToBLSCaller P.toPairingGroupFamily := ⟨n, d, pkS, pkA₁, pkA₂, skA⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d α)
        (vesToBlsHandler P cL kL caller q) st).map
        (fun (a, s') => (a, (s'.2, s'.1.map Prod.fst))) =
      vesUnforgeOracle P n d pkS skS pkA₁ pkA₂ skA q (st.2, st.1.map Prod.fst) := by
  intro pkS skS caller
  have hsk : (ofBits skS : ZMod (P.G₀.order d)) = α := by
    simp only [skS, PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_zmod_val]
  rcases q with ⟨op, word⟩
  cases op with
  | hash =>
    simp only [vesToBlsHandler, vesUnforgeOracle, PairingGroupFamily.blsLoggedWordHandler,
      runWith_norm, pmf_norm]
    peel_binds hc
    dsimp only [caller]
    simp [List.take_of_length_le (hlen hc.1)]
  | createVES =>
    simp only [vesToBlsHandler, vesUnforgeOracle, vesCreateWord,
      PairingGroupFamily.blsLoggedWordHandler, runWith_norm, pmf_norm, ProbComp.eval_bind]
    peel_binds hc
    dsimp only [caller]
    simp only [P.G₀.smul_encode, hsk, List.take_of_length_le (hlen (α • hc.1)), List.map_cons]
  | adjudicate =>
    simp only [vesToBlsHandler, vesUnforgeOracle, PairingGroupFamily.blsLoggedWordHandler,
      runWith_norm, pmf_norm]
    peel_binds hc
    dsimp only [caller]
    simp [List.take_of_length_le (hlen hc.1)]

/-- **Concrete zero-loss reduction from VES unforgeability to native BLS EUF-CMA**: for any
`cL, kL` bounding `(P.G₀.encode (description n) x).length`, `vesUnforgeGame` wins with probability
at most `wordEufCmaGame` of `vesToBlsForger` against `P.blsNativeROMScheme`. -/
theorem succProbability_vesUnforgeGame_le_bls (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (cL kL : ℕ) (A : VESForger P.toPairingGroupFamily) (n : ℕ)
    (hlen : ∀ x : P.G₀.Carrier (description n),
      (P.G₀.encode (description n) x).length ≤ vesReplyCap P.toPairingGroupFamily cL kL
        (description n)) :
    Game.succProbability (vesUnforgeGame P description A n) ≤
      Game.succProbability (wordEufCmaGame
        ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (description n))
        (vesToBlsForger P description cL kL A n)) := by
  let d := description n
  apply Game.succProbability_mono
  simp only [vesUnforgeGame, wordEufCmaGame, worldGame,
    eval_world_worldRealize, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  change ZMod (P.G₀.order d) at α
  dsimp only
  have hrl := P.runWith_runLogged_routeWord_blsNativeROMScheme n d α
    (vesToBlsForger P description cL kL A n (P.G₁.encode d (α • P.G₁.generator d)))
  rw [hrl]
  dsimp only [vesToBlsForger, PrimeOrderGroupFamily.Companion.toFamily]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, runWith_norm, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun adjKeys hadj => ?_
  supp_cases hadj [eval_vesAdjKeyGenWord] with ⟨skA, -, rfl⟩
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q => ProbOracleComp.runWith (P.blsLoggedWordHandler d α)
      (vesToBlsHandler P cL kL ⟨n, d, P.G₁.encode d (α • P.G₁.generator d),
        P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d),
        P.G₀.encScalar d skA⟩ q))
    (oracle' := vesUnforgeOracle P n d (P.G₁.encode d (α • P.G₁.generator d))
      (P.G₁.toFamily.encScalar d α) (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encScalar d skA))
    (represent := fun s : List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d) =>
      (s.2, s.1.map Prod.fst))
    (fun q s => vesToBls_step_sim P n d hlen α _ _ _ q s)
    (A n d (P.G₁.encode d (α • P.G₁.generator d)) (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d))) ([], [])
  simp only [List.map_nil] at hsim
  rw [← hsim, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, vesStar⟩, ⟨pairs, cache⟩⟩ _ => ?_
  simp only [DecodablePairingGroupFamily.blsNativeROMScheme, interp_norm, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨hStar, _⟩ _ => ?_
  simp only [PMF.pure_apply]
  split_ifs with h1 h2 h2'
  · exact le_rfl
  · exfalso
    have h1' : vesVerifyWord P d (P.G₁.encode d (α • P.G₁.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d hStar) vesStar = true ∧
        (!List.contains (pairs.map Prod.fst) mStar) = true := by
      simpa only [eq_comm (a := true), Bool.and_eq_true] using h1
    obtain ⟨helem, hpair⟩ := blsVerify_vesAdjudicateWord_of_vesVerifyWord P d h1'.1
    dsimp only [d] at helem hpair h1'
    exact h2 (by simp only [helem, hpair, h1'.2, decide_true, Bool.and_true])
  · exact zero_le
  · exact zero_le

/-- **Intermediate step toward adaptive EUF-CMA unforgeability of word-level Type-3 BGLS VES from
co-CDH**: an unregistered intermediate step after Boneh–Gentry–Lynn–Shacham (*Aggregate and
Verifiably Encrypted Signatures from Bilinear Maps*, full version `aggreg.pdf`, Section 4.1:
Definition 4.1, p. 11; and Section 4, Theorem 4.4), **not** full registered BGLS Theorem 4.4 (full
deviations-free Theorem 4.4 and primary-source bibliography and registry verification remain open
under `#5293` and `#640`, alongside `Pairing.BLSSecurity`).

If `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a polynomial-time computable
sequence of group descriptions `description`, then word-level BGLS VES satisfies `VESUnforgeable`
against every uniform strict oracle-PPT forger with `hash`, `createVES`, and `adjudicate` oracles
by direct zero-loss reduction to `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`, with the
following deviations:

1. **Stronger freshness condition:** `vesUnforgeGame` forbids only a prior `createVES` query at
   `mStar` (`!created.contains mStar`), whereas Definition 4.1 (p. 11) forbids querying either the
   VES-creation oracle or the adjudication oracle at the target message `M`.
2. **Deterministic description family:** composing with `CoCDH.eufCma_blsNativeROMScheme` fixes a
   deterministic polynomial-time sequence `description` (`PMF.pure (description n)`), whereas
   `CoCDH.vesOpaqueNoAdj` accepts an arbitrary polynomially bounded `setup : ℕ → PMF P.G₀.Desc`.
3. **Type-3 pairing variant:** uses an asymmetric `DecodablePairingGroupFamily` with a matched
   adjudicator public-key pair `(pkA₁, pkA₂)` (`Params.AdjudicatorKeyValid`; see
   `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig`) instead of a Type-2 pairing with an
   isomorphism `ψ : G₂ → G₁`. -/
theorem CoCDH.vesUnforgeable (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    VESUnforgeable P description := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le)
  have hEuf := PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPB
  obtain ⟨cL, kL, hlen⟩ := P.G₀.exists_length_encode_le
  intro A hA
  have hneg := hEuf.negligible (vesToBlsForger P description cL kL A)
    (isOraclePPT_vesToBlsForger P hdesc cL kL hA)
  negligible using fun n =>
    succProbability_vesUnforgeGame_le_bls P description cL kL A n (hlen (description n))

/-! ### Part 2: No-adjudication opacity step from co-CDH -/

/-- An adversary for the no-adjudication chosen-VES opacity game: receives
`(n, d, pkS, pkA₁, pkA₂)`, queries only the random oracle `H` (channel `true`) and VES-creation
oracle `CreateVES` (channel `false`, including on the target message itself), with **no**
adjudication oracle, and outputs a candidate ordinary BLS signature `(m*, σ*)`. -/
abbrev VESOpacityNoAdjAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → List Bool → List Bool → List Bool →
    FunctionOracleComp Bool (List Bool × List Bool)

/-- A no-adjudication opacity adversary is uniform strict oracle-PPT when one oracle-PPT program
handles `encVESPublicInput P`. -/
@[expose] def VESOpacityNoAdjAdversary.IsOraclePPT {P : PairingGroupFamily}
    (A : VESOpacityNoAdjAdversary P) : Prop :=
  IsOraclePPTOn (encVESPublicInput P) encWordPair
    (fun x => A x.secParam x.groupParameters x.signerPK x.adjPK₁ x.adjPK₂)

/-- Oracle of the no-adjudication chosen-VES opacity game: channel `true` answers `H(m)` from the
shared lazy random oracle, and channel `false` answers `CreateVES(m)` using `vesCreateWord` (no
adjudication channel is provided). -/
@[expose] noncomputable def vesOpacityNoAdjOracle (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (skS pkA₁ : List Bool) :
    Bool × List Bool → StateT (List (List Bool × P.G₀.Carrier d)) PMF (List Bool)
  | (true, m), cache => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, cache')
  | (false, m), cache => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      let ves ← ProbComp.eval (vesCreateWord P n d skS pkA₁ (P.G₀.encode d h))
      return (ves, cache')

/-- Fixed-group no-adjudication chosen-VES opacity experiment: samples signer and adjudicator keys,
runs `A` against `vesOpacityNoAdjOracle`, and checks whether `(mStar, sigStar)` passes
`(P.blsNativeROMScheme n d).verify` against the shared random oracle (extracted without `skA`, even
if `CreateVES(mStar)` was queried, without access to an adjudication oracle). -/
@[expose] noncomputable def vesOpacityNoAdjExperiment (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) : Game := do
  let (pkS, skS) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let ((pkA₁, pkA₂), _) ← ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)
  let ((mStar, sigStar), cache) ←
    ProbOracleComp.runWith (vesOpacityNoAdjOracle P.toPairingGroupFamily n d skS pkA₁)
      (A n d pkS pkA₁ pkA₂) []
  (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
    ((P.blsNativeROMScheme n d).verify pkS mStar sigStar) cache).map Prod.fst

/-- The no-adjudication chosen-VES opacity game for an arbitrary setup law
`setup : ℕ → PMF P.G₀.Desc`. -/
@[expose] noncomputable def vesOpacityNoAdjGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) (n : ℕ) : Game :=
  (setup n).bind fun d => vesOpacityNoAdjExperiment P n d A

/-- Intermediate step toward BGLS chosen-VES opacity (Boneh–Gentry–Lynn–Shacham, *Aggregate and
Verifiably Encrypted Signatures from Bilinear Maps*, full version `aggreg.pdf`, Section 4.1,
Definition 4.2, pp. 14–16, and Section 4, Theorem 4.5), **not** full BGLS opacity: every uniform
strict oracle-PPT adversary given only `H` and `CreateVES` (with **no adjudication oracle**
`Adjudicate`) has negligible probability of winning `vesOpacityNoAdjGame`. Full-adjudication
opacity remains open under `#5293`. -/
@[expose] def VESOpaqueNoAdj (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    [∀ d, Fintype (P.G₀.Carrier d)] : Prop :=
  ∀ A : VESOpacityNoAdjAdversary P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (vesOpacityNoAdjGame P setup A n)

/-! ### Uniform strict-PPT co-CDH reduction for no-adjudication opacity -/

/-- Caller context for the unit-loss (tight within the restricted no-adjudication-oracle game)
`t = 1` chosen-VES opacity step → co-CDH reduction. -/
private structure VESOpacityCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  leftZeroWord : List Bool
  leftOneWord : List Bool
  rightZeroWord : List Bool
  adjPK₁Word : List Bool
  adjPK₂Word : List Bool
  negRightWord : List Bool
  negShiftRightWord : List Bool

private enc_structure encVESOpacityCaller (P : PairingGroupFamily) : VESOpacityCaller P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  leftZeroWord : encBits,
  leftOneWord : encBits,
  rightZeroWord : encBits,
  adjPK₁Word : encBits,
  adjPK₂Word : encBits,
  negRightWord : encBits,
  negShiftRightWord : encBits

/-- Build the opacity caller from a co-CDH input `(n, d, u₀, u₁, v₀)` and shift scalar `s : ℕ`. -/
private def mkVESOpacityCaller (P : PairingGroupFamily) (x : P.G₀.CoCDHInput P.G₁) (s : ℕ) :
    VESOpacityCaller P :=
  let d := x.groupParameters
  let q := P.G₀.order d
  let u₀Word := P.G₀.encode d x.leftZero
  let u₁Word := P.G₁.encode d x.leftOne
  let v₀Word := P.G₀.encode d x.rightZero
  ⟨x.secParam, d, u₀Word, u₁Word, v₀Word,
    P.G₀.add (d, u₀Word, P.G₀.smul (d, s, P.G₀.encode d (P.G₀.generator d))),
    P.G₁.add (d, u₁Word, P.G₁.smul (d, s, P.G₁.encode d (P.G₁.generator d))),
    P.G₀.smul (d, q - 1, v₀Word),
    P.G₀.smul (d, q - s % q, v₀Word)⟩

/-- Stateful PPT oracle simulating `H(m) = v₀ + ρ • g₀` and
`CreateVES(m) = (ρ • u₀ + r' • pkA₁ - s • v₀, r' • g₀ - v₀)` against a co-CDH challenge. -/
private noncomputable def vesOpacitySimOracle (P : PairingGroupFamily) (caller : VESOpacityCaller P)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ)) :
    ProbComp (List Bool × List (List Bool × ℕ)) := do
  let d := caller.groupParameters
  let (ρ, cache') ← memoize (fun _ => P.G₀.sampleExp caller.secParam d) req.2 cache
  if req.1 then
    return (P.G₀.add (d, caller.rightZeroWord,
      P.G₀.smul (d, ρ, P.G₀.encode d (P.G₀.generator d))), cache')
  else
    let r' ← P.G₀.sampleExp caller.secParam d
    let ω := P.G₀.add (d,
      P.G₀.add (d, P.G₀.smul (d, ρ, caller.leftZeroWord),
        P.G₀.smul (d, r', caller.adjPK₁Word)),
      caller.negShiftRightWord)
    let μ := P.G₀.add (d, P.G₀.smul (d, r', P.G₀.encode d (P.G₀.generator d)),
      caller.negRightWord)
    return (encWordPair (ω, μ), cache')

/-- Uniform strict-PPT co-CDH reduction for the no-adjudication chosen-VES opacity step: embeds
`pkS = u₁`, `pkA₁ = u₀ + s • g₀`, `pkA₂ = u₁ + s • g₁`, runs `A` against `vesOpacitySimOracle`,
and extracts `(σ* - ρ* • u₀)` from the adversary's BLS signature forgery. -/
noncomputable def vesOpacityNoAdjToCoCDHAdversary (P : DecodablePairingGroupFamily)
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ => do
    let s ← P.G₀.sampleExp n d
    let caller := mkVESOpacityCaller P.toPairingGroupFamily ⟨n, d, u₀, u₁, v₀⟩ s
    let ((mStar, sigStar), cache) ←
      ((A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word).runState
        (vesOpacitySimOracle P.toPairingGroupFamily caller)).run []
    let (ρStar, _) ← memoize (fun _ => P.G₀.sampleExp n d) mStar cache
    let q := P.G₀.order d
    let sigClean := if P.isElem₀ (d, sigStar) then sigStar else P.G₀.encode d 0
    let outWord := P.G₀.add (d, sigClean, P.G₀.smul (d, q - ρStar % q, caller.leftZeroWord))
    return (P.decode₀ d outWord).getD 0

attribute [local fun_prop]
  PrimeOrderGroupFamily.encCoCDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftZero_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftOne_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_rightZero_polyTime

private theorem computableInPolyTime_mkVESOpacityCaller (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.CoCDHInput P.G₁ × ℕ => mkVESOpacityCaller P p.1 p.2)
      (encProd (P.G₀.encCoCDHInput P.G₁) encNat) (encVESOpacityCaller P) := by
  realize_ppt [mkVESOpacityCaller]

private abbrev encVESOpCall (P : PairingGroupFamily) :=
  encHandlerCall (encVESOpacityCaller P) (encFinEnum Bool) (encMemoCache encBits encNat)

private theorem isPPTOn_vesOpacitySimOracle (P : PairingGroupFamily) :
    IsPPTOn (encVESOpCall P) (encProd encBits (encMemoCache encBits encNat))
      (fun p => vesOpacitySimOracle P p.1 p.2.1 p.2.2) := by
  realize_ppt [vesOpacitySimOracle, encVESOpCall, encVESOpacityCaller]

private theorem isPPTOn_vesOpacityRun (P : PairingGroupFamily)
    {A : VESOpacityNoAdjAdversary P} (hA : A.IsOraclePPT) :
    IsPPTOn (encVESOpacityCaller P) (encProd encWordPair (encMemoCache encBits encNat))
      (fun caller => ((A caller.secParam caller.groupParameters caller.leftOneWord
        caller.adjPK₁Word caller.adjPK₂Word).runState (vesOpacitySimOracle P caller)).run []) := by
  let EC := encVESOpacityCaller P
  obtain ⟨cS, dS, hlenS⟩ := (P.G₀.isPPTOn_sampleExp
    (encVESOpacityCaller_secParam_polyTime P ComputableInPolyTime.id')
    (encVESOpacityCaller_groupParameters_polyTime P ComputableInPolyTime.id')).length_le
  have hprep : ComputableInPolyTime
      (fun c : VESOpacityCaller P =>
        (⟨c.secParam, c.groupParameters, c.leftOneWord, c.adjPK₁Word, c.adjPK₂Word⟩ :
          VESPublicInput P)) EC (encVESPublicInput P) := by
    realize_ppt [EC, encVESPublicInput, encVESOpacityCaller]
  have hgrowth : PolyBounded
      (fun pair : VESOpacityCaller P × List Bool => (encProd EC encBits pair).length)
      (fun p => 4 * (encBits p.2).length + 2 * (cS * ((EC p.1).length + 1) ^ dS) + 3) := by
    growth_poly
  exact hA.run_interpret_preprocess_of_bounded_growth hprep (isPPTOn_vesOpacitySimOracle P)
    (.const []) (fun _ _ => True) (fun _ => trivial)
    (growth := fun c w => 4 * (encBits w).length + 2 * (cS * ((EC c).length + 1) ^ dS) + 3)
    hgrowth fun caller req cache _ result hres => by
      refine ⟨trivial, ?_⟩
      supp_cases hres [vesOpacitySimOracle] with ⟨⟨ρ, cache'⟩, hmemo, hres⟩
      rw [ProbComp.eval_memoize] at hmemo
      have hgro := memoize_cache_growth_le encBits encNat
        (fun _ => ProbComp.eval (P.G₀.sampleExp caller.secParam caller.groupParameters))
        req.2 cache (cS * ((EC caller).length + 1) ^ dS)
        (fun r hr => hlenS caller r hr) (ρ, cache') hmemo
      cases hreq : req.1
      · supp_cases hres [hreq, Bool.false_eq_true]
        dsimp only at hgro ⊢
        omega
      · supp_cases hres [hreq]
        dsimp only at hgro ⊢
        omega

private def vesOpacityFinishWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sigStar leftZeroWord : List Bool) (ρStar : ℕ) : List Bool :=
  let qOrd := P.G₀.order d
  let sigClean := if P.isElem₀ (d, sigStar) then sigStar else P.G₀.encode d 0
  let outWord := P.G₀.add (d, sigClean, P.G₀.smul (d, qOrd - ρStar % qOrd, leftZeroWord))
  if P.isElem₀ (d, outWord) then outWord else P.G₀.encode d 0

private theorem computableInPolyTime_vesOpacityFinishWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × ℕ =>
        vesOpacityFinishWord P x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encNat))) encBits := by
  realize_ppt [vesOpacityFinishWord]

private abbrev encVESOpacityPostIn (P : PairingGroupFamily) :
    (VESOpacityCaller P × ((List Bool × List Bool) × List (List Bool × ℕ))) ↪ List Bool :=
  encProd (encVESOpacityCaller P) (encProd encWordPair (encMemoCache encBits encNat))

private theorem isPPTOn_vesOpacityPost (P : DecodablePairingGroupFamily) :
    IsPPTOn (encVESOpacityPostIn P.toPairingGroupFamily) encBits
      (fun p => do
        let (ρStar, _) ← memoize (fun _ => P.G₀.sampleExp p.1.secParam p.1.groupParameters)
          p.2.1.1 p.2.2
        return vesOpacityFinishWord P p.1.groupParameters p.2.1.2 p.1.leftZeroWord ρStar) := by
  have _ := computableInPolyTime_vesOpacityFinishWord P
  realize_ppt [encVESOpacityPostIn, encVESOpacityCaller]

/-- `vesOpacityNoAdjToCoCDHAdversary` is uniform strict PPT for every uniform strict oracle-PPT
no-adjudication opacity adversary `A`. -/
theorem isPPT_vesOpacityNoAdjToCoCDHAdversary (P : DecodablePairingGroupFamily)
    {A : VESOpacityNoAdjAdversary P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    (vesOpacityNoAdjToCoCDHAdversary P A).IsPPT := by
  dsimp only [PrimeOrderGroupFamily.CoCDHAdversary.IsPPT]
  have _ := computableInPolyTime_mkVESOpacityCaller P.toPairingGroupFamily
  have _ := isPPTOn_vesOpacityRun P.toPairingGroupFamily hA
  have _ := isPPTOn_vesOpacityPost P
  refine (show IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits (fun x => do
      let s ← P.G₀.sampleExp x.secParam x.groupParameters
      let caller := mkVESOpacityCaller P.toPairingGroupFamily x s
      let res ← ((A caller.secParam caller.groupParameters caller.leftOneWord
        caller.adjPK₁Word caller.adjPK₂Word).runState
          (vesOpacitySimOracle P.toPairingGroupFamily caller)).run []
      let (ρStar, _) ← memoize (fun _ => P.G₀.sampleExp caller.secParam caller.groupParameters)
        res.1.1 res.2
      return vesOpacityFinishWord P caller.groupParameters res.1.2 caller.leftZeroWord ρStar) by
    realize_ppt).congr fun x => ?_
  rcases x with ⟨n, d, u₀, u₁, v₀⟩
  dsimp only [vesOpacityNoAdjToCoCDHAdversary]
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
  peel_binds s
  set caller := mkVESOpacityCaller P.toPairingGroupFamily ⟨n, d, u₀, u₁, v₀⟩ s
  have hsec : caller.secParam = n := rfl
  have hdesc : caller.groupParameters = d := rfl
  simp only [hsec, hdesc]
  peel_binds res pair
  rw [PMF.pure_map]
  exact congrArg PMF.pure
    (P.toDecodableG₀.encode_decode_getD d _ (0 : P.G₀.Carrier d)).symm

/-! ### Quantitative co-CDH bound for the no-adjudication opacity step -/

private theorem eval_blsVerify_fst (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (pk m sig : List Bool) (cache : List (List Bool × P.G₀.Carrier d)) :
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      ((P.blsNativeROMScheme n d).verify pk m sig) cache).map Prod.fst =
      (ROMSignature.oracle (P.G₀.Carrier d) m cache).bind fun ⟨h, _⟩ =>
        PMF.pure (P.isElem₀ (d, sig) &&
          decide (P.pairEncoded (d, P.G₀.encode d h, pk) =
            P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)))) := by
  simp only [DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.runWith_map,
    OracleComp.runWith_query, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

/-- Exact-uniform version of `vesOpacityNoAdjOracle`: draws blinding scalars uniformly from
`ZMod q`. -/
private noncomputable def vesOpacityIdealOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (skS skA : ZMod (P.G₀.order d)) :
    Bool × List Bool → StateT (List (List Bool × P.G₀.Carrier d)) PMF (List Bool)
  | (true, m), cache => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, cache')
  | (false, m), cache => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      let r ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      return (encodeVES P d ((toParams P d).createVES skS (skA • P.G₀.generator d) h r), cache')

/-- Exact-uniform version of `vesOpacitySimOracle` using `ZMod q` caches. -/
private noncomputable def vesOpacityIdealSimOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a b s : ZMod (P.G₀.order d)) :
    Bool × List Bool → StateT (List (List Bool × ZMod (P.G₀.order d))) PMF (List Bool)
  | (op, m), cache => do
      let (ρ, cache') ← memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) m cache
      if op then
        PMF.pure (P.G₀.encode d (b • P.G₀.generator d + ρ • P.G₀.generator d), cache')
      else
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r' =>
          let u₀ := a • P.G₀.generator d
          let v₀ := b • P.G₀.generator d
          let pkA₁ := (a + s) • P.G₀.generator d
          let ω := (ρ • u₀ + r' • pkA₁) - s • v₀
          let μ := r' • P.G₀.generator d - v₀
          (encodeVES P d ⟨ω, μ⟩, cache')

private theorem vesOpacity_ideal_create_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a b s ρ : ZMod (P.G₀.order d)) (c' : List (List Bool × P.G₀.Carrier d)) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r' =>
      (encodeVES P d ⟨(ρ • (a • P.G₀.generator d) + r' • ((a + s) • P.G₀.generator d)) -
        s • (b • P.G₀.generator d), r' • P.G₀.generator d - b • P.G₀.generator d⟩, c')) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r =>
      (encodeVES P d ((toParams P d).createVES a ((a + s) • P.G₀.generator d)
        (b • P.G₀.generator d + ρ • P.G₀.generator d) r), c') := by
  have halg (r' : ZMod (P.G₀.order d)) :
      (⟨(ρ • (a • P.G₀.generator d) + r' • ((a + s) • P.G₀.generator d)) -
        s • (b • P.G₀.generator d), r' • P.G₀.generator d - b • P.G₀.generator d⟩ :
        VES (P.G₀.Carrier d)) =
      (toParams P d).createVES a ((a + s) • P.G₀.generator d)
        (b • P.G₀.generator d + ρ • P.G₀.generator d) (r' - b) := by
    refine VES.ext ?_ (by simp [Params.createVES, toParams, sub_smul])
    simp only [Params.createVES, smul_smul, ← add_smul, ← sub_smul]
    congr 1; ring
  relabel_uniform (fun r' => r' - b) with r'
  simp only [halg]

private theorem vesOpacity_ideal_sim_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (a b s : ZMod (P.G₀.order d))
    (q : Bool × List Bool) (cache : List (List Bool × ZMod (P.G₀.order d))) :
    let rep : List (List Bool × ZMod (P.G₀.order d)) → List (List Bool × P.G₀.Carrier d) :=
      List.map fun e => (e.1, b • P.G₀.generator d + e.2 • P.G₀.generator d)
    (vesOpacityIdealSimOracle P d a b s q cache).map (fun x => (x.1, rep x.2)) =
      vesOpacityIdealOracle P d a (a + s) q (rep cache) := by
  intro rep
  let φ : ZMod (P.G₀.order d) ≃ P.G₀.Carrier d :=
    Equiv.ofBijective (fun ρ => b • P.G₀.generator d + ρ • P.G₀.generator d)
      ((Equiv.addLeft (b • P.G₀.generator d)).bijective.comp (P.G₀.smul_generator_bijective d))
  have hφ : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map φ =
      PMF.uniformOfFintype (P.G₀.Carrier d) := PMF.uniformOfFintype_map_equiv φ
  have hlook : @List.lookup _ _ instBEqOfDecidableEq q.2 (rep cache) =
      (cache.lookup q.2).map φ :=
    (List.lookup_beq_congr List.instBEq instBEqOfDecidableEq q.2 (rep cache)).symm.trans
      (List.lookup_map_snd cache φ q.2)
  rcases q with ⟨op, m⟩
  simp only [vesOpacityIdealSimOracle, vesOpacityIdealOracle, ROMSignature.oracle, Cslib.memoize]
  cases hcl : cache.lookup m with
  | some ρ =>
    have hrl : @List.lookup _ _ instBEqOfDecidableEq m (rep cache) = some (φ ρ) := by
      rw [hlook, hcl]; rfl
    cases op with
    | true =>
      simp only [hrl, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.pure_map,
        ↓reduceIte, φ]
      rfl
    | false =>
      have hφρ : φ ρ = b • P.G₀.generator d + ρ • P.G₀.generator d := rfl
      simp only [hrl, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def, hφρ]
      simpa only [← PMF.bind_pure_comp, Function.comp_def] using
        vesOpacity_ideal_create_eq P d a b s ρ (rep cache)
  | none =>
    have hrl : @List.lookup _ _ instBEqOfDecidableEq m (rep cache) = none := by
      rw [hlook, hcl]; rfl
    cases op with
    | true =>
      simp only [hrl, pmf_norm, ↓reduceIte, ← hφ, Function.comp_def, rep, List.map_cons, φ]
      rfl
    | false =>
      simp only [hrl, pmf_norm, Bool.false_eq_true, ↓reduceIte, ← hφ, PMF.map_comp,
        Function.comp_def]
      peel_binds ρ
      have hφρ : φ ρ = b • P.G₀.generator d + ρ • P.G₀.generator d := rfl
      simpa only [rep, List.map_cons, ← PMF.bind_pure_comp, Function.comp_def, hφρ] using
        vesOpacity_ideal_create_eq P d a b s ρ
          ((m, b • P.G₀.generator d + ρ • P.G₀.generator d) :: rep cache)

private theorem vesOpacityIdeal_finish_mono (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (a b : ZMod (P.G₀.order d))
    (mStar sigStar : List Bool) (cache : List (List Bool × ZMod (P.G₀.order d))) :
    let rep : List (List Bool × ZMod (P.G₀.order d)) → List (List Bool × P.G₀.Carrier d) :=
      List.map fun e => (e.1, b • P.G₀.generator d + e.2 • P.G₀.generator d)
    ((ROMSignature.oracle (P.G₀.Carrier d) mStar (rep cache)).bind fun ⟨hStar, _⟩ =>
      PMF.pure (P.isElem₀ (d, sigStar) &&
        decide (P.pairEncoded (d, P.G₀.encode d hStar, P.G₁.encode d (a • P.G₁.generator d)) =
          P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d))))) true ≤
    ((memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) mStar cache).bind
      fun ⟨ρStar, _⟩ =>
      PMF.pure (decide ((P.decode₀ d sigStar).getD 0 - ρStar • (a • P.G₀.generator d) =
        (a * b) • P.G₀.generator d))) true := by
  intro rep
  let φ : ZMod (P.G₀.order d) ≃ P.G₀.Carrier d :=
    Equiv.ofBijective (fun ρ => b • P.G₀.generator d + ρ • P.G₀.generator d)
      ((Equiv.addLeft (b • P.G₀.generator d)).bijective.comp (P.G₀.smul_generator_bijective d))
  have hlook : @List.lookup _ _ instBEqOfDecidableEq mStar (rep cache) =
      (cache.lookup mStar).map φ :=
    (List.lookup_beq_congr List.instBEq instBEqOfDecidableEq mStar (rep cache)).symm.trans
      (List.lookup_map_snd cache φ mStar)
  have hfin_win (ρStar : ZMod (P.G₀.order d)) :
      (PMF.pure (P.isElem₀ (d, sigStar) &&
        decide (P.pairEncoded (d, P.G₀.encode d (φ ρStar), P.G₁.encode d (a • P.G₁.generator d)) =
          P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d))))) true ≤
      (PMF.pure (decide ((P.decode₀ d sigStar).getD 0 - ρStar • (a • P.G₀.generator d) =
        (a * b) • P.G₀.generator d))) true := by
    simp only [PMF.pure_apply]
    split_ifs with h1 h2 h2'
    · exact le_rfl
    · exfalso
      simp only [eq_comm (a := true), Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨σ, hdec, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h1.1
      change P.G₀.Carrier d at σ
      change P.G₀.encode d σ = sigStar at hσ
      have hpair := h1.2
      rw [← hσ, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff]
        at hpair
      have hσEq : σ = a • φ ρStar :=
        (P.pair_right_generator_injective d (by simpa only [map_smul, LinearMap.smul_apply]
          using hpair)).symm
      have hsub : σ - ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d := by
        have hφρ : φ ρStar = b • P.G₀.generator d + ρStar • P.G₀.generator d := rfl
        rw [hσEq, hφρ]
        simp only [smul_add, smul_smul, mul_comm ρStar a, add_sub_cancel_right]
      exact h2 (by simp [show P.decode₀ d sigStar = some σ from hdec, hsub])
    · exact zero_le
    · exact zero_le
  simp only [ROMSignature.oracle, Cslib.memoize]
  cases hcl : cache.lookup mStar with
  | some ρStar =>
    have hrl : @List.lookup _ _ instBEqOfDecidableEq mStar (rep cache) = some (φ ρStar) := by
      rw [hlook, hcl]; rfl
    simp only [hrl, PMF.monad_pure_eq_pure, PMF.pure_bind]
    exact hfin_win ρStar
  | none =>
    have hrl : @List.lookup _ _ instBEqOfDecidableEq mStar (rep cache) = none := by
      rw [hlook, hcl]; rfl
    simp only [hrl, pmf_norm, ← PMF.uniformOfFintype_map_equiv φ, Function.comp_def]
    exact PMF.bind_apply_mono_on_support _ true fun ρStar _ => hfin_win ρStar

private theorem vesOpacityIdeal_le_idealCoCDH (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) :
    Game.succProbability (do
      let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let skA ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pkS := P.G₁.encode d (a • P.G₁.generator d)
      let pkA₁ := P.G₀.encode d (skA • P.G₀.generator d)
      let pkA₂ := P.G₁.encode d (skA • P.G₁.generator d)
      let ((mStar, sigStar), cache) ←
        ProbOracleComp.runWith (vesOpacityIdealOracle P.toPairingGroupFamily d a skA)
          (A n d pkS pkA₁ pkA₂) []
      let (hStar, _) ← ROMSignature.oracle (P.G₀.Carrier d) mStar cache
      return P.isElem₀ (d, sigStar) &&
        decide (P.pairEncoded (d, P.G₀.encode d hStar, pkS) =
          P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d)))) ≤
    Game.succProbability (do
      let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let b ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pkS := P.G₁.encode d (a • P.G₁.generator d)
      let pkA₁ := P.G₀.encode d ((a + s) • P.G₀.generator d)
      let pkA₂ := P.G₁.encode d ((a + s) • P.G₁.generator d)
      let ((mStar, sigStar), cache) ←
        ProbOracleComp.runWith (vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s)
          (A n d pkS pkA₁ pkA₂) []
      let (ρStar, _) ← memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) mStar cache
      let σ := (P.decode₀ d sigStar).getD 0
      return decide (σ - ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d)) := by
  apply Game.succProbability_mono
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_mono_on_support _ true fun a _ => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) (PMF.bind _ _)]
  refine PMF.bind_apply_mono_on_support _ true fun b _ => ?_
  have hshift : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (a + ·) =
      PMF.uniformOfFintype (ZMod (P.G₀.order d)) :=
    PMF.uniformOfFintype_map_equiv (Equiv.addLeft a)
  conv_lhs => rw [← hshift, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun s _ => ?_
  dsimp only [Function.comp_apply]
  let rep : List (List Bool × ZMod (P.G₀.order d)) → List (List Bool × P.G₀.Carrier d) :=
    List.map fun e => (e.1, b • P.G₀.generator d + e.2 • P.G₀.generator d)
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s)
    (oracle' := vesOpacityIdealOracle P.toPairingGroupFamily d a (a + s))
    (represent := rep) (vesOpacity_ideal_sim_step P.toPairingGroupFamily d a b s)
    (A n d (P.G₁.encode d (a • P.G₁.generator d))
      (P.G₀.encode d ((a + s) • P.G₀.generator d))
      (P.G₁.encode d ((a + s) • P.G₁.generator d))) []
  simp only [rep, List.map_nil] at hsim
  rw [← hsim, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, sigStar⟩, cache⟩ _ => ?_
  exact vesOpacityIdeal_finish_mono P d a b mStar sigStar cache

private theorem vesOpacityKeyGen_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo
      (do
        let (pkS, skS) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
        let ((pkA₁, pkA₂), _) ← ProbComp.eval (vesAdjKeyGenWord P n d)
        return (pkS, skS, pkA₁, pkA₂))
      (do
        let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let skA ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        return (P.G₁.encode d (a • P.G₁.generator d), P.G₁.toFamily.encScalar d a,
          P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d)))
      ((2 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hbind := (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm.bind
    fun ks _ => (closeTo_vesAdjKeyGenWord P n d).symm.map
      fun adj => (ks.1, ks.2, adj.1.1, adj.1.2)
  have hEqR :
      (P.G₁.toFamily.schnorrIdealKeyGen d).bind (fun ks =>
        (vesAdjIdealKeyGen P d).map fun adj =>
          (ks.1, ks.2, adj.1.1, adj.1.2)) =
      (do
        let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let skA ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        return (P.G₁.encode d (a • P.G₁.generator d), P.G₁.toFamily.encScalar d a,
          P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d))) := by
    simp only [PrimeOrderGroupFamily.schnorrIdealKeyGen, vesAdjIdealKeyGen,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PrimeOrderGroupFamily.Companion.toFamily,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  have hEqL :
      (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).bind (fun ks =>
        (ProbComp.eval (vesAdjKeyGenWord P n d)).map fun adj =>
          (ks.1, ks.2, adj.1.1, adj.1.2)) =
      (do
        let (pkS, skS) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
        let ((pkA₁, pkA₂), _) ← ProbComp.eval (vesAdjKeyGenWord P n d)
        return (pkS, skS, pkA₁, pkA₂)) := by
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp,
      Function.comp_def]
  rw [← hEqL, ← hEqR]
  refine hbind.mono ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div, one_add_one_eq_two]

private theorem vesOpacityOracle_step_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (a skA : ZMod (P.G₀.order d)) (q : Bool × List Bool)
    (cache : List (List Bool × P.G₀.Carrier d)) :
    CloseTo
      (vesOpacityNoAdjOracle P n d (P.G₁.toFamily.encScalar d a)
        (P.G₀.encode d (skA • P.G₀.generator d)) q cache)
      (vesOpacityIdealOracle P d a skA q cache)
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  rcases q with ⟨op, m⟩
  cases op with
  | true =>
    simp only [vesOpacityNoAdjOracle, vesOpacityIdealOracle, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    exact (CloseTo.refl _).mono zero_le
  | false =>
    simp only [vesOpacityNoAdjOracle, vesOpacityIdealOracle, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    peel_binds hc
    rw [eval_vesCreateWord_eq, PMF.bind_map]
    convert (P.G₀.closeTo_uniform_sampleExp n d).symm.map
      (fun r => (encodeVES P d
        ((toParams P d).createVES a (skA • P.G₀.generator d) hc.1 r), hc.2)) using 1
    · exact PMF.bind_pure_comp _ _
    · exact PMF.bind_pure_comp _ _

private theorem vesOpacityReal_inner_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (A : VESOpacityNoAdjAdversary P) {Q : ℕ}
    (a skA : ZMod (P.G₀.order d))
    (hQ : (A n d (P.G₁.encode d (a • P.G₁.generator d))
      (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d))).IsQueryBounded Q) :
    CloseTo
      (ProbOracleComp.runWith (vesOpacityNoAdjOracle P n d
        (P.G₁.toFamily.encScalar d a) (P.G₀.encode d (skA • P.G₀.generator d)))
        (A n d (P.G₁.encode d (a • P.G₁.generator d))
          (P.G₀.encode d (skA • P.G₀.generator d))
          (P.G₁.encode d (skA • P.G₁.generator d))) [])
      (ProbOracleComp.runWith (vesOpacityIdealOracle P d a skA)
        (A n d (P.G₁.encode d (a • P.G₁.generator d))
          (P.G₀.encode d (skA • P.G₀.generator d))
          (P.G₁.encode d (skA • P.G₁.generator d))) [])
      (((Q : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have h := ProbOracleComp.closeTo_runWith_of_isQueryBounded
    (vesOpacityOracle_step_closeTo P n d a skA) hQ []
  refine h.mono ?_
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_div (pow_ne_zero n two_ne_zero),
    ENNReal.coe_one, ENNReal.coe_natCast, mul_one_div]

private theorem vesOpacityReal_closeTo_ideal (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ a skA : ZMod (P.G₀.order d),
      (A n d (P.G₁.encode d (a • P.G₁.generator d))
        (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d))).IsQueryBounded Q) :
    Game.advantage (vesOpacityNoAdjExperiment P n d A)
      (do
        let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let skA ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let pkS := P.G₁.encode d (a • P.G₁.generator d)
        let pkA₁ := P.G₀.encode d (skA • P.G₀.generator d)
        let pkA₂ := P.G₁.encode d (skA • P.G₁.generator d)
        let ((mStar, sigStar), cache) ←
          ProbOracleComp.runWith (vesOpacityIdealOracle P.toPairingGroupFamily d a skA)
            (A n d pkS pkA₁ pkA₂) []
        let (hStar, _) ← ROMSignature.oracle (P.G₀.Carrier d) mStar cache
        return P.isElem₀ (d, sigStar) &&
          decide (P.pairEncoded (d, P.G₀.encode d hStar, pkS) =
            P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d)))) ≤
      ((Q + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  let cont (t : List Bool × List Bool × List Bool × List Bool) : Game := do
    let ((mStar, sigStar), cache) ←
      ProbOracleComp.runWith (vesOpacityNoAdjOracle P.toPairingGroupFamily n d t.2.1 t.2.2.1)
        (A n d t.1 t.2.2.1 t.2.2.2) []
    let (hStar, _) ← ROMSignature.oracle (P.G₀.Carrier d) mStar cache
    return P.isElem₀ (d, sigStar) &&
      decide (P.pairEncoded (d, P.G₀.encode d hStar, t.1) =
        P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d)))
  have hEqLeft : vesOpacityNoAdjExperiment P n d A =
      (do
        let (pkS, skS) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
        let ((pkA₁, pkA₂), _) ← ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)
        return (pkS, skS, pkA₁, pkA₂)).bind cont := by
    simp only [vesOpacityNoAdjExperiment, eval_blsVerify_fst, cont, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  rw [hEqLeft]
  game_trans using [(vesOpacityKeyGen_closeTo P.toPairingGroupFamily n d).bind_left cont,
    by simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
       peel_binds a skA
       exact (vesOpacityReal_inner_closeTo P.toPairingGroupFamily n d A a skA
         (hQ a skA)).bind_left _]
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div, Nat.cast_add, add_comm]
  norm_cast

private theorem vesOpacitySim_reply_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (a b : ZMod (P.G₀.order d)) (sN : ℕ) (op : Bool) (ρN : ℕ) (c' : List (List Bool × ℕ)) :
    let caller := mkVESOpacityCaller P ⟨n, d, a • P.G₀.generator d, a • P.G₁.generator d,
      b • P.G₀.generator d⟩ sN
    let castCache : List (List Bool × ℕ) → List (List Bool × ZMod (P.G₀.order d)) :=
      List.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d)))
    CloseTo
      ((ProbComp.eval (if op then
        pure (P.G₀.add (d, caller.rightZeroWord,
          P.G₀.smul (d, ρN, P.G₀.encode d (P.G₀.generator d))), c')
      else do
        let r' ← P.G₀.sampleExp n d
        let ω := P.G₀.add (d, P.G₀.add (d, P.G₀.smul (d, ρN, caller.leftZeroWord),
          P.G₀.smul (d, r', caller.adjPK₁Word)), caller.negShiftRightWord)
        let μ := P.G₀.add (d, P.G₀.smul (d, r', P.G₀.encode d (P.G₀.generator d)),
          caller.negRightWord)
        return (encWordPair (ω, μ), c'))).map (fun x => (x.1, castCache x.2)))
      (if op then
        PMF.pure (P.G₀.encode d (b • P.G₀.generator d +
          (ρN : ZMod (P.G₀.order d)) • P.G₀.generator d), castCache c')
      else
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r' =>
          (encodeVES P d ⟨((ρN : ZMod (P.G₀.order d)) • (a • P.G₀.generator d) +
            r' • ((a + (sN : ZMod (P.G₀.order d))) • P.G₀.generator d)) -
            (sN : ZMod (P.G₀.order d)) • (b • P.G₀.generator d),
            r' • P.G₀.generator d - b • P.G₀.generator d⟩, castCache c'))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  intro caller castCache
  have hpkA₁ : caller.adjPK₁Word = P.G₀.encode d ((a + (sN : ZMod (P.G₀.order d))) •
      P.G₀.generator d) := by
    simp only [caller, mkVESOpacityCaller, P.G₀.smul_encode, P.G₀.add_encode, add_smul]
  have hnegV : caller.negRightWord = P.G₀.encode d (-(b • P.G₀.generator d)) := by
    have hq1 : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
      have hpos : 1 ≤ P.G₀.order d := (P.G₀.prime_order d).one_lt.le
      rw [Nat.cast_sub hpos, ZMod.natCast_self, Nat.cast_one, zero_sub]
    simp only [caller, mkVESOpacityCaller, P.G₀.smul_encode, hq1, neg_one_smul]
  have hnegSV : caller.negShiftRightWord =
      P.G₀.encode d (-((sN : ZMod (P.G₀.order d)) • (b • P.G₀.generator d))) := by
    simp only [caller, mkVESOpacityCaller, P.G₀.smul_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul]
  cases op with
  | true =>
    simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_map, caller, mkVESOpacityCaller,
      P.G₀.smul_encode, P.G₀.add_encode]
    exact (CloseTo.refl _).mono zero_le
  | false =>
    rw [hpkA₁, hnegV, hnegSV]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map, caller, mkVESOpacityCaller, P.G₀.smul_encode, P.G₀.add_encode,
      ← sub_eq_add_neg, encodeVES]
    convert (P.G₀.closeTo_uniform_sampleExp n d).symm.map (fun r' =>
      (encWordPair (P.G₀.encode d (((ρN : ZMod (P.G₀.order d)) • (a • P.G₀.generator d) +
        r' • ((a + (sN : ZMod (P.G₀.order d))) • P.G₀.generator d)) -
        (sN : ZMod (P.G₀.order d)) • (b • P.G₀.generator d)),
        P.G₀.encode d (r' • P.G₀.generator d - b • P.G₀.generator d)), castCache c')) using 1
    rw [PMF.map_comp]
    exact PMF.bind_pure_comp _ _

private theorem memoize_sampleExp_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (m : List Bool) (cache : List (List Bool × ℕ)) :
    let castCache : List (List Bool × ℕ) → List (List Bool × ZMod (P.G₀.order d)) :=
      List.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d)))
    CloseTo
      ((ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) m cache)).map
        fun x => ((x.1 : ZMod (P.G₀.order d)), castCache x.2))
      (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) m (castCache cache))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  intro castCache
  rw [ProbComp.eval_memoize]
  have hlook : (castCache cache).lookup m = (cache.lookup m).map Nat.cast :=
    List.lookup_map_snd cache Nat.cast m
  simp only [Cslib.memoize]
  cases hcl : cache.lookup m with
  | some ρ =>
    have hrl : (castCache cache).lookup m = some (ρ : ZMod (P.G₀.order d)) := by
      rw [hlook, hcl]; rfl
    simp only [hrl, PMF.monad_pure_eq_pure, PMF.pure_map]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    have hrl : (castCache cache).lookup m = none := by rw [hlook, hcl]; rfl
    simp only [hrl]
    convert (P.G₀.closeTo_uniform_sampleExp n d).symm.map
      (fun ρ => (ρ, (m, ρ) :: castCache cache)) using 1
    · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
        PMF.map_comp, castCache, List.map_cons]
      exact PMF.bind_pure_comp _ _
    · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      exact (PMF.bind_pure_comp _ _).symm

private theorem vesOpacitySim_step_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (a b : ZMod (P.G₀.order d)) (sN : ℕ) (q : Bool × List Bool)
    (cache : List (List Bool × ℕ)) :
    let caller := mkVESOpacityCaller P ⟨n, d, a • P.G₀.generator d, a • P.G₁.generator d,
      b • P.G₀.generator d⟩ sN
    let castCache : List (List Bool × ℕ) → List (List Bool × ZMod (P.G₀.order d)) :=
      List.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d)))
    CloseTo
      ((ProbComp.eval (vesOpacitySimOracle P caller q cache)).map (fun x => (x.1, castCache x.2)))
      (vesOpacityIdealSimOracle P d a b (sN : ZMod (P.G₀.order d)) q (castCache cache))
      ((2 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  intro caller castCache
  rcases q with ⟨op, m⟩
  dsimp only [vesOpacitySimOracle, vesOpacityIdealSimOracle]
  simp only [ProbComp.eval_bind, PMF.map_bind, PMF.monad_bind_eq_bind]
  let idealCont (x : ZMod (P.G₀.order d) × List (List Bool × ZMod (P.G₀.order d))) :=
    if op then
      PMF.pure (P.G₀.encode d (b • P.G₀.generator d + x.1 • P.G₀.generator d), x.2)
    else
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r' =>
        (encodeVES P d ⟨(x.1 • (a • P.G₀.generator d) +
          r' • ((a + (sN : ZMod (P.G₀.order d))) • P.G₀.generator d)) -
          (sN : ZMod (P.G₀.order d)) • (b • P.G₀.generator d),
          r' • P.G₀.generator d - b • P.G₀.generator d⟩, x.2)
  have h1 : CloseTo
      ((ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) m cache)).bind fun x =>
        (ProbComp.eval (if op then
          pure (P.G₀.add (d, caller.rightZeroWord,
            P.G₀.smul (d, x.1, P.G₀.encode d (P.G₀.generator d))), x.2)
        else do
          let r' ← P.G₀.sampleExp n d
          let ω := P.G₀.add (d, P.G₀.add (d, P.G₀.smul (d, x.1, caller.leftZeroWord),
            P.G₀.smul (d, r', caller.adjPK₁Word)), caller.negShiftRightWord)
          let μ := P.G₀.add (d, P.G₀.smul (d, r', P.G₀.encode d (P.G₀.generator d)),
            caller.negRightWord)
          return (encWordPair (ω, μ), x.2))).map fun y => (y.1, castCache y.2))
      ((ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) m cache)).bind fun x =>
        idealCont ((x.1 : ZMod (P.G₀.order d)), castCache x.2))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) :=
    CloseTo.bind_right _ fun ⟨ρN, c'⟩ _ => vesOpacitySim_reply_closeTo P n d a b sN op ρN c'
  have h2 := (memoize_sampleExp_closeTo P n d m cache).bind_left idealCont
  rw [PMF.bind_map] at h2
  refine (h1.trans h2).mono ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div, one_add_one_eq_two]

private theorem vesOpacityCoCDH_perS_closeTo (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ a skA : ZMod (P.G₀.order d),
      (A n d (P.G₁.encode d (a • P.G₁.generator d))
        (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d))).IsQueryBounded Q)
    (a b : ZMod (P.G₀.order d)) (sN : ℕ) :
    let caller := mkVESOpacityCaller P.toPairingGroupFamily
      ⟨n, d, a • P.G₀.generator d, a • P.G₁.generator d, b • P.G₀.generator d⟩ sN
    let s : ZMod (P.G₀.order d) := (sN : ZMod (P.G₀.order d))
    CloseTo
      ((ProbComp.eval (((A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word).runState
          (vesOpacitySimOracle P.toPairingGroupFamily caller)).run [])).bind fun res =>
        (ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) res.1.1 res.2)).bind fun ⟨ρStar, _⟩ =>
          PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
            (ρStar : ZMod (P.G₀.order d)) • (a • P.G₀.generator d) =
            (a * b) • P.G₀.generator d)))
      ((ProbOracleComp.runWith (vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s)
          (A n d (P.G₁.encode d (a • P.G₁.generator d))
            (P.G₀.encode d ((a + s) • P.G₀.generator d))
            (P.G₁.encode d ((a + s) • P.G₁.generator d))) []).bind fun res =>
        (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) res.1.1 res.2).bind
          fun ⟨ρStar, _⟩ =>
          PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
            ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d)))
      (((2 * Q + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  intro caller s
  let castCache : List (List Bool × ℕ) → List (List Bool × ZMod (P.G₀.order d)) :=
    List.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d)))
  have hpk1 : caller.adjPK₁Word = P.G₀.encode d ((a + s) • P.G₀.generator d) := by
    simp only [caller, mkVESOpacityCaller, s, P.G₀.smul_encode, P.G₀.add_encode, add_smul]
  have hpk2 : caller.adjPK₂Word = P.G₁.encode d ((a + s) • P.G₁.generator d) := by
    simp only [caller, mkVESOpacityCaller, s, P.G₁.smul_encode, P.G₁.add_encode, add_smul]
  have hQcall :
      (A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word).IsQueryBounded Q := by
    rw [hpk1, hpk2]
    exact hQ a (a + s)
  have hrunC := ProbOracleComp.closeTo_runWith_map_of_isQueryBounded
    (fun q st => ProbComp.eval (vesOpacitySimOracle P.toPairingGroupFamily caller q st))
    (vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s) castCache
    ((2 : ℝ≥0) / 2 ^ n : ℝ≥0) (vesOpacitySim_step_closeTo P.toPairingGroupFamily n d a b sN)
    hQcall []
  rw [ProbOracleComp.eval_runState]
  let post (res : (List Bool × List Bool) × List (List Bool × ZMod (P.G₀.order d))) : Game :=
    (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) res.1.1 res.2).bind
      fun ⟨ρStar, _⟩ => PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
        ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d))
  have h1 : CloseTo
      ((ProbOracleComp.runWith
        (fun q st => ProbComp.eval (vesOpacitySimOracle P.toPairingGroupFamily caller q st))
        (A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word) []).bind fun res =>
        (ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) res.1.1 res.2)).bind fun ⟨ρStar, _⟩ =>
          PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
            (ρStar : ZMod (P.G₀.order d)) • (a • P.G₀.generator d) =
            (a * b) • P.G₀.generator d)))
      (((ProbOracleComp.runWith
        (fun q st => ProbComp.eval (vesOpacitySimOracle P.toPairingGroupFamily caller q st))
        (A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word) []).map
          fun x => (x.1, castCache x.2)).bind post)
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    rw [PMF.bind_map]
    peel_binds res
    have hmem := (memoize_sampleExp_closeTo P.toPairingGroupFamily n d res.1.1 res.2).bind_left
      fun ⟨ρStar, _⟩ => PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
        ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d))
    simpa only [post, PMF.bind_map, Function.comp_def] using hmem
  have h2 := hrunC.bind_left post
  have h12 := h1.trans h2
  have hnil : castCache [] = [] := rfl
  rw [hnil] at h12
  conv at h12 => arg 2; rw [hpk1, hpk2]
  refine h12.mono ?_
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_div (pow_ne_zero n two_ne_zero),
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ← mul_div_assoc, ← ENNReal.add_div]
  norm_cast
  ring_nf
  exact le_rfl

private theorem vesOpacityCoCDH_closeTo_ideal (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ a skA : ZMod (P.G₀.order d),
      (A n d (P.G₁.encode d (a • P.G₁.generator d))
        (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d))).IsQueryBounded Q) :
    Game.advantage
      (ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (vesOpacityNoAdjToCoCDHAdversary P A n d)))
      (do
        let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let b ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let pkS := P.G₁.encode d (a • P.G₁.generator d)
        let pkA₁ := P.G₀.encode d ((a + s) • P.G₀.generator d)
        let pkA₂ := P.G₁.encode d ((a + s) • P.G₁.generator d)
        let ((mStar, sigStar), cache) ←
          ProbOracleComp.runWith (vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s)
            (A n d pkS pkA₁ pkA₂) []
        let (ρStar, _) ← memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) mStar cache
        let σ := (P.decode₀ d sigStar).getD 0
        return decide (σ - ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d)) ≤
      ((2 * Q + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
  have hdecEq (a : ZMod (P.G₀.order d)) (sigStar : List Bool) (ρN : ℕ) :
      (P.decode₀ d (P.G₀.add (d, if P.isElem₀ (d, sigStar) then sigStar else P.G₀.encode d 0,
        P.G₀.smul (d, P.G₀.order d - ρN % P.G₀.order d,
          P.G₀.encode d (a • P.G₀.generator d))))).getD 0 =
      (P.decode₀ d sigStar).getD 0 - (ρN : ZMod (P.G₀.order d)) • (a • P.G₀.generator d) := by
    have hclean : (if P.isElem₀ (d, sigStar) then sigStar else P.G₀.encode d 0) =
        P.G₀.encode d ((P.decode₀ d sigStar).getD (0 : P.G₀.Carrier d)) :=
      (P.toDecodableG₀.encode_decode_getD d sigStar (0 : P.G₀.Carrier d)).symm
    rw [hclean, P.G₀.smul_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul, P.G₀.add_encode,
      ← sub_eq_add_neg, P.decode₀_encode, Option.getD_some]
  refine Game.closeTo_iff_advantage_le.mp ?_
  dsimp only [coCdhExperiment, vesOpacityNoAdjToCoCDHAdversary]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds a b
  have hclean :
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun sN =>
        let caller := mkVESOpacityCaller P.toPairingGroupFamily
          ⟨n, d, a • P.G₀.generator d, a • P.G₁.generator d, b • P.G₀.generator d⟩ sN
        (ProbComp.eval (((A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word).runState
            (vesOpacitySimOracle P.toPairingGroupFamily caller)).run [])).bind fun res =>
          (ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) res.1.1 res.2)).bind
            fun ⟨ρStar, _⟩ =>
            PMF.pure (decide ((P.decode₀ d (P.G₀.add (d,
              if P.isElem₀ (d, res.1.2) then res.1.2 else P.G₀.encode d 0,
              P.G₀.smul (d, P.G₀.order d - ρStar % P.G₀.order d, caller.leftZeroWord)))).getD 0 =
              (a * b) • P.G₀.generator d))) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun sN =>
        let caller := mkVESOpacityCaller P.toPairingGroupFamily
          ⟨n, d, a • P.G₀.generator d, a • P.G₁.generator d, b • P.G₀.generator d⟩ sN
        (ProbComp.eval (((A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word).runState
            (vesOpacitySimOracle P.toPairingGroupFamily caller)).run [])).bind fun res =>
          (ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) res.1.1 res.2)).bind
            fun ⟨ρStar, _⟩ =>
            PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
              (ρStar : ZMod (P.G₀.order d)) • (a • P.G₀.generator d) =
              (a * b) • P.G₀.generator d))) := by
    peel_binds sN res ρ
    simp only [mkVESOpacityCaller, hdecEq a res.1.2 ρ.1]
  rw [hclean]
  have hstep1 := CloseTo.bind_right (ProbComp.eval (P.G₀.sampleExp n d)) fun sN _ =>
    vesOpacityCoCDH_perS_closeTo P n d A hQ a b sN
  have hstep2 := (P.G₀.closeTo_uniform_sampleExp n d).symm.bind_left fun s =>
    (ProbOracleComp.runWith (vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s)
        (A n d (P.G₁.encode d (a • P.G₁.generator d))
          (P.G₀.encode d ((a + s) • P.G₀.generator d))
          (P.G₁.encode d ((a + s) • P.G₁.generator d))) []).bind fun res =>
      (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) res.1.1 res.2).bind
        fun ⟨ρStar, _⟩ =>
        PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
          ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d))
  rw [PMF.bind_map] at hstep2
  refine (hstep1.trans hstep2).mono ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div]
  norm_cast

/-- **Concrete co-CDH bound for the no-adjudication chosen-VES opacity step**: in this
restricted no-adjudication game (`vesOpacityNoAdjGame`), if `A` makes at most `Q` oracle queries
on every canonical key tuple for `d ∈ (setup n).support`, then its success probability is at most
the co-CDH success probability of `vesOpacityNoAdjToCoCDHAdversary P A` plus `(3 * Q + 4) / 2 ^ n`
(unit loss factor `1` within the restricted game, not full BGLS Theorem 4.5). -/
theorem succProbability_vesOpacityNoAdjGame_le_coCdh (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) (n Q : ℕ)
    (hQ : ∀ d ∈ (setup n).support, ∀ a skA : ZMod (P.G₀.order d),
      (A n d (P.G₁.encode d (a • P.G₁.generator d))
        (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d))).IsQueryBounded Q) :
    Game.succProbability (vesOpacityNoAdjGame P setup A n) ≤
      Game.succProbability (P.G₀.coCdhGame P.G₁ setup
        (vesOpacityNoAdjToCoCDHAdversary P A) n) +
        ((3 * Q + 4 : ℕ) : ℝ≥0) / 2 ^ n := by
  have hperD (d : P.G₀.Desc) (hd : d ∈ (setup n).support) :
      Game.succProbability (vesOpacityNoAdjExperiment P n d A) ≤
        Game.succProbability (ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
          (P.G₁.generator d) (vesOpacityNoAdjToCoCDHAdversary P A n d))) +
          ((3 * Q + 4 : ℕ) : ℝ≥0) / 2 ^ n := by
    have h1 := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (vesOpacityReal_closeTo_ideal P n d A (hQ d hd)))
    have h2 := NNReal.coe_le_coe.mpr (vesOpacityIdeal_le_idealCoCDH P n d A)
    have h3 := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr ((Game.advantage_comm _ _).trans_le
        (vesOpacityCoCDH_closeTo_ideal P n d A (hQ d hd))))
    have hdiv : ((Q : ℝ) + 2) / 2 ^ n + (2 * (Q : ℝ) + 2) / 2 ^ n =
        (3 * (Q : ℝ) + 4) / 2 ^ n := by ring
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 h3 ⊢
    linarith
  have henn :
      (vesOpacityNoAdjGame P setup A n) true ≤
        (P.G₀.coCdhGame P.G₁ setup (vesOpacityNoAdjToCoCDHAdversary P A) n) true +
          (((3 * Q + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    simp only [vesOpacityNoAdjGame, PrimeOrderGroupFamily.coCdhGame, Game.withSetup,
      PMF.bind_apply]
    calc ∑' d, setup n d * vesOpacityNoAdjExperiment P n d A true
        ≤ ∑' d, setup n d * ((ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
            (P.G₁.generator d) (vesOpacityNoAdjToCoCDHAdversary P A n d))) true +
            (((3 * Q + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0)) := by
          refine tsum_le_tsum fun d => ?_
          by_cases hd : setup n d = 0
          · simp [hd]
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hle := hperD d ((PMF.mem_support_iff (setup n) d).mpr hd)
            rw [← ENNReal.coe_le_coe, ENNReal.coe_add] at hle
            simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hle
      _ = ∑' d, (setup n d * (ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
            (P.G₁.generator d) (vesOpacityNoAdjToCoCDHAdversary P A n d))) true +
            setup n d * (((3 * Q + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0)) := by
          congr 1; funext d; rw [mul_add]
      _ = (∑' d, setup n d * (ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
            (P.G₁.generator d) (vesOpacityNoAdjToCoCDHAdversary P A n d))) true) +
          (∑' d, setup n d * (((3 * Q + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0)) := tsum_add
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add]
  simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using henn

/-- **Intermediate no-adjudication step toward BGLS VES opacity from co-CDH**: for any setup law
`setup : ℕ → PMF P.G₀.Desc` whose supported descriptions have polynomially bounded encoding
lengths, `P.G₀.CoCDH P.G₁ setup` implies `VESOpaqueNoAdj P setup`.

This is an intermediate step toward Boneh–Gentry–Lynn–Shacham (*Aggregate and Verifiably Encrypted
Signatures from Bilinear Maps*, full version `aggreg.pdf`, Section 4.1, Definition 4.2, pp. 14–16,
and Section 4, Theorem 4.5), **not** full BGLS Theorem 4.5: `VESOpaqueNoAdj` grants the adversary
only `H` and
`CreateVES` with **no adjudication oracle** `Adjudicate` (leaving full-adjudication opacity open
under `#5293`). The unit loss factor in `succProbability_vesOpacityNoAdjGame_le_coCdh` holds for
this restricted no-adjudication game and does not improve on Theorem 4.5's `e(q_A + 1)`
adjudication-oracle reduction loss. Like `VESUnforgeable`, this formalizes the Type-3 asymmetric
pairing variant with a matched adjudicator public-key pair (`VerifiablyEncryptedSig`). -/
theorem CoCDH.vesOpaqueNoAdj (P : DecodablePairingGroupFamily)
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    (hCoCDH : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    VESOpaqueNoAdj P setup := by
  intro A hA
  obtain ⟨cD, kD, hdescLen⟩ := hsetup
  obtain ⟨c₀, k₀, hlen₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨t, ht, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hA
  obtain ⟨cT, kT, htle⟩ := ht.exists_le
  let L0 (n : ℕ) := cD * (n + 1) ^ kD
  let L (n : ℕ) := 2 * n + 2 * L0 n + 2 * (c₁ * (L0 n + 1) ^ k₁) +
    2 * (c₀ * (L0 n + 1) ^ k₀) + c₁ * (L0 n + 1) ^ k₁ + 16
  let Q (n : ℕ) := cT * (L n + 1) ^ kT
  have hbreak := hCoCDH (vesOpacityNoAdjToCoCDHAdversary P A)
    (isPPT_vesOpacityNoAdjToCoCDHAdversary P hA)
  negligible using fun n =>
    succProbability_vesOpacityNoAdjGame_le_coCdh P setup A n (Q n) fun d hd a skA => by
      have hdL : (P.G₀.encDesc d).length ≤ L0 n := hdescLen n d hd
      have h1 : (P.G₁.encode d (a • P.G₁.generator d)).length ≤ c₁ * (L0 n + 1) ^ k₁ :=
        (hlen₁ d _).trans (by gcongr)
      have h2 : (P.G₀.encode d (skA • P.G₀.generator d)).length ≤ c₀ * (L0 n + 1) ^ k₀ :=
        (hlen₀ d _).trans (by gcongr)
      have h3 : (P.G₁.encode d (skA • P.G₁.generator d)).length ≤ c₁ * (L0 n + 1) ^ k₁ :=
        (hlen₁ d _).trans (by gcongr)
      refine (hcomp.isQueryBounded ⟨n, d, P.G₁.encode d (a • P.G₁.generator d),
        P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d)⟩).mono ?_
      refine (htle _).trans ?_
      dsimp only [Q, L]
      gcongr
      enc_len [encVESPublicInput_apply]

end Cslib.Crypto.VerifiablyEncryptedSig
