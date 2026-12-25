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
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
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
   p. 11, and Section 4.4, Theorem 4.5, pp. 14-17), **not** full BGLS Theorem 4.5. Adversaries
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
  Bilinear Maps*, EUROCRYPT 2003 (authors' full version `aggreg.pdf`, Section 4.1: Definition 4.1
  and Definition 4.2, p. 11; Section 4.4: Theorem 4.4, pp. 13-14, and Theorem 4.5, pp. 14-17). No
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
@[expose] def vesAdjudicateReplyWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkS pkA₂ skA hWord payload : List Bool) : List Bool :=
  let p := vesPairDecoder.decode payload
  if encWordPair p = payload ∧ vesVerifyWord P d pkS pkA₂ hWord p.2 = true then
    encWordPair ([true], vesAdjudicateWord P.toPairingGroupFamily d skA p.2)
  else
    []

/-- Stateful oracle for the adaptive VES unforgeability game, maintaining `(hashCache, created)`
where `hashCache` is the shared lazy random-oracle cache and `created` logs messages queried to
`createVES`. -/
@[expose] noncomputable def vesUnforgeOracle (P : BiDecodablePairingGroupFamily) (n : ℕ)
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
@[expose] noncomputable def vesUnforgeGame (P : BiDecodablePairingGroupFamily)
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
@[expose] def VESUnforgeable (P : BiDecodablePairingGroupFamily)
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
private noncomputable def vesToBlsHandler (P : BiDecodablePairingGroupFamily) (cL kL : ℕ)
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
noncomputable def vesToBlsForger (P : BiDecodablePairingGroupFamily)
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

/-- `vesToBlsForger` is uniform strict oracle-PPT whenever `description` is computable in
polynomial time from unary `n` and `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_vesToBlsForger (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (cL kL : ℕ) {A : VESForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPT encWordPair (vesToBlsForger P description cL kL A) := by
  dsimp only [VESForger.IsOraclePPT] at hA
  have hcap : ComputableInPolyTime (vesReplyCap P.toPairingGroupFamily cL kL) P.G₀.encDesc
      encUnary := by realize_ppt [vesReplyCap]
  have hver := computableInPolyTime_vesVerifyWord P
  have hadj := computableInPolyTime_vesAdjudicateWord P.toPairingGroupFamily
  have hkey := isPPTOn_vesAdjKeyGenWord P.toPairingGroupFamily
  have henc : ComputableInPolyTime encWordPair encWordPair encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have hhand : IsOraclePPTOn (encProd (encVESToBLSCaller P.toPairingGroupFamily)
      (encProd (encFinEnum VESOracleOp) encBits)) encBits
      (fun p => vesToBlsHandler P cL kL p.1 p.2) := by
    realize_oracle_ppt [vesToBlsHandler, vesAdjudicateReplyWord]
  realize_oracle_ppt [vesToBlsForger]

private theorem vesToBls_step_sim (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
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
  have hsk : (ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α := by
    simp [PrimeOrderGroupFamily.encScalar]
  rcases q with ⟨_ | _ | _, word⟩ <;>
    simp only [vesToBlsHandler, vesUnforgeOracle, vesCreateWord,
      PairingGroupFamily.blsLoggedWordHandler, runWith_norm, pmf_norm] <;>
    peel_binds hc
  · simp [List.take_of_length_le (hlen hc.1)]
  · simp [P.G₀.smul_encode, hsk, List.take_of_length_le (hlen (α • hc.1))]
  · simp [List.take_of_length_le (hlen hc.1)]

/-- **Concrete zero-loss reduction from VES unforgeability to native BLS EUF-CMA**: for any
`cL, kL` bounding `(P.G₀.encode (description n) x).length`, `vesUnforgeGame` wins with probability
at most `wordEufCmaGame` of `vesToBlsForger` against `P.blsNativeROMScheme`. -/
theorem succProbability_vesUnforgeGame_le_bls (P : BiDecodablePairingGroupFamily)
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
  simp only [vesUnforgeGame, wordEufCmaGame, worldGame, eval_world_worldRealize, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  rw [P.runWith_runLogged_routeWord_blsNativeROMScheme n d α]
  simp only [vesToBlsForger, PrimeOrderGroupFamily.Companion.toFamily, runWith_norm, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun adjKeys hadj => ?_
  supp_cases hadj [eval_vesAdjKeyGenWord] with ⟨skA, -, rfl⟩
  dsimp only
  have hsim := ProbOracleComp.runWith_map_state _ _
    (fun s : List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d) =>
      (s.2, s.1.map Prod.fst))
    (vesToBls_step_sim P n d hlen α (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encScalar d skA))
    (A n d (P.G₁.encode d (α • P.G₁.generator d)) (P.G₀.encode d (skA • P.G₀.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d))) ([], [])
  simp only [List.map_nil] at hsim
  rw [← hsim, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, vesStar⟩, ⟨pairs, cache⟩⟩ _ => ?_
  simp only [DecodablePairingGroupFamily.blsNativeROMScheme, interp_norm, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨hStar, _⟩ _ => ?_
  rcases h1 : vesVerifyWord P d (P.G₁.encode d (α • P.G₁.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d hStar) vesStar &&
      !(pairs.map Prod.fst).contains mStar with _ | _
  · simp [PMF.pure_apply]
  · obtain ⟨hv, hnc⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨helem, hpair⟩ := blsVerify_vesAdjudicateWord_of_vesVerifyWord P d hv
    dsimp only [d] at helem hpair
    simp [PMF.pure_apply, helem, hpair, by simpa using hnc]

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
3. **Type-3 pairing variant:** uses an asymmetric `BiDecodablePairingGroupFamily` with a matched
   adjudicator public-key pair `(pkA₁, pkA₂)` (`Params.AdjudicatorKeyValid`; see
   `CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig`) instead of a Type-2 pairing with an
   isomorphism `ψ : G₂ → G₁`. -/
theorem CoCDH.vesUnforgeable (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    VESUnforgeable P description := by
  have hEuf := PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme
    P.toDecodablePairingGroupFamily hCoCDH
    (polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le))
  obtain ⟨cL, kL, hlen⟩ := P.G₀.exists_length_encode_le
  intro A hA
  have hneg := hEuf.negligible _ (isOraclePPT_vesToBlsForger P hdesc cL kL hA)
  negligible using fun n => succProbability_vesUnforgeGame_le_bls P description cL kL A n (hlen _)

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
Definition 4.2, p. 11, and Section 4.4, Theorem 4.5, pp. 14-17), **not** full BGLS opacity: every
uniform strict oracle-PPT adversary given only `H` and `CreateVES` (with **no adjudication
oracle** `Adjudicate`) has negligible probability of winning `vesOpacityNoAdjGame`.
Full-adjudication opacity remains open under `#5293`. -/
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

private noncomputable def vesOpacitySimReply (P : PairingGroupFamily)
    (caller : VESOpacityCaller P) (op : Bool) (ρ : ℕ) (c' : List (List Bool × ℕ)) :
    ProbComp (List Bool × List (List Bool × ℕ)) :=
  let d := caller.groupParameters
  if op then
    return (P.G₀.add (d, caller.rightZeroWord,
      P.G₀.smul (d, ρ, P.G₀.encode d (P.G₀.generator d))), c')
  else do
    let r' ← P.G₀.sampleExp caller.secParam d
    let ω := P.G₀.add (d,
      P.G₀.add (d, P.G₀.smul (d, ρ, caller.leftZeroWord),
        P.G₀.smul (d, r', caller.adjPK₁Word)),
      caller.negShiftRightWord)
    let μ := P.G₀.add (d, P.G₀.smul (d, r', P.G₀.encode d (P.G₀.generator d)),
      caller.negRightWord)
    return (encWordPair (ω, μ), c')

/-- Stateful PPT oracle simulating `H(m) = v₀ + ρ • g₀` and
`CreateVES(m) = (ρ • u₀ + r' • pkA₁ - s • v₀, r' • g₀ - v₀)` against a co-CDH challenge. -/
private noncomputable def vesOpacitySimOracle (P : PairingGroupFamily) (caller : VESOpacityCaller P)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ)) :
    ProbComp (List Bool × List (List Bool × ℕ)) := do
  let (ρ, cache') ← memoize (fun _ => P.G₀.sampleExp caller.secParam caller.groupParameters)
    req.2 cache
  vesOpacitySimReply P caller req.1 ρ cache'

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

private theorem isPPTOn_vesOpacityRun (P : PairingGroupFamily)
    {A : VESOpacityNoAdjAdversary P} (hA : A.IsOraclePPT) :
    IsPPTOn (encVESOpacityCaller P) (encProd encWordPair (encMemoCache encBits encNat))
      (fun caller => ((A caller.secParam caller.groupParameters caller.leftOneWord
        caller.adjPK₁Word caller.adjPK₂Word).runState (vesOpacitySimOracle P caller)).run []) := by
  let EC := encVESOpacityCaller P
  obtain ⟨cS, dS, hlenS⟩ := (P.G₀.isPPTOn_sampleExp
    (encVESOpacityCaller_secParam_polyTime P ComputableInPolyTime.id')
    (encVESOpacityCaller_groupParameters_polyTime P ComputableInPolyTime.id')).length_le
  have hsim : IsPPTOn (encHandlerCall EC (encFinEnum Bool) (encMemoCache encBits encNat))
      (encProd encBits (encMemoCache encBits encNat))
      (fun p => vesOpacitySimOracle P p.1 p.2.1 p.2.2) := by
    realize_ppt [vesOpacitySimOracle, vesOpacitySimReply, EC, encVESOpacityCaller]
  exact hA.run_interpret_preprocess_of_bounded_growth
    (prepare := fun c : VESOpacityCaller P =>
      ⟨c.secParam, c.groupParameters, c.leftOneWord, c.adjPK₁Word, c.adjPK₂Word⟩)
    (by realize_ppt [EC, encVESPublicInput, encVESOpacityCaller]) hsim
    (.const []) (fun _ _ => True) (fun _ => trivial)
    (growth := fun c w => 4 * (encBits w).length + 2 * (cS * ((EC c).length + 1) ^ dS) + 3)
    (by growth_poly) fun caller req cache _ result hres => by
      refine ⟨trivial, ?_⟩
      supp_cases hres [vesOpacitySimOracle] with ⟨⟨ρ, cache'⟩, hmemo, hres⟩
      have hgro := memoize_cache_growth_le encBits encNat
        (fun _ => ProbComp.eval (P.G₀.sampleExp caller.secParam caller.groupParameters))
        req.2 cache (cS * ((EC caller).length + 1) ^ dS)
        (hlenS caller) (ρ, cache') (by rwa [← ProbComp.eval_memoize])
      cases hreq : req.1 <;> supp_cases hres [vesOpacitySimReply, hreq, Bool.false_eq_true] <;>
        exact hgro.trans_eq (by omega)

private def vesOpacityFinishWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sigStar leftZeroWord : List Bool) (ρStar : ℕ) : List Bool :=
  let qOrd := P.G₀.order d
  let sigClean := if P.isElem₀ (d, sigStar) then sigStar else P.G₀.encode d 0
  let outWord := P.G₀.add (d, sigClean, P.G₀.smul (d, qOrd - ρStar % qOrd, leftZeroWord))
  if P.isElem₀ (d, outWord) then outWord else P.G₀.encode d 0

/-- `vesOpacityNoAdjToCoCDHAdversary` is uniform strict PPT for every uniform strict oracle-PPT
no-adjudication opacity adversary `A`. -/
theorem isPPT_vesOpacityNoAdjToCoCDHAdversary (P : DecodablePairingGroupFamily)
    {A : VESOpacityNoAdjAdversary P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    (vesOpacityNoAdjToCoCDHAdversary P A).IsPPT := by
  dsimp only [PrimeOrderGroupFamily.CoCDHAdversary.IsPPT]
  have hrun := isPPTOn_vesOpacityRun P.toPairingGroupFamily hA
  refine (show IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits (fun x => do
      let s ← P.G₀.sampleExp x.secParam x.groupParameters
      let caller := mkVESOpacityCaller P.toPairingGroupFamily x s
      let res ← ((A caller.secParam caller.groupParameters caller.leftOneWord
        caller.adjPK₁Word caller.adjPK₂Word).runState
          (vesOpacitySimOracle P.toPairingGroupFamily caller)).run []
      let (ρStar, _) ← memoize (fun _ => P.G₀.sampleExp caller.secParam caller.groupParameters)
        res.1.1 res.2
      return vesOpacityFinishWord P caller.groupParameters res.1.2 caller.leftZeroWord ρStar) by
    have hmk : ComputableInPolyTime
        (fun p : P.G₀.CoCDHInput P.G₁ × ℕ => mkVESOpacityCaller P.toPairingGroupFamily p.1 p.2)
        (encProd (P.G₀.encCoCDHInput P.G₁) encNat)
        (encVESOpacityCaller P.toPairingGroupFamily) := by
      realize_ppt [mkVESOpacityCaller]
    have hpost : IsPPTOn (encProd (encVESOpacityCaller P.toPairingGroupFamily)
        (encProd encWordPair (encMemoCache encBits encNat))) encBits
        (fun p => do
          let (ρStar, _) ← memoize (fun _ => P.G₀.sampleExp p.1.secParam p.1.groupParameters)
            p.2.1.1 p.2.2
          return vesOpacityFinishWord P p.1.groupParameters p.2.1.2 p.1.leftZeroWord ρStar) := by
      realize_ppt [vesOpacityFinishWord, encVESOpacityCaller]
    realize_ppt).congr fun ⟨n, d, u₀, u₁, v₀⟩ => ?_
  dsimp only [vesOpacityNoAdjToCoCDHAdversary, mkVESOpacityCaller]
  simp only [pmf_norm]
  peel_binds s res pair
  exact congrArg PMF.pure (P.toDecodableG₀.encode_decode_getD d _ (0 : P.G₀.Carrier d)).symm

/-! ### Quantitative co-CDH bound for the no-adjudication opacity step -/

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

private noncomputable def vesOpacityIdealSimReply (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a b s : ZMod (P.G₀.order d)) (op : Bool) (ρ : ZMod (P.G₀.order d))
    (c' : List (List Bool × ZMod (P.G₀.order d))) :
    PMF (List Bool × List (List Bool × ZMod (P.G₀.order d))) :=
  if op then
    PMF.pure (P.G₀.encode d (b • P.G₀.generator d + ρ • P.G₀.generator d), c')
  else
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun r' =>
      let u₀ := a • P.G₀.generator d
      let v₀ := b • P.G₀.generator d
      let pkA₁ := (a + s) • P.G₀.generator d
      (encodeVES P d ⟨(ρ • u₀ + r' • pkA₁) - s • v₀, r' • P.G₀.generator d - v₀⟩, c')

/-- Exact-uniform version of `vesOpacitySimOracle` using `ZMod q` caches. -/
private noncomputable def vesOpacityIdealSimOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a b s : ZMod (P.G₀.order d)) :
    Bool × List Bool → StateT (List (List Bool × ZMod (P.G₀.order d))) PMF (List Bool)
  | (op, m), cache => do
      let (ρ, cache') ← memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) m cache
      vesOpacityIdealSimReply P d a b s op ρ cache'

private noncomputable def vesOpacityIdealGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) : Game := do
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
      P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d)))

private noncomputable def vesOpacityIdealCoCDHPost (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (a b : ZMod (P.G₀.order d))
    (res : (List Bool × List Bool) × List (List Bool × ZMod (P.G₀.order d))) : Game :=
  (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) res.1.1 res.2).bind
    fun ⟨ρStar, _⟩ => PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
      ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d))

private noncomputable def vesOpacityIdealCoCDHPerS (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily)
    (a b s : ZMod (P.G₀.order d)) : Game :=
  (ProbOracleComp.runWith (vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s)
    (A n d (P.G₁.encode d (a • P.G₁.generator d))
      (P.G₀.encode d ((a + s) • P.G₀.generator d))
      (P.G₁.encode d ((a + s) • P.G₁.generator d))) []).bind
    (vesOpacityIdealCoCDHPost P d a b)

private noncomputable def vesOpacityIdealCoCDHGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let b ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let s ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  vesOpacityIdealCoCDHPerS P n d A a b s

private def vesOpacityRep (P : PairingGroupFamily) (d : P.G₀.Desc) (b : ZMod (P.G₀.order d)) :
    List (List Bool × ZMod (P.G₀.order d)) → List (List Bool × P.G₀.Carrier d) :=
  List.map fun e => (e.1, b • P.G₀.generator d + e.2 • P.G₀.generator d)

private def vesOpacityCastCache (P : PairingGroupFamily) (d : P.G₀.Desc) :
    List (List Bool × ℕ) → List (List Bool × ZMod (P.G₀.order d)) :=
  List.map fun e => (e.1, (e.2 : ZMod (P.G₀.order d)))

private theorem map_memoize_uniform_eq_oracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (b : ZMod (P.G₀.order d)) (m : List Bool)
    (cache : List (List Bool × ZMod (P.G₀.order d))) :
    (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) m cache).map
        (fun x => (b • P.G₀.generator d + x.1 • P.G₀.generator d, vesOpacityRep P d b x.2)) =
      ROMSignature.oracle (P.G₀.Carrier d) m (vesOpacityRep P d b cache) := by
  let φ : ZMod (P.G₀.order d) ≃ P.G₀.Carrier d :=
    Equiv.ofBijective (fun ρ => b • P.G₀.generator d + ρ • P.G₀.generator d)
      ((Equiv.addLeft (b • P.G₀.generator d)).bijective.comp (P.G₀.smul_generator_bijective d))
  have hlook : @List.lookup _ _ instBEqOfDecidableEq m (vesOpacityRep P d b cache) =
      (cache.lookup m).map φ :=
    (List.lookup_beq_congr List.instBEq instBEqOfDecidableEq m _).symm.trans
      (List.lookup_map_snd cache φ m)
  simp only [ROMSignature.oracle, Cslib.memoize, hlook]
  cases cache.lookup m with
  | some ρ => simp only [Option.map_some, pmf_norm, φ]; rfl
  | none =>
    simp only [Option.map_none, pmf_norm, ← PMF.uniformOfFintype_map_equiv φ, vesOpacityRep,
      List.map_cons, φ]
    rfl

private theorem vesOpacity_ideal_sim_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (a b s : ZMod (P.G₀.order d))
    (q : Bool × List Bool) (cache : List (List Bool × ZMod (P.G₀.order d))) :
    (vesOpacityIdealSimOracle P d a b s q cache).map (fun x => (x.1, vesOpacityRep P d b x.2)) =
      vesOpacityIdealOracle P d a (a + s) q (vesOpacityRep P d b cache) := by
  rcases q with ⟨_ | _, m⟩
  · simp only [vesOpacityIdealSimOracle, vesOpacityIdealSimReply, vesOpacityIdealOracle,
      Bool.false_eq_true, ↓reduceIte, ← map_memoize_uniform_eq_oracle P d b m cache, pmf_norm]
    peel_binds ρc
    rw [← PMF.bind_pure_comp]
    relabel_uniform (fun r' => r' - b) with r'
    refine congrArg (fun v => PMF.pure (encodeVES P d v, vesOpacityRep P d b ρc.2))
      (VES.ext ?_ (by simp [Params.createVES, toParams, sub_smul]))
    simp only [Params.createVES, smul_smul, ← add_smul, ← sub_smul]
    congr 1; ring
  · simp only [vesOpacityIdealSimOracle, vesOpacityIdealSimReply, vesOpacityIdealOracle,
      ↓reduceIte, ← map_memoize_uniform_eq_oracle P d b m cache, pmf_norm]

private theorem vesOpacityIdeal_le_idealCoCDH (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) :
    Game.succProbability (vesOpacityIdealGame P n d A) ≤
      Game.succProbability (vesOpacityIdealCoCDHGame P n d A) := by
  apply Game.succProbability_mono
  simp only [vesOpacityIdealGame, vesOpacityIdealCoCDHGame, vesOpacityIdealCoCDHPerS, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun a _ => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d))) (PMF.bind _ _)]
  refine PMF.bind_apply_mono_on_support _ true fun b _ => ?_
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addLeft a), PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun s _ => ?_
  simp only [Function.comp_apply, Equiv.coe_addLeft]
  rw [← show vesOpacityRep P.toPairingGroupFamily d b [] = [] from rfl,
    ← ProbOracleComp.runWith_map_state _ _ (vesOpacityRep P.toPairingGroupFamily d b)
      (vesOpacity_ideal_sim_step P.toPairingGroupFamily d a b s), PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, sigStar⟩, cache⟩ _ => ?_
  dsimp only [Function.comp_apply]
  rw [← map_memoize_uniform_eq_oracle P.toPairingGroupFamily d b mStar cache, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨ρStar, _⟩ _ => ?_
  dsimp only [Function.comp_apply]
  rcases h1 : P.isElem₀ (d, sigStar) &&
      decide (P.pairEncoded (d, P.G₀.encode d (b • P.G₀.generator d + ρStar • P.G₀.generator d),
        P.G₁.encode d (a • P.G₁.generator d)) =
        P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d))) with _ | _
  · simp [PMF.pure_apply]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨σ, hdec, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h1.1
    change P.G₀.Carrier d at σ
    change P.G₀.encode d σ = sigStar at hσ
    have hσEq : σ = a • (b • P.G₀.generator d + ρStar • P.G₀.generator d) :=
      (P.pair_right_generator_injective d (by
        dsimp only
        rw [map_smul, LinearMap.smul_apply, ← map_smul]
        exact P.GT.encode_injective d (by simpa only [← hσ, P.pairEncoded_encode] using h1.2))).symm
    simp [PMF.pure_apply, show P.decode₀ d sigStar = some σ from hdec, hσEq, smul_add, smul_smul,
      mul_comm ρStar a]

private theorem vesOpacityReal_closeTo_ideal (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ a skA : ZMod (P.G₀.order d),
      (A n d (P.G₁.encode d (a • P.G₁.generator d))
        (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d))).IsQueryBounded Q) :
    Game.advantage (vesOpacityNoAdjExperiment P n d A) (vesOpacityIdealGame P n d A) ≤
      ((Q + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  let cont (ks : List Bool × List Bool) (adj : (List Bool × List Bool) × List Bool) : Game := do
    let ((mStar, sigStar), cache) ←
      ProbOracleComp.runWith (vesOpacityNoAdjOracle P.toPairingGroupFamily n d ks.2 adj.1.1)
        (A n d ks.1 adj.1.1 adj.1.2) []
    let (hStar, _) ← ROMSignature.oracle (P.G₀.Carrier d) mStar cache
    return P.isElem₀ (d, sigStar) &&
      decide (P.pairEncoded (d, P.G₀.encode d hStar, ks.1) =
        P.pairEncoded (d, sigStar, P.G₁.encode d (P.G₁.generator d)))
  rw [show vesOpacityNoAdjExperiment P n d A =
      (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).bind fun ks =>
        (ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)).bind (cont ks) from by
    simp only [vesOpacityNoAdjExperiment, DecodablePairingGroupFamily.blsNativeROMScheme, cont,
      runWith_norm, pmf_norm, ← PMF.bind_pure_comp]]
  refine (CloseTo.trans (δ := (Q : ℝ≥0∞) * ((1 : ℝ≥0) / 2 ^ n : ℝ≥0))
    ((P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm.bind fun ks _ =>
      (closeTo_vesAdjKeyGenWord P.toPairingGroupFamily n d).symm.bind_left (cont ks)) ?_).mono ?_
  · simp only [vesOpacityIdealGame, cont, PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PrimeOrderGroupFamily.Companion.toFamily, vesAdjIdealKeyGen, pmf_norm]
    peel_binds a skA
    refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded (ε := ((1 : ℝ≥0) / 2 ^ n : ℝ≥0))
      (fun q cache => ?_) (hQ a skA) []).bind_left _
    rcases q with ⟨_ | _, m⟩ <;>
      simp only [vesOpacityNoAdjOracle, vesOpacityIdealOracle, pmf_norm]
    · peel_binds hc
      rw [eval_vesCreateWord_eq, PMF.bind_map]
      simpa only [← PMF.bind_pure_comp, Function.comp_def] using
        (P.G₀.closeTo_uniform_sampleExp n d).symm.map fun r =>
          (encodeVES P.toPairingGroupFamily d
            ((toParams P.toPairingGroupFamily d).createVES a (skA • P.G₀.generator d) hc.1 r),
            hc.2)
    · exact (CloseTo.refl _).mono zero_le
  · ennreal_to_real
    push_cast
    exact le_of_eq (by ring)

private theorem memoize_sampleExp_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (m : List Bool) (cache : List (List Bool × ℕ)) :
    CloseTo
      ((ProbComp.eval (memoize (fun _ => P.G₀.sampleExp n d) m cache)).map
        fun x => ((x.1 : ZMod (P.G₀.order d)), vesOpacityCastCache P d x.2))
      (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) m
        (vesOpacityCastCache P d cache))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  rw [ProbComp.eval_memoize]
  simp only [Cslib.memoize, List.lookup_map_snd cache Nat.cast m, vesOpacityCastCache]
  cases cache.lookup m with
  | some ρ =>
    simp only [Option.map_some, pmf_norm]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    simp only [Option.map_none, pmf_norm, List.map_cons]
    simpa only [PMF.map_comp, ← PMF.bind_pure_comp, pmf_norm, vesOpacityCastCache] using
      (P.G₀.closeTo_uniform_sampleExp n d).symm.map fun ρ =>
        (ρ, (m, ρ) :: vesOpacityCastCache P d cache)

private theorem vesOpacitySim_step_closeTo (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (a b : ZMod (P.G₀.order d)) (sN : ℕ) (q : Bool × List Bool)
    (cache : List (List Bool × ℕ)) :
    let caller := mkVESOpacityCaller P ⟨n, d, a • P.G₀.generator d, a • P.G₁.generator d,
      b • P.G₀.generator d⟩ sN
    CloseTo
      ((ProbComp.eval (vesOpacitySimOracle P caller q cache)).map
        (fun x => (x.1, vesOpacityCastCache P d x.2)))
      (vesOpacityIdealSimOracle P d a b (sN : ZMod (P.G₀.order d)) q
        (vesOpacityCastCache P d cache))
      ((2 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  intro caller
  rcases q with ⟨op, m⟩
  dsimp only [vesOpacitySimOracle, vesOpacityIdealSimOracle]
  simp only [pmf_norm]
  have h2 := (memoize_sampleExp_closeTo P n d m cache).bind_left
    fun x => vesOpacityIdealSimReply P d a b (sN : ZMod (P.G₀.order d)) op x.1 x.2
  rw [PMF.bind_map] at h2
  refine (CloseTo.trans (ε := ((1 : ℝ≥0) / 2 ^ n : ℝ≥0)) ?_ h2).mono (by
    ennreal_to_real
    push_cast
    exact le_of_eq (by ring))
  refine CloseTo.bind_right _ fun ⟨ρN, c'⟩ _ => ?_
  cases op
  · have hq1 : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
      rw [Nat.cast_sub (P.G₀.prime_order d).one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    simp only [vesOpacitySimReply, vesOpacityIdealSimReply, Bool.false_eq_true, ↓reduceIte,
      pmf_norm, caller, mkVESOpacityCaller, P.G₀.smul_encode, P.G₀.add_encode,
      ZMod.natCast_sub_mod_eq_neg, hq1, neg_smul, one_smul, ← add_smul, ← sub_eq_add_neg,
      encodeVES]
    simpa only [PMF.map_comp, ← PMF.bind_pure_comp, pmf_norm] using
      (P.G₀.closeTo_uniform_sampleExp n d).symm.map fun r' =>
        (encWordPair (P.G₀.encode d (((ρN : ZMod (P.G₀.order d)) • (a • P.G₀.generator d) +
          r' • ((a + (sN : ZMod (P.G₀.order d))) • P.G₀.generator d)) -
          (sN : ZMod (P.G₀.order d)) • (b • P.G₀.generator d)),
          P.G₀.encode d (r' • P.G₀.generator d - b • P.G₀.generator d)),
          vesOpacityCastCache P d c')
  · simp only [vesOpacitySimReply, vesOpacityIdealSimReply, ↓reduceIte, pmf_norm, caller,
      mkVESOpacityCaller, P.G₀.smul_encode, P.G₀.add_encode]
    exact (CloseTo.refl _).mono zero_le

private theorem vesOpacityCoCDH_closeTo_ideal (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (A : VESOpacityNoAdjAdversary P.toPairingGroupFamily) {Q : ℕ}
    (hQ : ∀ a skA : ZMod (P.G₀.order d),
      (A n d (P.G₁.encode d (a • P.G₁.generator d))
        (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₁.encode d (skA • P.G₁.generator d))).IsQueryBounded Q) :
    Game.advantage
      (ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (vesOpacityNoAdjToCoCDHAdversary P A n d)))
      (vesOpacityIdealCoCDHGame P n d A) ≤
      ((2 * Q + 2 : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  dsimp only [coCdhExperiment, vesOpacityNoAdjToCoCDHAdversary, vesOpacityIdealCoCDHGame]
  simp only [ProbComp.eval_uniform, pmf_norm]
  peel_binds a b
  refine (CloseTo.trans (CloseTo.bind_right _ (ε := ((2 * Q + 1 : ℕ) : ℝ≥0∞) / 2 ^ n)
    fun sN _ => ?_) (by
      simpa only [PMF.bind_map, Function.comp_def] using
        (P.G₀.closeTo_uniform_sampleExp n d).symm.bind_left
          (vesOpacityIdealCoCDHPerS P n d A a b))).mono ?_
  · let caller := mkVESOpacityCaller P.toPairingGroupFamily
      ⟨n, d, a • P.G₀.generator d, a • P.G₁.generator d, b • P.G₀.generator d⟩ sN
    let s : ZMod (P.G₀.order d) := (sN : ZMod (P.G₀.order d))
    have hpk1 : caller.adjPK₁Word = P.G₀.encode d ((a + s) • P.G₀.generator d) := by
      simp only [caller, mkVESOpacityCaller, s, P.G₀.smul_encode, P.G₀.add_encode, add_smul]
    have hpk2 : caller.adjPK₂Word = P.G₁.encode d ((a + s) • P.G₁.generator d) := by
      simp only [caller, mkVESOpacityCaller, s, P.G₁.smul_encode, P.G₁.add_encode, add_smul]
    dsimp only [vesOpacityIdealCoCDHPerS]
    rw [ProbOracleComp.eval_runState]
    have hQcall :
        (A n d caller.leftOneWord caller.adjPK₁Word caller.adjPK₂Word).IsQueryBounded Q := by
      rw [hpk1, hpk2]
      exact hQ a (a + s)
    have h2 := (ProbOracleComp.closeTo_runWith_map_of_isQueryBounded
      (fun q st => ProbComp.eval (vesOpacitySimOracle P.toPairingGroupFamily caller q st))
      (vesOpacityIdealSimOracle P.toPairingGroupFamily d a b s)
      (vesOpacityCastCache P.toPairingGroupFamily d) ((2 : ℝ≥0) / 2 ^ n : ℝ≥0)
      (vesOpacitySim_step_closeTo P.toPairingGroupFamily n d a b sN) hQcall []).bind_left
      (vesOpacityIdealCoCDHPost P d a b)
    simp only [vesOpacityCastCache, List.map_nil, hpk1, hpk2] at h2
    refine (CloseTo.trans (ε := ((1 : ℝ≥0) / 2 ^ n : ℝ≥0)) ?_ h2).mono ?_
    · rw [PMF.bind_map, hpk1, hpk2]
      peel_binds res
      have hclean : (if P.isElem₀ (d, res.1.2) then res.1.2 else P.G₀.encode d 0) =
          P.G₀.encode d ((P.decode₀ d res.1.2).getD (0 : P.G₀.Carrier d)) :=
        (P.toDecodableG₀.encode_decode_getD d res.1.2 (0 : P.G₀.Carrier d)).symm
      simpa only [vesOpacityIdealCoCDHPost, vesOpacityCastCache, caller, mkVESOpacityCaller, hclean,
        P.G₀.smul_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul, P.G₀.add_encode, ← sub_eq_add_neg,
        P.decode₀_encode, Option.getD_some, PMF.bind_map, Function.comp_def] using
        (memoize_sampleExp_closeTo P.toPairingGroupFamily n d res.1.1 res.2).bind_left
          fun ⟨ρStar, _⟩ => PMF.pure (decide ((P.decode₀ d res.1.2).getD 0 -
            ρStar • (a • P.G₀.generator d) = (a * b) • P.G₀.generator d))
    · ennreal_to_real
      push_cast
      exact le_of_eq (by ring)
  · ennreal_to_real
    push_cast
    exact le_of_eq (by ring)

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
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal]
  simp only [vesOpacityNoAdjGame, PrimeOrderGroupFamily.coCdhGame, Game.withSetup, PMF.bind_apply]
  refine (PMF.tsum_mul_mono_support (setup n)
    (g := fun d => ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d)
      (P.G₁.generator d) (vesOpacityNoAdjToCoCDHAdversary P A n d)) true +
      (((3 * Q + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0)) fun d hd => ?_).trans_eq
    (by simpa only [one_mul] using PMF.tsum_mul_affine (setup n) _ 1 _)
  have h1 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (vesOpacityReal_closeTo_ideal P n d A (hQ d hd)))
  have h2 := NNReal.coe_le_coe.mpr (vesOpacityIdeal_le_idealCoCDH P n d A)
  have h3 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr ((Game.advantage_comm _ _).trans_le
      (vesOpacityCoCDH_closeTo_ideal P n d A (hQ d hd))))
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast at h1 h2 h3 ⊢
  have : ((Q : ℝ) + 2) / 2 ^ n + (2 * (Q : ℝ) + 2) / 2 ^ n = (3 * (Q : ℝ) + 4) / 2 ^ n := by ring
  linarith

/-- **Intermediate no-adjudication step toward BGLS VES opacity from co-CDH**: for any setup law
`setup : ℕ → PMF P.G₀.Desc` whose supported descriptions have polynomially bounded encoding
lengths, `P.G₀.CoCDH P.G₁ setup` implies `VESOpaqueNoAdj P setup`.

This is an intermediate step toward Boneh–Gentry–Lynn–Shacham (*Aggregate and Verifiably Encrypted
Signatures from Bilinear Maps*, full version `aggreg.pdf`, Section 4.1, Definition 4.2, p. 11,
and Section 4.4, Theorem 4.5, pp. 14-17), **not** full BGLS Theorem 4.5: `VESOpaqueNoAdj` grants
the adversary only `H` and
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
  have hbreak := hCoCDH _ (isPPT_vesOpacityNoAdjToCoCDHAdversary P hA)
  negligible using fun n =>
    succProbability_vesOpacityNoAdjGame_le_coCdh P setup A n (cT * (L n + 1) ^ kT)
      fun d hd a skA => by
      have hdL : (P.G₀.encDesc d).length ≤ L0 n := hdescLen n d hd
      have h1 (x : P.G₁.Carrier d) : (P.G₁.encode d x).length ≤ c₁ * (L0 n + 1) ^ k₁ :=
        (hlen₁ d x).trans (by gcongr)
      have := h1 (a • P.G₁.generator d)
      have := h1 (skA • P.G₁.generator d)
      have : (P.G₀.encode d (skA • P.G₀.generator d)).length ≤ c₀ * (L0 n + 1) ^ k₀ :=
        (hlen₀ d _).trans (by gcongr)
      refine (hcomp.isQueryBounded ⟨n, d, P.G₁.encode d (a • P.G₁.generator d),
        P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d)⟩).mono
        ((htle _).trans ?_)
      dsimp only [L]
      gcongr
      enc_len [encVESPublicInput_apply]

end Cslib.Crypto.VerifiablyEncryptedSig
