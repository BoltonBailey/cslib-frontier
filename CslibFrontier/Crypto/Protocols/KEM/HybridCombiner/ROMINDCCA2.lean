/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.SinglePoint
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Pre+Post-Challenge ROM IND-CCA2 Games and Certified `EncodedGapDH` Reduction for UG and CG

This module defines the full pre- and post-challenge KDF random-oracle IND-CCA2 security games
(`hybridROMCCA2RealGame`, `hybridROMCCA2IdealGame`, `HybridROMINDCCA2`) for nominal-group hybrid
KEM combiners (UG and CG of [ConnollyBarnesGrubbs2026], Sections 6.2.1 and PR `#130` Sections 5.7,
6.1.3 (`EncodedGapDH`), and 6.4.1, commits `7f5e2c605c22` and `f66e61012992`), together with:

1. **Canonical KDF-input framing decoder (`decKDFInputWord`)**: exact polynomial-time partial
   inverse of `encKDFInput`.
2. **Encoded-Gap-DH inverse-order bound (`EncodedGapDH.negligible_expected_inv_order`)**: whenever
   `E.toSharedSecret` is efficiently computable and defined on non-identity elements,
   `EncodedGapDH F E setup` implies negligible expected inverse group order.
3. **Single-point pre-population, until-bad bound, and shared `(setup, a, b)` algebraic helper
   (`advantage_hybridROMCCA2_of_reduction_le`)**: bridges the two-phase real/ideal lazy KDF
   random-oracle games via `RandomOracle.programmed_bounds_prob` to the bad event that Phase 1 or
   Phase 2 causes a KDF query at `q*`, and packages the fixed-`(d, b)` to setup-averaged algebraic
   reduction step shared by UG and CG.
4. **Certified `EncodedGapDH` table simulator (`hybridROMSimHandler`, `hybridROMToEncodedGapDH`,
   `isOraclePPTOn_hybridROMToEncodedGapDH`)**: uniform strict oracle-PPT reduction answering both
   `.kdf` and `.decaps` queries across Phase 1 and Phase 2 via `queryDDHWord` against
   `encodedDDHFunctionOracle`.
5. **Parameterized closed lazy-ROM simulator (`HybridROMLazyEnv`, `hybridROMLazyHandler`,
   `hybridROMFlaggedOracleHandler`)**: shared association-list `Cslib.memoize` simulator with
   PPT certificate (`isPPTOn_hybridROMLazyHandler`), bounded cache growth
   (`hybridROMLazyHandler_growth`), and `RandomOracle.ofList` step-map proof
   (`hybridROMLazyHandler_step_map`, `hybridROMFlaggedOracleHandler_eq_map`,
   `hybridROMFlaggedOracleHandler_lift_const`), reused by CG's `C2PRI` extractor and shared-seed
   G-type distinguishers.
6. **Checked negative witness (`not_hybridROMINDCCA2_constEncoding`)**: constant
   `SharedSecretEncoding.const` breaks `HybridROMINDCCA2` via a 1-query `.kdf` adversary with
   advantage `1 - (2 ^ outLen n)⁻¹`.

## Formal-setting deviations from [ConnollyBarnesGrubbs2026]

Relative to the draft specification and theorems of [ConnollyBarnesGrubbs2026] (Sections 5.3,
5.5, 6.1.3, 6.2.1, and PR `#130` Sections 5.7 and 6.4.1), this formalization works in the
following model:
* **Classical ROM (not QROM):** the KDF random oracle is modeled as a classical lazy oracle
  (`RandomOracle.answer`), not a quantum-accessible random oracle.
* **Prime-order group family:** the traditional component is a `DecodablePrimeOrderGroupFamily`
  (prime-order additive group with canonical encoding/decoding), rather than an abstract nominal
  group with cofactor or twist; concrete curve instantiations belong to downstream modules.
* **Approximate fair-coin exponent sampling (`F.sampleExp`):** honest traditional key generation
  and encapsulation sample exponents via `F.sampleExp` (uniform strict-PPT fair-coin sampling
  within statistical distance `1 / 2 ^ n` of uniform on `ZMod (F.order d)`, including `0`).
* **Arbitrary setup law `setup : ℕ → PMF F.Desc`:** group parameters are drawn from `setup n`
  (with a polynomial description-length support bound `hDescBound` in UG, or a PPT sampler
  `setupProb` in CG).
* **Expanded-key format and framed bit-string encodings:** keys are expanded `(pk, sk)` pairs
  rather than seed-derived keys (shared-seed G-type combiners are treated separately), and KDF
  inputs and hybrid ciphertexts use framed bit-string encodings (`encKDFInput`,
  `encHybridCiphertext`) rather than unframed fixed-length byte concatenation.
* **Infallible closed `kemPQ` and `toSharedSecret = none` convention:** `kemPQ.keyGen` and
  `kemPQ.encaps` are closed `ProbComp` programs without failure return (decapsulation returns
  `Option (List Bool)`), and whenever `E.toSharedSecret d ((a * b) • F.generator d) = none`, both
  real and ideal games return `PMF.pure false` (contributing zero distinguishing advantage).
* **Two-experiment advantage and unbundled properties:** `HybridROMINDCCA2` states
  two-experiment indistinguishability (`Game.advantage real ideal`, related to single-bit guessing
  advantage by `Adv_CCA' = 2 * Adv_CCA`), does not bundle combined-KEM correctness or efficiency,
  and does not provide a bridge to `Frameworks.lean`.

See `CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.UGROMINDCCA2` and
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.CGROMINDCCA2` for the table-to-cache simulation
proof, CG's `C2PRI` extractor, and the headline theorems `EncodedGapDH.ugROMINDCCA2` and
`EncodedGapDH.cgROMINDCCA2`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.decKDFInputWord`: canonical polynomial-time partial
  inverse of `encKDFInput`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMOp`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMPhase1Input`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMChallenge`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMPhase2Input`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMCCA2Adversary`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMCCA2Adversary.IsPPT`: two-stage ROM
  IND-CCA2 oracle interface, input records/encodings, and uniform strict oracle-PPT adversary class.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.routeHybridROMQuery`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMOracleHandler`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMCCA2WithKey`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMCCA2At`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMCCA2RealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMCCA2IdealGame`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMINDCCA2`: two-experiment pre+post-challenge
  lazy-ROM IND-CCA2 games and security notion.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMSimEntry`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.romKdfSelect`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.romDecapsSelect`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.romSimLookup`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMSimHandler`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.extractEncodedDHSelect`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.extractEncodedDHWord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMToEncodedGapDH`: lazy DDH-oracle simulator
  and explicit `EncodedGapDH` reduction.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.HybridROMLazyEnv`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMLazyHandler`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMFlaggedOracleHandler`: parameterized closed
  lazy-ROM simulator and matching flagged random-oracle handler.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.decKDFInputWord_enc`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decKDFInputWord_eq_some_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.computableInPolyTime_decKDFInputWord`: exact
  round-trip and polynomial-time certificate for `decKDFInputWord`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH.negligible_expected_inv_order`:
  `EncodedGapDH` implies negligible expected inverse group order.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.advantage_hybridROMCCA2_of_reduction_le`: algebraic
  helper step lifting fixed-`(d, b)` bad-event reduction bounds to setup-averaged ROM IND-CCA2
  advantage.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isOraclePPTOn_hybridROMToEncodedGapDH`: uniform
  strict oracle-PPT certificate for `hybridROMToEncodedGapDH`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.isPPTOn_hybridROMLazyHandler`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMLazyHandler_growth`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMLazyHandler_step_map`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.runWith_hybridROMLazyHandler_map_ofList`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMFlaggedOracleHandler_eq_map`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.hybridROMFlaggedOracleHandler_lift_const`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.runWith_hybridROMFlaggedOracleHandler_lift_const`:
  PPT, bounded-growth, and `RandomOracle.ofList` / flagged-handler simulation theorems for
  `hybridROMLazyHandler`.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.3 and 5.5, 6.1.3, 6.2.1, and PR `#130`
  Sections 5.7 and 6.4.1 (commits `7f5e2c605c22` and `f66e61012992`).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  §12.4.4, Theorem 12.22.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Canonical KDF-Input Word Decoder & ROM Interface -/

/-- Strict partial decoder backing `decKDFInputWord`. -/
private def kdfInputPartialDecoder : PartialDecoder encKDFInput :=
  PartialDecoder.ofDecoder <|
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
      (fun (ss₁, ss₂, ctx) => ⟨ss₁, ss₂, ctx⟩)
      (fun x => (x.ss₁, x.ss₂, x.ctx))
      (fun _ => rfl)
      (fun _ => encKDFInput_apply _)

/-- Canonical polynomial-time partial inverse of `encKDFInput`. -/
def decKDFInputWord (w : List Bool) : Option KDFInput :=
  kdfInputPartialDecoder.decode w

/-- Exact round-trip: `decKDFInputWord (encKDFInput x) = some x`. -/
theorem decKDFInputWord_enc (x : KDFInput) :
    decKDFInputWord (encKDFInput x) = some x :=
  kdfInputPartialDecoder.decode_enc x

/-- Exact characterization of `decKDFInputWord w = some x`. -/
theorem decKDFInputWord_eq_some_iff (w : List Bool) (x : KDFInput) :
    decKDFInputWord w = some x ↔ w = encKDFInput x := by
  rw [decKDFInputWord, kdfInputPartialDecoder.decode_eq_some_iff, eq_comm]

/-- Polynomial-time certificate for `decKDFInputWord`. -/
@[fun_prop]
theorem computableInPolyTime_decKDFInputWord :
    ComputableInPolyTime decKDFInputWord encBits (encSilentOption encKDFInput) :=
  kdfInputPartialDecoder.computable

/-- Oracle operations of a two-stage ROM IND-CCA2 adversary against a nominal-group hybrid KEM
(UG or CG): random-oracle KDF queries (`kdf`) and hybrid decapsulation queries (`decaps`). -/
inductive HybridROMOp where
  /-- Evaluate the KDF random oracle on an arbitrary bit string. -/
  | kdf
  /-- Decapsulate a candidate hybrid ciphertext word. -/
  | decaps
  deriving DecidableEq

instance : FinEnum HybridROMOp :=
  FinEnum.ofList [.kdf, .decaps] (by intro x; cases x <;> simp)

instance : Finite HybridROMOp :=
  Finite.of_injective (fun | .kdf => false | .decaps => true) (by rintro (_ | _) (_ | _) <;> simp)

/-- Phase-1 input `(1^n, d, pkPQ, pkTrad)` to a two-stage nominal-group ROM IND-CCA2 adversary. -/
structure HybridROMPhase1Input (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`, encoded in unary. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : F.Desc
  /-- Post-quantum component public key `pk_PQ`. -/
  pkPQ : List Bool
  /-- Encoded traditional group public key `pk_T = F.encode d (b • g)`. -/
  pkTrad : List Bool

/-- Framed encoding of `HybridROMPhase1Input F`. -/
enc_structure encHybridROMPhase1Input (F : PrimeOrderGroupFamily) : HybridROMPhase1Input F where
  secParam : encUnary, groupParameters : F.encDesc, pkPQ : encBits, pkTrad : encBits

/-- Challenge `(d, pkPQ, pkTrad, ctPQ*, ctTrad*, key)` given to Phase 2 of a ROM IND-CCA2
adversary. -/
structure HybridROMChallenge (F : PrimeOrderGroupFamily) where
  /-- Group description `d`. -/
  groupParameters : F.Desc
  /-- Post-quantum component public key `pk_PQ`. -/
  pkPQ : List Bool
  /-- Encoded traditional group public key `pk_T`. -/
  pkTrad : List Bool
  /-- Post-quantum challenge ciphertext `ct_PQ*`. -/
  ctPQ : List Bool
  /-- Encoded traditional ephemeral element `ct_T* = F.encode d (a • g)`. -/
  ctTrad : List Bool
  /-- Challenge symmetric key (`H(q*)` in real, uniform `outLen n`-bit string in ideal). -/
  key : List Bool

/-- Framed encoding of `HybridROMChallenge F`. -/
enc_structure encHybridROMChallenge (F : PrimeOrderGroupFamily) : HybridROMChallenge F where
  groupParameters : F.encDesc, pkPQ : encBits, pkTrad : encBits, ctPQ : encBits,
  ctTrad : encBits, key : encBits

/-- Phase-2 input `(1^n, state, challenge)` to a two-stage nominal-group ROM IND-CCA2 adversary. -/
structure HybridROMPhase2Input (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`, encoded in unary. -/
  secParam : ℕ
  /-- Saved state word emitted by Phase 1. -/
  state : List Bool
  /-- Challenge tuple `(d, pkPQ, pkTrad, ctPQ*, ctTrad*, key)`. -/
  challenge : HybridROMChallenge F

/-- Framed encoding of `HybridROMPhase2Input F`. -/
enc_structure encHybridROMPhase2Input (F : PrimeOrderGroupFamily) : HybridROMPhase2Input F where
  secParam : encUnary, state : encBits, challenge : (encHybridROMChallenge F)

/-- Two-stage pre- and post-challenge ROM IND-CCA2 adversary against a nominal-group hybrid KEM
(UG or CG, [ConnollyBarnesGrubbs2026], Sections 6.2.1 and PR `#130` Section 6.4.1). -/
structure HybridROMCCA2Adversary (F : PrimeOrderGroupFamily) where
  /-- Phase 1: given `(1^n, d, pkPQ, pkTrad)`, make `.kdf` and unrestricted `.decaps` queries. -/
  phase1 : HybridROMPhase1Input F → FunctionOracleComp HybridROMOp (List Bool)
  /-- Phase 2: given `(1^n, state, challenge)`, make `.kdf` and punctured `.decaps` queries. -/
  phase2 : HybridROMPhase2Input F → FunctionOracleComp HybridROMOp Bool

/-- Uniform strict oracle-PPT admissibility of both stages of a `HybridROMCCA2Adversary`. -/
structure HybridROMCCA2Adversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : HybridROMCCA2Adversary F) : Prop where
  /-- Phase 1 is uniform strict oracle-PPT on `encHybridROMPhase1Input F`. -/
  phase1 : IsOraclePPTOn (encHybridROMPhase1Input F) encBits A.phase1
  /-- Phase 2 is uniform strict oracle-PPT on `encHybridROMPhase2Input F`. -/
  phase2 : IsOraclePPTOn (encHybridROMPhase2Input F) encBool A.phase2

/-! ### Section 2: Lazy KDF Random-Oracle Pre+Post-Challenge IND-CCA2 Games -/

/-- Translate a word-level `HybridROMOp` query into a `ProbOracleComp` over the KDF random oracle
(`List Bool → List Bool`): `.kdf` forwards directly, while `.decaps` checks canonical framing,
challenge inequality (`ctChal?`), `kemPQ.ctSpace`, `F.isElem`, `kemPQ.decaps`, and
`E.toSharedSecret`, making **zero** KDF queries on any failing or rejected path (PR `#130` §5.7). -/
@[expose] def routeHybridROMQuery (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (n : ℕ) (d : F.Desc)
    (pkPQ skPQ pkT : List Bool) (b : ZMod (F.order d)) (ctChal? : Option (List Bool)) :
    HybridROMOp × List Bool → ProbOracleComp (fun _ : List Bool => List Bool) (List Bool)
  | (.kdf, w) => ProbOracleComp.query w
  | (.decaps, ctWord) =>
    let ct := decHybridCiphertext.decode ctWord
    if ctChal? == some ctWord ||
        !(isCanonicalHybridCT ctWord && kemPQ.ctSpace n ct.pq && F.isElem (d, ct.trad)) then
      pure []
    else
      match kemPQ.decaps n skPQ ct.pq,
          (F.decode d ct.trad).bind fun U => E.toSharedSecret d (b • U) with
      | some ssPQ, some ssT =>
        (fun k => encSilentOption encBits (some k)) <$>
          ProbOracleComp.query (encKDFInput ⟨ssPQ, ssT, ctx ⟨n, ct.pq, ct.trad, pkPQ, pkT⟩⟩)
      | _, _ => pure []

/-- Lazy KDF random-oracle handler for Phase 1 (`ctChal? = none`) and Phase 2
(`ctChal? = some chalCT`) of the nominal-group hybrid ROM IND-CCA2 games. -/
@[expose] noncomputable def hybridROMOracleHandler (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkPQ skPQ pkT : List Bool) (b : ZMod (F.order d))
    (ctChal? : Option (List Bool)) (req : HybridROMOp × List Bool) :
    StateT (RandomOracle.Cache (fun _ : List Bool => List Bool)) PMF (List Bool) :=
  ProbOracleComp.runWith (RandomOracle.answer fun _ => BitString.uniformList (outLen n))
    (routeHybridROMQuery F E kemPQ ctx n d pkPQ skPQ pkT b ctChal? req)

/-- Inner fixed-key pre+post-challenge ROM IND-CCA2 experiment for a given PQ key pair
`(pkPQ, skPQ)` and traditional group exponents `(a, b)` (`isReal = true` supplies `H(q*)`,
`isReal = false` supplies an independent uniform `outLen n`-bit key; both return `false` if
`E.toSharedSecret d ((a * b) • g) = none`). -/
-- negative-witness: not_hybridROMINDCCA2_constEncoding
@[expose] noncomputable def hybridROMCCA2WithKey (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (isReal : Bool) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (pkPQ skPQ : List Bool) (a b : ZMod (F.order d)) : Game :=
  let pkT := F.encode d (b • F.generator d)
  let ctTStar := F.encode d (a • F.generator d)
  (ProbOracleComp.runWith
      (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b none)
      (A.phase1 ⟨n, d, pkPQ, pkT⟩) (fun _ => none)).bind fun (stA, cache₁) =>
  (ProbComp.eval (kemPQ.encaps n pkPQ)).bind fun ePQ =>
  match E.toSharedSecret d ((a * b) • F.generator d) with
  | none => PMF.pure false
  | some ssTStar =>
    let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, pkPQ, pkT⟩⟩
    let step : PMF (List Bool × RandomOracle.Cache (fun _ : List Bool => List Bool)) :=
      if isReal then
        RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) qStar cache₁
      else
        (BitString.uniformList (outLen n)).map fun kStar => (kStar, cache₁)
    step.bind fun (kStar, cache₂) =>
    (ProbOracleComp.runWith
      (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b
        (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
      (A.phase2 ⟨n, stA, ⟨d, pkPQ, pkT, ePQ.2, ctTStar, kStar⟩⟩) cache₂).map Prod.fst

/-- Core fixed-`(d, a, b)` pre+post-challenge ROM IND-CCA2 experiment for a nominal-group hybrid
combiner: samples `(pkPQ, skPQ) ← kemPQ.keyGen n` and runs `hybridROMCCA2WithKey`. -/
-- negative-witness: not_hybridROMINDCCA2_constEncoding
@[expose] noncomputable def hybridROMCCA2At (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (isReal : Bool) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) : Game :=
  (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
    hybridROMCCA2WithKey F E kemPQ ctx outLen isReal A n d kPQ.1 kPQ.2 a b

/-- Two-experiment real pre+post-challenge ROM IND-CCA2 experiment for a nominal-group hybrid
combiner (UG or CG): draws `d ← setup n` and exponents `a, b` via `F.sampleExp n d`. -/
@[expose] noncomputable def hybridROMCCA2RealGame (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
    (ProbComp.eval (F.sampleExp n d)).bind fun bNat =>
      hybridROMCCA2At F E kemPQ ctx outLen true A n d aNat bNat

/-- Two-experiment ideal pre+post-challenge ROM IND-CCA2 experiment for a nominal-group hybrid
combiner (UG or CG): identical to `hybridROMCCA2RealGame` except that the challenge key is an
independent uniform `outLen n`-bit string. -/
@[expose] noncomputable def hybridROMCCA2IdealGame (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM)
    (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (F.sampleExp n d)).bind fun aNat =>
    (ProbComp.eval (F.sampleExp n d)).bind fun bNat =>
      hybridROMCCA2At F E kemPQ ctx outLen false A n d aNat bNat

/-- **Pre- and post-challenge ROM IND-CCA2 security** for a nominal-group hybrid KEM combiner
(UG or CG, [ConnollyBarnesGrubbs2026], Sections 6.2.1 and PR `#130` Section 6.4.1).

Formal-setting notes relative to [ConnollyBarnesGrubbs2026]: models a classical lazy random oracle
(not QROM) over a prime-order `DecodablePrimeOrderGroupFamily` with `F.sampleExp` approximate
scalars (within `1 / 2 ^ n` of uniform on `ZMod (F.order d)`, including `0`), arbitrary setup law
`setup`, expanded `(pk, sk)` keys, framed bit-string encodings (`encKDFInput`,
`encHybridCiphertext`), infallible closed `kemPQ.keyGen`/`kemPQ.encaps`, `PMF.pure false` when
`E.toSharedSecret d ((a * b) • F.generator d) = none`, two-experiment advantage
(`Adv_CCA' = 2 * Adv_CCA`), unbundled correctness/efficiency, and no `Frameworks.lean` bridge. -/
@[expose] def HybridROMINDCCA2 (F : DecodablePrimeOrderGroupFamily) (E : SharedSecretEncoding F)
    (setup : ℕ → PMF F.Desc) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (hybridROMCCA2RealGame F E setup kemPQ ctx outLen)
    (hybridROMCCA2IdealGame F E setup kemPQ ctx outLen)
    HybridROMCCA2Adversary.IsPPT

/-! ### Section 3: `EncodedGapDH` Implies Negligible Expected Inverse Group Order -/

/-- Zero-query `EncodedGapDH` adversary outputting `elemToSS (d, b • g)` (wins whenever `a = 1`
and `b ≠ 0`). -/
private def encodedGapDHOneAdversary (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool)) : F.GapCDHAdversary :=
  fun input => pure ((elemToSS (input.groupParameters, input.rightPublic)).getD [])

/-- **Uniform strict oracle-PPT certificate** for `encodedGapDHOneAdversary`. -/
private theorem isOraclePPTOn_encodedGapDHOneAdversary {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits)) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (encodedGapDHOneAdversary F elemToSS) := by
  unfold encodedGapDHOneAdversary
  realize_oracle_ppt

private theorem inv_order_le_two_mul_oneAdversary {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome) (d : F.Desc) :
    (F.order d : ℝ≥0∞)⁻¹ ≤
      2 * ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        PMF.pure (decide (E.toSharedSecret d ((a * b) • F.generator d) =
          some ((elemToSS (d, F.encode d (b • F.generator d))).getD [])))) true := by
  let μ := PMF.uniformOfFintype (ZMod (F.order d))
  have hterm : μ 1 * (∑' b : ZMod (F.order d), μ b * if b ≠ 0 then (1 : ℝ≥0∞) else 0) ≤
      (μ.bind fun a => μ.bind fun b =>
        PMF.pure (decide (E.toSharedSecret d ((a * b) • F.generator d) =
          some ((elemToSS (d, F.encode d (b • F.generator d))).getD [])))) true := by
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum (f := _) (1 : ZMod (F.order d)))
    rw [PMF.bind_apply]
    refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun b => ?_) zero_le
    by_cases hb : b = 0
    · simp [hb]
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
        (hNonzero d _ (smul_ne_zero hb (F.generator_ne_zero d)))
      simp only [hb, ne_eq, not_false_eq_true, ↓reduceIte, mul_one, one_mul, helem_eq, hz,
        Option.getD_some, decide_true, PMF.pure_apply_self, le_rfl]
  have hsum : (∑' b : ZMod (F.order d), μ b * if b ≠ 0 then (1 : ℝ≥0∞) else 0) =
      1 - (F.order d : ℝ≥0∞)⁻¹ := by
    have hsplit : μ 0 + ∑' b, (if b ≠ 0 then μ b else 0) = 1 := by
      have h0 : μ 0 = ∑' b : ZMod (F.order d), if b = 0 then μ b else 0 := by simp
      rw [h0, ← tsum_add, ← PMF.tsum_coe μ]
      congr 1; funext b; by_cases hb : b = 0 <;> simp [hb]
    have hsub : (∑' b : ZMod (F.order d), if b ≠ 0 then μ b else 0) = 1 - μ 0 :=
      ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top μ 0) (add_comm (μ 0) _ ▸ hsplit)
    simpa only [mul_ite, mul_one, mul_zero, μ, PMF.uniformOfFintype_apply, ZMod.card] using hsub
  have h2q : (F.order d : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast (F.prime_order d).two_le)
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 - (F.order d : ℝ≥0∞)⁻¹ :=
    ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (by norm_num) h2q) <|
      (add_le_add_right h2q (1 / 2 : ℝ≥0∞)).trans_eq (by
        rw [one_div, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  calc (F.order d : ℝ≥0∞)⁻¹ = 2 * ((F.order d : ℝ≥0∞)⁻¹ * (1 / 2 : ℝ≥0∞)) := by
        rw [one_div, ← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    _ ≤ 2 * (μ 1 * ∑' b, μ b * if b ≠ 0 then (1 : ℝ≥0∞) else 0) := by
        rw [hsum, PMF.uniformOfFintype_apply, ZMod.card]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm zero_le

/-- **`EncodedGapDH` implies negligible expected inverse group order** whenever `E.toSharedSecret`
is efficiently computable and succeeds on all non-identity elements (zero extra assumption). -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem EncodedGapDH.negligible_expected_inv_order {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    (hEGDH : EncodedGapDH F E setup)
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    (hNonzero : ∀ d (P : F.Carrier d), P ≠ 0 → (E.toSharedSecret d P).isSome) :
    Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hAdv := hEGDH (encodedGapDHOneAdversary F elemToSS)
    (isOraclePPTOn_encodedGapDHOneAdversary helem)
  have hle (n : ℕ) : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      2 * Game.succProbability (encodedGapDHWordGame F E setup
        (encodedGapDHOneAdversary F elemToSS) n) := by
    simpa only [encodedGapDHWordGame, Game.withSetup, PMF.bind_const,
      Game.advantage_pure_false] using
      F.toPrimeOrderGroupFamily.expected_inv_order_le_mul_advantage_bind (setup n) _
        (fun _ => PMF.pure false) 2 fun d _ => by
          simpa only [ENNReal.coe_ofNat, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero,
            zero_add, encodedGapDHOneAdversary, ProbOracleComp.run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind] using
            inv_order_le_two_mul_oneAdversary helem_eq hNonzero d
  negligible using hle

/-! ### Section 4: Single-Point Pre-Population & Until-Bad Bound -/

/-- Bad-event indicator game at fixed `(d, a, b)`: returns `true` iff the ideal unprogrammed
execution of `A` queries the KDF random oracle at the challenge input `q*`. -/
-- negative-witness: exempt (bad-event indicator game for until-bad reduction, not a security game)
@[expose] noncomputable def hybridROMBadAt (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) : Game :=
  (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
  (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun ePQ =>
  match E.toSharedSecret d ((a * b) • F.generator d) with
  | none => PMF.pure false
  | some ssTStar =>
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩
    (BitString.uniformList (outLen n)).bind fun kStar =>
    (ProbOracleComp.runWith
      (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b none)
      (A.phase1 ⟨n, d, kPQ.1, pkT⟩) (fun _ => none)).bind fun (stA, c₁) =>
    (ProbOracleComp.runWith
      (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2 pkT b
        (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
      (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩) c₁).map
      fun (_, c₂) => decide (c₂ qStar ≠ none)

/-- Rewrite `hybridROMCCA2At` into a single combined `ProbOracleComp.runWith` over the KDF random
oracle pre-populated at `qStar ↦ some kStar` when `isReal = true`, and empty when `isReal = false`.
-/
private theorem hybridROMCCA2At_eq_prepopulated (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (isReal : Bool) (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) :
    hybridROMCCA2At F E kemPQ ctx outLen isReal A n d a b =
    (ProbComp.eval (kemPQ.keyGen n)).bind fun kPQ =>
    (ProbComp.eval (kemPQ.encaps n kPQ.1)).bind fun ePQ =>
    match E.toSharedSecret d ((a * b) • F.generator d) with
    | none => PMF.pure false
    | some ssTStar =>
      let pkT := F.encode d (b • F.generator d)
      let ctTStar := F.encode d (a • F.generator d)
      let qStar := encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩
      (BitString.uniformList (outLen n)).bind fun kStar =>
      let p1 := ProbOracleComp.simulate
        (routeHybridROMQuery F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b none)
        (A.phase1 ⟨n, d, kPQ.1, pkT⟩)
      let p2 (stA : List Bool) := ProbOracleComp.simulate
        (routeHybridROMQuery F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b
          (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
        (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩)
      (ProbOracleComp.runWith (RandomOracle.answer fun _ => BitString.uniformList (outLen n))
        (p1 >>= p2)
        (if isReal then Function.update (fun _ => none) qStar (some kStar)
         else fun _ => none)).map Prod.fst := by
  unfold hybridROMCCA2At hybridROMCCA2WithKey
  peel_binds kPQ
  rw [PMF.bind_comm]
  peel_binds ePQ
  cases hss : E.toSharedSecret d ((a * b) • F.generator d) with
  | none => simp [PMF.bind_const]
  | some ssTStar =>
    have hSim (ctChal? : Option (List Bool)) {α : Type}
        (prog : FunctionOracleComp HybridROMOp α) (c) :
        ProbOracleComp.runWith
          (hybridROMOracleHandler F E kemPQ ctx outLen n d kPQ.1 kPQ.2
            (F.encode d (b • F.generator d)) b ctChal?) prog c =
        ProbOracleComp.runWith (RandomOracle.answer fun _ => BitString.uniformList (outLen n))
          (ProbOracleComp.simulate
            (routeHybridROMQuery F E kemPQ ctx n d kPQ.1 kPQ.2
              (F.encode d (b • F.generator d)) b ctChal?) prog) c :=
      (ProbOracleComp.runWith_simulate ..).symm
    cases isReal with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def, hSim,
        ProbOracleComp.runWith_bind, PMF.map_bind]
      rw [PMF.bind_comm]
    | true =>
      simp only [↓reduceIte, hSim]
      simpa only [] using RandomOracle.runWith_answer_between_eq_prepopulated
        (BitString.uniformList (outLen n))
        (encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, F.encode d (a • F.generator d), kPQ.1,
          F.encode d (b • F.generator d)⟩⟩)
        (ProbOracleComp.simulate (routeHybridROMQuery F E kemPQ ctx n d kPQ.1 kPQ.2
          (F.encode d (b • F.generator d)) b none)
          (A.phase1 ⟨n, d, kPQ.1, F.encode d (b • F.generator d)⟩))
        (fun stA kStar => ProbOracleComp.simulate
          (routeHybridROMQuery F E kemPQ ctx n d kPQ.1 kPQ.2
            (F.encode d (b • F.generator d)) b
            (some (encHybridCiphertext ⟨ePQ.2, F.encode d (a • F.generator d)⟩)))
          (A.phase2 ⟨n, stA, ⟨d, kPQ.1, F.encode d (b • F.generator d), ePQ.2,
            F.encode d (a • F.generator d), kStar⟩⟩))

/-- Pointwise until-bad bound for `hybridROMCCA2At`: the distinguishing advantage between
real (`H(q*)`) and ideal (fresh uniform `k*`) at fixed `(d, a, b)` is at most the probability
that the unprogrammed ideal execution queries the KDF random oracle at `q*`. -/
private theorem advantage_hybridROMCCA2At_le_bad {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {outLen : ℕ → ℕ} (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) :
    Game.advantage
      (hybridROMCCA2At F E kemPQ ctx outLen true A n d a b)
      (hybridROMCCA2At F E kemPQ ctx outLen false A n d a b) ≤
    Game.succProbability (hybridROMBadAt F E kemPQ ctx outLen A n d a b) := by
  rw [hybridROMCCA2At_eq_prepopulated F E kemPQ ctx outLen true,
    hybridROMCCA2At_eq_prepopulated F E kemPQ ctx outLen false, hybridROMBadAt]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun kPQ _ =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun ePQ _ => ?_
  cases hss : E.toSharedSecret d ((a * b) • F.generator d) with
  | none => rw [Game.advantage_self]; exact zero_le
  | some ssTStar =>
    refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun kStar _ => ?_
    let pkT := F.encode d (b • F.generator d)
    let ctTStar := F.encode d (a • F.generator d)
    let p1 := ProbOracleComp.simulate (routeHybridROMQuery F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b none)
      (A.phase1 ⟨n, d, kPQ.1, pkT⟩)
    let p2 stA := ProbOracleComp.simulate (routeHybridROMQuery F E kemPQ ctx n d kPQ.1 kPQ.2 pkT b
      (some (encHybridCiphertext ⟨ePQ.2, ctTStar⟩)))
      (A.phase2 ⟨n, stA, ⟨d, kPQ.1, pkT, ePQ.2, ctTStar, kStar⟩⟩)
    have hprog := RandomOracle.programmed_bounds_prob (BitString.uniformList (outLen n)) (p1 >>= p2)
      (encKDFInput ⟨ePQ.1, ssTStar, ctx ⟨n, ePQ.2, ctTStar, kPQ.1, pkT⟩⟩) kStar true
    rw [← Probability.PMF.map_decide_apply_true] at hprog
    simp only [p1, p2, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate,
      PMF.map_bind] at hprog
    exact NNReal.coe_le_coe.mp (by
      unfold hybridROMOracleHandler
      simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate, PMF.map_bind,
        Bool.false_eq_true, ↓reduceIte] using
        Game.advantage_le_of_apply_le (PMF.apply_ne_top _ _) hprog.1 hprog.2)

/-! ### Section 5: Certified `EncodedGapDH` Table Simulator & Reduction -/

/-- One entry in the `EncodedGapDH` word-level simulation table for UG and CG:
* `isDecaps = false`: a direct `.kdf` query `(wordA = rawWord, key)`.
* `isDecaps = true`: a `.decaps` query `(wordA = ssPQ, wordB = ctT, wordC = ctx, key)`. -/
structure HybridROMSimEntry where
  /-- `false` for a `.kdf` query, `true` for a `.decaps` query. -/
  isDecaps : Bool
  /-- Raw KDF input word (for `.kdf`) or decapsulated `ssPQ` (for `.decaps`). -/
  wordA : List Bool
  /-- Empty (for `.kdf`) or encoded group element `ctT` (for `.decaps`). -/
  wordB : List Bool
  /-- Empty (for `.kdf`) or combiner context word `ctx` (for `.decaps`). -/
  wordC : List Bool
  /-- Sampled `outLen n`-bit KDF reply. -/
  key : List Bool
  deriving DecidableEq

/-- Framed encoding of `HybridROMSimEntry`. -/
private enc_structure encHybridROMSimEntry : HybridROMSimEntry where
  isDecaps : encBool, wordA : encBits, wordB : encBits, wordC : encBits, key : encBits

/-- Match a simulation table entry against a direct `.kdf` query `w` using `queryDDHWord`. -/
@[expose] def romKdfSelect (w : List Bool) (e : HybridROMSimEntry) :
    FunctionOracleComp Unit (Option (List Bool)) :=
  if e.isDecaps then
    match decKDFInputWord w with
    | some x =>
      if x.ss₁ == e.wordA && x.ctx == e.wordC then
        (fun b => if b then some e.key else none) <$> queryDDHWord e.wordB x.ss₂
      else pure none
    | none => pure none
  else
    pure (if e.wordA == w then some e.key else none)

/-- Match a simulation table entry against a `.decaps` query `(ssPQ, ctT, ctx)` using
`queryDDHWord`. -/
@[expose] def romDecapsSelect (ssPQ ctT ctx : List Bool) (e : HybridROMSimEntry) :
    FunctionOracleComp Unit (Option (List Bool)) :=
  if e.isDecaps then
    pure (if e.wordA == ssPQ && e.wordB == ctT && e.wordC == ctx then some e.key else none)
  else
    match decKDFInputWord e.wordA with
    | some x =>
      if x.ss₁ == ssPQ && x.ctx == ctx then
        (fun b => if b then some e.key else none) <$> queryDDHWord ctT x.ss₂
      else pure none
    | none => pure none

/-- Look up the first matching entry in `table`, or sample a fresh `m`-bit key and prepend
`mkEntry key`. -/
@[expose] noncomputable def romSimLookup (m : ℕ)
    (select : HybridROMSimEntry → FunctionOracleComp Unit (Option (List Bool)))
    (mkEntry : List Bool → HybridROMSimEntry) (table : List HybridROMSimEntry) :
    FunctionOracleComp Unit (List Bool × List HybridROMSimEntry) := do
  match ← table.findSomeM? select with
  | some key => return (key, table)
  | none =>
    let key ← ProbOracleComp.sample (BitString.sampleList m)
    return (key, mkEntry key :: table)

/-- Stateful `EncodedGapDH` query simulator handling both `.kdf` and `.decaps` queries (for Phase 1
when `ctChal? = none` and Phase 2 when `ctChal? = some chalCT`). Handles identity ciphertexts
`ctT == F.encode d 0` directly via `elemToSS (d, F.encode d 0)` without DDH calls. -/
@[expose] noncomputable def hybridROMSimHandler (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pkPQ skPQ pkT : List Bool) (ctChal? : Option (List Bool))
    (req : HybridROMOp × List Bool) (table : List HybridROMSimEntry) :
    FunctionOracleComp Unit (List Bool × List HybridROMSimEntry) :=
  match req with
  | (.kdf, w) =>
    romSimLookup (outLen n) (romKdfSelect w) (fun k => ⟨false, w, [], [], k⟩) table
  | (.decaps, ctWord) =>
    let ct := decHybridCiphertext.decode ctWord
    if ctChal? == some ctWord ||
        !(isCanonicalHybridCT ctWord && kemPQ.ctSpace n ct.pq && F.isElem (d, ct.trad)) then
      pure ([], table)
    else
      match kemPQ.decaps n skPQ ct.pq with
      | none => pure ([], table)
      | some ssPQ =>
        let ctxW := ctx ⟨n, ct.pq, ct.trad, pkPQ, pkT⟩
        if ct.trad == F.encode d 0 then
          match elemToSS (d, F.encode d 0) with
          | none => pure ([], table)
          | some z₀ => do
            let w := encKDFInput ⟨ssPQ, z₀, ctxW⟩
            let (k, t') ← romSimLookup (outLen n) (romKdfSelect w)
              (fun k => ⟨false, w, [], [], k⟩) table
            return (encSilentOption encBits (some k), t')
        else do
          let (k, t') ← romSimLookup (outLen n) (romDecapsSelect ssPQ ct.trad ctxW)
            (fun k => ⟨true, ssPQ, ct.trad, ctxW, k⟩) table
          return (encSilentOption encBits (some k), t')

/-- Test whether a `.kdf` table entry's `ss₂` field satisfies `queryDDHWord cTStar ss₂`. -/
@[expose] def extractEncodedDHSelect (cTStar : List Bool) (e : HybridROMSimEntry) :
    FunctionOracleComp Unit (Option (List Bool)) :=
  if e.isDecaps then pure none
  else
    match decKDFInputWord e.wordA with
    | some x => (fun b => if b then some x.ss₂ else none) <$> queryDDHWord cTStar x.ss₂
    | none => pure none

/-- Scan `table` for the first `.kdf` entry whose `ss₂` satisfies `queryDDHWord cTStar ss₂`. -/
@[expose] def extractEncodedDHWord (cTStar : List Bool) (table : List HybridROMSimEntry) :
    FunctionOracleComp Unit (List Bool) :=
  (fun r => r.getD []) <$> table.findSomeM? (extractEncodedDHSelect cTStar)

/-- Bundled Phase-1 caller state for `hybridROMToEncodedGapDH`. -/
private structure ROMGapDHPhase1Caller (F : PrimeOrderGroupFamily) where
  input : GapCDHInput F
  pkPQ : List Bool
  skPQ : List Bool

/-- Framed encoding of `ROMGapDHPhase1Caller F`. -/
private enc_structure encROMGapDHPhase1Caller (F : PrimeOrderGroupFamily) :
    ROMGapDHPhase1Caller F where
  input : (encGapCDHInput F), pkPQ : encBits, skPQ : encBits

/-- Bundled Phase-2 caller state for `hybridROMToEncodedGapDH`. -/
private structure ROMGapDHPhase2Caller (F : PrimeOrderGroupFamily) where
  input : GapCDHInput F
  pkPQ : List Bool
  skPQ : List Bool
  stA : List Bool
  table₁ : List HybridROMSimEntry
  ctPQ : List Bool
  kStar : List Bool

/-- Framed encoding of `ROMGapDHPhase2Caller F`. -/
private enc_structure encROMGapDHPhase2Caller (F : PrimeOrderGroupFamily) :
    ROMGapDHPhase2Caller F where
  input : (encGapCDHInput F), pkPQ : encBits, skPQ : encBits, stA : encBits,
  table₁ : (encList encHybridROMSimEntry), ctPQ : encBits, kStar : encBits

/-- Interpret a `HybridROMOp` oracle program under `hybridROMSimHandler` starting from `table₀`. -/
@[expose] noncomputable def romSimRun (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pkPQ skPQ pkT : List Bool) (ctChal? : Option (List Bool))
    {α : Type} (prog : FunctionOracleComp HybridROMOp α) (table₀ : List HybridROMSimEntry) :
    FunctionOracleComp Unit (α × List HybridROMSimEntry) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (hybridROMSimHandler F elemToSS kemPQ ctx outLen n d pkPQ skPQ pkT ctChal?))
    prog).run table₀

/-- Explicit uniform strict oracle-PPT `EncodedGapDH` reduction for both UG and CG: simulates
Phase 1 and Phase 2 using `hybridROMSimHandler` and extracts `ssT*` from `.kdf` entries via
`extractEncodedDHWord`. -/
@[expose] noncomputable def hybridROMToEncodedGapDH (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) : F.GapCDHAdversary :=
  fun input => do
    let kPQ ← ProbOracleComp.sample (kemPQ.keyGen input.secParam)
    let (stA, table₁) ← romSimRun F elemToSS kemPQ ctx outLen input.secParam input.groupParameters
      kPQ.1 kPQ.2 input.rightPublic none
      (A.phase1 ⟨input.secParam, input.groupParameters, kPQ.1, input.rightPublic⟩) []
    let ePQ ← ProbOracleComp.sample (kemPQ.encaps input.secParam kPQ.1)
    let kStar ← ProbOracleComp.sample (BitString.sampleList (outLen input.secParam))
    let (_, table₂) ← romSimRun F elemToSS kemPQ ctx outLen input.secParam input.groupParameters
      kPQ.1 kPQ.2 input.rightPublic (some (encHybridCiphertext ⟨ePQ.2, input.leftPublic⟩))
      (A.phase2 ⟨input.secParam, stA, ⟨input.groupParameters, kPQ.1, input.rightPublic,
        ePQ.2, input.leftPublic, kStar⟩⟩) table₁
    extractEncodedDHWord input.leftPublic table₂

/-- Algebraic helper step (not a standalone averaging headline theorem) shared by UG and CG:
lifts a fixed-`(d, b)` (`b ≠ 0`) `a`-averaged bound on `hybridROMBadAt` against
`hybridROMToEncodedGapDH` plus an auxiliary game `extra d a b` (`PMF.pure false` for UG, `C2PRI`
game for CG) and `c / F.order d` into a `hybridROMCCA2RealGame` vs `hybridROMCCA2IdealGame`
advantage bound. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_hybridROMCCA2_of_reduction_le {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {setup : ℕ → PMF F.Desc}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily) (n : ℕ)
    (extra : (d : F.Desc) → ZMod (F.order d) → ZMod (F.order d) → Game) (c : ℝ≥0)
    (hFixed : ∀ d ∈ (setup n).support, ∀ b : ZMod (F.order d), b ≠ 0 →
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          hybridROMBadAt F E kemPQ ctx outLen A n d a b) ≤
        Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (ProbComp.eval ((hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
            ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
            fun req => pure (encodedDDHFunctionOracle F E d b req.2))).map
            fun guess => decide (E.toSharedSecret d ((a * b) • F.generator d) = some guess)) +
        Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          extra d a b) +
        c * (F.order d : ℝ≥0)⁻¹) :
    Game.advantage
        (hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n)
        (hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n) ≤
      Game.succProbability (encodedGapDHWordGame F E setup
        (hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A) n) +
      Game.succProbability ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b => extra d a b) +
      (c + 1) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      4 / 2 ^ n := by
  let R := hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A
  let μ (d : F.Desc) := PMF.uniformOfFintype (ZMod (F.order d))
  let gAt (isReal : Bool) (d : F.Desc) := (μ d).bind fun a => (μ d).bind fun b =>
    hybridROMCCA2At F E kemPQ ctx outLen isReal A n d a b
  let eAt (d : F.Desc) := (μ d).bind fun a => (μ d).bind fun b => extra d a b
  have hSmp (isReal : Bool) : Game.advantage ((setup n).bind fun d =>
      (F.sampleExp n d).eval.bind fun a => (F.sampleExp n d).eval.bind fun b =>
        hybridROMCCA2At F E kemPQ ctx outLen isReal A n d a b)
      ((setup n).bind (gAt isReal)) ≤ 2 / 2 ^ n :=
    Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
      F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d _
  have hHop : Game.advantage (hybridROMCCA2RealGame F E setup kemPQ ctx outLen A n)
      (hybridROMCCA2IdealGame F E setup kemPQ ctx outLen A n) ≤
      Game.advantage ((setup n).bind (gAt true)) ((setup n).bind (gAt false)) + 4 / 2 ^ n := by
    dsimp only [hybridROMCCA2RealGame, hybridROMCCA2IdealGame]
    game_trans [(setup n).bind (gAt true), (setup n).bind (gAt false)] using
      [hSmp true, le_rfl, hSmp false]
  refine hHop.trans (add_le_add ?_ le_rfl)
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
    ENNReal.coe_toNNReal (F.toPrimeOrderGroupFamily.expected_inv_order_ne_top (setup n))]
  have hAff := Game.coe_advantage_bind_le_affine_tsum (setup n) (gAt true) (gAt false)
    (b := 0) (c := 1) (err := fun d => encodedGapDHWordGame F E (fun _ => PMF.pure d) R n true +
      eAt d true + ((c + 1 : ℝ≥0) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) fun d hd => by
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    have hqne : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    have hAdv : Game.advantage (gAt true d) (gAt false d) ≤
        Game.succProbability ((μ d).bind fun b => (μ d).bind fun a =>
          hybridROMBadAt F E kemPQ ctx outLen A n d a b) := by
      have hcomm (flag : Bool) : gAt flag d = (μ d).bind fun b => (μ d).bind fun a =>
          hybridROMCCA2At F E kemPQ ctx outLen flag A n d a b := PMF.bind_comm _ _ _
      rw [hcomm true, hcomm false]
      exact Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun b _ =>
        Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun a _ =>
          advantage_hybridROMCCA2At_le_bad A n d a b
    have hPerD := hAdv.trans ((Game.succProbability_bind_uniform_le_inv_add (0 : ZMod (F.order d))
      (fun b => (μ d).bind fun a => hybridROMBadAt F E kemPQ ctx outLen A n d a b) _
      (hFixed d hd)).trans_eq
      (c := Game.succProbability (encodedGapDHWordGame F E (fun _ => PMF.pure d) R n) +
        Game.succProbability (eAt d) + (c + 1) * (F.order d : ℝ≥0)⁻¹) (by
        simp only [Finset.sum_add_distrib, mul_add]
        rw [← div_eq_inv_mul, ← Game.succProbability_uniform,
          ← div_eq_inv_mul, ← Game.succProbability_uniform]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card, ← mul_assoc,
          inv_mul_cancel₀ hqne, one_mul, add_mul]
        rw [show ((μ d).bind fun b => (μ d).bind fun a => _) =
            encodedGapDHWordGame F E (fun _ => PMF.pure d) R n by
          simp only [encodedGapDHWordGame, Game.withSetup, PMF.pure_bind, ProbComp.eval_bind,
            ProbComp.eval_pure, ProbComp.eval_uniform]
          exact PMF.bind_comm (μ d) (μ d) _, PMF.bind_comm (μ d) (μ d) (fun b a => extra d a b)]
        ac_rfl))
    simpa only [zero_add, one_mul, ENNReal.coe_add, ENNReal.coe_mul,
      Game.coe_succProbability_ennreal, ENNReal.coe_inv hqne, ENNReal.coe_natCast] using
      ENNReal.coe_le_coe.mpr hPerD
  simpa only [eAt, encodedGapDHWordGame, Game.withSetup, PMF.pure_bind, zero_add, one_mul,
    mul_add, tsum_add, mul_left_comm (setup n _) ((c + 1 : ℝ≥0) : ℝ≥0∞), ENNReal.tsum_mul_left,
    PMF.bind_apply] using hAff

/-- Support step lemma for `romSimLookup`: either preserves `table` or prepends one fresh
`m`-bit-keyed entry. -/
private theorem romSimLookup_step {m : ℕ}
    {select : HybridROMSimEntry → FunctionOracleComp Unit (Option (List Bool))}
    {mkEntry : List Bool → HybridROMSimEntry} {table : List HybridROMSimEntry}
    {key : List Bool} {t' : List HybridROMSimEntry}
    (hm : (key, t') ∈ OracleComp.support (romSimLookup m select mkEntry table)) :
    t' = table ∨ ∃ k, k.length = m ∧ t' = mkEntry k :: table := by
  supp_cases hm [romSimLookup] with ⟨found, _, hm⟩
  cases found with
  | some k => supp_cases hm; exact Or.inl rfl
  | none =>
    supp_cases hm with ⟨_, hk, rfl, rfl⟩
    have hlen : key.length = m := by
      simpa only [ProbOracleComp.support_sample, BitString.eval_sampleList,
        BitString.mem_support_uniformList_iff] using hk
    exact Or.inr ⟨key, hlen, rfl⟩

private theorem isOraclePPTOn_romSimLookup {α : Type} {input : α ↪ List Bool}
    {m : α → ℕ} {table : α → List HybridROMSimEntry}
    {select : α → HybridROMSimEntry → FunctionOracleComp Unit (Option (List Bool))}
    {mkEntry : α → List Bool → HybridROMSimEntry}
    (hm : ComputableInPolyTime m input encUnary)
    (htable : ComputableInPolyTime table input (encList encHybridROMSimEntry))
    (hselect : IsOraclePPTOn (encProd input encHybridROMSimEntry) (encSilentOption encBits)
      (fun p => select p.1 p.2))
    (hmk : ComputableInPolyTime (fun p : α × List Bool => mkEntry p.1 p.2)
      (encProd input encBits) encHybridROMSimEntry) :
    IsOraclePPTOn input (encProd encBits (encList encHybridROMSimEntry))
      (fun a => romSimLookup (m a) (select a) (mkEntry a) (table a)) := by
  have _ := IsOraclePPTOn.findSomeM?With htable hselect
  realize_ppt [romSimLookup]

private structure ROMSimCall (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  groupParameters : F.Desc
  pkPQ : List Bool
  skPQ : List Bool
  pkT : List Bool
  ctChal? : Option (List Bool)
  op : HybridROMOp
  arg : List Bool
  table : List HybridROMSimEntry

private enc_structure encROMSimCall (F : PrimeOrderGroupFamily) : ROMSimCall F where
  secParam : encUnary, groupParameters : F.encDesc, pkPQ : encBits, skPQ : encBits,
  pkT : encBits, ctChal? : (encSilentOption encBits), op : (encFinEnum HybridROMOp),
  arg : encBits, table : (encList encHybridROMSimEntry)

private theorem isOraclePPTOn_hybridROMSimHandler {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encROMSimCall F.toPrimeOrderGroupFamily)
      (encProd encBits (encList encHybridROMSimEntry))
      (fun c => hybridROMSimHandler F elemToSS kemPQ ctx outLen c.secParam c.groupParameters
        c.pkPQ c.skPQ c.pkT c.ctChal? (c.op, c.arg) c.table) := by
  have _ := hEffPQ.ctSpace_poly; have _ := hEffPQ.decaps_poly
  have hKdf {α : Type} {enc : α ↪ List Bool} (m : α → ℕ) (tab : α → List HybridROMSimEntry)
      (q : α → List Bool) (hm : ComputableInPolyTime m enc encUnary)
      (htab : ComputableInPolyTime tab enc (encList encHybridROMSimEntry))
      (hq : ComputableInPolyTime q enc encBits) :
      IsOraclePPTOn enc (encProd encBits (encList encHybridROMSimEntry))
        (fun a => romSimLookup (m a) (romKdfSelect (q a))
          (fun k => ⟨false, q a, [], [], k⟩) (tab a)) :=
    isOraclePPTOn_romSimLookup hm htab (by realize_oracle_ppt [romKdfSelect]) (by realize_ppt)
  have _ := hKdf (enc := encROMSimCall F.toPrimeOrderGroupFamily)
    (fun c => outLen c.secParam) (fun c => c.table) (fun c => c.arg)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ := hKdf (enc := encProd (encROMSimCall F.toPrimeOrderGroupFamily) encBits)
    (fun p => outLen p.1.secParam) (fun p => p.1.table) Prod.snd
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have _ := isOraclePPTOn_romSimLookup
    (input := encProd (encROMSimCall F.toPrimeOrderGroupFamily) (encProd encBits encBits))
    (m := fun p => outLen p.1.secParam) (table := fun p => p.1.table)
    (select := fun p e => romDecapsSelect p.2.1 (decHybridCiphertext.decode p.1.arg).trad p.2.2 e)
    (mkEntry := fun p k => ⟨true, p.2.1, (decHybridCiphertext.decode p.1.arg).trad, p.2.2, k⟩)
    (by realize_ppt) (by realize_ppt) (by realize_oracle_ppt [romDecapsSelect]) (by realize_ppt)
  unfold hybridROMSimHandler; realize_oracle_ppt

/-- Structural characterization of any table update produced in the support of
`hybridROMSimHandler`: either `res.2 = table`, or one new entry `e` is prepended — either a `.kdf`
entry (`isDecaps = false`), a zero-element `.decaps` entry (`isDecaps = false`), or a valid
non-zero `.decaps` entry (`isDecaps = true`). -/
theorem hybridROMSimHandler_table_cases {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {ctChal? : Option (List Bool)}
    {req : HybridROMOp × List Bool} {table : List HybridROMSimEntry}
    {res : List Bool × List HybridROMSimEntry}
    (hres : res ∈ OracleComp.support (hybridROMSimHandler F elemToSS kemPQ ctx outLen
      n d pkPQ skPQ pkT ctChal? req table)) :
    res.2 = table ∨
      ∃ k, k.length = outLen n ∧
        ((req.1 = .kdf ∧ res.2 = ⟨false, req.2, [], [], k⟩ :: table) ∨
        (req.1 = .decaps ∧
          let ct := decHybridCiphertext.decode req.2
          ctChal? ≠ some req.2 ∧ isCanonicalHybridCT req.2 = true ∧
          kemPQ.ctSpace n ct.pq = true ∧ F.isElem (d, ct.trad) = true ∧
          ∃ ssPQ, kemPQ.decaps n skPQ ct.pq = some ssPQ ∧
            ((ct.trad = F.encode d 0 ∧ ∃ z₀, elemToSS (d, F.encode d 0) = some z₀ ∧
                res.2 = ⟨false, encKDFInput ⟨ssPQ, z₀,
                  ctx ⟨n, ct.pq, ct.trad, pkPQ, pkT⟩⟩, [], [], k⟩ :: table) ∨
             (ct.trad ≠ F.encode d 0 ∧
                res.2 = ⟨true, ssPQ, ct.trad,
                  ctx ⟨n, ct.pq, ct.trad, pkPQ, pkT⟩, k⟩ :: table)))) := by
  rcases req with ⟨op, w⟩
  cases op with
  | kdf =>
    rcases romSimLookup_step hres with heq | ⟨k, hk, heq⟩
    · exact Or.inl heq
    · exact Or.inr ⟨k, hk, Or.inl ⟨rfl, heq⟩⟩
  | decaps =>
    dsimp only [hybridROMSimHandler] at hres
    by_cases hbad : (ctChal? == some w || !(isCanonicalHybridCT w &&
        kemPQ.ctSpace n (decHybridCiphertext.decode w).pq &&
        F.isElem (d, (decHybridCiphertext.decode w).trad))) = true
    · simp only [hbad, ↓reduceIte] at hres
      supp_cases hres
      exact Or.inl rfl
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hres
      obtain ⟨hne, hcan, hsp, hElem⟩ := hybrid_valid_of_not_bad hbad
      cases hdec : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none =>
        simp only [hdec] at hres
        supp_cases hres
        exact Or.inl rfl
      | some ssPQ =>
        simp only [hdec] at hres
        by_cases hzero : ((decHybridCiphertext.decode w).trad == F.encode d 0) = true
        · simp only [hzero, ↓reduceIte] at hres
          cases hz : elemToSS (d, F.encode d 0) with
          | none =>
            simp only [hz] at hres
            supp_cases hres
            exact Or.inl rfl
          | some z₀ =>
            simp only [hz] at hres
            supp_cases hres with ⟨⟨_, _⟩, hlk, rfl, rfl⟩
            rcases romSimLookup_step hlk with heq | ⟨k, hk, heq⟩
            · exact Or.inl heq
            · exact Or.inr ⟨k, hk, Or.inr ⟨rfl, beq_eq_false_iff_ne.mp hne, hcan, hsp, hElem,
                ssPQ, hdec, Or.inl ⟨beq_iff_eq.mp hzero, z₀, rfl, heq⟩⟩⟩
        · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hres
          supp_cases hres with ⟨⟨_, _⟩, hlk, rfl, rfl⟩
          rcases romSimLookup_step hlk with heq | ⟨k, hk, heq⟩
          · exact Or.inl heq
          · exact Or.inr ⟨k, hk, Or.inr ⟨rfl, beq_eq_false_iff_ne.mp hne, hcan, hsp, hElem,
              ssPQ, hdec, Or.inr ⟨fun h => hzero (by rw [h, beq_self_eq_true]), heq⟩⟩⟩

private theorem hybridROMSimHandler_step {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {Caller : Type} {input : Caller ↪ List Bool}
    {n : Caller → ℕ} {d : Caller → F.Desc} {pkPQ skPQ pkT : Caller → List Bool}
    {ctChal? : Caller → Option (List Bool)}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input F.encDesc)
    (hpkPQ : ComputableInPolyTime pkPQ input encBits)
    (hskPQ : ComputableInPolyTime skPQ input encBits)
    (hpkT : ComputableInPolyTime pkT input encBits) :
    ∃ entryBound : Caller → List Bool → ℕ,
      PolyBounded (fun p : Caller × List Bool => (encProd input encBits p).length)
        (fun ⟨c, w⟩ => entryBound c w) ∧
      ∀ (c : Caller) (req : HybridROMOp × List Bool) (table : List HybridROMSimEntry)
        (res : List Bool × List HybridROMSimEntry),
        res ∈ OracleComp.support (hybridROMSimHandler F elemToSS kemPQ ctx outLen
          (n c) (d c) (pkPQ c) (skPQ c) (pkT c) (ctChal? c) req table) →
        res.2 = table ∨
          ∃ e, res.2 = e :: table ∧ (encHybridROMSimEntry e).length ≤ entryBound c req.2 := by
  have _ := hEffPQ.decaps_poly
  let ssW (p : Caller × List Bool) :=
    (kemPQ.decaps (n p.1) (skPQ p.1) (decHybridCiphertext.decode p.2).pq).getD []
  let ctxW (p : Caller × List Bool) := let ct := decHybridCiphertext.decode p.2
    ctx ⟨n p.1, ct.pq, ct.trad, pkPQ p.1, pkT p.1⟩
  let z0W (p : Caller × List Bool) := (elemToSS (d p.1, F.encode (d p.1) 0)).getD []
  have hLen (f : Caller × List Bool → List Bool)
      (hf : ComputableInPolyTime f (encProd input encBits) encBits) :
      PolyBounded (fun p => (encProd input encBits p).length) (fun p => (f p).length) := by
    simpa only [encBits_apply] using hf.polyBounded_length
  have hssLen := hLen ssW (by realize_ppt [ssW])
  have hctxLen := hLen ctxW (by realize_ppt [ctxW])
  have hz0Len := hLen z0W (by realize_ppt [z0W])
  let eb (c : Caller) (w : List Bool) : ℕ :=
    8 * w.length + 8 * (ssW (c, w)).length + 8 * (z0W (c, w)).length +
      8 * (ctxW (c, w)).length + outLen (n c) + 20
  refine ⟨eb, by unfold eb; growth_poly, fun c req table res hres => ?_⟩
  rcases hybridROMSimHandler_table_cases hres with heq | ⟨k, hk, hcase⟩
  · exact Or.inl heq
  · rcases hcase with ⟨_, heq⟩ | ⟨_, _, hcan, _, _, ssPQ, hdec, ⟨_, z₀, hz, heq⟩ | ⟨_, heq⟩⟩
    · exact Or.inr ⟨_, heq, by enc_len [encHybridROMSimEntry_apply, eb, hk]⟩
    · have hssEq : ssPQ.length = (ssW (c, req.2)).length := by simp [ssW, hdec]
      have hzEq : z₀.length = (z0W (c, req.2)).length := by simp [z0W, hz]
      exact Or.inr ⟨_, heq, by
        enc_len [encHybridROMSimEntry_apply, encKDFInput_apply, eb, ctxW, hk, hssEq, hzEq]⟩
    · have hssEq : ssPQ.length = (ssW (c, req.2)).length := by simp [ssW, hdec]
      have htrad : (decHybridCiphertext.decode req.2).trad.length ≤ req.2.length := by
        conv_rhs => rw [(beq_iff_eq.mp hcan).symm]
        enc_len [encHybridCiphertext_apply]
      exact Or.inr ⟨_, heq, by enc_len [encHybridROMSimEntry_apply, eb, ctxW, hk, hssEq, htrad]⟩

private theorem isOraclePPTOn_hybridROMSimRun {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {Caller In Out : Type} {encC : Caller ↪ List Bool} {encIn : In ↪ List Bool}
    {encOut : Out ↪ List Bool} {prog : In → FunctionOracleComp HybridROMOp Out}
    (hProg : IsOraclePPTOn encIn encOut prog)
    {prepare : Caller → In} (hPrep : ComputableInPolyTime prepare encC encIn)
    {n : Caller → ℕ} {d : Caller → F.Desc} {pkPQ skPQ pkT : Caller → List Bool}
    {ctChal? : Caller → Option (List Bool)} {init : Caller → List HybridROMSimEntry}
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc)
    (hpkPQ : ComputableInPolyTime pkPQ encC encBits)
    (hskPQ : ComputableInPolyTime skPQ encC encBits)
    (hpkT : ComputableInPolyTime pkT encC encBits)
    (hctChal : ComputableInPolyTime ctChal? encC (encSilentOption encBits))
    (hInit : ComputableInPolyTime init encC (encList encHybridROMSimEntry)) :
    IsOraclePPTOn encC (encProd encOut (encList encHybridROMSimEntry))
      (fun c => romSimRun F elemToSS kemPQ ctx outLen (n c) (d c) (pkPQ c) (skPQ c) (pkT c)
        (ctChal? c) (prog (prepare c)) (init c)) := by
  have hSim := isOraclePPTOn_hybridROMSimHandler (F := F) helem hEffPQ hctx houtLen
  obtain ⟨b, hbPoly, hb⟩ := hybridROMSimHandler_step (F := F) (ctChal? := ctChal?)
    helem hEffPQ hctx houtLen hn hd hpkPQ hskPQ hpkT
  unfold romSimRun
  exact hProg.run_interpret_preprocess_open_of_cons_le
    (input := encC) (operationEncoding := encFinEnum HybridROMOp)
    (entryEncoding := encHybridROMSimEntry) (prepare := prepare)
    (handler := fun c req tab => hybridROMSimHandler F elemToSS kemPQ ctx outLen
      (n c) (d c) (pkPQ c) (skPQ c) (pkT c) (ctChal? c) req tab)
    (initial := init) (entryBound := b) hPrep
    (hSim.preprocess
      (prepare := fun p : Caller × (HybridROMOp × List Bool) × List HybridROMSimEntry =>
        ⟨n p.1, d p.1, pkPQ p.1, skPQ p.1, pkT p.1, ctChal? p.1, p.2.1.1, p.2.1.2, p.2.2⟩)
      (by realize_ppt [encHandlerCall]))
    hInit hbPoly hb

/-- **Uniform strict oracle-PPT certificate** for `hybridROMToEncodedGapDH`. -/
theorem isOraclePPTOn_hybridROMToEncodedGapDH {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : HybridROMCCA2Adversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (hybridROMToEncodedGapDH F elemToSS kemPQ ctx outLen A) := by
  have _ := hEffPQ.keyGen_ppt
  have _ := hEffPQ.encaps_ppt
  let run1 (c : ROMGapDHPhase1Caller F.toPrimeOrderGroupFamily) :=
    romSimRun F elemToSS kemPQ ctx outLen c.input.secParam c.input.groupParameters
      c.pkPQ c.skPQ c.input.rightPublic none
      (A.phase1 ⟨c.input.secParam, c.input.groupParameters, c.pkPQ, c.input.rightPublic⟩) []
  let run2 (c : ROMGapDHPhase2Caller F.toPrimeOrderGroupFamily) :=
    romSimRun F elemToSS kemPQ ctx outLen c.input.secParam c.input.groupParameters
      c.pkPQ c.skPQ c.input.rightPublic
      (some (encHybridCiphertext ⟨c.ctPQ, c.input.leftPublic⟩))
      (A.phase2 ⟨c.input.secParam, c.stA, ⟨c.input.groupParameters, c.pkPQ, c.input.rightPublic,
        c.ctPQ, c.input.leftPublic, c.kStar⟩⟩) c.table₁
  have hP1 : IsOraclePPTOn (encROMGapDHPhase1Caller F.toPrimeOrderGroupFamily)
      (encProd encBits (encList encHybridROMSimEntry)) run1 :=
    isOraclePPTOn_hybridROMSimRun helem hEffPQ hctx houtLen hA.phase1
      (prepare := fun c : ROMGapDHPhase1Caller F.toPrimeOrderGroupFamily =>
        ⟨c.input.secParam, c.input.groupParameters, c.pkPQ, c.input.rightPublic⟩)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hP2 : IsOraclePPTOn (encROMGapDHPhase2Caller F.toPrimeOrderGroupFamily)
      (encProd encBool (encList encHybridROMSimEntry)) run2 :=
    isOraclePPTOn_hybridROMSimRun helem hEffPQ hctx houtLen hA.phase2
      (prepare := fun c : ROMGapDHPhase2Caller F.toPrimeOrderGroupFamily =>
        ⟨c.input.secParam, c.stA, ⟨c.input.groupParameters, c.pkPQ, c.input.rightPublic,
          c.ctPQ, c.input.leftPublic, c.kStar⟩⟩)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hExt : IsOraclePPTOn
      (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) (encList encHybridROMSimEntry))
      encBits (fun p => extractEncodedDHWord p.1.leftPublic p.2) := by
    have _ := IsOraclePPTOn.findSomeM?With
      (input := encProd (encGapCDHInput F.toPrimeOrderGroupFamily) (encList encHybridROMSimEntry))
      (list := Prod.snd) (select := fun p e => extractEncodedDHSelect p.1.leftPublic e)
      (by realize_ppt) (by realize_oracle_ppt [extractEncodedDHSelect])
    realize_oracle_ppt [extractEncodedDHWord]
  change IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits (fun input => do
    let kPQ ← ProbOracleComp.sample (kemPQ.keyGen input.secParam)
    let (stA, table₁) ← run1 ⟨input, kPQ.1, kPQ.2⟩
    let ePQ ← ProbOracleComp.sample (kemPQ.encaps input.secParam kPQ.1)
    let kStar ← ProbOracleComp.sample (BitString.sampleList (outLen input.secParam))
    let (_, table₂) ← run2 ⟨input, kPQ.1, kPQ.2, stA, table₁, ePQ.2, kStar⟩
    extractEncodedDHWord input.leftPublic table₂)
  realize_oracle_ppt

/-! ### Section 6: Shared Parameterized Lazy-ROM Simulator -/

/-- Environment for closed lazy-ROM simulation of `hybridROMOracleHandler` using a known
exponent representative `bNat` and shared-secret encoding `elemToSS`. -/
structure HybridROMLazyEnv (F : PrimeOrderGroupFamily) where
  /-- Security parameter `n`, encoded in unary. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : F.Desc
  /-- Traditional group secret exponent (non-negative integer representative). -/
  bNat : ℕ
  /-- Post-quantum public key `pk_PQ`. -/
  pkPQ : List Bool
  /-- Post-quantum secret key `sk_PQ`. -/
  skPQ : List Bool
  /-- Encoded traditional public key `pk_T`. -/
  pkT : List Bool
  /-- Optional challenge hybrid ciphertext word excluded during Phase 2. -/
  ctChal? : Option (List Bool)

/-- Framed encoding of `HybridROMLazyEnv F`. -/
enc_structure encHybridROMLazyEnv (F : PrimeOrderGroupFamily) : HybridROMLazyEnv F where
  secParam : encUnary, groupParameters : F.encDesc, bNat : encNat, pkPQ : encBits, skPQ : encBits,
  pkT : encBits, ctChal? : (encSilentOption encBits)

/-- Parameterized closed lazy KDF random-oracle handler over `Aux × List (List Bool × List Bool)`
simulating `hybridROMOracleHandler` via `Cslib.memoize`, with caller-supplied decapsulation hook
`onDecaps` (e.g., `Unit` no-op for shared-seed distinguishers or collision recording for CG `C2PRI`
extraction). -/
@[expose] noncomputable def hybridROMLazyHandler (F : DecodablePrimeOrderGroupFamily)
    (elemToSS : F.Desc × List Bool → Option (List Bool))
    (kemPQ : WordKEM) (ctx : ContextInput → List Bool) (outLen : ℕ → ℕ)
    {Aux : Type}
    (onDecaps : HybridCiphertext (List Bool) (List Bool) → List Bool → Aux → Aux)
    (env : HybridROMLazyEnv F.toPrimeOrderGroupFamily)
    (req : HybridROMOp × List Bool) (st : Aux × List (List Bool × List Bool)) :
    ProbComp (List Bool × (Aux × List (List Bool × List Bool))) :=
  if req.1 == .kdf then do
    let res ← Cslib.memoize (fun _ => BitString.sampleList (outLen env.secParam)) req.2 st.2
    return (res.1, (st.1, res.2))
  else
    let ct := decHybridCiphertext.decode req.2
    if (env.ctChal? == some req.2) ||
        !(isCanonicalHybridCT req.2 && kemPQ.ctSpace env.secParam ct.pq) then
      pure ([], st)
    else
      match kemPQ.decaps env.secParam env.skPQ ct.pq with
      | none => pure ([], st)
      | some ssPQ =>
        if !F.isElem (env.groupParameters, ct.trad) then
          pure ([], st)
        else
          match elemToSS (env.groupParameters, F.smul (env.groupParameters, env.bNat, ct.trad)) with
          | none => pure ([], st)
          | some ssT => do
            let aux' := onDecaps ct ssPQ st.1
            let q := encKDFInput ⟨ssPQ, ssT,
              ctx ⟨env.secParam, ct.pq, ct.trad, env.pkPQ, env.pkT⟩⟩
            let res ← Cslib.memoize (fun _ => BitString.sampleList (outLen env.secParam)) q st.2
            return (encSilentOption encBits (some res.1), (aux', res.2))

/-- Random-oracle handler augmented with auxiliary state `Aux` matching `hybridROMLazyHandler`
under `RandomOracle.ofList`. -/
@[expose] noncomputable def hybridROMFlaggedOracleHandler (F : DecodablePrimeOrderGroupFamily)
    (E : SharedSecretEncoding F) (kemPQ : WordKEM) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) {Aux : Type}
    (onDecaps : HybridCiphertext (List Bool) (List Bool) → List Bool → Aux → Aux)
    (n : ℕ) (d : F.Desc) (pkPQ skPQ pkT : List Bool) (b : ZMod (F.order d))
    (ctChal? : Option (List Bool)) (req : HybridROMOp × List Bool)
    (st : Aux × RandomOracle.Cache (fun _ : List Bool => List Bool)) :
    PMF (List Bool × (Aux × RandomOracle.Cache (fun _ : List Bool => List Bool))) :=
  match req.1 with
  | .kdf =>
    (RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) req.2 st.2).map
      fun (r, c') => (r, (st.1, c'))
  | .decaps =>
    let ct := decHybridCiphertext.decode req.2
    if (ctChal? == some req.2) || !(isCanonicalHybridCT req.2 && kemPQ.ctSpace n ct.pq) then
      PMF.pure ([], st)
    else
      match kemPQ.decaps n skPQ ct.pq with
      | none => PMF.pure ([], st)
      | some ssPQ =>
        match F.decode d ct.trad with
        | none => PMF.pure ([], st)
        | some U =>
          match E.toSharedSecret d (b • U) with
          | none => PMF.pure ([], st)
          | some ssT =>
            let aux' := onDecaps ct ssPQ st.1
            let q := encKDFInput ⟨ssPQ, ssT, ctx ⟨n, ct.pq, ct.trad, pkPQ, pkT⟩⟩
            (RandomOracle.answer (fun _ => BitString.uniformList (outLen n)) q st.2).map
              fun (r, c') => (encSilentOption encBits (some r), (aux', c'))

/-- **Uniform strict-PPT certificate** for `hybridROMLazyHandler`. -/
theorem isPPTOn_hybridROMLazyHandler {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {Caller Aux : Type} {input : Caller ↪ List Bool} {encAux : Aux ↪ List Bool}
    {mkEnv : Caller → HybridROMLazyEnv F.toPrimeOrderGroupFamily}
    {onDecaps : Caller → HybridCiphertext (List Bool) (List Bool) → List Bool → Aux → Aux}
    (hmk : ComputableInPolyTime mkEnv input (encHybridROMLazyEnv F.toPrimeOrderGroupFamily))
    (hon : ComputableInPolyTime (fun p : Caller × HybridCiphertext (List Bool) (List Bool) ×
        List Bool × Aux => onDecaps p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd input (encProd encHybridCiphertext (encProd encBits encAux))) encAux)
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn
      (encHandlerCall input (encFinEnum HybridROMOp)
        (encProd encAux (encMemoCache encBits encBits)))
      (encProd encBits (encProd encAux (encMemoCache encBits encBits)))
      (fun ⟨c, req, st⟩ =>
        hybridROMLazyHandler F elemToSS kemPQ ctx outLen (onDecaps c) (mkEnv c) req st) := by
  have _ := hEffPQ.ctSpace_poly; have _ := hEffPQ.decaps_poly
  have _ := F.computableInPolyTime_isElem; have _ := F.computableInPolyTime_smul
  have _ : ComputableInPolyTime (fun x : KDFInput => encKDFInput x) encKDFInput encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := encKDFInput))
  unfold hybridROMLazyHandler
  realize_ppt [encHandlerCall]

/-- Polynomial per-query state growth for `hybridROMLazyHandler`. -/
theorem hybridROMLazyHandler_growth {F : DecodablePrimeOrderGroupFamily}
    {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {Caller Aux : Type} {input : Caller ↪ List Bool} {encAux : Aux ↪ List Bool}
    {mkEnv : Caller → HybridROMLazyEnv F.toPrimeOrderGroupFamily}
    {onDecaps : Caller → HybridCiphertext (List Bool) (List Bool) → List Bool → Aux → Aux}
    {auxGrowth : Caller → List Bool → ℕ}
    (hmk : ComputableInPolyTime mkEnv input (encHybridROMLazyEnv F.toPrimeOrderGroupFamily))
    (hauxPoly : PolyBounded (fun p : Caller × List Bool => (encProd input encBits p).length)
      (fun ⟨c, w⟩ => auxGrowth c w))
    (haux : ∀ c w ssPQ aux, isCanonicalHybridCT w = true →
      (encAux (onDecaps c (decHybridCiphertext.decode w) ssPQ aux)).length ≤
        (encAux aux).length + auxGrowth c w)
    (helem : ComputableInPolyTime elemToSS (encProd F.encDesc encBits) (encSilentOption encBits))
    (hEffPQ : kemPQ.Efficient) (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ growth : Caller → List Bool → ℕ,
      PolyBounded (fun p : Caller × List Bool => (encProd input encBits p).length)
        (fun ⟨c, w⟩ => growth c w) ∧
      ∀ c req st, ∀ res ∈ (ProbComp.eval
          (hybridROMLazyHandler F elemToSS kemPQ ctx outLen (onDecaps c) (mkEnv c) req st)).support,
        (encProd encAux (encMemoCache encBits encBits) res.2).length ≤
          (encProd encAux (encMemoCache encBits encBits) st).length + growth c req.2 := by
  have _ := hEffPQ.decaps_poly
  have _ := F.computableInPolyTime_smul
  let qWord (p : Caller × List Bool) : List Bool :=
    let e := mkEnv p.1
    let ct := decHybridCiphertext.decode p.2
    (kemPQ.decaps e.secParam e.skPQ ct.pq).elim [] fun ssPQ =>
      (elemToSS (e.groupParameters, F.smul (e.groupParameters, e.bNat, ct.trad))).elim []
        fun ssT => encKDFInput ⟨ssPQ, ssT, ctx ⟨e.secParam, ct.pq, ct.trad, e.pkPQ, e.pkT⟩⟩
  have hq : ComputableInPolyTime qWord (encProd input encBits) encBits := by realize_ppt [qWord]
  have hqLen := by simpa only [encBits_apply] using hq.polyBounded_length
  let growth (c : Caller) (w : List Bool) : ℕ :=
    2 * auxGrowth c w + 4 * w.length + 4 * (qWord (c, w)).length +
      2 * outLen (mkEnv c).secParam + 6
  refine ⟨growth, ?_, fun c ⟨op, w⟩ st res hres => ?_⟩
  · unfold growth
    growth_poly
  set e := mkEnv c with he
  have htriv (h : res ∈ (ProbComp.eval (pure ([], st))).support) :
      (encProd encAux (encMemoCache encBits encBits) res.2).length ≤
        (encProd encAux (encMemoCache encBits encBits) st).length + growth c w :=
    (by simpa [PMF.mem_support_pure_iff] using h : res = ([], st)) ▸ Nat.le_add_right _ _
  have hmemo q mres (hm : mres ∈ (ProbComp.eval (Cslib.memoize
      (fun _ => BitString.sampleList (outLen e.secParam)) q st.2)).support) := by
    simpa only [encBits_apply, he] using memoize_cache_growth_le encBits encBits
      (fun _ => BitString.uniformList (outLen e.secParam)) q st.2 (outLen e.secParam)
      (fun _ hv => (BitString.length_of_mem_support_uniformList hv).le) mres
      (by simpa only [ProbComp.eval_memoize, BitString.eval_sampleList] using hm)
  cases op with
  | kdf =>
    simp only [hybridROMLazyHandler, beq_self_eq_true, ↓reduceIte] at hres
    supp_cases hres with ⟨mres, hmres, rfl⟩
    have hcache := hmemo w mres hmres
    enc_len [growth]
  | decaps =>
    simp only [hybridROMLazyHandler, reduceCtorEq, beq_iff_eq, ↓reduceIte] at hres
    set ct := decHybridCiphertext.decode w
    by_cases hbad : ((e.ctChal? == some w) ||
        !(isCanonicalHybridCT w && kemPQ.ctSpace e.secParam ct.pq)) = true
    · exact htriv (by simpa only [hbad, ↓reduceIte] using hres)
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hres
      have hcan : isCanonicalHybridCT w = true := by
        cases h1 : (e.ctChal? == some w) <;> cases h2 : isCanonicalHybridCT w <;>
          cases h3 : kemPQ.ctSpace e.secParam ct.pq <;> simp_all
      cases hdPQ : kemPQ.decaps e.secParam e.skPQ ct.pq with
      | none => exact htriv (by simpa only [hdPQ] using hres)
      | some ssPQ =>
        simp only [hdPQ] at hres
        split_ifs at hres
        · exact htriv hres
        · cases hdT : elemToSS (e.groupParameters, F.smul (e.groupParameters, e.bNat, ct.trad)) with
          | none => exact htriv (by simpa only [hdT] using hres)
          | some ssT =>
            simp only [hdT] at hres
            supp_cases hres with ⟨mres, hmres, rfl⟩
            have hcache := hmemo _ mres hmres
            rw [show (encKDFInput ⟨ssPQ, ssT,
                ctx ⟨e.secParam, ct.pq, ct.trad, e.pkPQ, e.pkT⟩⟩).length = (qWord (c, w)).length
              by simp only [qWord, e, ct, hdPQ, hdT, Option.elim_some]] at hcache
            have haux' := haux c w ssPQ st.1 hcan
            enc_len [growth, ct]

/-- Single-step `RandomOracle.ofList` bridge from `hybridROMLazyHandler` to
`hybridROMFlaggedOracleHandler`. -/
theorem hybridROMLazyHandler_step_map {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    {Aux : Type}
    (onDecaps : HybridCiphertext (List Bool) (List Bool) → List Bool → Aux → Aux)
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {n : ℕ} {d : F.Desc} {bNat : ℕ} {pkPQ skPQ pkT : List Bool} {ctChal? : Option (List Bool)}
    (req : HybridROMOp × List Bool) (st : Aux × List (List Bool × List Bool)) :
    (ProbComp.eval (hybridROMLazyHandler F elemToSS kemPQ ctx outLen onDecaps
      ⟨n, d, bNat, pkPQ, skPQ, pkT, ctChal?⟩ req st)).map
      (Prod.map id (Prod.map id RandomOracle.ofList)) =
    hybridROMFlaggedOracleHandler F E kemPQ ctx outLen onDecaps n d pkPQ skPQ pkT
      (bNat : ZMod (F.order d)) ctChal? req (st.1, RandomOracle.ofList st.2) := by
  rcases req with ⟨op, w⟩
  rcases st with ⟨aux, cache⟩
  cases op with
  | kdf =>
    have hmem := RandomOracle.memoize_map_ofList
      (fun _ : List Bool => BitString.uniformList (outLen n)) w cache
    have hpost := congrArg (PMF.map fun p : List Bool ×
        RandomOracle.Cache (fun _ : List Bool => List Bool) => (p.1, (aux, p.2))) hmem
    simpa only [hybridROMLazyHandler, hybridROMFlaggedOracleHandler, beq_self_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq] using hpost
  | decaps =>
    have hneq : (HybridROMOp.decaps == HybridROMOp.kdf) = false := rfl
    simp only [hybridROMLazyHandler, hybridROMFlaggedOracleHandler, hneq, Bool.false_eq_true,
      ↓reduceIte]
    by_cases hbad : ((ctChal? == some w) ||
        !(isCanonicalHybridCT w && kemPQ.ctSpace n (decHybridCiphertext.decode w).pq)) = true
    · simp only [hbad, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases hdPQ : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
      | some ssPQ =>
        cases hdecU : F.decode d (decHybridCiphertext.decode w).trad with
        | none =>
          have his : F.isElem (d, (decHybridCiphertext.decode w).trad) = false := by
            simp [DecodablePrimeOrderGroupFamily.isElem, hdecU]
          simp only [his, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
            Prod.map_apply, id_eq]
        | some U =>
          have hUenc := F.encode_eq_of_decode_eq_some hdecU
          simp only [hUenc, F.isElem_encode, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            F.smul_encode, helem_eq]
          cases hssT : E.toSharedSecret d ((bNat : ZMod (F.order d)) • U) with
          | none => simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
          | some ssT =>
            have hmem := RandomOracle.memoize_map_ofList
              (fun _ : List Bool => BitString.uniformList (outLen n))
              (encKDFInput ⟨ssPQ, ssT, ctx ⟨n, (decHybridCiphertext.decode w).pq, F.encode d U,
                pkPQ, pkT⟩⟩) cache
            let aux' := onDecaps (decHybridCiphertext.decode w) ssPQ aux
            have hpost := congrArg (PMF.map fun p : List Bool ×
                RandomOracle.Cache (fun _ : List Bool => List Bool) =>
              (encSilentOption encBits (some p.1), (aux', p.2))) hmem
            simpa only [aux', ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
              BitString.eval_sampleList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
              Prod.map_apply, id_eq] using hpost

/-- Multi-step `RandomOracle.ofList` bridge from `hybridROMLazyHandler` to
`hybridROMFlaggedOracleHandler`. -/
theorem runWith_hybridROMLazyHandler_map_ofList {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {elemToSS : F.Desc × List Bool → Option (List Bool)}
    {kemPQ : WordKEM} {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ} {Aux α : Type}
    (onDecaps : HybridCiphertext (List Bool) (List Bool) → List Bool → Aux → Aux)
    (helem_eq : ∀ d (P : F.Carrier d), elemToSS (d, F.encode d P) = E.toSharedSecret d P)
    {n : ℕ} {d : F.Desc} {bNat : ℕ} {pkPQ skPQ pkT : List Bool} {ctChal? : Option (List Bool)}
    (prog : FunctionOracleComp HybridROMOp α) (st : Aux × List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun req s => ProbComp.eval
        (hybridROMLazyHandler F elemToSS kemPQ ctx outLen onDecaps
          ⟨n, d, bNat, pkPQ, skPQ, pkT, ctChal?⟩ req s)) prog st).map
      (Prod.map id (Prod.map id RandomOracle.ofList)) =
    ProbOracleComp.runWith
      (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen onDecaps n d pkPQ skPQ pkT
        (bNat : ZMod (F.order d)) ctChal?)
      prog (st.1, RandomOracle.ofList st.2) :=
  ProbOracleComp.runWith_map_state _ _ (Prod.map id RandomOracle.ofList)
    (fun req s => hybridROMLazyHandler_step_map onDecaps helem_eq req s) prog st

/-- Whenever a deterministic auxiliary-state transition `nextAux req a` leaves `a` unchanged on
`.kdf` and rejected `.decaps` queries (including `kemPQ.decaps = none`, `F.decode = none`, and
`E.toSharedSecret = none`), and agrees with `onDecaps ct ssPQ a` on accepted `.decaps` queries,
lifting `hybridROMOracleHandler` with `nextAux req a` equals `hybridROMFlaggedOracleHandler`. -/
theorem hybridROMFlaggedOracleHandler_eq_map {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {outLen : ℕ → ℕ} {Aux : Type}
    (onDecaps : HybridCiphertext (List Bool) (List Bool) → List Bool → Aux → Aux)
    (nextAux : HybridROMOp × List Bool → Aux → Aux)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    {ctChal? : Option (List Bool)} (req : HybridROMOp × List Bool) (a : Aux)
    (c : RandomOracle.Cache (fun _ : List Bool => List Bool))
    (hkdf : ∀ w, req = (.kdf, w) → nextAux req a = a)
    (hrej : ∀ w, req = (.decaps, w) →
      let ct := decHybridCiphertext.decode w
      ((ctChal? == some w) || !(isCanonicalHybridCT w && kemPQ.ctSpace n ct.pq)) = true ∨
      kemPQ.decaps n skPQ ct.pq = none ∨
      F.decode d ct.trad = none ∨
      (∃ U, F.decode d ct.trad = some U ∧ E.toSharedSecret d (b • U) = none) →
      nextAux req a = a)
    (hacc : ∀ w ssPQ U ssT, req = (.decaps, w) →
      let ct := decHybridCiphertext.decode w
      ctChal? ≠ some w → isCanonicalHybridCT w = true → kemPQ.ctSpace n ct.pq = true →
      kemPQ.decaps n skPQ ct.pq = some ssPQ →
      F.decode d ct.trad = some U → E.toSharedSecret d (b • U) = some ssT →
      nextAux req a = onDecaps ct ssPQ a) :
    (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b ctChal? req c).map
      (Prod.map id fun c' => (nextAux req a, c')) =
    hybridROMFlaggedOracleHandler F E kemPQ ctx outLen onDecaps n d pkPQ skPQ pkT b
      ctChal? req (a, c) := by
  rcases req with ⟨op, w⟩
  cases op with
  | kdf =>
    simp only [hybridROMFlaggedOracleHandler, hybridROMOracleHandler, routeHybridROMQuery,
      ProbOracleComp.runWith_query, hkdf w rfl]; rfl
  | decaps =>
    dsimp only [hybridROMFlaggedOracleHandler, hybridROMOracleHandler, routeHybridROMQuery]
    by_cases hbad : ((ctChal? == some w) ||
        !(isCanonicalHybridCT w && kemPQ.ctSpace n (decHybridCiphertext.decode w).pq)) = true
    · have hbad' : ((ctChal? == some w) || !(isCanonicalHybridCT w &&
          kemPQ.ctSpace n (decHybridCiphertext.decode w).pq &&
          F.isElem (d, (decHybridCiphertext.decode w).trad))) = true := by
        cases h1 : (ctChal? == some w) <;> cases h2 : isCanonicalHybridCT w <;>
          cases h3 : kemPQ.ctSpace n (decHybridCiphertext.decode w).pq <;> simp_all
      simp only [hbad, hbad', ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply,
        id_eq, hrej w rfl (.inl hbad)]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have ⟨hnc, hcan, hsp⟩ : (ctChal? == some w) = false ∧ isCanonicalHybridCT w = true ∧
          kemPQ.ctSpace n (decHybridCiphertext.decode w).pq = true := by
        cases h1 : (ctChal? == some w) <;> cases h2 : isCanonicalHybridCT w <;>
          cases h3 : kemPQ.ctSpace n (decHybridCiphertext.decode w).pq <;> simp_all
      cases hdecPQ : kemPQ.decaps n skPQ (decHybridCiphertext.decode w).pq with
      | none =>
        have hnext := hrej w rfl (.inr (.inl hdecPQ))
        cases F.isElem (d, (decHybridCiphertext.decode w).trad) <;>
          simp [hnc, hcan, hsp, hnext]
      | some ssPQ =>
        cases hdecU : F.decode d (decHybridCiphertext.decode w).trad with
        | none =>
          have his : F.isElem (d, (decHybridCiphertext.decode w).trad) = false := by
            simp [DecodablePrimeOrderGroupFamily.isElem, hdecU]
          simp [hnc, hcan, hsp, his, hrej w rfl (.inr (.inr (.inl hdecU)))]
        | some U =>
          have his : F.isElem (d, (decHybridCiphertext.decode w).trad) = true := by
            simp [DecodablePrimeOrderGroupFamily.isElem, hdecU]
          simp only [hnc, hcan, hsp, his, Bool.and_self, Bool.not_true, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, Option.bind_some]
          cases hssT : E.toSharedSecret d (b • U) with
          | none =>
            simp [hrej w rfl (.inr (.inr (.inr ⟨U, hdecU, hssT⟩)))]
          | some ssT =>
            have hnext := hacc w ssPQ U ssT rfl (beq_eq_false_iff_ne.mp hnc) hcan hsp hdecPQ
              hdecU hssT
            simp [hnext, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
              Function.comp_def, Prod.map_def]

/-- When `onDecaps` leaves the auxiliary state fixed at `a₀`, `hybridROMFlaggedOracleHandler` is
`hybridROMOracleHandler` lifted with constant `a₀`. -/
theorem hybridROMFlaggedOracleHandler_lift_const {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {outLen : ℕ → ℕ} {Aux : Type} (a₀ : Aux)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    {ctChal? : Option (List Bool)} (req : HybridROMOp × List Bool)
    (c : RandomOracle.Cache (fun _ : List Bool => List Bool)) :
    (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b ctChal? req c).map
      (Prod.map id fun c' => (a₀, c')) =
    hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ a => a) n d pkPQ skPQ pkT b
      ctChal? req (a₀, c) :=
  hybridROMFlaggedOracleHandler_eq_map (fun _ _ a => a) (fun _ a => a) req a₀ c
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

/-- Multi-step lift of `hybridROMOracleHandler` into `hybridROMFlaggedOracleHandler` with constant
auxiliary state `a₀`. -/
theorem runWith_hybridROMFlaggedOracleHandler_lift_const {F : DecodablePrimeOrderGroupFamily}
    {E : SharedSecretEncoding F} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {outLen : ℕ → ℕ} {Aux α : Type} (a₀ : Aux)
    {n : ℕ} {d : F.Desc} {pkPQ skPQ pkT : List Bool} {b : ZMod (F.order d)}
    {ctChal? : Option (List Bool)} (prog : FunctionOracleComp HybridROMOp α)
    (c₀ : RandomOracle.Cache (fun _ : List Bool => List Bool)) :
    (ProbOracleComp.runWith
        (hybridROMOracleHandler F E kemPQ ctx outLen n d pkPQ skPQ pkT b ctChal?) prog c₀).map
      (Prod.map id fun c' => (a₀, c')) =
    ProbOracleComp.runWith
      (hybridROMFlaggedOracleHandler F E kemPQ ctx outLen (fun _ _ a => a) n d pkPQ skPQ pkT b
        ctChal?)
      prog (a₀, c₀) :=
  ProbOracleComp.runWith_map_state _ _ (fun c => (a₀, c))
    (fun req c => hybridROMFlaggedOracleHandler_lift_const a₀ req c) prog c₀

/-! ### Section 7: Checked Negative Witness for `HybridROMINDCCA2` -/

/-- One-query `.kdf` adversary breaking `HybridROMINDCCA2` whenever the traditional shared-secret
encoding is constant `w` and the PQ component encapsulates `(k, k)` (as in a transparent KEM):
queries `.kdf` on `encKDFInput ⟨ctPQ*, w, ctx*⟩` and compares the reply with `chal.key`. -/
private def constEncodingROMCCA2Attack (F : PrimeOrderGroupFamily) (ctx : ContextInput → List Bool)
    (outLen : ℕ → ℕ) (w : List Bool) : HybridROMCCA2Adversary F where
  phase1 _ := pure []
  phase2 input := do
    let ch := input.challenge
    let q := encKDFInput ⟨ch.ctPQ, w,
      ctx ⟨input.secParam, ch.ctPQ, ch.ctTrad, ch.pkPQ, ch.pkTrad⟩⟩
    let reply ← List.take (outLen input.secParam) <$> ProbOracleComp.query (HybridROMOp.kdf, q)
    return reply == ch.key

/-- **Uniform strict oracle-PPT certificate** for `constEncodingROMCCA2Attack`. -/
private theorem isPPT_constEncodingROMCCA2Attack {F : PrimeOrderGroupFamily}
    {ctx : ContextInput → List Bool} {outLen : ℕ → ℕ}
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) (w : List Bool) :
    (constEncodingROMCCA2Attack F ctx outLen w).IsPPT where
  phase1 := (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
  phase2 := by
    unfold constEncodingROMCCA2Attack
    dsimp only
    realize_oracle_ppt

/-- **Checked negative witness for `hybridROMCCA2RealGame` / `hybridROMCCA2IdealGame`**:
against a constant shared-secret encoding `SharedSecretEncoding.const F w` and any PQ component
whose encapsulation satisfies `enc.1 = enc.2`, a one-query `.kdf` adversary achieves exact
advantage `1 - (2 ^ outLen n)⁻¹`, refuting `HybridROMINDCCA2` whenever `outLen n ≥ 1`
eventually. -/
theorem not_hybridROMINDCCA2_constEncoding {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {kemPQ : WordKEM} {ctx : ContextInput → List Bool}
    {outLen : ℕ → ℕ} (w : List Bool)
    (hctx : ComputableInPolyTime ctx encContextInput encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hTransparent : ∀ n kPQ, kPQ ∈ (ProbComp.eval (kemPQ.keyGen n)).support →
      ∀ ePQ ∈ (ProbComp.eval (kemPQ.encaps n kPQ.1)).support, ePQ.1 = ePQ.2)
    (hOutPos : ∀ᶠ n in Filter.atTop, 1 ≤ outLen n) :
    ¬ HybridROMINDCCA2 F (.const F w) setup kemPQ ctx outLen := by
  intro hSec
  have hNeg := hSec (constEncodingROMCCA2Attack F.toPrimeOrderGroupFamily ctx outLen w)
    (isPPT_constEncodingROMCCA2Attack hctx houtLen w)
  have hEval (n : ℕ) :
      Game.advantage
        (hybridROMCCA2RealGame F (.const F w) setup kemPQ ctx outLen
          (constEncodingROMCCA2Attack F.toPrimeOrderGroupFamily ctx outLen w) n)
        (hybridROMCCA2IdealGame F (.const F w) setup kemPQ ctx outLen
          (constEncodingROMCCA2Attack F.toPrimeOrderGroupFamily ctx outLen w) n) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
    have hReal : hybridROMCCA2RealGame F (.const F w) setup kemPQ ctx outLen
        (constEncodingROMCCA2Attack F.toPrimeOrderGroupFamily ctx outLen w) n = PMF.pure true := by
      unfold hybridROMCCA2RealGame hybridROMCCA2At hybridROMCCA2WithKey
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun d _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun a _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun kPQ hkPQ => ?_
      simp only [constEncodingROMCCA2Attack, ProbOracleComp.runWith_pure, PMF.pure_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ePQ hePQ => ?_
      simp only [SharedSecretEncoding.const, ↓reduceIte, RandomOracle.answer, PMF.bind_map,
        Function.comp_def, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hybridROMOracleHandler,
        routeHybridROMQuery, hTransparent n kPQ hkPQ ePQ hePQ, Function.update_self,
        PMF.pure_bind, PMF.pure_map]
      exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun kStar hkStar => by
        simp [List.take_of_length_le (BitString.length_of_mem_support_uniformList hkStar).le]
    have hIdeal : hybridROMCCA2IdealGame F (.const F w) setup kemPQ ctx outLen
        (constEncodingROMCCA2Attack F.toPrimeOrderGroupFamily ctx outLen w) n =
        (PMF.uniformOfFintype (BitString (outLen n))).bind fun v =>
          (PMF.uniformOfFintype (BitString (outLen n))).bind fun s =>
            (PMF.pure v).map fun s' => decide (s' = s) := by
      unfold hybridROMCCA2IdealGame hybridROMCCA2At hybridROMCCA2WithKey
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun d _ =>
        (Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
          (Probability.PMF.bind_congr_on_support _ _ _ fun b _ =>
            (Probability.PMF.bind_congr_on_support _ _ _ fun kPQ _ => by
              simp only [constEncodingROMCCA2Attack, SharedSecretEncoding.const, Bool.false_eq_true,
                ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.bind_map,
                Function.comp_def, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, hybridROMOracleHandler, routeHybridROMQuery,
                RandomOracle.answer, PMF.map_bind, PMF.pure_map, BitString.uniformList]
              refine (Probability.PMF.bind_congr_on_support _ _ _ fun ePQ _ => ?_).trans
                (PMF.bind_const _ _)
              pmf_swap
              simp only [Prod.map_apply, List.take_of_length_le List.length_ofFn.le, beq_eq_decide,
                List.ofFn_injective.eq_iff, eq_comm]).trans (PMF.bind_const _ _)).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    rw [hReal, hIdeal, Game.advantage_pure_true_left, Game.failProbability_eq,
      Game.succProbability_bind_uniformOfFintype_decide_eq]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
    (negligible_of_eventually_le hNeg (hOutPos.mono fun n hn => ?_))
  dsimp only; rw [hEval n]
  have h2 : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ outLen n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn
  exact le_tsub_of_add_le_left
    ((add_le_add_left (by simpa only [one_div] using inv_anti₀ (by norm_num) h2) (1 / 2)).trans_eq
      (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1))

end Cslib.Crypto.Protocols.KEM.HybridCombiner
