/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS.Scheme
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.RandomOracle.FiniteDomain
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive EUF-ID-CMA security of identity-bound asymmetric word-level Hess IBS under co-CDH

This module proves asymptotic adaptive chosen-identity chosen-message unforgeability
(`HessIBSEufIdCma`, `PrimeOrderGroupFamily.CoCDH.hessIBSEufIdCma`) for the identity-bound
asymmetric word-level Hess identity-based signature variant
(`CslibFrontier.Crypto.Protocols.HessIBS.Scheme`) in the random-oracle model under the existing
co-Computational Diffie–Hellman assumption `PrimeOrderGroupFamily.CoCDH` ([BonehShoup2023], Attack
Game 15.1 and Definition 15.3, p. 628), introducing **zero new hardness assumptions**.

This module formalizes an **unregistered identity-bound asymmetric variant / intermediate step**
structured after Florian Hess (*Efficient Identity Based Signature Schemes Based on Pairings*,
SAC 2002 / LNCS 2595, 2003) and Bellare–Namprempre–Neven (*Security Proofs for Identity-Based
Identification and Signature Schemes*, J. Cryptology 2009), **not** a registered deviations-free
formalization of Hess (SAC 2002) Scheme 1 (full deviations-free Hess Scheme 1 and primary-source
bibliography / `CslibFrontierResults/` registration remain open under `#5293` and `#640`,
alongside `Pairing.BLSSecurity`).

## Deviations from Hess (SAC 2002) Scheme 1

1. **Identity-bound Fiat–Shamir hash `H₂(id, msg, r)`:** `encodeHashPoint` binds `(id, msg, r)`
   rather than Hess's `h(m, r)`. This eliminates target-identity guessing (`q_H1` loss) and ensures
   equal-index forks automatically share `(id*, msg*, r*)` for a direct reduction to native BLS
   EUF-CMA (`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`).
2. **Asymmetric Type-3 pairing with fixed `p₁ = g₀` under `CoCDH`:** formulated over a
   `DecodablePairingGroupFamily` `(G₀, G₁, GT)` with `p₁ = P.G₀.generator d` and
   `g₂ = P.G₁.generator d` (`toParams`) under `PrimeOrderGroupFamily.CoCDH`, rather than Hess's
   symmetric `G₁ = G₂` pairing with arbitrary `P₁ ∈ G₁*` under CDH.
3. **Deterministic polynomial-time group description family:** `CoCDH.hessIBSEufIdCma` fixes a
   deterministic polynomial-time sequence `description : ℕ → P.G₀.Desc`
   (`PMF.pure (description n)`), inherited from `CoCDH.eufCma_blsNativeROMScheme` (and used by
   `hessToBlsForger` to compute `description n` from `(n, mpkWord)`), rather than a randomized
   group-generation algorithm.
4. **Approximate-uniform `sampleExp` key and nonce sampling:** master setup
   (`hessSetupWord = P.G₁.toFamily.schnorrSigKeyGen`) and signing nonces (`P.G₀.sampleExp n d`)
   use `sampleExp` (within `1 / 2 ^ n` statistical distance of uniform on `ZMod q`) rather than
   exact uniform draws on `ZMod q`.

## Proof architecture

1. **Adaptive EUF-ID-CMA game (`hessIBSEufIdCmaGame`, `HessIBSEufIdCma`)**: the adversary
   receives `(1^n, d, mpk)` and adaptively queries four oracle channels (`HessOracleOp`: `H₁`
   into `G₀`, `H₂` into `ZMod q`, `Extract`, and `Sign`), winning when it outputs a valid fresh
   signature `(id*, msg*, sig*)` with `id*` never extracted and `(id*, msg*)` never signed.
2. **Ideal key/nonce hop (`closeTo_hessIBSEufIdCmaGame_idealGame`)**: replaces `hessSetupWord` and
   `sampleExp` signing nonces by ideal uniform `ZMod q` draws via
   `ProbOracleComp.closeTo_runWith_of_isQueryBounded` at statistical cost `(B + 1) / 2 ^ n`.
3. **Zero-knowledge signing simulation (`closeTo_runWith_hessIdeal_sim`)**: replaces real signing
   using `msk` by simulator draws `(a, v) ← ZMod q × ZMod q` programming `H₂(id, msg, r) := v`
   via `OracleComp.closeTo_run_interpret_simulation_of_budget_invariant`,
   `Probability.PMF.toOuterMeasure_mem_list_le`, and `Interactive.CloseTo.bind_of_eq_on` at
   statistical cost `B ^ 2 / q`.
4. **Concrete forking reduction to BLS EUF-CMA (`hessToBlsForger`,
   `isOraclePPT_hessToBlsForger`, `succProbability_hessIBSEufIdCmaGame_le_bls`)**: compiles any
   saved-coin Hess IBS forger into a uniform strict oracle-PPT BLS word forger running two spliced
   passes over `H₂` against the persistent BLS `H₁` and `Extract` oracles, using
   `OracleComp.IsQueryBounded.run_interpret_presample`,
   `RandomOracle.map_fst_runWith_memoize_eq_uniform_fun`, `OracleComp.take_runWithAnswers`,
   `Probability.Forking.le_add_sqrt_fork`, and `hessExtractKeyWord_of_fork`, then composes with
   `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.HessOracleOp`, `Cslib.Crypto.Protocols.HessIBS.encHessOracleOp`:
  four-channel adaptive IBS oracle interface.
* `Cslib.Crypto.Protocols.HessIBS.HessIBSForger`, `Cslib.Crypto.Protocols.HessIBS.encHessInput`,
  `Cslib.Crypto.Protocols.HessIBS.HessIBSForger.IsOraclePPT`: adaptive word-level IBS forger
  interface and uniform strict oracle-PPT predicate.
* `Cslib.Crypto.Protocols.HessIBS.HessGameState`, `Cslib.Crypto.Protocols.HessIBS.hessGameOracle`,
  `Cslib.Crypto.Protocols.HessIBS.hessGameFinish`,
  `Cslib.Crypto.Protocols.HessIBS.hessIBSEufIdCmaGame`,
  `Cslib.Crypto.Protocols.HessIBS.HessIBSEufIdCma`: adaptive EUF-ID-CMA game and asymptotic
  unforgeability predicate.
* `Cslib.Crypto.Protocols.HessIBS.hessToBlsForger`: explicit uniform strict oracle-PPT two-pass
  forking reduction to native BLS EUF-CMA.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.isOraclePPT_hessToBlsForger`: uniform strict oracle-PPT
  certificate for `hessToBlsForger`.
* `Cslib.Crypto.Protocols.HessIBS.succProbability_hessIBSEufIdCmaGame_le_bls`: concrete forking
  advantage bound relating `hessIBSEufIdCmaGame` to `wordEufCmaGame` of `hessToBlsForger`.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.hessIBSEufIdCma`: asymptotic adaptive EUF-ID-CMA
  security of this identity-bound asymmetric word-level Hess IBS variant under
  `PrimeOrderGroupFamily.CoCDH` (tracked under `#5293` and `#640`).

## References

* Florian Hess, *Efficient Identity Based Signature Schemes Based on Pairings*, Selected Areas in
  Cryptography (SAC 2002), LNCS 2595, 2003. No `references.bib` or `register_result` entry is
  added here (left open for primary-source Hess / BNN bibliography and registry verification
  under `#5293` and `#640`).
* M. Bellare, C. Namprempre, G. Neven, *Security Proofs for Identity-Based Identification and
  Signature Schemes*, Journal of Cryptology, 2009.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 15.1 & Definition 15.3 (p. 628), and Section 15.5.1,
  Theorem 15.1 (pp. 627–629).
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Oracle interface and adaptive EUF-ID-CMA game -/

/-- Four oracle channels of the adaptive EUF-ID-CMA Hess IBS game: `H₁` (identity hash into `G₀`),
`H₂` (Fiat–Shamir challenge hash into `ZMod q`), `Extract` (identity key extraction), and `Sign`
(identity signing). -/
inductive HessOracleOp where
  /-- Random oracle `H₁ : List Bool → G₀`. -/
  | hashId
  /-- Random oracle `H₂ : List Bool → ZMod q`. -/
  | hashMsg
  /-- Key extraction oracle `id ↦ s • H₁(id)`. -/
  | extract
  /-- Signing oracle `(id, msg) ↦ HessSign(s • H₁(id), id, msg)`. -/
  | sign
  deriving DecidableEq

/-- `HessOracleOp` has 4 elements, hence is `Finite`. -/
instance : Finite HessOracleOp :=
  Finite.of_equiv (Bool × Bool)
    { toFun := fun
        | (false, false) => .hashId
        | (false, true) => .hashMsg
        | (true, false) => .extract
        | (true, true) => .sign
      invFun := fun
        | .hashId => (false, false)
        | .hashMsg => (false, true)
        | .extract => (true, false)
        | .sign => (true, true)
      left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
      right_inv := by intro op; cases op <;> rfl }

/-- Fixed two-bit injective encoding of `HessOracleOp`. -/
@[expose] def encHessOracleOp : HessOracleOp ↪ List Bool where
  toFun
    | .hashId => [false, false]
    | .hashMsg => [false, true]
    | .extract => [true, false]
    | .sign => [true, true]
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

/-- Public input `(1^n, d, mpkWord)` to an adaptive Hess IBS forger. -/
abbrev encHessInput (P : PairingGroupFamily) : ℕ × P.G₀.Desc × List Bool ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc encBits)

/-- Adaptive word-level Hess IBS forger taking `(n, d, mpkWord)` with 4-channel oracle access
and outputting `(idStar, msgStar, sigStar)`. -/
abbrev HessIBSForger (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc → List Bool → FunctionOracleComp HessOracleOp (List Bool × List Bool × List Bool)

/-- Uniform strict oracle-PPT predicate for a `HessIBSForger`. -/
@[expose] def HessIBSForger.IsOraclePPT {P : PairingGroupFamily} (A : HessIBSForger P) : Prop :=
  IsOraclePPTOn (encHessInput P) encWordTriple (fun x => A x.1 x.2.1 x.2.2)

/-- Joint state of the adaptive Hess IBS EUF-ID-CMA game: lazy `H₁` and `H₂` random-oracle caches
together with logs of extracted identities and signed `(id, msg)` pairs. -/
structure HessGameState (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Lazy cache for `H₁ : List Bool → G₀`. -/
  h1Cache : List (List Bool × P.G₀.Carrier d)
  /-- Lazy cache for `H₂ : List Bool → ZMod q`. -/
  h2Cache : List (List Bool × ZMod (P.G₀.order d))
  /-- Identities queried to the key-extraction oracle `Extract`. -/
  extracted : List (List Bool)
  /-- `(id, msg)` pairs queried to the signing oracle `Sign`. -/
  signed : List (List Bool × List Bool)

/-- Stateful oracle handler of the real adaptive EUF-ID-CMA game with native `sampleExp` signing
nonces. -/
@[expose] noncomputable def hessGameOracle (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mskWord : List Bool) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool)
  | (.hashId, id), st => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
      return (P.G₀.encode d qid, { st with h1Cache := h1' })
  | (.hashMsg, pt), st => do
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d)) pt st.h2Cache
      return (P.G₀.encScalar d v, { st with h2Cache := h2' })
  | (.extract, id), st => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
      return (hessExtractWord P d mskWord (P.G₀.encode d qid),
        { st with h1Cache := h1', extracted := id :: st.extracted })
  | (.sign, req), st => do
      let (id, msg) := hessPairDecoder.decode req
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
      let skWord := hessExtractWord P d mskWord (P.G₀.encode d qid)
      let k ← ProbComp.eval (P.G₀.sampleExp n d)
      let rWord := hessCommitWord P d k
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
        (encodeHashPoint id msg rWord) st.h2Cache
      return (hessSignCoreWord P d skWord k (P.G₀.encScalar d v),
        { st with h1Cache := h1', h2Cache := h2', signed := (id, msg) :: st.signed })

/-- Final winning predicate of the adaptive EUF-ID-CMA game, sharing `h1Cache` and `h2Cache` with
the forger's execution. -/
@[expose] noncomputable def hessGameFinish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mpkWord : List Bool)
    (out : (List Bool × List Bool × List Bool) × HessGameState P.toPairingGroupFamily d) :
    PMF Bool := do
  let ((idStar, msgStar, sigStar), st) := out
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let (qid, _) ← ROMSignature.oracle (P.G₀.Carrier d) idStar st.h1Cache
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d mpkWord (P.G₀.encode d qid)
    uWord vWord
  let (vStar, _) ← ROMSignature.oracle (ZMod (P.G₀.order d))
    (encodeHashPoint idStar msgStar rWord) st.h2Cache
  return hessVerifyCheckWord P d sigStar (P.G₀.encScalar d vStar) &&
    !st.extracted.contains idStar && !st.signed.contains (idStar, msgStar)

/-- **Adaptive EUF-ID-CMA game for identity-bound word-level Hess IBS**: runs native setup
`hessSetupWord`, answers `A`'s adaptive `H₁`, `H₂`, `Extract`, and `Sign` queries via
`hessGameOracle`, and checks validity and freshness via `hessGameFinish`. -/
@[expose] noncomputable def hessIBSEufIdCmaGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (A : HessIBSForger P.toPairingGroupFamily) :
    Game := do
  let (mpkWord, mskWord) ← ProbComp.eval (hessSetupWord P.toPairingGroupFamily n d)
  let out ← ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d mskWord)
    (A n d mpkWord) ⟨[], [], [], []⟩
  hessGameFinish P d mpkWord out

/-- **Asymptotic adaptive EUF-ID-CMA security of identity-bound asymmetric word-level Hess IBS**:
every uniform strict oracle-PPT forger wins `hessIBSEufIdCmaGame` along `description` with
negligible probability.

Structured after Hess (SAC 2002) Scheme 1 and Bellare–Namprempre–Neven (2009), specialized to an
identity-bound Fiat–Shamir hash `H₂(id, msg, r)`, an asymmetric Type-3 pairing family with fixed
`p₁ = g₀`, a deterministic polynomial-time description sequence `description`, and `sampleExp`
key/nonce sampling (tracked as an unregistered variant/step under `#5293` and `#640`). -/
@[expose] def HessIBSEufIdCma (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] : Prop :=
  ∀ A : HessIBSForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (hessIBSEufIdCmaGame P n (description n) A)

/-! ### Section 2: Ideal and zero-knowledge-simulated intermediate games (Game 0 → 1 → 2) -/

/-- Shared `H₁`, `H₂`, and `Extract` channels of the ideal and simulated intermediate games,
parameterized by the `.sign` oracle handler. -/
private noncomputable def hessOracleWithSign (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (signOp : List Bool → StateT (HessGameState P d) PMF (List Bool)) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool)
  | (.hashId, id), st => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
      return (P.G₀.encode d qid, { st with h1Cache := h1' })
  | (.hashMsg, pt), st => do
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d)) pt st.h2Cache
      return (P.G₀.encScalar d v, { st with h2Cache := h2' })
  | (.extract, id), st => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
      return (P.G₀.encode d (s • qid), { st with h1Cache := h1', extracted := id :: st.extracted })
  | (.sign, req), st => signOp req st

/-- Game 1 oracle: identical to `hessGameOracle`, except signing draws ideal uniform `k : ZMod q`
and uses master secret `s : ZMod q`. -/
private noncomputable def hessIdealOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool) :=
  hessOracleWithSign P d s fun req st => do
    let (id, msg) := hessPairDecoder.decode req
    let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
    let k ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let rWord := P.GT.encode d (k • P.GT.generator d)
    let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
      (encodeHashPoint id msg rWord) st.h2Cache
    let uWord := P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d)
    return (encWordPair (uWord, P.G₀.encScalar d v),
      { st with h1Cache := h1', h2Cache := h2', signed := (id, msg) :: st.signed })

/-- Game 2 oracle parameterized by an explicit `(a, v) : ZMod q × ZMod q` signing sample: signing
simulates without `s` by setting `u = a • g₀`, computing `r = e(u, g₁) - v • e(qid, mpk)`, and
programming `H₂` at `(id, msg, r)` with `v`. -/
private noncomputable def hessSimPairOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (av : ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool) :=
  hessOracleWithSign P d s fun req st => do
    let (id, msg) := hessPairDecoder.decode req
    let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
    let u := av.1 • P.G₀.generator d
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let rWord := hessRecoverCommitWord P d mpkWord (P.G₀.encode d qid)
      (P.G₀.encode d u) (P.G₀.encScalar d av.2)
    let pt := encodeHashPoint id msg rWord
    return (encWordPair (P.G₀.encode d u, P.G₀.encScalar d av.2),
      ⟨h1', (pt, av.2) :: st.h2Cache, st.extracted, (id, msg) :: st.signed⟩)

/-- Game 2 oracle: draws uniform `(a, v)` on each step and delegates to `hessSimPairOracle`. -/
private noncomputable def hessSimOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (q : HessOracleOp × List Bool) (st : HessGameState P d) :
    PMF (List Bool × HessGameState P d) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))).bind fun av =>
    hessSimPairOracle P d s av q st

private theorem closeTo_hessGameOracle_ideal_step (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (q : HessOracleOp × List Bool) (st : HessGameState P d) :
    CloseTo
      (hessGameOracle P n d (P.G₀.encScalar d s) q st)
      (hessIdealOracle P d s q st)
      (1 / 2 ^ n : ℝ≥0∞) := by
  rcases q with ⟨op, req⟩
  cases op with
  | hashId | hashMsg => exact (CloseTo.refl _).mono zero_le
  | extract =>
      simp only [hessGameOracle, hessIdealOracle, hessOracleWithSign, hessExtractWord_encode]
      exact (CloseTo.refl _).mono zero_le
  | sign =>
      dsimp only [hessGameOracle, hessIdealOracle, hessOracleWithSign]
      refine CloseTo.bind_right (ROMSignature.oracle (P.G₀.Carrier d)
          (hessPairDecoder.decode req).1 st.h1Cache) fun ⟨qid, h1'⟩ _ => ?_
      set dm := hessPairDecoder.decode req
      let body (k : ZMod (P.G₀.order d)) : PMF (List Bool × HessGameState P d) := do
        let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
          (encodeHashPoint dm.1 dm.2 (P.GT.encode d (k • P.GT.generator d))) st.h2Cache
        return (encWordPair (P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d),
            P.G₀.encScalar d v),
          { st with h1Cache := h1', h2Cache := h2', signed := (dm.1, dm.2) :: st.signed })
      convert ((P.G₀.closeTo_uniform_sampleExp n d).symm).bind_left body using 1
      · rw [PMF.monad_bind_eq_bind, PMF.bind_map]
        exact PMF.bind_congr_on_support _ _ _ fun k _ => by
          simp only [Function.comp_def, body, dm, hessExtractWord_encode, hessCommitWord_eq,
            toParams_commit, hessSignCoreWord_encode, encodeSig]
      · simp

private theorem hessSimSign_relabel (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (id msg : List Bool) (qid : P.G₀.Carrier d)
    (h1' : List (List Bool × P.G₀.Carrier d)) (st : HessGameState P d) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))).bind fun av =>
        let u := av.1 • P.G₀.generator d
        let rWord := hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d))
          (P.G₀.encode d qid) (P.G₀.encode d u) (P.G₀.encScalar d av.2)
        PMF.pure (encWordPair (P.G₀.encode d u, P.G₀.encScalar d av.2),
          (⟨h1', (encodeHashPoint id msg rWord, av.2) :: st.h2Cache, st.extracted,
            (id, msg) :: st.signed⟩ : HessGameState P d))) =
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun k =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        let rWord := P.GT.encode d (k • P.GT.generator d)
        let uWord := P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d)
        PMF.pure (encWordPair (uWord, P.G₀.encScalar d v),
          (⟨h1', (encodeHashPoint id msg rWord, v) :: st.h2Cache, st.extracted,
            (id, msg) :: st.signed⟩ : HessGameState P d))) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨qLog, hqid⟩ := (P.G₀.smul_generator_bijective d).surjective qid
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
  relabel_uniform ← (Equiv.addRight (v * (s * qLog))) with k
  have hu : (k + v * (s * qLog)) • P.G₀.generator d = v • (s • qid) + k • P.G₀.generator d := by
    rw [← hqid, smul_smul, smul_smul, ← add_smul]
    exact congrArg (· • P.G₀.generator d) (by ring)
  have hr : hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d))
      (P.G₀.encode d qid) (P.G₀.encode d ((k + v * (s * qLog)) • P.G₀.generator d))
      (P.G₀.encScalar d v) = P.GT.encode d (k • P.GT.generator d) := by
    rw [hessRecoverCommitWord_encode, ← hqid]
    refine congrArg (P.GT.encode d) ?_
    dsimp only [toParams]
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
      P.pair_generator d, smul_smul, smul_smul, ← sub_smul]
    exact congrArg (· • P.GT.generator d) (by ring)
  rw [Equiv.coe_addRight, hr, hu]

/-- **One-step zero-knowledge signing simulation**: on any channel `q` when `h2Cache.length ≤ B`,
replacing `hessIdealOracle` with `hessSimOracle` incurs statistical distance at most `B / q`. -/
private theorem closeTo_hessIdeal_sim_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) (B : ℕ)
    (q : HessOracleOp × List Bool) (st : HessGameState P d) (hlen : st.h2Cache.length ≤ B) :
    CloseTo (hessIdealOracle P d s q st) (hessSimOracle P d s q st)
      ((B : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rcases q with ⟨op, req⟩
  cases op with
  | hashId | hashMsg | extract =>
      simp only [hessSimOracle, hessIdealOracle, hessSimPairOracle, hessOracleWithSign,
        PMF.bind_const]
      exact (CloseTo.refl _).mono zero_le
  | sign =>
      set dm := hessPairDecoder.decode req
      unfold hessIdealOracle hessSimOracle hessSimPairOracle hessOracleWithSign
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      conv =>
        arg 2
        rw [PMF.bind_comm]
      refine CloseTo.bind_right (ROMSignature.oracle (P.G₀.Carrier d) dm.1 st.h1Cache)
        fun ⟨qid, h1'⟩ _ => ?_
      rw [hessSimSign_relabel P d s dm.1 dm.2 qid h1' st]
      let ptOf (k : ZMod (P.G₀.order d)) : List Bool :=
        encodeHashPoint dm.1 dm.2 (P.GT.encode d (k • P.GT.generator d))
      have hptInj : Function.Injective ptOf := fun k₁ k₂ h =>
        (P.GT.toFamily.smul_generator_bijective d).injective (P.GT.encode_injective d
          (congrArg (fun x : List Bool × List Bool × List Bool => x.2.2)
            (encodeHashPoint_injective (a₁ := (_, _, _)) (a₂ := (_, _, _)) h)))
      have hpt : ∀ y, (PMF.uniformOfFintype (ZMod (P.G₀.order d))).toOuterMeasure
          {k | ptOf k = y} ≤ (P.G₀.order d : ℝ≥0∞)⁻¹ := fun y => by
        rcases Set.eq_empty_or_nonempty {k | ptOf k = y} with h | ⟨k₀, rfl⟩
        · simp [h]
        · rw [show {k | ptOf k = ptOf k₀} = {k₀} from Set.ext fun _ => hptInj.eq_iff,
            PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
      have hbad : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).toOuterMeasure
          {k | ptOf k ∈ st.h2Cache.map Prod.fst} ≤ (B : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞) := by
        have hle := Probability.PMF.toOuterMeasure_mem_list_le
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))) ptOf hpt (st.h2Cache.map Prod.fst)
        rw [List.length_map, ← div_eq_mul_inv] at hle
        exact hle.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr hlen) _)
      refine (Interactive.CloseTo.bind_of_eq_on (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _ _
        {k | ptOf k ∈ st.h2Cache.map Prod.fst} fun k _ hk => ?_).mono hbad
      have hnone : @List.lookup (List Bool) _ instBEqOfDecidableEq (ptOf k) st.h2Cache = none := by
        rw [@List.lookup_beq_congr (List Bool) _ instBEqOfDecidableEq
          (by let _ : BEq (List Bool) := instBEqOfDecidableEq; infer_instance) List.instBEq _]
        exact List.lookup_eq_none_iff.mpr fun e he => bne_iff_ne.mpr fun h =>
          hk (List.mem_map.mpr ⟨e, he, h.symm⟩)
      change ((ROMSignature.oracle (ZMod (P.G₀.order d)) (ptOf k)).run st.h2Cache).bind _ = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none (Digest := ZMod (P.G₀.order d)) hnone]
      simp only [PMF.bind_bind, PMF.pure_bind]
      rfl

/-- **Game 1 → Game 2 (ZK signing simulation across `B` queries)**: on any `B`-query-bounded
program starting from empty `h2Cache`, replacing `hessIdealOracle` with `hessSimOracle` changes
the joint output and state by at most `B ^ 2 / q`. -/
private theorem closeTo_runWith_hessIdeal_sim (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {α : Type}
    {prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) α} {B : ℕ}
    (hB : prog.IsQueryBounded B) :
    CloseTo
      (OracleComp.runWith (hessIdealOracle P d s) prog ⟨[], [], [], []⟩)
      (OracleComp.runWith (hessSimOracle P d s) prog ⟨[], [], [], []⟩)
      ((B * B : ℕ) / (P.G₀.order d : ℝ≥0∞)) := by
  have hlenStep : ∀ q (st : HessGameState P d) a st',
      (a, st') ∈ (hessIdealOracle P d s q st).support →
        st'.h2Cache.length ≤ st.h2Cache.length + 1 := by
    rintro ⟨op, req⟩ st a st' hmem
    unfold hessIdealOracle hessOracleWithSign at hmem
    cases op with
    | hashId | extract =>
        supp_cases hmem
        exact Nat.le_succ _
    | hashMsg =>
        supp_cases hmem with ⟨r, hr, _, rfl⟩
        exact ROMSignature.length_le_of_mem_support_oracle hr
    | sign =>
        supp_cases hmem with ⟨_, _, _, r, hr, _, rfl⟩
        exact ROMSignature.length_le_of_mem_support_oracle hr
  have h := OracleComp.closeTo_run_interpret_simulation_of_budget_invariant
    (cost := fun _ => 1) (hessIdealOracle P d s) (hessSimOracle P d s) PMF.pure
    (fun k st => st.h2Cache.length + k ≤ B) ((B : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞))
    (fun k q st hinv a st' hmem =>
      (Nat.add_le_add_right (hlenStep q st a st' hmem) k).trans (by omega))
    (fun k q st hinv => by
      simpa only [Nat.cast_one, one_mul, PMF.pure_map, Prod.mk.eta, PMF.bind_pure,
        PMF.pure_bind] using closeTo_hessIdeal_sim_step P d s B q st (by omega))
    prog hB ⟨[], [], [], []⟩ (by simp)
  simpa only [OracleComp.runWith_eq_run_interpret, PMF.pure_map, Prod.mk.eta, PMF.bind_pure,
    PMF.pure_bind, Nat.cast_mul, mul_div_assoc] using h

/-! ### Section 3: Native word-level forking pass and uniform strict oracle-PPT BLS forger -/

/-- Cached entry of the `H₂` oracle table during a native forking pass. `tag = 0` marks an entry
programmed by a simulated signing call; `tag = i + 1` marks the pass's `i`-th fresh `H₂` query. -/
private structure HessH2Entry where
  point : List Bool
  chal : List Bool
  tag : ℕ

private enc_structure encHessH2Entry : HessH2Entry where
  point : encBits, chal : encBits, tag : encUnary

/-- Mutable state of one native Hess IBS forking pass. -/
private structure HessForkState where
  h2Table : List HessH2Entry
  extracted : List (List Bool)
  signed : List (List Bool × List Bool)
  h2Count : ℕ
  used : ℕ

private enc_structure encHessForkState : HessForkState where
  h2Table : (encList encHessH2Entry),
  extracted : (encList encBits),
  signed : (encList encWordPair),
  h2Count : encUnary,
  used : encUnary

/-- Full caller bundle passed into one native Hess IBS forking pass. -/
private structure HessForkCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  mpkWord : List Bool
  coins : List Bool
  simA : List ℕ
  simV : List ℕ
  h2Bank : List ℕ

private enc_structure encHessForkCaller (P : PairingGroupFamily) : HessForkCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  mpkWord : encBits,
  coins : encBits,
  simA : (encList encNat),
  simV : (encList encNat),
  h2Bank : (encList encNat)

/-- Output of one native Hess IBS forking pass: `tag = j + 1` on a winning pass naming `H₂` query
index `j`, or `tag = 0` otherwise, alongside the candidate identity and decoded signature words. -/
private structure HessPassResult where
  tag : ℕ
  idStar : List Bool
  uWord : List Bool
  vWord : List Bool

private enc_structure encHessPassResult : HessPassResult where
  tag : encUnary, idStar : encBits, uWord : encBits, vWord : encBits

/-- Pure helper for the `.hashMsg` channel of one native forking pass. -/
private def hessForkHashMsgStep (P : PairingGroupFamily) (caller : HessForkCaller P)
    (pt : List Bool) (st : HessForkState) : List Bool × HessForkState :=
  match st.h2Table.find? (fun e => e.point == pt) with
  | some e => (e.chal, { st with used := st.used + 1 })
  | none =>
      match caller.h2Bank[st.h2Count]? with
      | some vNat =>
          let vWord := (vNat % P.G₀.order caller.groupParameters).bits
          (vWord, ⟨⟨pt, vWord, st.h2Count + 1⟩ :: st.h2Table, st.extracted, st.signed,
            st.h2Count + 1, st.used + 1⟩)
      | none => ([], { st with used := st.used + 1 })

/-- Pure state-independent signing core for one native forking pass, producing the signature word,
programmed `H₂` table entry, and decoded `(id, msg)` pair. -/
private def hessForkSignCore (P : PairingGroupFamily) (d : P.G₀.Desc)
    (mpkWord req qidWord : List Bool) (aNat vNat : ℕ) :
    List Bool × HessH2Entry × (List Bool × List Bool) :=
  let dm := hessPairDecoder.decode req
  let vWord := (vNat % P.G₀.order d).bits
  let uWord := P.G₀.smul (d, aNat, P.G₀.encode d (P.G₀.generator d))
  let rWord := hessRecoverCommitWord P d mpkWord qidWord uWord vWord
  (encWordPair (uWord, vWord), ⟨encodeHashPoint dm.1 dm.2 rWord, vWord, 0⟩, dm)

/-- Pure helper for the `.sign` channel once `qidWord` has been obtained from the outer BLS
hash oracle. -/
private def hessForkSignPost (P : PairingGroupFamily) (caller : HessForkCaller P)
    (req qidWord : List Bool) (st : HessForkState) : List Bool × HessForkState :=
  let core := hessForkSignCore P caller.groupParameters caller.mpkWord req qidWord
    (caller.simA.getD st.used 0) (caller.simV.getD st.used 0)
  (core.1, ⟨core.2.1 :: st.h2Table, st.extracted, core.2.2 :: st.signed, st.h2Count, st.used + 1⟩)

/-- One oracle step of a native Hess IBS forking pass, calling the outer BLS oracle (`Bool`:
`true` for `H_BLS`, `false` for `Sign_BLS`) with replies truncated at `P.G₀.elemLenBound`. -/
private noncomputable def hessForkStep (P : PairingGroupFamily) (caller : HessForkCaller P)
    (request : HessOracleOp × List Bool) (st : HessForkState) :
    FunctionOracleComp Bool (List Bool × HessForkState) :=
  let lim := P.G₀.elemLenBound caller.groupParameters
  match request.1 with
  | .hashId =>
      (fun qidWord => (qidWord, { st with used := st.used + 1 })) <$>
        (List.take lim <$> ProbOracleComp.query (true, request.2))
  | .hashMsg => pure (hessForkHashMsgStep P caller request.2 st)
  | .extract =>
      (fun skWord => (skWord, ⟨st.h2Table, request.2 :: st.extracted, st.signed, st.h2Count,
        st.used + 1⟩)) <$> (List.take lim <$> ProbOracleComp.query (false, request.2))
  | .sign =>
      (fun qidWord => hessForkSignPost P caller request.2 qidWord st) <$>
        (List.take lim <$> ProbOracleComp.query (true, (hessPairDecoder.decode request.2).1))

/-- Pure post-processing for `hessForkFinish` once `qidWord` has been queried for `idStar`. -/
private def hessForkFinishPost (P : DecodablePairingGroupFamily)
    (caller : HessForkCaller P.toPairingGroupFamily) (outWord qidWord : List Bool)
    (st : HessForkState) : HessPassResult :=
  let (idStar, msgStar, sigStar) := hessTripleDecoder.decode outWord
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let d := caller.groupParameters
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d caller.mpkWord qidWord uWord vWord
  let pt := encodeHashPoint idStar msgStar rWord
  let (h2Word, rawTag) :=
    match st.h2Table.find? (fun e => e.point == pt) with
    | some e => (e.chal, e.tag)
    | none =>
        match caller.h2Bank[st.h2Count]? with
        | some vNat => ((vNat % P.G₀.order d).bits, st.h2Count + 1)
        | none => ([], 0)
  let won := hessVerifyCheckWord P d sigStar h2Word &&
    !st.extracted.contains idStar && !st.signed.contains (idStar, msgStar)
  ⟨if won then rawTag else 0, idStar, uWord, vWord⟩

/-- Final check of one native forking pass: queries `H_BLS(idStar)` once and runs
`hessForkFinishPost`. -/
private noncomputable def hessForkFinish (P : DecodablePairingGroupFamily)
    (caller : HessForkCaller P.toPairingGroupFamily) (outWord : List Bool)
    (st : HessForkState) : FunctionOracleComp Bool HessPassResult :=
  let idStar := (hessTripleDecoder.decode outWord).1
  let lim := P.G₀.elemLenBound caller.groupParameters
  (fun qidWord => hessForkFinishPost P caller outWord qidWord st) <$>
    (List.take lim <$> ProbOracleComp.query (true, idStar))

/-- Input word prepared for the compiled saved-coin replay machine inside `hessForkPass`. -/
private def hessForkPrepare (P : PairingGroupFamily) (c e : ℕ) (caller : HessForkCaller P) :
    List Bool × List Bool :=
  let inp := encProd encUnary encBits (caller.secParam, caller.mpkWord)
  (caller.coins.take (c * (inp.length + 1) ^ e), inp)

/-- One complete native Hess IBS forking pass calling the outer BLS oracle (`Bool`). -/
private noncomputable def hessForkPass (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e : ℕ) (caller : HessForkCaller P.toPairingGroupFamily) :
    FunctionOracleComp Bool HessPassResult := do
  let prep := hessForkPrepare P.toPairingGroupFamily c e caller
  let (outWord, st) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (hessForkStep P.toPairingGroupFamily caller))
    (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) prep.1 prep.2)).run
    ⟨[], [], [], 0, 0⟩
  hessForkFinish P caller outWord st

/-- **Explicit uniform strict oracle-PPT BLS word forger** built from a compiled saved-coin Hess
IBS forger: samples the forger's coins, signing simulation banks, and two `H₂` answer banks, runs
one native forking pass, splices `H₂` at the named fork index, runs a second pass on the spliced
bank, and extracts a BLS signature via `hessExtractKeyWord`. -/
noncomputable def hessToBlsForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD : ℕ) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n mpkWord => do
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let coins ← ProbOracleComp.sample (BitString.sampleList B)
    let simA ← ProbOracleComp.sample (OracleComp.replicate B (P.G₀.sampleExp n d))
    let simV ← ProbOracleComp.sample (OracleComp.replicate B (P.G₀.sampleExp n d))
    let h2Bank1 ← ProbOracleComp.sample (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))
    let h2Bank2 ← ProbOracleComp.sample (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))
    let res1 ← hessForkPass P machine c e ⟨n, d, mpkWord, coins, simA, simV, h2Bank1⟩
    if res1.tag = 0 then
      return ([], [])
    else
      let j := res1.tag - 1
      let h2Splice := h2Bank1.take j ++ h2Bank2.drop j
      (fun res2 => (res1.idStar, hessExtractKeyWord P.toPairingGroupFamily d
        res1.uWord res1.vWord res2.uWord res2.vWord)) <$>
        hessForkPass P machine c e ⟨n, d, mpkWord, coins, simA, simV, h2Splice⟩

/-! ### Polynomial-time and uniform strict oracle-PPT certificates for `hessToBlsForger` -/

private abbrev HessStepInput (P : PairingGroupFamily) : Type :=
  HessForkCaller P × (HessOracleOp × List Bool) × HessForkState

private abbrev encHessStepInput (P : PairingGroupFamily) : HessStepInput P ↪ List Bool :=
  encHandlerCall (encHessForkCaller P) encHessOracleOp encHessForkState

private abbrev HessSignCoreInput (P : PairingGroupFamily) : Type :=
  P.G₀.Desc × List Bool × List Bool × List Bool × ℕ × ℕ

private abbrev encHessSignCoreInput (P : PairingGroupFamily) : HessSignCoreInput P ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits (encProd encBits (encProd encNat encNat))))

private theorem computableInPolyTime_listGetElemNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1[p.2]?)
      (encProd (encList encNat) encUnary) (encOption encNat) :=
  ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_hessForkHashMsgStep (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : HessStepInput P => hessForkHashMsgStep P x.1 x.2.1.2 x.2.2)
      (encHessStepInput P) (encProd encBits encHessForkState) := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := computableInPolyTime_listGetElemNat
  realize_ppt [hessForkHashMsgStep, encHessStepInput, encHandlerCall]

private theorem computableInPolyTime_hessForkSignCore (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : HessSignCoreInput P =>
        hessForkSignCore P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (encHessSignCoreInput P) (encProd encBits (encProd encHessH2Entry encWordPair)) := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_generator
  have _ := hessPairDecoder.computableInPolyTime
  have _ := computableInPolyTime_hessRecoverCommitWord P
  realize_ppt [hessForkSignCore, encodeHashPoint, encHessSignCoreInput, encWordPair]

private theorem computableInPolyTime_hessForkSignPost (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => hessForkSignPost P p.1.1 p.1.2.1.2 p.2 p.1.2.2)
      (encProd (encHessStepInput P) encBits) (encProd encBits encHessForkState) := by
  have _ := computableInPolyTime_hessForkSignCore P
  realize_ppt [hessForkSignPost, encHessStepInput, encHandlerCall]

private theorem isOraclePPTOn_hessForkStep (P : PairingGroupFamily) :
    IsOraclePPTOn (encHessStepInput P) (encProd encBits encHessForkState)
      (fun x : HessStepInput P => hessForkStep P x.1 x.2.1 x.2.2) := by
  have _ := computableInPolyTime_hessForkHashMsgStep P
  have _ := computableInPolyTime_hessForkSignPost P
  have _ := hessPairDecoder.computableInPolyTime
  realize_oracle_ppt [hessForkStep, encHessStepInput]

private theorem isOraclePPTOn_hessForkFinish (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd (encHessForkCaller P.toPairingGroupFamily) (encProd encBits encHessForkState))
      encHessPassResult
      (fun p => hessForkFinish P p.1 p.2.1 p.2.2) := by
  have hpost : ComputableInPolyTime
      (fun p : (HessForkCaller P.toPairingGroupFamily × List Bool × HessForkState) × List Bool =>
        hessForkFinishPost P p.1.1 p.1.2.1 p.2 p.1.2.2)
      (encProd (encProd (encHessForkCaller P.toPairingGroupFamily)
        (encProd encBits encHessForkState)) encBits)
      encHessPassResult := by
    have _ := P.G₀.computableInPolyTime_order
    have _ := hessTripleDecoder.computableInPolyTime
    have _ := hessPairDecoder.computableInPolyTime
    have _ := computableInPolyTime_hessRecoverCommitWord P.toPairingGroupFamily
    have _ := computableInPolyTime_hessVerifyCheckWord P
    have _ := computableInPolyTime_listGetElemNat
    realize_ppt [hessForkFinishPost, encodeHashPoint, encWordTriple, encWordPair]
  have _ := hessTripleDecoder.computableInPolyTime
  have _ := hpost
  realize_ppt [hessForkFinish, encWordTriple, encWordPair]

private theorem length_mod_bits_le (a : ℕ) {q : ℕ} (hq : 0 < q) :
    (a % q).bits.length ≤ q.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size (le_of_lt (Nat.mod_lt a hq))

private theorem isOraclePPTOn_hessForkPass (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e : ℕ)
    (hreplay : IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2)) :
    IsOraclePPTOn (encHessForkCaller P.toPairingGroupFamily) encHessPassResult
      (hessForkPass P machine c e) := by
  obtain ⟨cOrd, dOrd, hOrd⟩ := P.G₀.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cLim, dLim, hLim⟩ := (P.G₀.computableInPolyTime_elemLenBound
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))).polyBounded_length.exists_le
  obtain ⟨cSign, dSign, hSign⟩ :=
    (computableInPolyTime_hessForkSignCore P.toPairingGroupFamily).polyBounded_length.exists_le
  let base (N : ℕ) : ℕ := 64 * (N + 1) + 64 * (cLim * (N + 1) ^ dLim) + 64
  let poly (N : ℕ) : ℕ :=
    base N + 64 * (cOrd * (N + 1) ^ dOrd) + 64 * (cSign * (base N) ^ dSign) + 64
  let inv (caller : HessForkCaller P.toPairingGroupFamily) (st : HessForkState) : Prop :=
    ∀ e ∈ st.h2Table, e.chal.length ≤ (P.G₀.order caller.groupParameters).bits.length
  refine (hreplay.run_interpret_preprocess_open_of_polyBounded
    (operationEncoding := encHessOracleOp) (stateEncoding := encHessForkState)
    (handler := hessForkStep P.toPairingGroupFamily)
    (by realize_ppt [hessForkPrepare]) (isOraclePPTOn_hessForkStep P.toPairingGroupFamily)
    (ComputableInPolyTime.const (⟨[], [], [], 0, 0⟩ : HessForkState))
    inv (fun _ _ h => False.elim (List.not_mem_nil h))
    (resources := fun caller w => poly (encProd (encHessForkCaller P.toPairingGroupFamily) encBits
      (caller, w)).length) ⟨poly, by fun_prop, fun _ => le_rfl⟩ ?_).bind_with
    (isOraclePPTOn_hessForkFinish P)
  intro caller ⟨op, w⟩ st hchal res hres
  set N := (encProd (encHessForkCaller P.toPairingGroupFamily) encBits (caller, w)).length with hN
  simp only [length_encProd, encHessForkCaller_apply, encBits_apply, encUnary_apply] at hN
  dsimp only [poly, base]
  have hordLe : (P.G₀.order caller.groupParameters).bits.length ≤ cOrd * (N + 1) ^ dOrd :=
    (hOrd caller.groupParameters).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hlimLe : P.G₀.elemLenBound caller.groupParameters ≤ cLim * (N + 1) ^ dLim :=
    (List.length_replicate ▸ hLim caller.groupParameters).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  unfold hessForkStep at hres
  cases op with
  | hashId | extract =>
      supp_cases hres
      exact ⟨hchal, (List.length_take_le _ _).trans (by omega),
        by enc_len [encHessForkState_apply]⟩
  | hashMsg =>
      supp_cases hres
      unfold hessForkHashMsgStep
      cases hfind : st.h2Table.find? (fun e => e.point == w) with
      | some e =>
          exact ⟨hchal, (hchal e (List.mem_of_find?_eq_some hfind)).trans (by omega),
            by enc_len [encHessForkState_apply]⟩
      | none =>
          cases hget : caller.h2Bank[st.h2Count]? with
          | none => exact ⟨hchal, by simp, by enc_len [encHessForkState_apply]⟩
          | some vNat =>
              have hbankLe := length_le_length_encList encNat caller.h2Bank
              have hlt := (List.getElem?_eq_some_iff.mp hget).1
              have hvLen := length_mod_bits_le vNat (P.G₀.prime_order caller.groupParameters).pos
              exact ⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hvLen) (hchal e),
                hvLen.trans (by omega), by enc_len [encHessForkState_apply, encHessH2Entry_apply]⟩
  | sign =>
      supp_cases hres with ⟨_, ⟨reply, _, rfl⟩, rfl⟩
      unfold hessForkSignPost
      set qidW := reply.take (P.G₀.elemLenBound caller.groupParameters)
      have hqidLe : qidW.length ≤ cLim * (N + 1) ^ dLim := (List.length_take_le _ _).trans hlimLe
      have hcoreLe := (hSign (caller.groupParameters, caller.mpkWord, w, qidW,
          caller.simA.getD st.used 0, caller.simV.getD st.used 0)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _ ≤ base N by
          have _ : (encNat _).length ≤ (encList encNat caller.simA).length :=
            SizedListEncoding.length_getD_le caller.simA st.used 0 (by simp [encNat_apply])
          have _ : (encNat _).length ≤ (encList encNat caller.simV).length :=
            SizedListEncoding.length_getD_le caller.simV st.used 0 (by simp [encNat_apply])
          enc_len [encHessSignCoreInput, base]) _))
      have hvLen := length_mod_bits_le (caller.simV.getD st.used 0)
        (P.G₀.prime_order caller.groupParameters).pos
      exact ⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hvLen) (hchal e),
        by enc_len [base] at hcoreLe ⊢,
        by enc_len [encHessForkState_apply, encWordPair, base] at hcoreLe ⊢⟩

/-- **`hessToBlsForger` is uniform strict oracle-PPT** (`IsOraclePPT (encProd encBits encBits)`):
all bank sampling, both native forking passes, splicing, and key extraction run in strict
oracle-PPT whenever `description` is computable in polynomial time. -/
theorem isOraclePPT_hessToBlsForger (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD : ℕ)
    (hreplay : IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2)) :
    IsOraclePPT (encProd encBits encBits)
      (hessToBlsForger P description machine c e keyC keyD) := by
  have _ := computableInPolyTime_savedCoinBudget c e keyC keyD
  have _ := isOraclePPTOn_hessForkPass P machine c e hreplay
  have _ := computableInPolyTime_hessExtractKeyWord P.toPairingGroupFamily
  realize_ppt [hessToBlsForger]

/-! ### Section 4: Two-oracle simulation, presampling, and `OracleComp.Forking` extraction -/

private theorem val_mod_bits_eq_encScalar (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    (v.val % P.G₀.order d).bits = P.G₀.encScalar d v := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [Nat.mod_eq_of_lt (ZMod.val_lt v)]
  rfl

private theorem smul_val_generator_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a : ZMod (P.G₀.order d)) :
    P.G₀.smul (d, a.val, P.G₀.encode d (P.G₀.generator d)) =
      P.G₀.encode d (a • P.G₀.generator d) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [P.G₀.smul_encode, ZMod.natCast_zmod_val]

/-- Two-oracle specification separating `H₁ : List Bool → G₀` (left) from fresh `H₂` misses
`List Bool → ZMod q` (right). -/
private abbrev H1H2Spec (P : PairingGroupFamily) (d : P.G₀.Desc) :
    OracleSpec (List Bool ⊕ List Bool) :=
  (fun _ : List Bool => P.G₀.Carrier d) ⊕ₒ (fun _ : List Bool => ZMod (P.G₀.order d))

/-- Online two-oracle handler answering `H₁` lazily via `ROMSignature.oracle G₀` and fresh `H₂`
misses uniformly in `ZMod q`. -/
private noncomputable def hessH1H2Online (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × P.G₀.Carrier d)) PMF (H1H2Spec P d q)
  | .inl id => ROMSignature.oracle (P.G₀.Carrier d) id
  | .inr _ => fun h1c => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (·, h1c)

private theorem run_hessH1H2Online_inl_bind {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] {α : Type} (id : List Bool)
    (cont : H1H2Spec P d (.inl id) → OracleComp (H1H2Spec P d) α)
    (h1 : List (List Bool × P.G₀.Carrier d)) :
    (OracleComp.interpret (hessH1H2Online P d)
        (OracleComp.query (spec := H1H2Spec P d) (.inl id) >>= cont)).run h1 =
      (ROMSignature.oracle (P.G₀.Carrier d) id h1).bind fun qh =>
        (OracleComp.interpret (hessH1H2Online P d) (cont qh.1)).run qh.2 := by
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, hessH1H2Online,
    pmf_norm]

private theorem run_hessH1H2Online_inr_bind {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] {α : Type} (pt : List Bool)
    (cont : H1H2Spec P d (.inr pt) → OracleComp (H1H2Spec P d) α)
    (h1 : List (List Bool × P.G₀.Carrier d)) :
    (OracleComp.interpret (hessH1H2Online P d)
        (OracleComp.query (spec := H1H2Spec P d) (.inr pt) >>= cont)).run h1 =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        (OracleComp.interpret (hessH1H2Online P d) (cont v)).run h1 := by
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, hessH1H2Online,
    pmf_norm]

/-- Evaluate the `.inr` (`H₂` fresh-miss) queries of an `H1H2Spec` program from a saved list `tape`
while preserving `.inl` (`H₁`) queries. -/
private def evalH2Tape {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (comp : OracleComp (H1H2Spec P d) α) (tape : List (ZMod (P.G₀.order d))) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) α :=
  Prod.fst <$> (OracleComp.interpret
    (m := StateT (List (ZMod (P.G₀.order d))) (OracleComp (fun _ : List Bool => P.G₀.Carrier d)))
    (OracleComp.sumHandler
      (fun q t => (·, t) <$> OracleComp.query q)
      (fun _ t => pure (t.headD 0, t.tail)))
    comp).run tape

@[local simp] private theorem evalH2Tape_pure {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (a : α) (tape : List (ZMod (P.G₀.order d))) :
    evalH2Tape (P := P) (d := d) (pure a) tape = pure a := by
  simp only [evalH2Tape, OracleComp.interpret_pure, StateT.run_pure, map_pure]

private theorem evalH2Tape_query_inl_bind {P : PairingGroupFamily} {d : P.G₀.Desc}
    {α : Type} (id : List Bool) (cont : H1H2Spec P d (.inl id) → OracleComp (H1H2Spec P d) α)
    (tape : List (ZMod (P.G₀.order d))) :
    evalH2Tape (OracleComp.query (spec := H1H2Spec P d) (.inl id) >>= cont) tape =
      (OracleComp.query id >>= fun qid => evalH2Tape (cont qid) tape) := by
  simp only [evalH2Tape, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_bind]
  dsimp only [StateT.run]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]

private theorem evalH2Tape_query_inr_bind {P : PairingGroupFamily} {d : P.G₀.Desc}
    {α : Type} (pt : List Bool) (cont : H1H2Spec P d (.inr pt) → OracleComp (H1H2Spec P d) α)
    (tape : List (ZMod (P.G₀.order d))) :
    evalH2Tape (OracleComp.query (spec := H1H2Spec P d) (.inr pt) >>= cont) tape =
      evalH2Tape (cont (tape.headD 0)) tape.tail := by
  simp only [evalH2Tape, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_bind]
  dsimp only [StateT.run]
  simp only [pure_bind]

/-- Evaluate the `.inl` (`H₁`) queries of an `H1H2Spec` program purely using `f` while preserving
`.inr` (`H₂` fresh-miss) queries. -/
private def evalH1Pure {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (f : List Bool → P.G₀.Carrier d) (comp : OracleComp (H1H2Spec P d) α) :
    OracleComp (fun _ : List Bool => ZMod (P.G₀.order d)) α :=
  OracleComp.interpret (OracleComp.sumHandler (fun q => pure (f q)) OracleComp.query) comp

private theorem evalH1Pure_bind {P : PairingGroupFamily} {d : P.G₀.Desc} {α β : Type}
    (f : List Bool → P.G₀.Carrier d) (comp : OracleComp (H1H2Spec P d) α)
    (cont : α → OracleComp (H1H2Spec P d) β) :
    evalH1Pure f (comp >>= cont) = evalH1Pure f comp >>= fun a => evalH1Pure f (cont a) :=
  OracleComp.interpret_bind _ comp cont

private theorem evalPure_evalH2Tape {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (f : List Bool → P.G₀.Carrier d) (comp : OracleComp (H1H2Spec P d) α)
    (tape : List (ZMod (P.G₀.order d))) :
    OracleComp.evalPure f (evalH2Tape comp tape) =
      (OracleComp.runWithAnswers 0 (evalH1Pure f comp) tape).1 := by
  induction comp using OracleComp.induction generalizing tape with
  | pure a => rfl
  | query_bind q cont ih =>
      rw [PFunctor.FreeM.bind_eq_bind]
      rcases q with id | pt
      · simp only [evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, pure_bind]
        exact ih (f id) tape
      · simp only [evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, OracleComp.runWithAnswers_query_bind]
        exact ih (tape.headD 0) tape.tail

private theorem runWith_evalH2Tape_eq_presample {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] {α : Type} {m : ℕ}
    (comp : OracleComp (H1H2Spec P d) α)
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) comp m)
    (h1 : List (List Bool × P.G₀.Carrier d)) :
    ((OracleComp.interpret (hessH1H2Online P d) comp).run h1).map Prod.fst =
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d))).bind fun h2 =>
        (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (evalH2Tape comp (List.ofFn h2)) h1).map Prod.fst := by
  induction hcost generalizing h1 with
  | pure a n => simp [pmf_norm, PMF.bind_const]
  | liftBind q cont n _ ih =>
      rcases q with id | pt
      · rw [run_hessH1H2Online_inl_bind, PMF.map_bind,
          PMF.bind_congr_on_support _ _ _ fun qh _ => ih qh.1 qh.2]
        simp only [Sum.elim_inl, Nat.add_zero]
        conv_rhs =>
          arg 2
          ext h2
          rw [evalH2Tape_query_inl_bind]
          simp only [OracleComp.runWith_bind, OracleComp.runWith_query, pmf_norm]
        pmf_swap
      · rw [run_hessH1H2Online_inr_bind]
        change _ = (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
          (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
            (evalH2Tape _ (List.ofFn h2)) h1).map Prod.fst
        rw [PMF.map_bind, PMF.bind_congr_on_support _ _ _ fun v _ => ih v h1]
        conv_rhs =>
          rw [← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_fin_succ,
            Probability.PMF.pi_uniformOfFintype]
        simp only [pmf_norm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
        peel_binds v h2
        rw [evalH2Tape_query_inr_bind]
        simp only [List.headD_cons, List.tail_cons]

private theorem evalH1Pure_isQueryBounded {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (f : List Bool → P.G₀.Carrier d) {comp : OracleComp (H1H2Spec P d) α} {m : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) comp m) :
    (evalH1Pure f comp).IsQueryBounded m :=
  h.interpret fun
    | .inl id => .pure (f id) 0
    | .inr pt => OracleComp.IsCostBounded.query pt

/-- One step of the two-oracle simulated pass: queries `H₁` on `.inl` and fresh `H₂` misses on
`.inr`, using fixed `(simA, simV)` banks for simulated signing. -/
private def hessH1H2Step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (req : HessOracleOp × List Bool) :
    StateT HessForkState (OracleComp (H1H2Spec P d)) (List Bool) := fun st =>
  match req.1 with
  | .hashId =>
      (fun qid => (P.G₀.encode d qid, { st with used := st.used + 1 })) <$>
        OracleComp.query (spec := H1H2Spec P d) (.inl req.2)
  | .extract =>
      (fun qid => (P.G₀.encode d (s • qid),
        { st with extracted := req.2 :: st.extracted, used := st.used + 1 })) <$>
        OracleComp.query (spec := H1H2Spec P d) (.inl req.2)
  | .sign =>
      (fun qid =>
        let a := (List.ofFn fun i => (simA i).val).getD st.used 0
        let v := (List.ofFn fun i => (simV i).val).getD st.used 0
        let core := hessForkSignCore P d (P.G₁.encode d (s • P.G₁.generator d))
          req.2 (P.G₀.encode d qid) a v
        (core.1, ⟨core.2.1 :: st.h2Table, st.extracted, core.2.2 :: st.signed,
          st.h2Count, st.used + 1⟩)) <$>
        OracleComp.query (spec := H1H2Spec P d) (.inl (hessPairDecoder.decode req.2).1)
  | .hashMsg =>
      match st.h2Table.find? (fun e => e.point == req.2) with
      | some e => pure (e.chal, { st with used := st.used + 1 })
      | none =>
          (fun v =>
            let vW := P.G₀.encScalar d v
            (vW, ⟨⟨req.2, vW, st.h2Count + 1⟩ :: st.h2Table, st.extracted, st.signed,
              st.h2Count + 1, st.used + 1⟩)) <$>
            OracleComp.query (spec := H1H2Spec P d) (.inr req.2)

/-- Two-oracle loop running a fixed-coin forger against `hessH1H2Step`. -/
private def hessH1H2Loop (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) : OracleComp (H1H2Spec P d) (List Bool × HessForkState) :=
  (OracleComp.interpret (hessH1H2Step P d s simA simV) prog).run st

/-- Two-oracle finish checking validity and freshness of `outWord`, querying `H₁(idStar)` and, on
an `H₂` miss, querying `.inr pt`. -/
private def hessH1H2Finish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (outWord : List Bool) (st : HessForkState) :
    OracleComp (H1H2Spec P.toPairingGroupFamily d) (HessPassResult × List (List Bool)) := do
  let (idStar, msgStar, sigStar) := hessTripleDecoder.decode outWord
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let qid ← OracleComp.query (spec := H1H2Spec P.toPairingGroupFamily d) (.inl idStar)
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uWord vWord
  let pt := encodeHashPoint idStar msgStar rWord
  match st.h2Table.find? (fun e => e.point == pt) with
  | some e =>
      let won := hessVerifyCheckWord P d sigStar e.chal &&
        !st.extracted.contains idStar && !st.signed.contains (idStar, msgStar)
      return (⟨if won then e.tag else 0, idStar, uWord, vWord⟩, st.extracted)
  | none =>
      let v ← OracleComp.query (spec := H1H2Spec P.toPairingGroupFamily d) (.inr pt)
      let won := hessVerifyCheckWord P d sigStar (P.G₀.encScalar d v) &&
        !st.extracted.contains idStar && !st.signed.contains (idStar, msgStar)
      return (⟨if won then st.h2Count + 1 else 0, idStar, uWord, vWord⟩, st.extracted)

/-- Complete two-oracle pass from state `st`. -/
private def hessH1H2From (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    OracleComp (H1H2Spec P.toPairingGroupFamily d) (HessPassResult × List (List Bool)) := do
  let (out, st') ← hessH1H2Loop P.toPairingGroupFamily d s simA simV prog st
  hessH1H2Finish P d s out st'

/-- Single-pass `H₁`-only program induced by fixing the `H₂` answer vector `h2`. -/
private def hessPassH1Prog (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (HessPassResult × List (List Bool)) :=
  evalH2Tape (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩) (List.ofFn h2)

/-- Single-pass `H₂`-only program in `OracleComp.Forking` format induced by fixing `H₁ := f`. -/
private def hessH2ForkProg (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => ZMod (P.G₀.order d))
      (Option ℕ × (HessPassResult × List (List Bool))) :=
  (fun p => (if p.1.tag = 0 then none else some (p.1.tag - 1), p)) <$>
    evalH1Pure f (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩)

private theorem hessH1H2Loop_query_bind (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (req : HessOracleOp × List Bool)
    (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    hessH1H2Loop P d s simA simV
        (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) req >>= k) st =
      (hessH1H2Step P d s simA simV req st >>= fun p =>
        hessH1H2Loop P d s simA simV (k p.1) p.2) := by
  simp only [hessH1H2Loop, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]

private theorem hessH1H2From_pure (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (out : List Bool) (st : HessForkState) :
    hessH1H2From P d s simA simV (pure out) st = hessH1H2Finish P d s out st := by
  simp only [hessH1H2From, hessH1H2Loop, OracleComp.run_interpret_pure, pure_bind]

private theorem hessH1H2From_query_bind (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (s : ZMod (P.G₀.order d)) {B : ℕ} (simA simV : Fin B → ZMod (P.G₀.order d))
    (req : HessOracleOp × List Bool)
    (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    hessH1H2From P d s simA simV
        (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) req >>= k) st =
      (hessH1H2Step P.toPairingGroupFamily d s simA simV req st >>= fun p =>
        hessH1H2From P d s simA simV (k p.1) p.2) := by
  simp only [hessH1H2From, hessH1H2Loop_query_bind, bind_assoc]

private theorem hessH1H2From_h2Cost (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    {prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)}
    (hb : prog.IsQueryBounded rem) (st : HessForkState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (hessH1H2From P d s simA simV prog st) (rem + 1) := by
  refine (hb.run_interpret ?_ st).bind ?_
  · rintro ⟨op, w⟩ s
    cases op with
    | hashId | extract | sign =>
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (Sum.inl _)).mono (by simp))
    | hashMsg =>
        dsimp only [StateT.run, hessH1H2Step]
        cases s.h2Table.find? (fun e => e.point == w) with
        | some _ => exact .pure _ 1
        | none =>
            exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
              (OracleComp.IsCostBounded.query (Sum.inr w))
  · rintro ⟨out, st'⟩
    dsimp only [hessH1H2Finish]
    refine ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
      (Sum.inl _)).bind (m := 1) fun _ => ?_).mono (by simp)
    cases st'.h2Table.find? _ with
    | some _ => exact .pure _ 1
    | none =>
        exact ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (Sum.inr _)).bind (m := 0) fun _ => .pure _ 0).mono (by simp)

/-- Correspondence between the word-level `h2Table` in `HessForkState` and `h2Cache` in
`HessGameState`, ensuring every zero-tag entry comes from a signed `(id, msg)` pair. -/
private structure HessForkH2Rel (P : PairingGroupFamily) (d : P.G₀.Desc)
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d))) : Prop where
  map_eq : st.h2Table.map (fun e => (e.point, e.chal)) =
    h2Cache.map (fun p => (p.1, P.G₀.encScalar d p.2))
  zero_signed : ∀ e ∈ st.h2Table,
    e.tag = 0 → ∃ id msg r, e.point = encodeHashPoint id msg r ∧ (id, msg) ∈ st.signed

private theorem find?_eq_lookup_of_rel {P : PairingGroupFamily} {d : P.G₀.Desc}
    {st : HessForkState} {h2Cache : List (List Bool × ZMod (P.G₀.order d))}
    (hrel : HessForkH2Rel P d st h2Cache) (pt : List Bool) :
    (st.h2Table.find? (fun e => e.point == pt)).map HessH2Entry.chal =
      (@List.lookup (List Bool) _ instBEqOfDecidableEq pt h2Cache).map (P.G₀.encScalar d) := by
  have h := hrel.map_eq
  clear hrel
  generalize st.h2Table = tbl at h ⊢
  induction tbl generalizing h2Cache with
  | nil => cases h2Cache <;> simp_all
  | cons e es ih =>
      cases h2Cache with
      | nil => simp at h
      | cons p ps =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨hpe, hc⟩, htail⟩ := h
          by_cases hpt : e.point = pt
          · simp only [List.find?_cons, List.lookup, hpt, beq_self_eq_true,
              show @BEq.beq (List Bool) instBEqOfDecidableEq pt p.1 = true from
                decide_eq_true (hpt.symm.trans hpe), Option.map_some, hc]
          · have hne : pt ≠ p.1 := fun heq => hpt (hpe.trans heq.symm)
            simp only [List.find?_cons, List.lookup, beq_false_of_ne hpt,
              show @BEq.beq (List Bool) instBEqOfDecidableEq pt p.1 = false from
                decide_eq_false hne]
            exact ih htail

private theorem hessH2_oracle_cases {P : PairingGroupFamily} {d : P.G₀.Desc}
    {st : HessForkState} {h2Cache : List (List Bool × ZMod (P.G₀.order d))}
    (hrel : HessForkH2Rel P d st h2Cache) (pt : List Bool) :
    (∀ e, st.h2Table.find? (fun x => x.point == pt) = some e →
      ∃ v, e.chal = P.G₀.encScalar d v ∧
        ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2Cache = PMF.pure (v, h2Cache)) ∧
    (st.h2Table.find? (fun x => x.point == pt) = none →
      ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2Cache =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
          PMF.pure (v, (pt, v) :: h2Cache)) := by
  have hfl := find?_eq_lookup_of_rel hrel pt
  refine ⟨fun e hfind => ?_, fun hfind => ?_⟩
  · rw [hfind] at hfl
    cases hlook : @List.lookup (List Bool) _ instBEqOfDecidableEq pt h2Cache with
    | none => simp [hlook] at hfl
    | some v =>
        rw [hlook] at hfl
        exact ⟨v, Option.some.inj (by simpa using hfl),
          ROMSignature.run_oracle_of_lookup_eq_some (Digest := ZMod (P.G₀.order d)) hlook⟩
  · rw [hfind] at hfl
    cases hlook : @List.lookup (List Bool) _ instBEqOfDecidableEq pt h2Cache with
    | some v => simp [hlook] at hfl
    | none =>
        exact ROMSignature.run_oracle_of_lookup_eq_none (Digest := ZMod (P.G₀.order d)) hlook

/-- Online two-oracle execution of `hessH1H2From` (with lazy `ROMSignature.oracle G₀` on `.inl`
and online uniform `ZMod q` on `.inr`) equals running `prog` with `hessSimPairOracle` on the
presampled `(simA, simV)` tape followed by `hessGameFinish`. -/
private theorem run_hessH1H2From_eq_simPresampled (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded rem)
    (h1 : List (List Bool × P.G₀.Carrier d)) (st : HessForkState)
    (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hused : st.used + rem ≤ B) (hrel : HessForkH2Rel P.toPairingGroupFamily d st h2Cache) :
    let tape := (List.ofFn fun i : Fin B => (simA i, simV i)).drop st.used
    ((OracleComp.interpret (hessH1H2Online P.toPairingGroupFamily d)
        (hessH1H2From P d s simA simV prog st)).run h1).map
        (fun p => decide (p.1.1.tag ≠ 0)) =
      (((OracleComp.interpret
        (OracleComp.withSampleList (0, 0) (hessSimPairOracle P.toPairingGroupFamily d s))
        prog).run (⟨h1, h2Cache, st.extracted, st.signed⟩, tape)).bind fun p =>
          hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
            (hessTripleDecoder.decode p.1, p.2.1)) := by
  induction hb generalizing h1 st h2Cache with
  | pure out _ =>
      set tri := hessTripleDecoder.decode out
      set uv := hessPairDecoder.decode tri.2.2
      simp only [hessH1H2From_pure, hessH1H2Finish, hessGameFinish, OracleComp.run_interpret_pure]
      rw [run_hessH1H2Online_inl_bind]
      simp only [pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨qid, h1'⟩ _ => ?_
      set rW := hessRecoverCommitWord P.toPairingGroupFamily d
        (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uv.1 uv.2
      set pt := encodeHashPoint tri.1 tri.2.1 rW
      cases hfind : st.h2Table.find? (fun e => e.point == pt) with
      | some e =>
          obtain ⟨v, hce, hor⟩ := (hessH2_oracle_cases hrel pt).1 e hfind
          simp only [hor, OracleComp.run_interpret_pure, pmf_norm, hce]
          refine congrArg PMF.pure ?_
          split_ifs with hwon
          · simp only [hwon, decide_eq_true_eq]
            intro h0
            have hpe := beq_iff_eq.mp (List.find?_some (p := fun x : HessH2Entry => x.point == pt)
              hfind)
            obtain ⟨id', msg', r', hpt', hmem'⟩ :=
              hrel.zero_signed e (List.mem_of_find?_eq_some hfind) h0
            obtain ⟨rfl, hmr⟩ := Prod.mk.inj (encodeHashPoint_injective (a₁ := (id', msg', r'))
              (a₂ := (tri.1, tri.2.1, rW)) (hpt'.symm.trans hpe))
            obtain ⟨rfl, _⟩ := Prod.mk.inj hmr
            simp [tri, hmem'] at hwon
          · simp_all
      | none =>
          rw [(hessH2_oracle_cases hrel pt).2 hfind, run_hessH1H2Online_inr_bind]
          simp only [OracleComp.run_interpret_pure, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun v _ => congrArg PMF.pure ?_
          split_ifs <;> simp_all
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      have hlt : st.used < B := by omega
      simp only [hessH1H2From_query_bind, OracleComp.run_interpret_bind,
        OracleComp.run_interpret_query, OracleComp.withSampleList]
      rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
      simp only [List.headD_cons, List.tail_cons, pmf_norm]
      cases op with
      | hashId | extract =>
          simp only [hessH1H2Step, hessSimPairOracle, hessOracleWithSign]
          rw [map_eq_bind_pure_comp, run_hessH1H2Online_inl_bind]
          simp only [Function.comp_def, OracleComp.run_interpret_pure, pmf_norm]
          exact PMF.bind_congr_on_support _ _ _ fun ⟨qid, h1'⟩ _ =>
            ih _ h1' _ h2Cache (by dsimp only; omega) ⟨hrel.map_eq, hrel.zero_signed⟩
      | sign =>
          simp only [hessH1H2Step, hessForkSignCore, hessSimPairOracle, hessOracleWithSign,
            List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
            val_mod_bits_eq_encScalar, smul_val_generator_eq]
          rw [map_eq_bind_pure_comp, run_hessH1H2Online_inl_bind]
          simp only [Function.comp_def, OracleComp.run_interpret_pure, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨qid, h1'⟩ _ =>
            ih _ h1' _ _ (by dsimp only; omega)
              ⟨by simp [hrel.map_eq], fun e he h0 => by
                rcases List.mem_cons.mp he with rfl | he'
                · exact ⟨_, _, _, rfl, List.mem_cons_self⟩
                · obtain ⟨i, m, r, hp, hm⟩ := hrel.zero_signed e he' h0
                  exact ⟨i, m, r, hp, List.mem_cons_of_mem _ hm⟩⟩
      | hashMsg =>
          simp only [hessH1H2Step, hessSimPairOracle, hessOracleWithSign]
          cases hfind : st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              obtain ⟨v, hce, hor⟩ := (hessH2_oracle_cases hrel w).1 e hfind
              simp only [hor, OracleComp.run_interpret_pure, hce, pmf_norm]
              exact ih _ h1 { st with used := st.used + 1 } h2Cache (by dsimp only; omega)
                ⟨hrel.map_eq, hrel.zero_signed⟩
          | none =>
              rw [(hessH2_oracle_cases hrel w).2 hfind, map_eq_bind_pure_comp,
                run_hessH1H2Online_inr_bind]
              simp only [Function.comp_def, OracleComp.run_interpret_pure, pmf_norm]
              exact PMF.bind_congr_on_support _ _ _ fun v _ =>
                ih _ h1 _ _ (by dsimp only; omega)
                  ⟨by simp [hrel.map_eq], fun e he h0 => (List.mem_cons.mp he).elim
                    (fun h => absurd (h ▸ h0) (Nat.succ_ne_zero _))
                    (fun he' => hrel.zero_signed e he' h0)⟩

/-- Query-log invariant for `runWithAnswers` on `evalH1Pure f (hessH1H2Loop ...)`: every nonzero
entry tag `j + 1` points to `queries[j]? = some e.point` with
`e.chal = encScalar (answers.getD j 0)`. -/
private structure HessRunInv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (answers : List (ZMod (P.G₀.order d))) (st : HessForkState)
    (queries : List (List Bool)) : Prop where
  len_eq : queries.length = st.h2Count
  entries : ∀ e ∈ st.h2Table,
    e.tag = 0 ∨ ∃ j < queries.length, e.tag = j + 1 ∧
      queries[j]? = some e.point ∧ e.chal = P.G₀.encScalar d (answers.getD j 0)

private theorem hessH1H2Loop_runWithAnswers_inv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (answers : List (ZMod (P.G₀.order d)))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) (queries : List (List Bool))
    (hinv : HessRunInv P d answers st queries) :
    let run := OracleComp.runWithAnswers 0
      (evalH1Pure f (hessH1H2Loop P d s simA simV prog st)) (answers.drop queries.length)
    HessRunInv P d answers run.1.2 (queries ++ run.2) := by
  let hStep : HessOracleOp × List Bool →
      StateT HessForkState (OracleComp (fun _ : List Bool => ZMod (P.G₀.order d))) (List Bool) :=
    fun req s' => evalH1Pure f (hessH1H2Step P d s simA simV req s')
  have hloop : ∀ prog st, evalH1Pure f (hessH1H2Loop P d s simA simV prog st) =
      (OracleComp.interpret hStep prog).run st := by
    intro prog st
    induction prog using OracleComp.induction generalizing st with
    | pure a => rfl
    | query_bind q k ih =>
        rw [PFunctor.FreeM.bind_eq_bind]
        simp only [hessH1H2Loop_query_bind, evalH1Pure_bind, interp_norm, hStep]
        exact congrArg (Bind.bind _) (funext fun p => ih p.1 p.2)
  rw [hloop]
  refine OracleComp.runWithAnswers_run_interpret_invariant 0 hStep answers (HessRunInv P d answers)
    (fun ⟨op, w⟩ s' qs hi => ?_) prog st queries hinv
  cases op with
  | hashId | extract =>
      simp only [hStep, StateT.run, hessH1H2Step, map_eq_bind_pure_comp, evalH1Pure,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.sumHandler, pure_bind, Function.comp_def, OracleComp.runWithAnswers_pure,
        OracleComp.runWithAnswersState, OracleComp.runWithAnswersOutput, List.append_nil]
      exact ⟨hi.len_eq, hi.entries⟩
  | sign =>
      simp only [hStep, StateT.run, hessH1H2Step, map_eq_bind_pure_comp, evalH1Pure,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        OracleComp.sumHandler, pure_bind, Function.comp_def, OracleComp.runWithAnswers_pure,
        OracleComp.runWithAnswersState, OracleComp.runWithAnswersOutput, List.append_nil]
      exact ⟨hi.len_eq, fun e he =>
        (List.mem_cons.mp he).elim (fun h => Or.inl (h ▸ rfl)) (hi.entries e)⟩
  | hashMsg =>
      simp only [hStep, StateT.run, hessH1H2Step]
      cases s'.h2Table.find? (fun e => e.point == w) with
      | some e =>
          simp only [evalH1Pure, OracleComp.interpret_pure, OracleComp.runWithAnswers_pure,
            OracleComp.runWithAnswersState, OracleComp.runWithAnswersOutput, List.append_nil]
          exact ⟨hi.len_eq, hi.entries⟩
      | none =>
          simp only [map_eq_bind_pure_comp, evalH1Pure, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler,
            Function.comp_def, OracleComp.runWithAnswers_query_bind, OracleComp.runWithAnswers_pure,
            OracleComp.runWithAnswersState, OracleComp.runWithAnswersOutput]
          refine ⟨by simp [hi.len_eq], fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he'
          · exact Or.inr ⟨qs.length, by simp, by simp [hi.len_eq], by simp,
              by simp [List.getD_eq_getElem?_getD]⟩
          · rcases hi.entries e he' with h0 | ⟨j, hjl, htj, hqj, hcj⟩
            · exact Or.inl h0
            · exact Or.inr ⟨j, by simp; omega, htj,
                by rw [List.getElem?_append_left hjl]; exact hqj, hcj⟩

/-- Specification of one `runWithAnswers` pass of `hessH2ForkProg`: the returned tag is always
bounded by `out.2.length`, and any positive tag `j + 1` certifies verification against `h2 j`,
non-extraction of `idStar`, and that query `j` in `out.2` equals the exact `H₂` point of the
recovered commitment. -/
private theorem hessH2ForkProg_runWithAnswers_spec (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
    let out := OracleComp.runWithAnswers 0
      (hessH2ForkProg P d s simA simV f prog) (List.ofFn h2)
    out.1.2.1.tag ≤ out.2.length ∧
      ∀ j : Fin (B + 1), out.1.2.1.tag = j.val + 1 →
        let rW := hessRecoverCommitWord P.toPairingGroupFamily d
          (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d (f out.1.2.1.idStar))
          out.1.2.1.uWord out.1.2.1.vWord
        ∃ sigStar msgStar : List Bool,
          hessPairDecoder.decode sigStar = (out.1.2.1.uWord, out.1.2.1.vWord) ∧
          hessVerifyCheckWord P d sigStar (P.G₀.encScalar d (h2 j)) = true ∧
          out.1.2.1.idStar ∉ out.1.2.2 ∧
          out.2[j.val]? = some (encodeHashPoint out.1.2.1.idStar msgStar rW) := by
  have hinv := hessH1H2Loop_runWithAnswers_inv P.toPairingGroupFamily d s simA simV
    (List.ofFn h2) f prog ⟨[], [], [], 0, 0⟩ [] ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hinv
  rcases hlrun : OracleComp.runWithAnswers 0
    (evalH1Pure f (hessH1H2Loop P.toPairingGroupFamily d s simA simV prog ⟨[], [], [], 0, 0⟩))
    (List.ofFn h2) with ⟨⟨outW, st'⟩, qs⟩
  simp only [hlrun] at hinv
  rcases htri : hessTripleDecoder.decode outW with ⟨idStar, msgStar, sigStar⟩
  rcases huv : hessPairDecoder.decode sigStar with ⟨uWord, vWord⟩
  set rW := hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d (f idStar)) uWord vWord
  set pt := encodeHashPoint idStar msgStar rW
  dsimp only
  simp only [hessH2ForkProg, hessH1H2From, evalH1Pure_bind, OracleComp.runWithAnswers_map,
    OracleComp.runWithAnswers_bind, hlrun]
  simp only [hessH1H2Finish, htri, huv, evalH1Pure, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.sumHandler, pure_bind]
  cases hfind : st'.h2Table.find? (fun e => e.point == pt) with
  | some e =>
      simp only [OracleComp.interpret_pure, OracleComp.runWithAnswers_pure, List.append_nil]
      have hpe := beq_iff_eq.mp (List.find?_some (p := fun e : HessH2Entry => e.point == pt) hfind)
      split_ifs with hwon
      · rcases hinv.entries e (List.mem_of_find?_eq_some hfind) with
          h0 | ⟨j', hjl', htj', hqj', hcj'⟩
        · exact ⟨by simp [h0], fun j hj => by simp [h0] at hj⟩
        · refine ⟨by simp only [htj']; omega, fun j hj => ?_⟩
          have hjeq : j' = j.val := by omega
          rw [hjeq, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hcj'
          simp only [j.isLt, ↓reduceDIte, Option.getD_some] at hcj'
          simp only [hcj', Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            List.contains_iff_mem] at hwon
          exact ⟨sigStar, msgStar, huv, hwon.1.1, hwon.1.2, by simpa [hpe, hjeq] using hqj'⟩
      · exact ⟨Nat.zero_le _, fun j hj => by simp at hj⟩
  | none =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        OracleComp.interpret_pure, OracleComp.runWithAnswers_query_bind,
        OracleComp.runWithAnswers_pure]
      split_ifs with hwon
      · refine ⟨by simp [hinv.len_eq], fun j hj => ?_⟩
        have hlenEq : qs.length = j.val := by have := hinv.len_eq; omega
        have hhd : ((List.ofFn h2).drop qs.length).headD 0 = h2 j := by
          rw [List.headD_eq_head?_getD, List.head?_drop, hlenEq, List.getElem?_ofFn]
          simp [j.isLt]
        simp only [hhd, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          List.contains_iff_mem] at hwon
        exact ⟨sigStar, msgStar, huv, hwon.1.1, hwon.1.2,
          by rw [← hlenEq, List.getElem?_append_right le_rfl]; simp [htri, huv]⟩
      · exact ⟨Nat.zero_le _, fun j hj => by simp at hj⟩

/-- Tag, query-length, and `validIndex` bounds for one `runWithAnswers` pass of `hessH1H2From`,
shared by `hessBlsForgerBody_eq_twoPass` and `succProbability_hessSimGame_le_idealBlsGame`. -/
private theorem hessH2ForkProg_tag_bounds (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded B) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
    let out := OracleComp.runWithAnswers 0
      (evalH1Pure f (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩)) (List.ofFn h2)
    out.1.1.tag ≤ out.2.length ∧ out.2.length ≤ B + 1 ∧
      (OracleComp.validIndex (B + 1) out.2.length
        (if out.1.1.tag = 0 then none else some (out.1.1.tag - 1))).isSome =
        decide (out.1.1.tag ≠ 0) := by
  have hspec := (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog h2).1
  have hlen := (evalH1Pure_isQueryBounded f
    (hessH1H2From_h2Cost P d s simA simV hb ⟨[], [], [], 0, 0⟩)).length_runWithAnswers_le 0
      (List.ofFn h2)
  simp only [hessH2ForkProg, OracleComp.runWithAnswers_map] at hspec
  refine ⟨hspec, hlen, ?_⟩
  cases htag : (OracleComp.runWithAnswers 0 (evalH1Pure f
      (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩)) (List.ofFn h2)).1.1.tag with
  | zero => simp [OracleComp.validIndex]
  | succ t =>
      have hlt2 : t < _ := lt_of_lt_of_le (Nat.lt_succ_self t) (htag ▸ hspec)
      have hlt1 : t < B + 1 := lt_of_lt_of_le hlt2 hlen
      simp only [OracleComp.validIndex, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Option.bind_some, hlt1, hlt2, and_self, ↓reduceDIte, Option.isSome_some, ne_eq,
        not_false_eq_true, decide_true]

/-! ### Section 5: Two-pass BLS reduction, bank closeness, and concrete/asymptotic security -/

/-- Deterministic saved-coin replay program of `machine` on `(n, P.G₁.encode d (s • g₁))`. -/
private def hessSavedProg (P : PairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e n : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool) :
    OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool) :=
  let inp := encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d))
  machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
    (coins.take (c * (inp.length + 1) ^ e)) inp

/-- Verify `(msg, sigW)` under native BLS and check freshness against `ext`. -/
private noncomputable def hessBlsVerifyFresh (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (msg sigW : List Bool) (ext : List (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool :=
  (fun ver => ver && !ext.contains msg) <$>
    (P.blsNativeROMScheme 0 d).verify (P.G₁.encode d (s • P.G₁.generator d)) msg sigW

/-- Two-pass + BLS-verify `H₁`-only program matching `hessToBlsForger` on ideal banks. -/
private noncomputable def hessTwoPassH1Prog (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool := do
  let (r₁, ext₁) ← hessPassH1Prog P d s simA simV h2₁ prog
  if h : 0 < r₁.tag ∧ r₁.tag - 1 < B + 1 then
    let (r₂, ext₂) ← hessPassH1Prog P d s simA simV
      (Probability.Forking.splice ⟨r₁.tag - 1, h.2⟩ h2₁ h2₂) prog
    hessBlsVerifyFresh P d s r₁.idStar
      (hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord r₂.uWord r₂.vWord)
      (ext₂ ++ ext₁)
  else
    hessBlsVerifyFresh P d s [] [] ext₁

private theorem tag_eq_of_validIndex {P : DecodablePairingGroupFamily} {d : P.G₀.Desc}
    {s : ZMod (P.G₀.order d)} {B : ℕ}
    {simA simV : Fin B → ZMod (P.G₀.order d)} {f : List Bool → P.G₀.Carrier d}
    {prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)}
    {h2 : Fin (B + 1) → ZMod (P.G₀.order d)} {j : Fin (B + 1)}
    (hidx : OracleComp.validIndex (B + 1)
      (OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog)
        (List.ofFn h2)).2.length
      (OracleComp.forkNamedPosition
        (OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog)
          (List.ofFn h2))) = some j) :
    (OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog)
      (List.ofFn h2)).1.2.1.tag = j.val + 1 := by
  have hp := (OracleComp.validIndex_eq_some hidx).1
  simp only [OracleComp.forkNamedPosition, hessH2ForkProg,
    OracleComp.runWithAnswers_map] at hp ⊢
  set t := (OracleComp.runWithAnswers 0
    (evalH1Pure f (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩))
    (List.ofFn h2)).1.1.tag
  by_cases h0 : t = 0
  · simp [h0] at hp
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hp
    omega

/-- **Deterministic fork extraction**: whenever `Probability.Forking.onTapes` succeeds on
`OracleComp.forkingAlgorithm 0 (B + 1) (hessH2ForkProg ...)`, `hessTwoPassH1Prog` evaluates to
`true` under `OracleComp.evalPure f`. -/
private theorem evalPure_hessTwoPassH1Prog_of_fork (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (hfork : (Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm 0 (B + 1)
        (fun _ : Unit => hessH2ForkProg P d s simA simV f prog)) () h2₁ h2₂).isSome = true) :
    OracleComp.evalPure f (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) = true := by
  obtain ⟨⟨j₀, out₁, out₂⟩, hsome⟩ := Option.isSome_iff_exists.mp hfork
  unfold Probability.Forking.onTapes OracleComp.forkingAlgorithm at hsome
  dsimp only at hsome
  cases hidx₁ : OracleComp.validIndex (B + 1) _ _ with
  | none =>
      rw [hidx₁] at hsome
      cases hsome
  | some j =>
      rw [hidx₁] at hsome
      dsimp only at hsome
      split_ifs at hsome with h3
      rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, h12⟩
      rcases Prod.mk.inj h12 with ⟨hout₁, hout₂⟩
      set h2S := Probability.Forking.splice j h2₁ h2₂
      have htake : out₁.2.take (j.val + 1) = out₂.2.take (j.val + 1) := by
        rw [← hout₁, ← hout₂]
        refine OracleComp.take_runWithAnswers 0 _ ?_
        dsimp only [h2S]
        rw [Probability.Forking.ofFn_splice,
          List.take_append_of_le_length (by simp [Nat.le_of_lt j.isLt]), List.take_take, min_self]
      have htag₁ : out₁.1.2.1.tag = j.val + 1 := hout₁ ▸ tag_eq_of_validIndex hidx₁
      have htag₂ : out₂.1.2.1.tag = j.val + 1 := hout₂ ▸ tag_eq_of_validIndex h3.1
      obtain ⟨sig₁, msg₁, hdec₁, hver₁, hne₁, hq₁⟩ :=
        (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog h2₁).2 j (hout₁.symm ▸ htag₁)
      obtain ⟨sig₂, msg₂, hdec₂, hver₂, hne₂, hq₂⟩ :=
        (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog h2S).2 j (hout₂.symm ▸ htag₂)
      simp only [hout₁] at hdec₁ hne₁ hq₁
      simp only [hout₂] at hdec₂ hne₂ hq₂
      have hqEq : out₁.2[j.val]? = out₂.2[j.val]? := by
        simpa only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] using
          congrArg (·[j.val]?) htake
      have hinj := Prod.mk.inj (encodeHashPoint_injective (a₁ := (_, _, _)) (a₂ := (_, _, _))
        (Option.some.inj (hq₁.symm.trans (hqEq.trans hq₂))))
      have hneV : h2₁ j ≠ h2S j := by simpa [h2S, Probability.Forking.splice] using h3.2
      have hextr := hessExtractKeyWord_of_fork P d s (f out₁.1.2.1.idStar) hver₁ hver₂
        (by
          rw [hdec₁, hdec₂]
          have hrec := (Prod.mk.inj hinj.2).2
          rw [← hinj.1] at hrec
          exact hrec)
        hneV
      rw [hdec₁, hdec₂] at hextr
      have he (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
          OracleComp.evalPure f (hessPassH1Prog P d s simA simV h2 prog) =
            (OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog)
              (List.ofFn h2)).1.2 := by
        rw [hessPassH1Prog, evalPure_evalH2Tape, hessH2ForkProg, OracleComp.runWithAnswers_map]
      have helem : P.isElem₀ (d, P.G₀.encode d (s • f out₁.1.2.1.idStar)) = true :=
        P.toDecodableG₀.isElem_encode d _
      have hfresh : (!(out₂.1.2.2 ++ out₁.1.2.2).contains out₁.1.2.1.idStar) = true := by
        simp [List.mem_append, hinj.1 ▸ hne₂, hne₁]
      unfold hessTwoPassH1Prog
      rw [OracleComp.evalPure_bind, he, hout₁]
      simp only [htag₁, Nat.succ_pos, Nat.add_sub_cancel, j.isLt, and_self, ↓reduceDIte, Fin.eta]
      rw [OracleComp.evalPure_bind, he, hout₂]
      simp only [hessBlsVerifyFresh, DecodablePairingGroupFamily.blsNativeROMScheme,
        OracleComp.evalPure_map, OracleComp.evalPure_query, hextr, helem, P.pairEncoded_encode,
        map_smul, LinearMap.smul_apply, decide_true, Bool.and_true, hfresh]

private theorem runCoins_probQuery_eq_liftRight {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (coins input : List Bool) :
    machine.runCoins
        (fun op w => ProbOracleComp.query
          (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
        coins input =
      OracleComp.liftRight (machine.runCoins
        (fun op w => OracleComp.query
          (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
        coins input) := by
  rw [OracleComp.liftRight, OracleComp.substitute_eq_interpret,
    Turing.MultiTapePTM.interpret_runCoins]
  rfl

private theorem runWith_blsLogged_hessForkLoop_bind (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded rem) (st : HessForkState)
    (pairs : List (List Bool × List Bool)) (h1 : List (List Bool × P.G₀.Carrier d))
    (base : List (List Bool)) (hcnt : st.h2Count + rem ≤ B)
    (hlog : pairs.map Prod.fst = st.extracted ++ base) :
    let caller : HessForkCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins,
        List.ofFn fun i => (simA i).val, List.ofFn fun i => (simV i).val,
        List.ofFn fun i => (h2 i).val⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
      (((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (hessForkStep P.toPairingGroupFamily caller))
        (OracleComp.liftRight prog)).run st) >>=
        fun p => hessForkFinish P caller p.1 p.2) (pairs, h1)).map
      (fun p => (p.1, p.2.2, p.2.1.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (evalH2Tape (hessH1H2From P d s simA simV prog st) ((List.ofFn h2).drop st.h2Count)) h1).map
      (fun p => (p.1.1, p.2, p.1.2 ++ base)) := by
  intro caller
  simp only [OracleComp.interpret_sumHandler_liftRight]
  induction hb generalizing st pairs h1 with
  | pure out _ =>
      simp only [OracleComp.run_interpret_pure, pure_bind, hessH1H2From_pure]
      unfold hessForkFinish hessH1H2Finish
      rw [evalH2Tape_query_inl_bind]
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        OracleComp.runWith_bind, OracleComp.runWith_query, PairingGroupFamily.blsLoggedWordHandler,
        pmf_norm, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
      dsimp only [Function.comp_def, Prod.map, id, caller]
      rw [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d qh.1), hlog]
      unfold hessForkFinishPost
      cases hfind : st.h2Table.find? _ with
      | some e => simp only [hfind, evalH2Tape_pure, OracleComp.runWith_pure, PMF.pure_map]
      | none =>
          have hlt : st.h2Count < B + 1 := by omega
          rw [evalH2Tape_query_inr_bind, List.drop_eq_getElem_cons (by simp [hlt]),
            List.getElem_ofFn]
          simp only [hfind, List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar,
            List.headD_cons, evalH2Tape_pure, OracleComp.runWith_pure, PMF.pure_map]
          rfl
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, bind_assoc,
        hessH1H2From_query_bind, ProbOracleComp.runWith_bind]
      cases op with
      | hashId | extract | sign =>
          simp only [hessForkStep, hessForkSignPost, hessH1H2Step, map_eq_bind_pure_comp,
            bind_assoc, Function.comp_def, pure_bind]
          rw [evalH2Tape_query_inl_bind]
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, OracleComp.runWith_bind, OracleComp.runWith_query,
            PairingGroupFamily.blsLoggedWordHandler, pmf_norm, caller]
          refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
          rw [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound d _)]
          simpa only [ProbOracleComp.runWith_bind, PMF.map_bind, caller] using
            ih _ _ _ qh.2 (by dsimp only; omega) (by simp [hlog])
      | hashMsg =>
          simp only [hessForkStep, hessForkHashMsgStep, hessH1H2Step, ProbOracleComp.runWith_pure,
            PMF.pure_bind]
          cases hfind : st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              simpa only [ProbOracleComp.runWith_bind, pure_bind] using
                ih e.chal { st with used := st.used + 1 } pairs h1 (by dsimp only; omega) hlog
          | none =>
              have hlt : st.h2Count < B + 1 := by omega
              simp only [caller, List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar,
                map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
              rw [evalH2Tape_query_inr_bind, List.drop_eq_getElem_cons (by simp [hlt]),
                List.getElem_ofFn]
              simp only [List.headD_cons, List.tail_cons]
              simpa only [ProbOracleComp.runWith_bind, caller] using
                ih (P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩))
                  ⟨⟨w, P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩), st.h2Count + 1⟩ :: st.h2Table,
                    st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩
                  pairs h1 (by dsimp only; omega) hlog

private theorem runWith_blsLogged_hessForkPass (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e : ℕ} (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (pairs : List (List Bool × List Bool)) (h1 : List (List Bool × P.G₀.Carrier d))
    (hb : (hessSavedProg P.toPairingGroupFamily d machine c e n s coins).IsQueryBounded B) :
    let caller : HessForkCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins,
        List.ofFn fun i => (simA i).val, List.ofFn fun i => (simV i).val,
        List.ofFn fun i => (h2 i).val⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
      (hessForkPass P machine c e caller) (pairs, h1)).map
      (fun p => (p.1, p.2.2, p.2.1.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1Prog P d s simA simV h2
        (hessSavedProg P.toPairingGroupFamily d machine c e n s coins)) h1).map
      (fun p => (p.1.1, p.2, p.1.2 ++ pairs.map Prod.fst)) := by
  intro caller
  unfold hessForkPass hessForkPrepare hessPassH1Prog
  dsimp only [caller]
  rw [runCoins_probQuery_eq_liftRight]
  simpa only [List.drop_zero, hessSavedProg] using
    runWith_blsLogged_hessForkLoop_bind P d s n coins simA simV h2
      (hessSavedProg P.toPairingGroupFamily d machine c e n s coins) hb
      ⟨[], [], [], 0, 0⟩ pairs h1 (pairs.map Prod.fst) (by simp) rfl

private theorem hessForkPass_mod_eq (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e : ℕ) (caller : HessForkCaller P.toPairingGroupFamily) :
    let q := P.G₀.order caller.groupParameters
    hessForkPass P machine c e caller =
      hessForkPass P machine c e { caller with
        simA := caller.simA.map (· % q)
        simV := caller.simV.map (· % q)
        h2Bank := caller.h2Bank.map (· % q) } := by
  intro q
  set caller' : HessForkCaller P.toPairingGroupFamily :=
    { caller with
      simA := caller.simA.map (· % q)
      simV := caller.simV.map (· % q)
      h2Bank := caller.h2Bank.map (· % q) }
  have hgetD (l : List ℕ) (i : ℕ) : (l.map (· % q)).getD i 0 % q = l.getD i 0 % q := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i]? <;> simp
  have hstep : hessForkStep P.toPairingGroupFamily caller =
      hessForkStep P.toPairingGroupFamily caller' := by
    funext ⟨op, w⟩ st
    cases op with
    | hashId | extract => rfl
    | hashMsg =>
        refine congrArg pure ?_
        unfold hessForkHashMsgStep
        cases st.h2Table.find? (fun e => e.point == w) with
        | some _ => rfl
        | none => cases h : caller.h2Bank[st.h2Count]? <;> simp [caller', List.getElem?_map, h, q]
    | sign =>
        simp only [hessForkStep]
        congr 1
        funext qidW
        dsimp only [hessForkSignPost, hessForkSignCore, caller']
        rw [P.G₀.smul_encode, P.G₀.smul_encode,
          ← ZMod.natCast_mod ((caller.simA.map (· % q)).getD st.used 0),
          ← ZMod.natCast_mod (caller.simA.getD st.used 0), hgetD, hgetD]
  have hfin : hessForkFinish P caller = hessForkFinish P caller' := by
    funext outWord st
    simp only [hessForkFinish]
    congr 1
    funext qidW
    unfold hessForkFinishPost
    dsimp only [caller']
    cases st.h2Table.find? _ with
    | some _ => rfl
    | none => cases h : caller.h2Bank[st.h2Count]? <;> simp [List.getElem?_map, h, q]
  simp only [hessForkPass, hessForkPrepare, hstep, hfin, caller']

/-- Ideal-key, ideal-bank BLS game matching `hessTwoPassH1Prog`. -/
private noncomputable def hessIdealBlsGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ) : Game :=
  let B := savedCoinBudget c e keyC keyD n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (PMF.uniformOfFintype (BitString B)).bind fun coins =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
            (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
              (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
                (hessTwoPassH1Prog P d s simA simV h2₁ h2₂
                  (hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins)))
                []).map Prod.fst

/-- Inner two-pass BLS forging game body under fixed key `s`, coin tape `coins`, and banks. -/
private noncomputable def hessBlsForgerBody (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool)
    (simA simV h2₁ h2₂ : List ℕ) : Game :=
  let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
  let forger : FunctionOracleComp Bool (List Bool × List Bool) := do
    let res1 ← hessForkPass P machine c e ⟨n, d, mpkWord, coins, simA, simV, h2₁⟩
    if res1.tag = 0 then return ([], [])
    else
      let j := res1.tag - 1
      let h2Splice := h2₁.take j ++ h2₂.drop j
      (fun res2 => (res1.idStar, hessExtractKeyWord P.toPairingGroupFamily d
        res1.uWord res1.vWord res2.uWord res2.vWord)) <$>
        hessForkPass P machine c e ⟨n, d, mpkWord, coins, simA, simV, h2Splice⟩
  (ProbOracleComp.runWith (P.blsLoggedWordHandler d s) forger ([], [])).bind
    fun out =>
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        ((P.blsNativeROMScheme n d).verify mpkWord out.1.1 out.1.2) out.2.2).map fun v =>
          v.1 && !(out.2.1.map Prod.fst).contains out.1.1

private theorem hessRunCoins_isQueryBounded (P : PairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool)
    (hkeyLen : (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD) :
    (hessSavedProg P d machine c e n s coins).IsQueryBounded (savedCoinBudget c e keyC keyD n) := by
  have hcost := machine.isCostBounded_runCoins
    (cost := fun _ : HessOracleOp × List Bool => 1)
    (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
    1 (fun op w => OracleComp.IsCostBounded.query (op, w))
    (coins.take (c * ((encProd encUnary encBits
      (n, P.G₁.encode d (s • P.G₁.generator d))).length + 1) ^ e))
    (encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d)))
  exact hcost.mono (by
    rw [mul_one]
    exact (List.length_take_le _ _).trans (clock_le_savedCoinBudget c e keyC keyD n hkeyLen))

private theorem hessBlsForgerBody_eq_twoPass (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e : ℕ} (s : ZMod (P.G₀.order d)) (coins : BitString B)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (hb : (hessSavedProg P.toPairingGroupFamily d machine c e n s
      (List.ofFn coins)).IsQueryBounded B) :
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessTwoPassH1Prog P d s simA simV h2₁ h2₂
        (hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins))) []).map
      Prod.fst =
    hessBlsForgerBody P n d machine c e s (List.ofFn coins)
      (List.ofFn fun i => (simA i).val) (List.ofFn fun i => (simV i).val)
      (List.ofFn fun i => (h2₁ i).val) (List.ofFn fun i => (h2₂ i).val) := by
  set prog := hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins)
  have hp1 := runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e) n (List.ofFn coins)
    simA simV h2₁ [] [] hb
  simp only [List.map_nil, List.append_nil] at hp1
  simp only [hessBlsForgerBody, hessTwoPassH1Prog, OracleComp.runWith_bind,
    ProbOracleComp.runWith_bind, pmf_norm]
  let cont (q : HessPassResult × List (List Bool × P.G₀.Carrier d) × List (List Bool)) : Game :=
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (if h : 0 < q.1.tag ∧ q.1.tag - 1 < B + 1 then
        hessPassH1Prog P d s simA simV (Probability.Forking.splice ⟨q.1.tag - 1, h.2⟩ h2₁ h2₂)
          prog >>= fun p =>
          hessBlsVerifyFresh P d s q.1.idStar
            (hessExtractKeyWord P.toPairingGroupFamily d q.1.uWord q.1.vWord p.1.uWord p.1.vWord)
            (p.2 ++ q.2.2)
      else hessBlsVerifyFresh P d s [] [] q.2.2) q.2.1).map Prod.fst
  change PMF.bind _ (cont ∘ fun p : (HessPassResult × List (List Bool)) × _ =>
    (p.1.1, p.2, p.1.2)) = _
  rw [← PMF.bind_map, ← hp1, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun q hq => ?_
  have htagLe : q.1.tag ≤ B + 1 := by
    have hpm : (q.1, q.2.2, q.2.1.map Prod.fst) ∈ _ :=
      hp1 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩
    supp_cases hpm with ⟨p, hp, hEq⟩
    have h1 : p.1 ∈ ((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1Prog P d s simA simV h2₁ prog) []).map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩
    unfold ROMSignature.oracle at h1
    rw [@RandomOracle.map_fst_runWith_memoize_eq_uniform_fun _ _ _ _ instBEqOfDecidableEq
      inferInstance _ _ _ _ (OracleComp.queriesSatisfy_queryFinset _) 0] at h1
    obtain ⟨fDom, _, hf⟩ := (PMF.mem_support_map_iff _ _ _).mp h1
    have hbounds := hessH2ForkProg_tag_bounds P d s simA simV
      (fun x => if hx : x ∈ _ then fDom ⟨x, hx⟩ else 0) prog hb h2₁
    dsimp only at hbounds
    rw [← evalPure_evalH2Tape] at hbounds
    rw [← hEq.1, ← congrArg Prod.fst hf]
    exact hbounds.1.trans hbounds.2.1
  dsimp only [cont]
  by_cases h0 : q.1.tag = 0
  · simp only [h0, ↓reduceIte, lt_self_iff_false, false_and, ↓reduceDIte, hessBlsVerifyFresh,
      ProbOracleComp.runWith_pure, PMF.pure_bind, OracleComp.runWith_map, pmf_norm,
      Function.comp_def]
    rfl
  · have hpos : 0 < q.1.tag ∧ q.1.tag - 1 < B + 1 := ⟨Nat.pos_of_ne_zero h0, by omega⟩
    set j : Fin (B + 1) := ⟨q.1.tag - 1, hpos.2⟩
    have hspl : (List.ofFn fun i => (h2₁ i).val).take (q.1.tag - 1) ++
        (List.ofFn fun i => (h2₂ i).val).drop (q.1.tag - 1) =
        List.ofFn fun i => (Probability.Forking.splice j h2₁ h2₂ i).val := by
      rw [← Probability.Forking.ofFn_splice j (fun i => (h2₁ i).val) (fun i => (h2₂ i).val)]
      exact congrArg List.ofFn
        (funext fun i => by simp [Probability.Forking.splice, apply_ite ZMod.val])
    simp only [h0, ↓reduceIte, hpos.1, hpos.2, and_self, ↓reduceDIte, hspl, hessBlsVerifyFresh,
      ProbOracleComp.runWith_map, OracleComp.runWith_bind, OracleComp.runWith_map, pmf_norm,
      Function.comp_def]
    have hstep := congrArg (fun μ => μ.bind fun x =>
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessBlsVerifyFresh P d s q.1.idStar
          (hessExtractKeyWord P.toPairingGroupFamily d q.1.uWord q.1.vWord x.1.uWord x.1.vWord)
          x.2.2) x.2.1).map Prod.fst)
      (runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e) n (List.ofFn coins)
        simA simV (Probability.Forking.splice j h2₁ h2₂) q.2.1 q.2.2 hb)
    simp only [PMF.bind_map, Function.comp_def, hessBlsVerifyFresh, OracleComp.runWith_map,
      pmf_norm] at hstep
    exact hstep.symm

private theorem wordEufCmaGame_hessToBlsForger_eq_ideal_banks (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order (description n)),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    CloseTo
      (hessIdealBlsGame P d machine c e keyC keyD n)
      (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (hessToBlsForger P description machine c e keyC keyD n))
      ((((4 * B + 3 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro d B
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let bank (m : ℕ) := ProbComp.eval (OracleComp.replicate m (P.G₀.sampleExp n d))
  let midGame : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      (BitString.uniformList B).bind fun coins =>
        (bank B).bind fun simA => (bank B).bind fun simV =>
          (bank (B + 1)).bind fun h2₁ => (bank (B + 1)).bind fun h2₂ =>
            hessBlsForgerBody P n d machine c e s coins simA simV h2₁ h2₂
  have hrep (m : ℕ) : CloseTo
      ((PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d))).map
        fun f => List.ofFn fun i => (f i).val)
      ((bank m).map (List.map (· % P.G₀.order d)))
      ((m : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    have hiid := ((P.G₀.closeTo_uniform_sampleExp n d).iid m).map
      fun f => List.ofFn fun i => (f i).val
    rw [Probability.PMF.iid_uniformOfFintype, Probability.PMF.iid_map, PMF.map_comp] at hiid
    dsimp only [bank]
    rw [ProbComp.eval_replicate_iid, PMF.map_comp]
    simpa only [Function.comp_def, List.map_ofFn, ZMod.val_natCast] using hiid
  have hstep1 : CloseTo midGame
      (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (hessToBlsForger P description machine c e keyC keyD n))
      (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    unfold wordEufCmaGame ROMSignature.worldGame
    refine (show midGame = _ from ?_) ▸
      (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).bind_left _
    rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
    dsimp only [Function.comp_def]
    rw [ROMSignature.eval_world_worldRealize, P.runWith_runLogged_routeWord_blsNativeROMScheme]
    simp only [pmf_norm, OracleComp.runWith_eq_run_interpret, hessToBlsForger,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      Function.comp_def, hessBlsForgerBody, bank]
    rfl
  have hstep2 : CloseTo (hessIdealBlsGame P d machine c e keyC keyD n) midGame
      ((4 * B + 2 : ℕ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    simp only [hessIdealBlsGame, midGame, BitString.uniformList, PMF.bind_map]
    peel_binds s coins
    have hqb := hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s
      (List.ofFn coins) (hkeyLen s)
    simp_rw [hessBlsForgerBody_eq_twoPass P n d machine s coins _ _ _ _ hqb]
    have hcl := (hrep B).bind fun a _ => (hrep B).bind fun v _ =>
      (hrep (B + 1)).bind fun h₁ _ => (hrep (B + 1)).bind_left
        (hessBlsForgerBody P n d machine c e s (List.ofFn coins) a v h₁)
    simp only [PMF.bind_map, Function.comp_def] at hcl
    have hbodyMod (a v h₁ h₂ : List ℕ) :
        hessBlsForgerBody P n d machine c e s (List.ofFn coins) a v h₁ h₂ =
        hessBlsForgerBody P n d machine c e s (List.ofFn coins) (a.map (· % P.G₀.order d))
          (v.map (· % P.G₀.order d)) (h₁.map (· % P.G₀.order d)) (h₂.map (· % P.G₀.order d)) := by
      dsimp only [hessBlsForgerBody]
      simp_rw [hessForkPass_mod_eq P machine c e ⟨n, d, _, _, a, v, _⟩,
        List.map_append, List.map_take, List.map_drop]
    simp_rw [← hbodyMod] at hcl
    exact hcl.mono (le_of_eq (by push_cast; ring))
  refine (hstep2.trans hstep1).mono (le_of_eq ?_)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  exact congrArg _ (by push_cast; ring)

/-- Saved-coin intermediate Hess game parameterized by the stateful oracle handler `oracle`. -/
private noncomputable def hessSavedGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ)
    (oracle : ZMod (P.G₀.order d) →
      HessOracleOp × List Bool → StateT (HessGameState P.toPairingGroupFamily d) PMF (List Bool)) :
    Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      (OracleComp.runWith (oracle s)
        (hessSavedProg P.toPairingGroupFamily d machine c e n s coins) ⟨[], [], [], []⟩).bind
        fun p => hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2)

/-- **Forking bound from Game 2 (`hessSimOracle`) to `hessIdealBlsGame`**: presamples `(simA, simV)`
via `OracleComp.IsQueryBounded.run_interpret_presample` and `H₂` via
`runWith_evalH2Tape_eq_presample`, converts lazy `H₁` to an eager uniform function on a finite
cover via `RandomOracle.bind_map_fst_runWith_memoize_eq_uniform_fun`, and applies
`Probability.Forking.le_add_sqrt_fork` with `evalPure_hessTwoPassH1Prog_of_fork`. -/
private theorem succProbability_hessSimGame_le_idealBlsGame (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD) :
    let B := savedCoinBudget c e keyC keyD n
    (Game.succProbability
      (hessSavedGame P d machine c e keyC keyD n (hessSimOracle P.toPairingGroupFamily d)) : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
        Real.sqrt (((B + 1 : ℕ) : ℝ) *
          (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ)) := by
  intro B
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let H2 : Type := Fin (B + 1) → ZMod (P.G₀.order d)
  let mkProg (s : ZMod (P.G₀.order d)) (coins : BitString B) :=
    hessSavedProg P.toPairingGroupFamily d machine c e n s (List.ofFn coins)
  have hqb (s coins) : (mkProg s coins).IsQueryBounded B :=
    hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s _ (hkeyLen s)
  let First : Type := ZMod (P.G₀.order d) × BitString B ×
    (Fin B → ZMod (P.G₀.order d)) × (Fin B → ZMod (P.G₀.order d))
  let dom : Finset (List Bool) :=
    (Finset.univ : Finset (First × H2 × H2)).biUnion fun p =>
      OracleComp.queryFinset (hessPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1
        (mkProg p.1.1 p.1.2.1)) ∪
      OracleComp.queryFinset (hessTwoPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2
        (mkProg p.1.1 p.1.2.1))
  let liftF (fDom : dom → P.G₀.Carrier d) (q : List Bool) : P.G₀.Carrier d :=
    if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0
  let firstPMF := PMF.uniformOfFintype (First × (dom → P.G₀.Carrier d))
  let A := OracleComp.forkingAlgorithm 0 (B + 1) fun st : First × (dom → P.G₀.Carrier d) =>
    hessH2ForkProg P d st.1.1 st.1.2.2.1 st.1.2.2.2 (liftF st.2) (mkProg st.1.1 st.1.2.1)
  have hacc : hessSavedGame P d machine c e keyC keyD n (hessSimOracle P.toPairingGroupFamily d) =
      Probability.Forking.accept firstPMF A := by
    unfold hessSavedGame Probability.Forking.accept
    simp only [First, firstPMF, ← Probability.PMF.uniformOfFintype_prod, BitString.uniformList,
      pmf_norm, Function.comp_def]
    peel_binds s coins
    unfold hessSimOracle
    rw [OracleComp.runWith_eq_run_interpret,
      ← (hqb s coins).run_interpret_presample (PMF.uniformOfFintype _) (0, 0)
        (hessSimPairOracle P.toPairingGroupFamily d s) ⟨[], [], [], []⟩,
      Probability.PMF.iid_uniformOfFintype, PMF.bind_bind]
    relabel_uniform (Equiv.arrowProdEquivProdArrow (Fin B) _ _).symm with p
    rcases p with ⟨simA, simV⟩
    symm
    dsimp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    have hsimH2 := run_hessH1H2From_eq_simPresampled P d s simA simV (mkProg s coins)
      (hqb s coins) [] ⟨[], [], [], 0, 0⟩ [] (by simp)
      ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [List.drop_zero] at hsimH2
    rw [← hsimH2]
    change PMF.map ((fun r : HessPassResult × List (List Bool) =>
      decide (r.1.tag ≠ 0)) ∘ Prod.fst) _ = _
    rw [← PMF.map_comp, runWith_evalH2Tape_eq_presample _
      (hessH1H2From_h2Cost P d s simA simV (hqb s coins) ⟨[], [], [], 0, 0⟩) []]
    unfold ROMSignature.oracle
    rw [@RandomOracle.bind_map_fst_runWith_memoize_eq_uniform_fun _ _ _ _ _
      instBEqOfDecidableEq inferInstance _ _ (PMF.uniformOfFintype H2) dom 0
      (fun h2 => evalH2Tape (hessH1H2From P d s simA simV (mkProg s coins) ⟨[], [], [], 0, 0⟩)
        (List.ofFn h2)) fun h2 _ =>
      (OracleComp.queriesSatisfy_queryFinset _).mono fun q hq =>
        Finset.mem_biUnion.mpr ⟨((s, coins, simA, simV), h2, h2), Finset.mem_univ _,
          Finset.mem_union_left _ hq⟩]
    simp only [pmf_norm, Function.comp_def]
    peel_binds fDom h2
    refine congrArg PMF.pure ?_
    dsimp only [A, OracleComp.forkingAlgorithm, hessH2ForkProg, OracleComp.forkNamedPosition, liftF]
    rw [evalPure_evalH2Tape, OracleComp.runWithAnswers_map]
    exact (hessH2ForkProg_tag_bounds P d s simA simV (liftF fDom) (mkProg s coins)
      (hqb s coins) h2).2.2.symm
  have hblsEq : hessIdealBlsGame P d machine c e keyC keyD n =
      firstPMF.bind fun st => (PMF.uniformOfFintype H2).bind fun h2₁ =>
        (PMF.uniformOfFintype H2).bind fun h2₂ => PMF.pure (OracleComp.evalPure (liftF st.2)
          (hessTwoPassH1Prog P d st.1.1 st.1.2.2.1 st.1.2.2.2 h2₁ h2₂
            (mkProg st.1.1 st.1.2.1))) := by
    unfold hessIdealBlsGame
    simp only [First, firstPMF, ← Probability.PMF.uniformOfFintype_prod, pmf_norm,
      Function.comp_def]
    peel_binds s coins simA simV
    unfold ROMSignature.oracle
    conv_lhs =>
      arg 2
      ext h2₁
      rw [@RandomOracle.bind_map_fst_runWith_memoize_eq_uniform_fun _ _ _ _ _
        instBEqOfDecidableEq inferInstance _ _ (PMF.uniformOfFintype H2) dom 0
        (fun h2₂ => hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins)) fun h2₂ _ =>
        (OracleComp.queriesSatisfy_queryFinset _).mono fun q hq =>
          Finset.mem_biUnion.mpr ⟨((s, coins, simA, simV), h2₁, h2₂), Finset.mem_univ _,
            Finset.mem_union_right _ hq⟩]
    simp only [← PMF.bind_pure_comp]
    pmf_swap
  have hfrkLe : ((Probability.Forking.fork firstPMF A).map Option.isSome true).toReal ≤
      (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ) := by
    rw [Game.coe_succProbability]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [hblsEq, Probability.Forking.fork]
    simp only [pmf_norm]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun st _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun h2₁ _ =>
        Probability.PMF.bind_apply_mono_on_support _ _ fun h2₂ _ => ?_
    cases hf : (Probability.Forking.onTapes A st h2₁ h2₂).isSome with
    | false => simp [PMF.pure_apply]
    | true =>
        rw [evalPure_hessTwoPassH1Prog_of_fork P d st.1.1 st.1.2.2.1 st.1.2.2.2
          (liftF st.2) (mkProg st.1.1 st.1.2.1) h2₁ h2₂ hf]
  rw [Game.coe_succProbability, hacc]
  exact (ZMod.card (P.G₀.order d) ▸ Probability.Forking.le_add_sqrt_fork firstPMF A).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfrkLe (Nat.cast_nonneg _))))

private theorem closeTo_hessIBSEufIdCmaGame_idealGame (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : HessIBSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD)
    (hreplayEq : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : HessOracleOp × List Bool → StateT Store PMF (List Bool)) st,
      ProbOracleComp.runWith oracle (encWordTriple <$> A n d pk) st =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) st) :
    let B := savedCoinBudget c e keyC keyD n
    CloseTo (hessIBSEufIdCmaGame P n d A)
      (hessSavedGame P d machine c e keyC keyD n (hessIdealOracle P.toPairingGroupFamily d))
      ((((B + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro B
  have hstep0 : CloseTo (hessIBSEufIdCmaGame P n d A)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
        (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (A n d mpkWord) ⟨[], [], [], []⟩).bind fun out => hessGameFinish P d mpkWord out)
      (1 / 2 ^ n : ℝ≥0∞) := by
    unfold hessIBSEufIdCmaGame
    have hbind := (closeTo_hessSetupWord P.toPairingGroupFamily n d).bind_left fun keys =>
      (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d keys.2)
        (A n d keys.1) ⟨[], [], [], []⟩).bind fun out => hessGameFinish P d keys.1 out
    rw [PMF.bind_map] at hbind
    simpa only [PMF.monad_bind_eq_bind, Function.comp_def,
      ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using hbind
  have hstep1 : CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
        (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (A n d mpkWord) ⟨[], [], [], []⟩).bind fun out => hessGameFinish P d mpkWord out)
      (hessSavedGame P d machine c e keyC keyD n (hessIdealOracle P.toPairingGroupFamily d))
      (B * (1 / 2 ^ n : ℝ≥0∞)) := by
    refine CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun s _ => ?_
    set mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    have hdecA :
        ((ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (A n d mpkWord) ⟨[], [], [], []⟩).bind fun out => hessGameFinish P d mpkWord out) =
        (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (encWordTriple <$> A n d mpkWord) ⟨[], [], [], []⟩).bind fun out =>
            hessGameFinish P d mpkWord (hessTripleDecoder.decode out.1, out.2) := by
      rw [ProbOracleComp.runWith_map, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun out _ => ?_
      dsimp only [Function.comp_def, Prod.map]
      rw [hessTripleDecoder.decode_enc]
      rfl
    rw [hdecA, hreplayEq mpkWord (hkeyLen s), PMF.bind_bind]
    refine CloseTo.bind_right (BitString.uniformList B) fun coins _ => ?_
    rw [runCoins_probQuery_eq_liftRight, ProbOracleComp.runWith_liftRight]
    have hqb : ProbOracleComp.IsQueryBounded (OracleComp.liftRight
        (hessSavedProg P.toPairingGroupFamily d machine c e n s coins)) B := by
      rw [OracleComp.liftRight, OracleComp.substitute_eq_interpret]
      exact (hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s
        coins (hkeyLen s)).probOracleComp
    simpa only [hessSavedProg, ProbOracleComp.runWith_liftRight] using
      (ProbOracleComp.closeTo_runWith_of_isQueryBounded
        (closeTo_hessGameOracle_ideal_step P.toPairingGroupFamily n d s)
        hqb ⟨[], [], [], []⟩).bind_left
        (fun p => hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2))
  refine (hstep0.trans hstep1).mono (le_of_eq ?_)
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, div_eq_mul_inv, div_eq_mul_inv]
  push_cast
  ring

/-- **Concrete forking reduction bound from word-level Hess IBS EUF-ID-CMA to native BLS EUF-CMA**:
for any saved-coin compilation `machine` of a Hess IBS forger `A` with budget
`B = savedCoinBudget c e keyC keyD n`, the real adaptive EUF-ID-CMA winning probability of `A` is
bounded in terms of the native BLS EUF-CMA winning probability of `hessToBlsForger` as
`Pr[HessWin] ≤ (B + 1) / 2^n + B^2 / q + (B + 1) / q + √((B + 1) · (Pr[BLSWin] + (4B + 3) / 2^n))`.
-/
theorem succProbability_hessIBSEufIdCmaGame_le_bls (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (A : HessIBSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order (description n)),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD)
    (hreplayEq : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : HessOracleOp × List Bool → StateT Store PMF (List Bool)) st,
      ProbOracleComp.runWith oracle (encWordTriple <$> A n (description n) pk) st =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) st) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let blsProb := Game.succProbability (wordEufCmaGame
      ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
      (P.blsNativeROMScheme n d)
      (hessToBlsForger P description machine c e keyC keyD n))
    (Game.succProbability (hessIBSEufIdCmaGame P n d A) : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) / 2 ^ n + ((B * B : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
      ((B + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
      Real.sqrt (((B + 1 : ℕ) : ℝ) *
        ((blsProb : ℝ) + ((4 * B + 3 : ℕ) : ℝ) / 2 ^ n)) := by
  intro d B blsProb
  have h01 := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (closeTo_hessIBSEufIdCmaGame_idealGame P n d A machine c e keyC keyD hkeyLen hreplayEq)))
  have h12 : CloseTo
      (hessSavedGame P d machine c e keyC keyD n (hessIdealOracle P.toPairingGroupFamily d))
      (hessSavedGame P d machine c e keyC keyD n (hessSimOracle P.toPairingGroupFamily d))
      ((((B * B : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have hqne : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
    rw [ENNReal.coe_div hqne, ENNReal.coe_natCast]
    unfold hessSavedGame
    peel_binds s coins
    exact (closeTo_runWith_hessIdeal_sim P.toPairingGroupFamily d s
      (hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s coins
        (hkeyLen s))).bind_left _
  have ha12 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp h12))
  have hfork := succProbability_hessSimGame_le_idealBlsGame P d machine c e keyC keyD n hkeyLen
  have hblsStep := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp
      (wordEufCmaGame_hessToBlsForger_eq_ideal_banks P description machine
        c e keyC keyD n hkeyLen)))
  have hsqrt :
      Real.sqrt (((B + 1 : ℕ) : ℝ) *
        (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ)) ≤
      Real.sqrt (((B + 1 : ℕ) : ℝ) * ((blsProb : ℝ) + ((4 * B + 3 : ℕ) : ℝ) / 2 ^ n)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by simpa only [blsProb, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
        NNReal.coe_ofNat] using hblsStep)
      (Nat.cast_nonneg _))
  cast_linarith [h01, ha12, hfork, hsqrt]

end Cslib.Crypto.Protocols.HessIBS

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HessIBS
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-- **Asymptotic adaptive EUF-ID-CMA security of identity-bound asymmetric word-level Hess IBS
under co-CDH**: an unregistered identity-bound asymmetric variant / intermediate step structured
after Florian Hess (SAC 2002 / LNCS 2595, 2003) and Bellare–Namprempre–Neven (2009), **not** a
registered deviations-free theorem for Hess (SAC 2002) Scheme 1 (tracked under `#5293` and `#640`,
alongside `Pairing.BLSSecurity`).

If `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` ([BonehShoup2023], Attack Game 15.1 &
Definition 15.3, p. 628) holds for a polynomial-time computable sequence of pairing-group
descriptions `description`, then word-level Hess IBS satisfies `HessIBSEufIdCma` against every
uniform strict oracle-PPT forger via `hessToBlsForger` (`isOraclePPT_hessToBlsForger`,
`succProbability_hessIBSEufIdCmaGame_le_bls`) and `CoCDH.eufCma_blsNativeROMScheme`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627–629), with the following deviations from
Hess (SAC 2002) Scheme 1:

1. **Identity-bound hash `H₂(id, msg, r)`:** `encodeHashPoint` binds `(id, msg, r)` instead of
   Hess's `h(m, r)`, eliminating target-identity guessing and enabling direct forking extraction to
   native BLS EUF-CMA.
2. **Asymmetric Type-3 pairing with fixed `p₁ = g₀` under `CoCDH`:** uses a
   `DecodablePairingGroupFamily` with `p₁ = P.G₀.generator d` and `g₂ = P.G₁.generator d` instead
   of a symmetric `G₁ = G₂` pairing with arbitrary `P₁ ∈ G₁*` under CDH.
3. **Deterministic description family:** fixes a deterministic polynomial-time sequence
   `description` (`PMF.pure (description n)`), inherited from `CoCDH.eufCma_blsNativeROMScheme`.
4. **Approximate-uniform `sampleExp` sampling:** uses `hessSetupWord` (`schnorrSigKeyGen`) and
   `P.G₀.sampleExp` instead of exact uniform draws on `ZMod q`. -/
theorem CoCDH.hessIBSEufIdCma (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    HessIBSEufIdCma P description := by
  intro A hA
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨c₂, k₂, hlen₂⟩ := hdesc.polyBounded_length.exists_le
  have h2 (n : ℕ) : (P.G₀.encDesc (description n)).length ≤ c₂ * (n + 1) ^ k₂ := by
    simpa only [encUnary_apply, List.length_replicate] using hlen₂ n
  have hdescPoly : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr ⟨c₂, k₂, h2⟩
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ by fun_prop)
  have hkeyLen : ∀ n (s : ZMod (P.G₀.order (description n))),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD := fun n s =>
    (hlen₁ _ _).trans ((Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (h2 n)) k₁)).trans (hkeyBound n))
  have hA' : IsOraclePPT encWordTriple (fun n mpk => A n (description n) mpk) := by
    refine hA.preprocess (prepare := fun p : ℕ × List Bool => (p.1, description p.1, p.2)) ?_
    have hd : ComputableInPolyTime (fun p : ℕ × List Bool => description p.1)
        (encProd encUnary encBits) P.G₀.encDesc := hdesc.comp (by fun_prop)
    dsimp only [encHessInput]; fun_prop
  obtain ⟨k, Control, _, machine, c, e, hreplay, _, hrun⟩ :=
    hA'.exists_savedCoins_of_length_le keyC keyD
  let B : ℕ → ℕ := savedCoinBudget c e keyC keyD
  let blsProb (n : ℕ) : ℝ≥0 := Game.succProbability (wordEufCmaGame
    ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
    (P.blsNativeROMScheme n (description n))
    (hessToBlsForger P description machine c e keyC keyD n))
  have hblsNeg : Negligible blsProb :=
    (CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPoly).negligible
      (hessToBlsForger P description machine c e keyC keyD)
      (isOraclePPT_hessToBlsForger P hdesc machine c e keyC keyD hreplay)
  have hBpoly : PolynomiallyBounded B := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hinvQ : Negligible fun n => ((P.G₀.order (description n) : ℝ≥0))⁻¹ :=
    hCoCDH.cdh.negligible_inv_order
  have hneg : Negligible fun n =>
      ((B n + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((B n * B n : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ +
      ((B n + 1 : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ +
      NNReal.sqrt (((B n + 1 : ℕ) : ℝ≥0) *
        (blsProb n + ((4 * B n + 3 : ℕ) : ℝ≥0) / 2 ^ n)) := by
    negligible
  refine negligible_of_le hneg fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hbound := succProbability_hessIBSEufIdCmaGame_le_bls P description A machine c e keyC keyD n
    (hkeyLen n) (hrun n)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_sqrt, div_eq_mul_inv] using hbound

end Cslib.Crypto.PrimeOrderGroupFamily
