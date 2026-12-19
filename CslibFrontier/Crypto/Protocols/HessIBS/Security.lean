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
   `OracleComp.IsCostBounded.run_interpret_presample_when`,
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

/-- Game 1 oracle: identical to `hessGameOracle`, except signing draws ideal uniform `k : ZMod q`
and uses master secret `s : ZMod q`. -/
private noncomputable def hessIdealOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) :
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
  | (.sign, req), st => do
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
  | (.sign, req), st => do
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
  have hcoe : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = (1 / 2 ^ n : ℝ≥0∞) := by simp
  rcases q with ⟨op, req⟩
  cases op with
  | hashId | hashMsg => exact (CloseTo.refl _).mono zero_le
  | extract =>
      have heq : hessGameOracle P n d (P.G₀.encScalar d s) (.extract, req) st =
          hessIdealOracle P d s (.extract, req) st := by
        simp only [hessGameOracle, hessIdealOracle, hessExtractWord_encode]
      exact heq ▸ (CloseTo.refl _).mono zero_le
  | sign =>
      dsimp only [hessGameOracle, hessIdealOracle]
      refine CloseTo.bind_right (ROMSignature.oracle (P.G₀.Carrier d)
          (hessPairDecoder.decode req).1 st.h1Cache) fun ⟨qid, h1'⟩ _ => ?_
      let dm := hessPairDecoder.decode req
      let body (k : ZMod (P.G₀.order d)) : PMF (List Bool × HessGameState P d) := do
        let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
          (encodeHashPoint dm.1 dm.2 (P.GT.encode d (k • P.GT.generator d))) st.h2Cache
        return (encWordPair (P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d),
            P.G₀.encScalar d v),
          { st with h1Cache := h1', h2Cache := h2', signed := (dm.1, dm.2) :: st.signed })
      have hbl : CloseTo
          ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun k : ℕ => body (k : ZMod (P.G₀.order d)))
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind body) (1 / 2 ^ n : ℝ≥0∞) := by
        simpa only [PMF.bind_map, Function.comp_def, hcoe] using
          ((P.G₀.closeTo_uniform_sampleExp n d).symm).bind_left body
      have hcongr :
          ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun k : ℕ => do
            let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
              (encodeHashPoint dm.1 dm.2 (hessCommitWord P d k)) st.h2Cache
            return (hessSignCoreWord P d (hessExtractWord P d (P.G₀.encScalar d s)
              (P.G₀.encode d qid)) k (P.G₀.encScalar d v),
              { st with h1Cache := h1', h2Cache := h2', signed := (dm.1, dm.2) :: st.signed })) =
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun k : ℕ => body (k : ZMod (P.G₀.order d)) :=
        PMF.bind_congr_on_support _ _ _ fun k _ => by
          simp only [body, hessExtractWord_encode, hessCommitWord_eq, toParams_commit,
            hessSignCoreWord_encode, encodeSig]
      simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, body, dm] using
        hcongr.symm ▸ hbl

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
  have hu : (k + v * (s * qLog)) • P.G₀.generator d =
      v • (s • qid) + k • P.G₀.generator d := by
    rw [← hqid, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  have hr : hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d))
      (P.G₀.encode d qid) (P.G₀.encode d ((k + v * (s * qLog)) • P.G₀.generator d))
      (P.G₀.encScalar d v) = P.GT.encode d (k • P.GT.generator d) := by
    rw [hessRecoverCommitWord_encode]; congr 1
    dsimp only [toParams]; rw [← hqid]; dsimp only
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
      P.pair_generator d, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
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
      simp only [hessSimOracle, hessSimPairOracle, PMF.bind_const]
      exact (CloseTo.refl _).mono zero_le
  | sign =>
      set dm := hessPairDecoder.decode req
      have hsim : hessSimOracle P d s (.sign, req) st =
          (ROMSignature.oracle (P.G₀.Carrier d) dm.1 st.h1Cache).bind fun qh =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))).bind fun av =>
              let u := av.1 • P.G₀.generator d
              let rW := hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d))
                (P.G₀.encode d qh.1) (P.G₀.encode d u) (P.G₀.encScalar d av.2)
              PMF.pure (encWordPair (P.G₀.encode d u, P.G₀.encScalar d av.2),
                ⟨qh.2, (encodeHashPoint dm.1 dm.2 rW, av.2) :: st.h2Cache, st.extracted,
                  (dm.1, dm.2) :: st.signed⟩) := by
        unfold hessSimOracle hessSimPairOracle
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
        pmf_swap
      rw [hsim]
      dsimp only [hessIdealOracle]
      refine CloseTo.bind_right (ROMSignature.oracle (P.G₀.Carrier d) dm.1 st.h1Cache)
        fun ⟨qid, h1'⟩ _ => ?_
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [hessSimSign_relabel P d s dm.1 dm.2 qid h1' st]
      let ptOf (k : ZMod (P.G₀.order d)) : List Bool :=
        encodeHashPoint dm.1 dm.2 (P.GT.encode d (k • P.GT.generator d))
      have hptInj : Function.Injective ptOf := fun k₁ k₂ h =>
        (P.GT.toFamily.smul_generator_bijective d).injective (P.GT.encode_injective d
          (congrArg (fun x : List Bool × List Bool × List Bool => x.2.2)
            (encodeHashPoint_injective
              (a₁ := (dm.1, dm.2, P.GT.encode d (k₁ • P.GT.generator d)))
              (a₂ := (dm.1, dm.2, P.GT.encode d (k₂ • P.GT.generator d))) h)))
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
      simp only [PMF.bind_bind, PMF.pure_bind]; rfl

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
    cases op with
    | hashId | extract =>
        unfold hessIdealOracle at hmem; supp_cases hmem; exact Nat.le_succ _
    | hashMsg =>
        unfold hessIdealOracle at hmem
        supp_cases hmem with ⟨r, hr, _, rfl⟩
        exact ROMSignature.length_le_of_mem_support_oracle hr
    | sign =>
        unfold hessIdealOracle at hmem
        supp_cases hmem with ⟨_, _, _, r, hr, _, rfl⟩
        exact ROMSignature.length_le_of_mem_support_oracle hr
  have h := OracleComp.closeTo_run_interpret_simulation_of_budget_invariant
    (cost := fun _ => 1) (hessIdealOracle P d s) (hessSimOracle P d s) PMF.pure
    (fun k st => st.h2Cache.length + k ≤ B) ((B : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞))
    (fun k q st hinv a st' hmem => by have := hlenStep q st a st' hmem; omega)
    (fun k q st hinv => by
      simpa only [Nat.cast_one, one_mul, PMF.pure_map, Prod.mk.eta, PMF.bind_pure,
        PMF.pure_bind] using closeTo_hessIdeal_sim_step P d s B q st (by omega))
    prog hB ⟨[], [], [], []⟩ (by simp)
  rw [OracleComp.runWith_eq_run_interpret, OracleComp.runWith_eq_run_interpret]
  simpa only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind, Nat.cast_mul,
    mul_div_assoc] using h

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
  have hprep : ComputableInPolyTime (hessForkPrepare P.toPairingGroupFamily c e)
      (encHessForkCaller P.toPairingGroupFamily) (encProd encBits encBits) := by
    realize_ppt [hessForkPrepare]
  obtain ⟨cOrd, dOrd, hOrd⟩ := P.G₀.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cLim, dLim, hLim⟩ :=
    (P.G₀.computableInPolyTime_elemLenBound (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
      ).polyBounded_length.exists_le
  obtain ⟨cSign, dSign, hSign⟩ :=
    (computableInPolyTime_hessForkSignCore P.toPairingGroupFamily).polyBounded_length.exists_le
  let poly (N : ℕ) : ℕ :=
    64 * (N + 1) + 64 * (cLim * (N + 1) ^ dLim) + 64 * (cOrd * (N + 1) ^ dOrd) +
      64 * (cSign * (64 * (N + 1) + 64 * (cLim * (N + 1) ^ dLim) + 64) ^ dSign) + 128
  let inv (caller : HessForkCaller P.toPairingGroupFamily) (st : HessForkState) : Prop :=
    (∀ e ∈ st.h2Table, e.chal.length ≤ (P.G₀.order caller.groupParameters).bits.length) ∧
      st.h2Count ≤ caller.h2Bank.length
  have hrun := hreplay.run_interpret_preprocess_open_of_polyBounded
    (operationEncoding := encHessOracleOp) (stateEncoding := encHessForkState)
    (handler := hessForkStep P.toPairingGroupFamily)
    hprep (isOraclePPTOn_hessForkStep P.toPairingGroupFamily)
    (ComputableInPolyTime.const (⟨[], [], [], 0, 0⟩ : HessForkState))
    inv (fun _ => ⟨fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _⟩)
    (resources := fun caller w => poly (encProd (encHessForkCaller P.toPairingGroupFamily) encBits
      (caller, w)).length)
    ⟨poly, by fun_prop, fun _ => le_rfl⟩ ?_
  · exact hrun.bind_with (isOraclePPTOn_hessForkFinish P)
  · intro caller ⟨op, w⟩ st ⟨hchal, hcnt⟩ res hres
    set N := (encProd (encHessForkCaller P.toPairingGroupFamily) encBits (caller, w)).length
    have hdescLe : (P.G₀.encDesc caller.groupParameters).length ≤ N := by
      dsimp only [N]; enc_len [encHessForkCaller_apply]
    have hwLe : w.length ≤ N := by dsimp only [N]; enc_len [encHessForkCaller_apply]
    have hordLe : (P.G₀.order caller.groupParameters).bits.length ≤ cOrd * (N + 1) ^ dOrd :=
      (by simpa only [encNat_apply] using hOrd caller.groupParameters : _ ≤ _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hlimLe : P.G₀.elemLenBound caller.groupParameters ≤ cLim * (N + 1) ^ dLim :=
      (by simpa only [encUnary_apply, List.length_replicate] using
        hLim caller.groupParameters : _ ≤ _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    cases op with
    | hashId | extract =>
        unfold hessForkStep at hres; supp_cases hres
        exact ⟨⟨hchal, hcnt⟩, (List.length_take_le _ _).trans (by dsimp only [poly]; omega),
          by dsimp only [poly]; enc_len [encHessForkState_apply]⟩
    | hashMsg =>
        unfold hessForkStep at hres; supp_cases hres
        unfold hessForkHashMsgStep
        have hbankLe : caller.h2Bank.length ≤ N :=
          (length_le_length_encList encNat caller.h2Bank).trans
            (by dsimp only [N]; enc_len [encHessForkCaller_apply])
        cases hfind : st.h2Table.find? (fun e => e.point == w) with
        | some e =>
            exact ⟨⟨hchal, hcnt⟩,
              (hchal e (List.mem_of_find?_eq_some hfind)).trans (by dsimp only [poly]; omega),
              by dsimp only [poly]; enc_len [encHessForkState_apply]⟩
        | none =>
            cases hget : caller.h2Bank[st.h2Count]? with
            | none =>
                exact ⟨⟨hchal, hcnt⟩, by simp,
                  by dsimp only [poly]; enc_len [encHessForkState_apply]⟩
            | some vNat =>
                have hlt := (List.getElem?_eq_some_iff.mp hget).1
                have hvLen := length_mod_bits_le vNat (P.G₀.prime_order caller.groupParameters).pos
                exact ⟨⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hvLen) (hchal e),
                    by dsimp only; omega⟩,
                  hvLen.trans (by dsimp only [poly]; omega),
                  by dsimp only [poly]; enc_len [encHessForkState_apply, encHessH2Entry_apply]⟩
    | sign =>
        unfold hessForkStep at hres
        supp_cases hres with ⟨_, ⟨reply, _, rfl⟩, rfl⟩
        unfold hessForkSignPost
        set qidW := reply.take (P.G₀.elemLenBound caller.groupParameters)
        set aNat := caller.simA.getD st.used 0
        set vNat := caller.simV.getD st.used 0
        set core := hessForkSignCore P.toPairingGroupFamily caller.groupParameters
          caller.mpkWord w qidW aNat vNat
        have hqidLe : qidW.length ≤ cLim * (N + 1) ^ dLim := (List.length_take_le _ _).trans hlimLe
        have hgetLe (l : List ℕ) : (encNat (l.getD st.used 0)).length ≤ (encList encNat l).length :=
          SizedListEncoding.length_getD_le l st.used 0 (by simp [encNat_apply])
        have haLe : (encNat aNat).length ≤ N :=
          (hgetLe _).trans (by dsimp only [N]; enc_len [encHessForkCaller_apply])
        have hvNatLe : (encNat vNat).length ≤ N :=
          (hgetLe _).trans (by dsimp only [N]; enc_len [encHessForkCaller_apply])
        have hmpkLe : caller.mpkWord.length ≤ N := by
          dsimp only [N]; enc_len [encHessForkCaller_apply]
        set Bsign := cSign * (64 * (N + 1) + 64 * (cLim * (N + 1) ^ dLim) + 64) ^ dSign
        have hcoreLe : (encProd encBits (encProd encHessH2Entry encWordPair) core).length ≤ Bsign :=
          (hSign (caller.groupParameters, caller.mpkWord, w, qidW, aNat, vNat)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len [encHessSignCoreInput]) _))
        have hvLen : core.2.1.chal.length ≤ (P.G₀.order caller.groupParameters).bits.length :=
          length_mod_bits_le vNat (P.G₀.prime_order caller.groupParameters).pos
        have h1 : core.1.length ≤ Bsign := (by enc_len : core.1.length ≤ _).trans hcoreLe
        have h2 : (encHessH2Entry core.2.1).length ≤ Bsign :=
          (by enc_len : (encHessH2Entry core.2.1).length ≤ _).trans hcoreLe
        have h3 : 2 * core.2.2.1.length + 1 + core.2.2.2.length ≤ Bsign :=
          (by enc_len [encWordPair] : 2 * core.2.2.1.length + 1 + core.2.2.2.length ≤ _).trans
            hcoreLe
        exact ⟨⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hvLen) (hchal e), hcnt⟩,
          h1.trans (by dsimp only [poly, Bsign]; omega),
          by dsimp only [poly, Bsign]; enc_len [encHessForkState_apply]⟩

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
  rw [Nat.mod_eq_of_lt (ZMod.val_lt v)]; rfl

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

private theorem evalH2Tape_query_inl_bind {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (id : List Bool) (cont : P.G₀.Carrier d → OracleComp (H1H2Spec P d) α)
    (tape : List (ZMod (P.G₀.order d))) :
    evalH2Tape (OracleComp.query (spec := H1H2Spec P d) (.inl id) >>= cont) tape =
      (OracleComp.query id >>= fun qid => evalH2Tape (cont qid) tape) := by
  simp only [evalH2Tape, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler, StateT.run_bind]
  dsimp only [StateT.run]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]

private theorem evalH2Tape_query_inr_bind {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (pt : List Bool) (cont : ZMod (P.G₀.order d) → OracleComp (H1H2Spec P d) α)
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
      · rw [evalH2Tape_query_inl_bind, OracleComp.evalPure_bind, OracleComp.evalPure_query]
        simp only [evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, pure_bind]
        exact ih (f id) tape
      · rw [evalH2Tape_query_inr_bind]
        simp only [evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, OracleComp.runWithAnswers_query_bind]
        exact ih (tape.headD 0) tape.tail

private theorem runWith_evalH2Tape_eq_presample {P : PairingGroupFamily} {d : P.G₀.Desc}
    [Fintype (P.G₀.Carrier d)] {α : Type}
    (comp : OracleComp (H1H2Spec P d) α)
    (h1 : List (List Bool × P.G₀.Carrier d)) (tape : List (ZMod (P.G₀.order d))) :
    let h2Online : ZMod (P.G₀.order d) → (q : List Bool ⊕ List Bool) →
        StateT (List (List Bool × P.G₀.Carrier d)) PMF (H1H2Spec P d q) :=
      fun v q => match q with
        | .inl id => ROMSignature.oracle (P.G₀.Carrier d) id
        | .inr _ => fun cache => PMF.pure (v, cache)
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d)) (evalH2Tape comp tape) h1).map
        Prod.fst =
      ((OracleComp.interpret
        (OracleComp.withSampleListWhen (Sum.elim (fun _ => false) (fun _ => true)) 0 h2Online)
        comp).run (h1, tape)).map Prod.fst := by
  intro h2Online
  induction comp using OracleComp.induction generalizing h1 tape with
  | pure a =>
      simp only [evalH2Tape, OracleComp.interpret_pure, StateT.run_pure, map_pure,
        OracleComp.runWith_pure, PMF.pure_map, PMF.monad_pure_eq_pure]
  | query_bind q cont ih =>
      rw [PFunctor.FreeM.bind_eq_bind]
      rcases q with id | pt
      · rw [evalH2Tape_query_inl_bind]
        simp only [OracleComp.runWith_bind, OracleComp.runWith_query,
          OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
          OracleComp.withSampleListWhen, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte,
          h2Online, pmf_norm, Function.comp_def]
        dsimp only [StateT.run]
        exact PMF.bind_congr_on_support _ _ _ fun qh _ => ih qh.1 qh.2 tape
      · rw [evalH2Tape_query_inr_bind]
        simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
          OracleComp.withSampleListWhen, Sum.elim_inr, ↓reduceIte, OracleComp.withSampleList,
          h2Online, pmf_norm]
        dsimp only [StateT.run]
        exact ih (tape.headD 0) h1 tape.tail

private theorem map_fst_runWith_romOracle_eq_uniform_fun {Digest α : Type}
    [Fintype Digest] [Nonempty Digest] (dom : Finset (List Bool))
    (prog : OracleComp (fun _ : List Bool => Digest) α)
    (hdom : prog.QueriesSatisfy (· ∈ dom)) (default : Digest) :
    (OracleComp.runWith (ROMSignature.oracle Digest) prog []).map Prod.fst =
      (PMF.uniformOfFintype (dom → Digest)).map fun f =>
        OracleComp.evalPure (fun q => if hq : q ∈ dom then f ⟨q, hq⟩ else default) prog :=
  @RandomOracle.map_fst_runWith_memoize_eq_uniform_fun _ _ _ _ instBEqOfDecidableEq
    (by let _ : BEq (List Bool) := instBEqOfDecidableEq; infer_instance) _ _ dom prog hdom default

private theorem evalH1Pure_isQueryBounded {P : PairingGroupFamily} {d : P.G₀.Desc} {α : Type}
    (f : List Bool → P.G₀.Carrier d) {comp : OracleComp (H1H2Spec P d) α} {m : ℕ}
    (h : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) comp m) :
    (evalH1Pure f comp).IsQueryBounded m := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind q cont n _ ih =>
      rcases q with id | pt
      · simpa only [evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, pure_bind, Sum.elim_inl, Nat.add_zero] using ih (f id)
      · simpa only [evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler, Sum.elim_inr] using
          OracleComp.IsCostBounded.liftBind pt (fun v => evalH1Pure f (cont v)) n ih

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

private theorem hessH1H2From_h2Cost (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    {prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)}
    (hb : prog.IsQueryBounded rem) (st : HessForkState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (hessH1H2From P d s simA simV prog st) (rem + 1) := by
  have hfin : ∀ out st', OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (hessH1H2Finish P d s out st') 1 := fun out st' => by
    unfold hessH1H2Finish
    refine (OracleComp.IsCostBounded.liftBind (cost := Sum.elim (fun _ => 0) (fun _ => 1))
      (Sum.inl _) _ 1 fun qid => ?_).mono (by simp)
    dsimp only
    cases st'.h2Table.find? _ with
    | some _ => exact .pure _ 1
    | none =>
        exact (OracleComp.IsCostBounded.liftBind (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (Sum.inr _) _ 0 fun _ => .pure _ 0).mono (by simp)
  induction hb generalizing st with
  | pure out n =>
      have hpure : hessH1H2From P d s simA simV (pure out) st =
          hessH1H2Finish P d s out st := by
        simp only [hessH1H2From, hessH1H2Loop, OracleComp.run_interpret_pure, pure_bind]
      rw [hpure]
      exact (hfin out st).mono (by omega)
  | liftBind req k n _ ih =>
      rcases req with ⟨op, w⟩
      have hEq : hessH1H2From P d s simA simV
          (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w) >>= k)
          st =
          (hessH1H2Step P.toPairingGroupFamily d s simA simV (op, w) st >>= fun p =>
            hessH1H2From P d s simA simV (k p.1) p.2) := by
        simp only [hessH1H2From, hessH1H2Loop, OracleComp.run_interpret_bind,
          OracleComp.run_interpret_query, bind_assoc]
      rw [hEq]
      cases op with
      | hashId | extract | sign =>
          simp only [hessH1H2Step, map_eq_bind_pure_comp, bind_assoc]
          exact (OracleComp.IsCostBounded.liftBind (cost := Sum.elim (fun _ => 0) (fun _ => 1))
            (Sum.inl _) _ (n + 1) fun qid => ih _ _).mono (by simp only [Sum.elim_inl]; omega)
      | hashMsg =>
          simp only [hessH1H2Step]
          cases st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              simpa only [pure_bind] using (ih e.chal _).mono (by omega)
          | none =>
              simp only [map_eq_bind_pure_comp, bind_assoc]
              exact (OracleComp.IsCostBounded.liftBind
                (cost := Sum.elim (fun _ => 0) (fun _ => 1))
                (Sum.inr w) _ (n + 1) fun v => ih _ _).mono (by simp only [Sum.elim_inr]; omega)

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
  have h := hrel.map_eq; clear hrel; generalize st.h2Table = tbl at h ⊢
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
    let hOnline : (q : List Bool ⊕ List Bool) →
        StateT (List (List Bool × P.G₀.Carrier d)) PMF (H1H2Spec P.toPairingGroupFamily d q) :=
      fun q h1c => match q with
        | .inl id => ROMSignature.oracle (P.G₀.Carrier d) id h1c
        | .inr _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (·, h1c)
    let tape := (List.ofFn fun i : Fin B => (simA i, simV i)).drop st.used
    ((OracleComp.interpret hOnline (hessH1H2From P d s simA simV prog st)).run h1).map
        (fun p => decide (p.1.1.tag ≠ 0)) =
      (((OracleComp.interpret
        (OracleComp.withSampleList (0, 0) (hessSimPairOracle P.toPairingGroupFamily d s))
        prog).run (⟨h1, h2Cache, st.extracted, st.signed⟩, tape)).bind fun p =>
          hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
            (hessTripleDecoder.decode p.1, p.2.1)) := by
  intro hOnline
  induction hb generalizing h1 st h2Cache with
  | pure out _ =>
      set tri := hessTripleDecoder.decode out
      set uv := hessPairDecoder.decode tri.2.2
      change ((OracleComp.interpret hOnline (hessH1H2Finish P d s out st)).run h1).map _ = _
      simp only [hessH1H2Finish, hessGameFinish, OracleComp.run_interpret_pure,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query, hOnline, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨qid, h1'⟩ _ => ?_
      set rW := hessRecoverCommitWord P.toPairingGroupFamily d
        (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uv.1 uv.2
      set pt := encodeHashPoint tri.1 tri.2.1 rW
      cases hfind : st.h2Table.find? (fun e => e.point == pt) with
      | some e =>
          obtain ⟨v, hce, hor⟩ := (hessH2_oracle_cases hrel pt).1 e hfind
          simp only [hor, OracleComp.run_interpret_pure, pmf_norm, hce]
          congr 1
          cases hwon : (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d v) &&
              !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) with
          | false => simp
          | true =>
              have htagNe : e.tag ≠ 0 := fun h0 => by
                have hpe := beq_iff_eq.mp (List.find?_some (p := fun e : HessH2Entry =>
                  e.point == pt) hfind)
                obtain ⟨id', msg', r', hpt', hmem'⟩ :=
                  hrel.zero_signed e (List.mem_of_find?_eq_some hfind) h0
                rcases Prod.mk.inj (encodeHashPoint_injective (a₁ := (tri.1, tri.2.1, rW))
                  (a₂ := (id', msg', r')) (hpe.symm.trans hpt')) with ⟨hid, hrest⟩
                rcases Prod.mk.inj hrest with ⟨hmsg, _⟩
                simp [hid, hmsg, hmem'] at hwon
              simp [htagNe]
      | none =>
          rw [(hessH2_oracle_cases hrel pt).2 hfind]
          simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
            OracleComp.run_interpret_pure, pmf_norm, Function.comp_def]
          refine PMF.bind_congr_on_support _ _ _ fun v _ => congrArg PMF.pure ?_
          cases (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d v) &&
            !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) <;> simp
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      have hlt : st.used < B := by omega
      have hstepTape : (List.ofFn fun i : Fin B => (simA i, simV i)).drop st.used =
          (simA ⟨st.used, hlt⟩, simV ⟨st.used, hlt⟩) ::
            (List.ofFn fun i : Fin B => (simA i, simV i)).drop (st.used + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
      rw [show hessH1H2From P d s simA simV
          (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w) >>= k)
          st = (hessH1H2Step P.toPairingGroupFamily d s simA simV (op, w) st >>= fun p =>
            hessH1H2From P d s simA simV (k p.1) p.2) by
        simp only [hessH1H2From, hessH1H2Loop, OracleComp.run_interpret_bind,
          OracleComp.run_interpret_query, bind_assoc]]
      simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        OracleComp.withSampleList, hstepTape, List.headD_cons, List.tail_cons, pmf_norm]
      cases op with
      | hashId | extract =>
          simp only [hessH1H2Step, hessSimPairOracle, map_eq_bind_pure_comp,
            OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
            OracleComp.run_interpret_pure, hOnline, pmf_norm]
          exact PMF.bind_congr_on_support _ _ _ fun ⟨qid, h1'⟩ _ =>
            ih _ h1' _ h2Cache (by dsimp only; omega) ⟨hrel.map_eq, hrel.zero_signed⟩
      | sign =>
          have hget (f : Fin B → ZMod (P.G₀.order d)) :
              (List.ofFn fun i => (f i).val).getD st.used 0 = (f ⟨st.used, hlt⟩).val := by
            simp [List.getD_eq_getElem?_getD, hlt]
          simp only [hessH1H2Step, hessForkSignCore, hessSimPairOracle, hget simA, hget simV,
            val_mod_bits_eq_encScalar, smul_val_generator_eq, map_eq_bind_pure_comp,
            OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
            OracleComp.run_interpret_pure, hOnline, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨qid, h1'⟩ _ =>
            ih _ h1' _ _ (by dsimp only; omega)
              ⟨by simp [hrel.map_eq], fun e he h0 => by
                rcases List.mem_cons.mp he with rfl | he'
                · exact ⟨_, _, _, rfl, List.mem_cons_self⟩
                · obtain ⟨i, m, r, hp, hm⟩ := hrel.zero_signed e he' h0
                  exact ⟨i, m, r, hp, List.mem_cons_of_mem _ hm⟩⟩
      | hashMsg =>
          simp only [hessH1H2Step, hessSimPairOracle]
          cases hfind : st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              obtain ⟨v, hce, hor⟩ := (hessH2_oracle_cases hrel w).1 e hfind
              simp only [hor, OracleComp.run_interpret_pure, hce, pmf_norm]
              exact ih _ h1 { st with used := st.used + 1 } h2Cache (by dsimp only; omega)
                ⟨hrel.map_eq, hrel.zero_signed⟩
          | none =>
              rw [(hessH2_oracle_cases hrel w).2 hfind]
              simp only [map_eq_bind_pure_comp, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.run_interpret_pure, hOnline,
                pmf_norm, Function.comp_def]
              refine PMF.bind_congr_on_support _ _ _ fun v _ =>
                ih _ h1 _ _ (by dsimp only; omega)
                  ⟨by simp [hrel.map_eq], fun e he h0 => (List.mem_cons.mp he).elim
                    (fun h => absurd (h ▸ h0) (Nat.succ_ne_zero _))
                    (fun he' => hrel.zero_signed e he' h0)⟩

/-- Query-log invariant for `runWithAnswers` on `evalH1Pure f (hessH1H2Loop ...)`: every nonzero
entry tag `j + 1` points to `queries[j]? = some e.point` with `e.chal = encScalar (h2 j)`. -/
private structure HessRunInv (P : PairingGroupFamily) (d : P.G₀.Desc) {B : ℕ}
    (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) (st : HessForkState)
    (queries : List (List Bool)) : Prop where
  len_eq : queries.length = st.h2Count
  entries : ∀ e ∈ st.h2Table,
    e.tag = 0 ∨ ∃ j : Fin (B + 1), e.tag = j.val + 1 ∧ j.val < queries.length ∧
      queries[j.val]? = some e.point ∧ e.chal = P.G₀.encScalar d (h2 j)

private theorem hessH1H2Loop_runWithAnswers_inv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded rem) (st : HessForkState) (queries : List (List Bool))
    (hcnt : st.h2Count + rem ≤ B) (hinv : HessRunInv P d h2 st queries) :
    let run := OracleComp.runWithAnswers 0
      (evalH1Pure f (hessH1H2Loop P d s simA simV prog st)) ((List.ofFn h2).drop queries.length)
    HessRunInv P d h2 run.1.2 (queries ++ run.2) ∧ run.1.2.h2Count ≤ st.h2Count + rem := by
  induction hb generalizing st queries with
  | pure out _ =>
      change HessRunInv P d h2 st (queries ++ []) ∧ st.h2Count ≤ st.h2Count + _
      exact ⟨by simpa using hinv, Nat.le_add_right _ _⟩
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      have hLloop : hessH1H2Loop P d s simA simV
          (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w) >>= k)
          st =
          (hessH1H2Step P d s simA simV (op, w) st >>= fun p =>
            hessH1H2Loop P d s simA simV (k p.1) p.2) := by
        simp only [hessH1H2Loop, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
      dsimp only
      rw [hLloop]
      cases op with
      | hashId =>
          simp only [hessH1H2Step, map_eq_bind_pure_comp, bind_assoc, Function.comp_def,
            pure_bind, evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.sumHandler]
          obtain ⟨h1, h2'⟩ := ih _ { st with used := st.used + 1 } queries
            (by dsimp only; omega) ⟨hinv.len_eq, hinv.entries⟩
          exact ⟨h1, h2'.trans (by dsimp only; omega)⟩
      | extract =>
          simp only [hessH1H2Step, map_eq_bind_pure_comp, bind_assoc, Function.comp_def,
            pure_bind, evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.sumHandler]
          obtain ⟨h1, h2'⟩ := ih _ { st with extracted := w :: st.extracted, used := st.used + 1 }
            queries (by dsimp only; omega) ⟨hinv.len_eq, hinv.entries⟩
          exact ⟨h1, h2'.trans (by dsimp only; omega)⟩
      | sign =>
          simp only [hessH1H2Step, map_eq_bind_pure_comp, bind_assoc, Function.comp_def,
            pure_bind, evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
            OracleComp.sumHandler]
          let core := hessForkSignCore P d (P.G₁.encode d (s • P.G₁.generator d)) w
            (P.G₀.encode d (f (hessPairDecoder.decode w).1))
            ((List.ofFn fun i => (simA i).val).getD st.used 0)
            ((List.ofFn fun i => (simV i).val).getD st.used 0)
          let st' : HessForkState :=
            ⟨core.2.1 :: st.h2Table, st.extracted, core.2.2 :: st.signed, st.h2Count, st.used + 1⟩
          obtain ⟨h1, h2'⟩ := ih core.1 st' queries (by dsimp only [st']; omega)
            ⟨hinv.len_eq, fun e he => by
              rcases List.mem_cons.mp he with rfl | he'
              · exact Or.inl rfl
              · exact hinv.entries e he'⟩
          exact ⟨h1, h2'.trans (by dsimp only [st']; omega)⟩
      | hashMsg =>
          simp only [hessH1H2Step]
          cases hfind : st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              simp only [pure_bind]
              obtain ⟨h1, h2'⟩ := ih e.chal { st with used := st.used + 1 } queries
                (by dsimp only; omega) ⟨hinv.len_eq, hinv.entries⟩
              exact ⟨h1, h2'.trans (by dsimp only; omega)⟩
          | none =>
              have hlt : queries.length < B + 1 := by have := hinv.len_eq; omega
              have hdrop : (List.ofFn h2).drop queries.length =
                  h2 ⟨queries.length, hlt⟩ :: (List.ofFn h2).drop (queries.length + 1) := by
                rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
              simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind,
                evalH1Pure, OracleComp.interpret_bind, OracleComp.interpret_query,
                OracleComp.sumHandler, OracleComp.runWithAnswers_query_bind, hdrop,
                List.headD_cons, List.tail_cons]
              let st' : HessForkState :=
                ⟨⟨w, P.G₀.encScalar d (h2 ⟨queries.length, hlt⟩), st.h2Count + 1⟩ :: st.h2Table,
                  st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩
              have hinv' : HessRunInv P d h2 st' (queries ++ [w]) := by
                refine ⟨by simp [st', hinv.len_eq], fun e he => ?_⟩
                rcases List.mem_cons.mp he with rfl | he'
                · exact Or.inr ⟨⟨queries.length, hlt⟩, by simp [hinv.len_eq], by simp,
                    by simp, rfl⟩
                · rcases hinv.entries e he' with h0 | ⟨j, htj, hjl, hqj, hcj⟩
                  · exact Or.inl h0
                  · exact Or.inr ⟨j, htj, by simp; omega,
                      by rw [List.getElem?_append_left hjl]; exact hqj, hcj⟩
              obtain ⟨h1, h2'⟩ := ih _ st' (queries ++ [w]) (by dsimp only [st']; omega) hinv'
              have hlenApp : (queries ++ [w]).length = queries.length + 1 := by simp
              rw [hlenApp, List.append_assoc] at h1
              rw [hlenApp] at h2'
              exact ⟨h1, h2'.trans (by dsimp only [st']; omega)⟩

/-- Specification of one `runWithAnswers` pass of `hessH2ForkProg`: the returned tag is always
bounded by `out.2.length`, and any positive tag `j + 1` certifies verification against `h2 j`,
non-extraction of `idStar`, and that query `j` in `out.2` equals the exact `H₂` point of the
recovered commitment. -/
private theorem hessH2ForkProg_runWithAnswers_spec (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded B) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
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
  have hloop := hessH1H2Loop_runWithAnswers_inv P.toPairingGroupFamily d s simA simV h2 f prog
    hb ⟨[], [], [], 0, 0⟩ [] (by simp) ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  simp only [List.length_nil, List.drop_zero, List.nil_append, Nat.zero_add] at hloop
  obtain ⟨hinv, hcntLe⟩ := hloop
  set lrun := OracleComp.runWithAnswers 0
    (evalH1Pure f (hessH1H2Loop P.toPairingGroupFamily d s simA simV prog ⟨[], [], [], 0, 0⟩))
    (List.ofFn h2)
  set tri := hessTripleDecoder.decode lrun.1.1
  set uv := hessPairDecoder.decode tri.2.2
  set rW := hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d (f tri.1)) uv.1 uv.2
  set pt := encodeHashPoint tri.1 tri.2.1 rW
  have hrun : OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog) (List.ofFn h2) =
      let frun := OracleComp.runWithAnswers 0
        (evalH1Pure f (hessH1H2Finish P d s lrun.1.1 lrun.1.2))
        ((List.ofFn h2).drop lrun.2.length)
      ((if frun.1.1.tag = 0 then none else some (frun.1.1.tag - 1), frun.1),
        lrun.2 ++ frun.2) := by
    simp only [hessH2ForkProg, hessH1H2From, evalH1Pure, OracleComp.interpret_bind,
      OracleComp.runWithAnswers_map, OracleComp.runWithAnswers_bind]; rfl
  rw [hrun]
  dsimp only [hessH1H2Finish, evalH1Pure]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
    pure_bind]
  cases hfind : lrun.1.2.h2Table.find? (fun e => e.point == pt) with
  | some e =>
      simp only [OracleComp.interpret_pure, OracleComp.runWithAnswers_pure, List.append_nil]
      have heMem := List.mem_of_find?_eq_some hfind
      have hpe := beq_iff_eq.mp (List.find?_some (p := fun e : HessH2Entry => e.point == pt) hfind)
      by_cases hwon : (hessVerifyCheckWord P d (hessTripleDecoder.decode lrun.1.1).2.2 e.chal &&
          !lrun.1.2.extracted.contains (hessTripleDecoder.decode lrun.1.1).1 &&
          !lrun.1.2.signed.contains ((hessTripleDecoder.decode lrun.1.1).1,
            (hessTripleDecoder.decode lrun.1.1).2.1)) = true
      · simp only [hwon, ↓reduceIte]
        rcases hinv.entries e heMem with h0 | ⟨j', htj', hjl', hqj', hcj'⟩
        · refine ⟨by simp [h0], fun j hj => by simp [h0] at hj⟩
        · refine ⟨by simp [htj']; omega, fun j hj => ?_⟩
          obtain rfl : j' = j := Fin.ext (by omega)
          rw [hcj'] at hwon
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwon
          exact ⟨tri.2.2, tri.2.1, rfl, hwon.1.1,
            fun h => Bool.false_ne_true (hwon.1.2.symm.trans (List.contains_iff_mem.mpr h)),
            by simpa only [hpe] using hqj'⟩
      · simp only [hwon]
        exact ⟨by simp, fun j hj => by simp at hj⟩
  | none =>
      have hlt : lrun.2.length < B + 1 := by have := hinv.len_eq; omega
      have hdrop : (List.ofFn h2).drop lrun.2.length =
          h2 ⟨lrun.2.length, hlt⟩ :: (List.ofFn h2).drop (lrun.2.length + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        OracleComp.interpret_pure, OracleComp.runWithAnswers_query_bind,
        OracleComp.runWithAnswers_pure, hdrop, List.headD_cons]
      by_cases hwon : (hessVerifyCheckWord P d (hessTripleDecoder.decode lrun.1.1).2.2
          (P.G₀.encScalar d (h2 ⟨lrun.2.length, hlt⟩)) &&
          !lrun.1.2.extracted.contains (hessTripleDecoder.decode lrun.1.1).1 &&
          !lrun.1.2.signed.contains ((hessTripleDecoder.decode lrun.1.1).1,
            (hessTripleDecoder.decode lrun.1.1).2.1)) = true
      · simp only [hwon, ↓reduceIte]
        refine ⟨by simp [hinv.len_eq], fun j hj => ?_⟩
        have hjEq : (⟨lrun.2.length, hlt⟩ : Fin (B + 1)) = j :=
          Fin.ext (by dsimp only; have := hinv.len_eq; omega)
        rw [hjEq] at hwon
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwon
        exact ⟨tri.2.2, tri.2.1, rfl, hwon.1.1,
          fun h => Bool.false_ne_true (hwon.1.2.symm.trans (List.contains_iff_mem.mpr h)),
          by rw [← congrArg Fin.val hjEq, List.getElem?_append_right le_rfl]; simp [tri]⟩
      · simp only [hwon]
        exact ⟨by simp, fun j hj => by simp at hj⟩

/-- Tag and query-length bounds for one `runWithAnswers` pass of `hessH1H2From`, shared by
`hessBlsForgerBody_eq_twoPass` and `succProbability_hessSimGame_le_idealBlsGame`. -/
private theorem hessH2ForkProg_tag_bounds (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded B) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
    let out := OracleComp.runWithAnswers 0
      (evalH1Pure f (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩)) (List.ofFn h2)
    out.1.1.tag ≤ out.2.length ∧ out.2.length ≤ B + 1 := by
  have hspec := (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog hb h2).1
  have hlen := (evalH1Pure_isQueryBounded f
    (hessH1H2From_h2Cost P d s simA simV hb ⟨[], [], [], 0, 0⟩)).length_runWithAnswers_le 0
      (List.ofFn h2)
  simp only [hessH2ForkProg, OracleComp.runWithAnswers_map] at hspec
  exact ⟨hspec, hlen⟩

/-! ### Section 5: Two-pass BLS reduction, bank closeness, and concrete/asymptotic security -/

/-- Two-pass + BLS-verify `H₁`-only program matching `hessToBlsForger` on ideal banks. -/
private def hessTwoPassH1Prog (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool := do
  let (r₁, ext₁) ← hessPassH1Prog P d s simA simV h2₁ prog
  if h : 0 < r₁.tag ∧ r₁.tag - 1 < B + 1 then
    let j : Fin (B + 1) := ⟨r₁.tag - 1, h.2⟩
    let (r₂, ext₂) ← hessPassH1Prog P d s simA simV (Probability.Forking.splice j h2₁ h2₂) prog
    let sigW := hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord r₂.uWord r₂.vWord
    let qid ← OracleComp.query r₁.idStar
    let mpkW := P.G₁.encode d (s • P.G₁.generator d)
    let ver := P.isElem₀ (d, sigW) &&
      decide (P.pairEncoded (d, P.G₀.encode d qid, mpkW) =
        P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))
    return ver && !(ext₂ ++ ext₁).contains r₁.idStar
  else
    let qid ← OracleComp.query ([] : List Bool)
    let mpkW := P.G₁.encode d (s • P.G₁.generator d)
    let ver := P.isElem₀ (d, []) &&
      decide (P.pairEncoded (d, P.G₀.encode d qid, mpkW) =
        P.pairEncoded (d, [], P.G₁.encode d (P.G₁.generator d)))
    return ver && !ext₁.contains ([] : List Bool)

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
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hp; omega

/-- **Deterministic fork extraction**: whenever `Probability.Forking.onTapes` succeeds on
`OracleComp.forkingAlgorithm 0 (B + 1) (hessH2ForkProg ...)`, `hessTwoPassH1Prog` evaluates to
`true` under `OracleComp.evalPure f`. -/
private theorem evalPure_hessTwoPassH1Prog_of_fork (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : prog.IsQueryBounded B) (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (hfork : (Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm 0 (B + 1)
        (fun _ : Unit => hessH2ForkProg P d s simA simV f prog)) () h2₁ h2₂).isSome = true) :
    OracleComp.evalPure f (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) = true := by
  obtain ⟨⟨j, out₁, out₂⟩, hsome⟩ := Option.isSome_iff_exists.mp hfork
  unfold Probability.Forking.onTapes OracleComp.forkingAlgorithm at hsome
  dsimp only at hsome
  cases hidx₁ : OracleComp.validIndex (B + 1) _ _ with
  | none => rw [hidx₁] at hsome; cases hsome
  | some j₁ =>
      rw [hidx₁] at hsome; dsimp only at hsome
      split_ifs at hsome with h3
      have hEq := Option.some.inj hsome
      obtain rfl : j = j₁ := (congrArg Prod.fst hEq).symm
      set h2S := Probability.Forking.splice j h2₁ h2₂
      have hout₁ : OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog)
          (List.ofFn h2₁) = out₁ := congrArg (fun x => x.2.1) hEq
      have hout₂ : OracleComp.runWithAnswers 0 (hessH2ForkProg P d s simA simV f prog)
          (List.ofFn h2S) = out₂ := congrArg (fun x => x.2.2) hEq
      have htake : out₁.2.take (j.val + 1) = out₂.2.take (j.val + 1) := by
        rw [← hout₁, ← hout₂]
        refine OracleComp.take_runWithAnswers 0 _ (List.ext_getElem (by simp) fun i hi _ => ?_)
        simp only [List.length_take, List.length_ofFn] at hi
        simp only [List.getElem_take, List.getElem_ofFn, h2S, Probability.Forking.splice]
        have hilt : (⟨i, by omega⟩ : Fin (B + 1)) < j := Fin.mk_lt_of_lt_val (by omega)
        simp [hilt]
      have htag₁ : out₁.1.2.1.tag = j.val + 1 := hout₁ ▸ tag_eq_of_validIndex hidx₁
      have htag₂ : out₂.1.2.1.tag = j.val + 1 := hout₂ ▸ tag_eq_of_validIndex h3.1
      obtain ⟨sig₁, msg₁, hdec₁, hver₁, hne₁, hq₁⟩ :=
        (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog hb h2₁).2 j (hout₁.symm ▸ htag₁)
      obtain ⟨sig₂, msg₂, hdec₂, hver₂, hne₂, hq₂⟩ :=
        (hessH2ForkProg_runWithAnswers_spec P d s simA simV f prog hb h2S).2 j (hout₂.symm ▸ htag₂)
      simp only [hout₁] at hdec₁ hne₁ hq₁
      simp only [hout₂] at hdec₂ hne₂ hq₂
      have hptEq : encodeHashPoint out₁.1.2.1.idStar msg₁
          (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
            (P.G₀.encode d (f out₁.1.2.1.idStar)) out₁.1.2.1.uWord out₁.1.2.1.vWord) =
        encodeHashPoint out₂.1.2.1.idStar msg₂
          (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
            (P.G₀.encode d (f out₂.1.2.1.idStar)) out₂.1.2.1.uWord out₂.1.2.1.vWord) := by
        have hqEq : out₁.2[j.val]? = out₂.2[j.val]? := by
          have := congrArg (·[j.val]?) htake
          simpa only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] using this
        exact Option.some.inj (hq₁.symm.trans (hqEq.trans hq₂))
      have hinj := Prod.mk.inj (encodeHashPoint_injective (a₁ := (_, _, _)) (a₂ := (_, _, _)) hptEq)
      have hneV : h2₁ j ≠ h2S j := by simpa [h2S, Probability.Forking.splice] using h3.2
      have hextr := hessExtractKeyWord_of_fork P d s (f out₁.1.2.1.idStar) hver₁ hver₂
        (by
          have hrec := (Prod.mk.inj hinj.2).2
          rw [← hinj.1] at hrec
          rw [hdec₁, hdec₂]
          exact hrec) hneV
      rw [hdec₁, hdec₂] at hextr
      have he1 : OracleComp.evalPure f (hessPassH1Prog P d s simA simV h2₁ prog) = out₁.1.2 := by
        rw [hessPassH1Prog, evalPure_evalH2Tape, ← hout₁, hessH2ForkProg,
          OracleComp.runWithAnswers_map]
      have he2 : OracleComp.evalPure f (hessPassH1Prog P d s simA simV h2S prog) = out₂.1.2 := by
        rw [hessPassH1Prog, evalPure_evalH2Tape, ← hout₂, hessH2ForkProg,
          OracleComp.runWithAnswers_map]
      have hcond : 0 < out₁.1.2.1.tag ∧ out₁.1.2.1.tag - 1 < B + 1 := ⟨by omega, by omega⟩
      have hjFin : (⟨out₁.1.2.1.tag - 1, hcond.2⟩ : Fin (B + 1)) = j :=
        Fin.ext (by dsimp only; omega)
      unfold hessTwoPassH1Prog
      rw [OracleComp.evalPure_bind, he1]; dsimp only
      simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, hjFin]
      rw [OracleComp.evalPure_bind, he2, hextr, OracleComp.evalPure_bind, OracleComp.evalPure_query]
      have helem : P.isElem₀ (d, P.G₀.encode d (s • f out₁.1.2.1.idStar)) = true := by
        change (P.decode₀ d (P.G₀.encode d (s • f out₁.1.2.1.idStar))).isSome = true
        rw [P.decode₀_encode]; rfl
      have hpair : P.pairEncoded (d, P.G₀.encode d (f out₁.1.2.1.idStar),
          P.G₁.encode d (s • P.G₁.generator d)) =
          P.pairEncoded (d, P.G₀.encode d (s • f out₁.1.2.1.idStar),
            P.G₁.encode d (P.G₁.generator d)) := by
        rw [P.pairEncoded_encode, P.pairEncoded_encode, map_smul, map_smul, LinearMap.smul_apply]
      have hnot : out₁.1.2.1.idStar ∉ out₂.1.2.2 ++ out₁.1.2.2 :=
        fun h => (List.mem_append.mp h).elim (hinj.1 ▸ hne₂) hne₁
      have hfresh : (!(out₂.1.2.2 ++ out₁.1.2.2).contains out₁.1.2.1.idStar) = true := by
        rw [Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hnot)]; rfl
      simp only [OracleComp.evalPure_pure, helem, hpair, decide_true, Bool.and_true, hfresh]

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
    Turing.MultiTapePTM.interpret_runCoins]; rfl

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
  induction hb generalizing st pairs h1 with
  | pure out _ =>
      have hcntB : st.h2Count ≤ B := by omega
      change (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
          (hessForkFinish P caller out st) (pairs, h1)).map _ =
        (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (evalH2Tape (hessH1H2Finish P d s out st) ((List.ofFn h2).drop st.h2Count)) h1).map _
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
      | some e =>
          simp only [hfind, evalH2Tape, OracleComp.interpret_pure, StateT.run_pure, map_pure,
            OracleComp.runWith_pure, PMF.pure_map]
      | none =>
          have hlt : st.h2Count < B + 1 := Nat.lt_succ_of_le hcntB
          have hdrop : (List.ofFn h2).drop st.h2Count =
              h2 ⟨st.h2Count, hlt⟩ :: (List.ofFn h2).drop (st.h2Count + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
          rw [evalH2Tape_query_inr_bind, hdrop]
          simp only [hfind, List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar,
            List.headD_cons, evalH2Tape, OracleComp.interpret_pure, StateT.run_pure, map_pure,
            OracleComp.runWith_pure, PMF.pure_map]; rfl
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      let hFork := OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (hessForkStep P.toPairingGroupFamily caller)
      have hLstep : (OracleComp.interpret hFork
          (OracleComp.liftRight (OracleComp.query (op, w) >>= k))).run st =
          (hessForkStep P.toPairingGroupFamily caller (op, w) st >>= fun res =>
            (OracleComp.interpret hFork (OracleComp.liftRight (k res.1))).run res.2) := by
        simp only [OracleComp.liftRight, OracleComp.substitute_eq_interpret, hFork,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          StateT.run_bind]; rfl
      have hRstep : hessH1H2From P d s simA simV
          (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w) >>= k)
          st =
          (hessH1H2Step P.toPairingGroupFamily d s simA simV (op, w) st >>= fun p =>
            hessH1H2From P d s simA simV (k p.1) p.2) := by
        simp only [hessH1H2From, hessH1H2Loop, OracleComp.run_interpret_bind,
          OracleComp.run_interpret_query, bind_assoc]
      change (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
        (((OracleComp.interpret hFork (OracleComp.liftRight _)).run st) >>= _) _).map _ = _
      rw [hLstep, bind_assoc, hRstep, ProbOracleComp.runWith_bind]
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
              simp only [pure_bind]
              exact ih e.chal { st with used := st.used + 1 } pairs h1 (by dsimp only; omega) hlog
          | none =>
              have hlt : st.h2Count < B + 1 := by omega
              have hdrop : (List.ofFn h2).drop st.h2Count =
                  h2 ⟨st.h2Count, hlt⟩ :: (List.ofFn h2).drop (st.h2Count + 1) := by
                rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_ofFn]
              simp only [caller, List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar,
                map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
              rw [evalH2Tape_query_inr_bind, hdrop]
              simp only [List.headD_cons, List.tail_cons]
              exact ih _ _ pairs h1 (by dsimp only; omega) hlog

private theorem runWith_blsLogged_hessForkPass (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e : ℕ} (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (pairs : List (List Bool × List Bool)) (h1 : List (List Bool × P.G₀.Carrier d))
    (hb : (machine.runCoins
      (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
      (coins.take (c * ((encProd encUnary encBits
        (n, P.G₁.encode d (s • P.G₁.generator d))).length + 1) ^ e))
      (encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d)))).IsQueryBounded B) :
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let inp := encProd encUnary encBits (n, mpkWord)
    let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
      (coins.take (c * (inp.length + 1) ^ e)) inp
    let caller : HessForkCaller P.toPairingGroupFamily :=
      ⟨n, d, mpkWord, coins, List.ofFn fun i => (simA i).val, List.ofFn fun i => (simV i).val,
        List.ofFn fun i => (h2 i).val⟩
    (ProbOracleComp.runWith (P.blsLoggedWordHandler d s)
      (hessForkPass P machine c e caller) (pairs, h1)).map
      (fun p => (p.1, p.2.2, p.2.1.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1Prog P d s simA simV h2 prog) h1).map
      (fun p => (p.1.1, p.2, p.1.2 ++ pairs.map Prod.fst)) := by
  intro mpkWord inp prog caller
  unfold hessForkPass hessForkPrepare hessPassH1Prog
  dsimp only [caller]
  rw [runCoins_probQuery_eq_liftRight]
  simpa only [List.drop_zero] using
    runWith_blsLogged_hessForkLoop_bind P d s n coins simA simV h2 prog hb
      ⟨[], [], [], 0, 0⟩ pairs h1 (pairs.map Prod.fst) (by simp) rfl

private theorem getElem?_mod_eq {q i : ℕ} {l₁ l₂ : List ℕ}
    (h : l₁.map (· % q) = l₂.map (· % q)) :
    (l₁[i]?).map (· % q) = (l₂[i]?).map (· % q) := by
  simpa only [List.getElem?_map] using congrArg (·[i]?) h

private theorem getD_mod_eq {q i : ℕ} {l₁ l₂ : List ℕ}
    (h : l₁.map (· % q) = l₂.map (· % q)) :
    l₁.getD i 0 % q = l₂.getD i 0 % q := by
  have hg := getElem?_mod_eq (i := i) h
  simp only [List.getD_eq_getElem?_getD]
  cases h1 : l₁[i]? <;> cases h2 : l₂[i]? <;>
    simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      Option.getD_none, Option.getD_some, Nat.zero_mod] at hg ⊢
  exact hg

private theorem hessForkPass_mod_eq (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e : ℕ) (n : ℕ) (d : P.G₀.Desc) (mpkW coins : List Bool)
    (a₁ a₂ v₁ v₂ h₁ h₂ : List ℕ)
    (hA : a₁.map (· % P.G₀.order d) = a₂.map (· % P.G₀.order d))
    (hV : v₁.map (· % P.G₀.order d) = v₂.map (· % P.G₀.order d))
    (hh2 : h₁.map (· % P.G₀.order d) = h₂.map (· % P.G₀.order d)) :
    hessForkPass P machine c e ⟨n, d, mpkW, coins, a₁, v₁, h₁⟩ =
      hessForkPass P machine c e ⟨n, d, mpkW, coins, a₂, v₂, h₂⟩ := by
  have hstep : hessForkStep P.toPairingGroupFamily ⟨n, d, mpkW, coins, a₁, v₁, h₁⟩ =
      hessForkStep P.toPairingGroupFamily ⟨n, d, mpkW, coins, a₂, v₂, h₂⟩ := by
    funext ⟨op, w⟩ st
    cases op with
    | hashId | extract => rfl
    | hashMsg =>
        refine congrArg pure ?_
        unfold hessForkHashMsgStep
        cases st.h2Table.find? (fun e => e.point == w) with
        | some _ => rfl
        | none =>
            have hg := getElem?_mod_eq (i := st.h2Count) hh2
            cases h1 : h₁[st.h2Count]? <;> cases h2 : h₂[st.h2Count]? <;>
              simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
                Option.some.injEq] at hg ⊢
            · rw [hg]
    | sign =>
        simp only [hessForkStep]; congr 1; funext qidW
        unfold hessForkSignPost hessForkSignCore
        have hsmul : P.G₀.smul (d, a₁.getD st.used 0, P.G₀.encode d (P.G₀.generator d)) =
            P.G₀.smul (d, a₂.getD st.used 0, P.G₀.encode d (P.G₀.generator d)) := by
          rw [P.G₀.smul_encode, P.G₀.smul_encode, ← ZMod.natCast_mod (a₁.getD st.used 0),
            ← ZMod.natCast_mod (a₂.getD st.used 0), getD_mod_eq hA]
        dsimp only; rw [hsmul, getD_mod_eq hV]
  have hfin : hessForkFinish P ⟨n, d, mpkW, coins, a₁, v₁, h₁⟩ =
      hessForkFinish P ⟨n, d, mpkW, coins, a₂, v₂, h₂⟩ := by
    funext outWord st; simp only [hessForkFinish]; congr 1; funext qidW
    unfold hessForkFinishPost; dsimp only
    cases st.h2Table.find? _ with
    | some _ => rfl
    | none =>
        have hg := getElem?_mod_eq (i := st.h2Count) hh2
        cases h1 : h₁[st.h2Count]? <;> cases h2 : h₂[st.h2Count]? <;>
          simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
            Option.some.injEq] at hg ⊢
        · simp only [hg]
  simp only [hessForkPass, hessForkPrepare, hstep, hfin]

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
              let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
              let inp := encProd encUnary encBits (n, mpkWord)
              let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
                ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
              (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
                (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) []).map Prod.fst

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
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let inp := encProd encUnary encBits (n, mpkWord)
    OracleComp.IsQueryBounded
      (machine.runCoins
        (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
          (op, w))
        (coins.take (c * (inp.length + 1) ^ e)) inp)
      (savedCoinBudget c e keyC keyD n) := by
  intro mpkWord inp
  have hcost := machine.isCostBounded_runCoins
    (cost := fun _ : HessOracleOp × List Bool => 1)
    (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
    1 (fun op w => OracleComp.IsCostBounded.query (op, w))
    (coins.take (c * (inp.length + 1) ^ e)) inp
  exact hcost.mono (by
    rw [mul_one]
    exact (List.length_take_le _ _).trans (clock_le_savedCoinBudget c e keyC keyD n hkeyLen))

private theorem hessBlsForgerBody_eq_twoPass (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e : ℕ} (s : ZMod (P.G₀.order d)) (coins : BitString B)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (hb : (machine.runCoins
      (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
      ((List.ofFn coins).take (c * ((encProd encUnary encBits
        (n, P.G₁.encode d (s • P.G₁.generator d))).length + 1) ^ e))
      (encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d)))).IsQueryBounded B) :
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let inp := encProd encUnary encBits (n, mpkWord)
    let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
      ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) []).map Prod.fst =
    hessBlsForgerBody P n d machine c e s (List.ofFn coins)
      (List.ofFn fun i => (simA i).val) (List.ofFn fun i => (simV i).val)
      (List.ofFn fun i => (h2₁ i).val) (List.ofFn fun i => (h2₂ i).val) := by
  intro mpkWord inp prog
  have hp1 := runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e) n (List.ofFn coins)
    simA simV h2₁ [] [] hb
  simp only [List.map_nil, List.append_nil] at hp1
  dsimp only [hessBlsForgerBody]
  simp only [hessTwoPassH1Prog, OracleComp.runWith_bind, ProbOracleComp.runWith_bind, pmf_norm]
  let cont (q : HessPassResult × List (List Bool × P.G₀.Carrier d) × List (List Bool)) : Game :=
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (if h : 0 < q.1.tag ∧ q.1.tag - 1 < B + 1 then
        let j : Fin (B + 1) := ⟨q.1.tag - 1, h.2⟩
        do
          let (r₂, ext₂) ← hessPassH1Prog P d s simA simV
            (Probability.Forking.splice j h2₁ h2₂) prog
          let sigW := hessExtractKeyWord P.toPairingGroupFamily d q.1.uWord q.1.vWord
            r₂.uWord r₂.vWord
          let qid ← OracleComp.query q.1.idStar
          return (P.isElem₀ (d, sigW) && decide (P.pairEncoded (d, P.G₀.encode d qid, mpkWord) =
            P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))) &&
            !(ext₂ ++ q.2.2).contains q.1.idStar
      else do
        let qid ← OracleComp.query ([] : List Bool)
        return (P.isElem₀ (d, []) && decide (P.pairEncoded (d, P.G₀.encode d qid, mpkWord) =
          P.pairEncoded (d, [], P.G₁.encode d (P.G₁.generator d)))) &&
          !q.2.2.contains ([] : List Bool)) q.2.1).map Prod.fst
  rw [show ((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1Prog P d s simA simV h2₁ prog) []).bind fun p => cont (p.1.1, p.2, p.1.2)) =
      (((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1Prog P d s simA simV h2₁ prog) []).map
        fun p => (p.1.1, p.2, p.1.2)).bind cont) by simp [PMF.bind_map, Function.comp_def]]
  rw [← hp1, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun q hq => ?_
  have htagLe : q.1.tag ≤ B + 1 := by
    have hmem : (q.1, q.2.2, q.2.1.map Prod.fst) ∈
        ((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (hessPassH1Prog P d s simA simV h2₁ prog) []).map
          fun p => (p.1.1, p.2, p.1.2)).support := by
      rw [← hp1, PMF.mem_support_map_iff]; exact ⟨q, hq, rfl⟩
    supp_cases hmem with ⟨p, hp, hEq⟩
    have hpm : p.1 ∈ ((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1Prog P d s simA simV h2₁ prog) []).map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩
    rw [map_fst_runWith_romOracle_eq_uniform_fun (OracleComp.queryFinset _) _
      (OracleComp.queriesSatisfy_queryFinset _) (0 : P.G₀.Carrier d),
      PMF.mem_support_map_iff] at hpm
    obtain ⟨fDom, _, hfEq⟩ := hpm
    let f : List Bool → P.G₀.Carrier d := fun x =>
      if hx : x ∈ OracleComp.queryFinset (hessPassH1Prog P d s simA simV h2₁ prog) then
        fDom ⟨x, hx⟩
      else 0
    have htagEq : q.1.tag = (OracleComp.evalPure f
        (evalH2Tape (hessH1H2From P d s simA simV prog ⟨[], [], [], 0, 0⟩)
          (List.ofFn h2₁))).1.tag := by rw [← hEq.1, ← congrArg Prod.fst hfEq]; rfl
    rw [htagEq, evalPure_evalH2Tape]
    have ⟨hspec, hlen⟩ := hessH2ForkProg_tag_bounds P d s simA simV f prog hb h2₁
    exact hspec.trans hlen
  dsimp only [cont]
  by_cases h0 : q.1.tag = 0
  · simp only [h0, ↓reduceIte, lt_self_iff_false, false_and, ↓reduceDIte,
      ProbOracleComp.runWith_pure, PMF.pure_bind, DecodablePairingGroupFamily.blsNativeROMScheme,
      OracleComp.runWith_bind, OracleComp.runWith_map, OracleComp.runWith_query,
      OracleComp.runWith_pure, pmf_norm, Function.comp_def, Prod.map]; rfl
  · have hpos : 0 < q.1.tag ∧ q.1.tag - 1 < B + 1 := ⟨Nat.pos_of_ne_zero h0, by omega⟩
    set j : Fin (B + 1) := ⟨q.1.tag - 1, hpos.2⟩
    have hspl : (List.ofFn fun i => (h2₁ i).val).take (q.1.tag - 1) ++
        (List.ofFn fun i => (h2₂ i).val).drop (q.1.tag - 1) =
        List.ofFn fun i => (Probability.Forking.splice j h2₁ h2₂ i).val := by
      rw [← Probability.Forking.ofFn_splice j (fun i => (h2₁ i).val) (fun i => (h2₂ i).val)]
      exact congrArg List.ofFn (funext fun i => by
        dsimp only [Probability.Forking.splice]; split_ifs <;> rfl)
    have hp2 := runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e) n (List.ofFn coins)
      simA simV (Probability.Forking.splice j h2₁ h2₂) q.2.1 q.2.2 hb
    simp only [h0, ↓reduceIte, hpos.1, hpos.2, and_self, ↓reduceDIte, hspl,
      ProbOracleComp.runWith_map, PMF.bind_map, Function.comp_def,
      DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.runWith_bind,
      OracleComp.runWith_map, OracleComp.runWith_query, OracleComp.runWith_pure,
      pmf_norm, Prod.map, id_eq]
    have hstep := congrArg (·.bind fun x : HessPassResult × List (List Bool × P.G₀.Carrier d) ×
        List (List Bool) =>
      (ROMSignature.oracle (P.G₀.Carrier d) q.1.idStar x.2.1).map fun qid =>
        let sigW := hessExtractKeyWord P.toPairingGroupFamily d q.1.uWord q.1.vWord
          x.1.uWord x.1.vWord
        (P.isElem₀ (d, sigW) && decide (P.pairEncoded (d, P.G₀.encode d qid.1, mpkWord) =
          P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))) &&
          !x.2.2.contains q.1.idStar) hp2
    simp only [PMF.bind_map, Function.comp_def] at hstep
    simpa only [← PMF.bind_pure_comp, Function.comp_def] using hstep.symm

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
  let bankBody (s : ZMod (P.G₀.order d)) (coins : List Bool) : Game :=
    (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simA =>
      (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simV =>
        (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind fun h2₁ =>
          (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind fun h2₂ =>
            hessBlsForgerBody P n d machine c e s coins simA simV h2₁ h2₂
  let midGame : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
      (BitString.uniformList B).bind fun coins => bankBody s coins
  have hrep : ∀ m : ℕ, CloseTo
      ((PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d))).map
        fun f => List.ofFn fun i => (f i).val)
      ((ProbComp.eval (OracleComp.replicate m (P.G₀.sampleExp n d))).map
        (List.map (· % P.G₀.order d)))
      (m * (1 / 2 ^ n : ℝ≥0∞)) := fun m => by
    have h1 : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
        (1 / 2 ^ n : ℝ≥0∞) := by
      simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat] using P.G₀.closeTo_uniform_sampleExp n d
    have hiid := (h1.iid m).map fun f => List.ofFn fun i => (f i).val
    rw [Probability.PMF.iid_uniformOfFintype, Probability.PMF.iid_map, PMF.map_comp] at hiid
    rw [ProbComp.eval_replicate_iid, PMF.map_comp]
    simpa only [Function.comp_def, List.map_ofFn, ZMod.val_natCast] using hiid
  have hbodyMod : ∀ s coins a v h₁ h₂,
      hessBlsForgerBody P n d machine c e s coins a v h₁ h₂ =
      hessBlsForgerBody P n d machine c e s coins (a.map (· % P.G₀.order d))
        (v.map (· % P.G₀.order d)) (h₁.map (· % P.G₀.order d)) (h₂.map (· % P.G₀.order d)) :=
    fun s coins a v h₁ h₂ => by
      have hm : ∀ l : List ℕ, (l.map (· % P.G₀.order d)).map (· % P.G₀.order d) =
          l.map (· % P.G₀.order d) := fun l => by simp [List.map_map, Function.comp_def]
      dsimp only [hessBlsForgerBody]
      have hp1 := hessForkPass_mod_eq P machine c e n d (P.G₁.encode d (s • P.G₁.generator d))
        coins a (a.map (· % P.G₀.order d)) v (v.map (· % P.G₀.order d)) h₁
        (h₁.map (· % P.G₀.order d)) (hm a).symm (hm v).symm (hm h₁).symm
      have hp2 (j : ℕ) := hessForkPass_mod_eq P machine c e n d
        (P.G₁.encode d (s • P.G₁.generator d)) coins a (a.map (· % P.G₀.order d)) v
        (v.map (· % P.G₀.order d)) (h₁.take j ++ h₂.drop j)
        ((h₁.map (· % P.G₀.order d)).take j ++ (h₂.map (· % P.G₀.order d)).drop j)
        (hm a).symm (hm v).symm (by simp [List.map_append, List.map_take, List.map_drop, hm])
      simp_rw [hp1, hp2]
  have hstep1 : CloseTo midGame
      (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (hessToBlsForger P description machine c e keyC keyD n))
      (1 / 2 ^ n : ℝ≥0∞) := by
    have hcl := (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).bind_left fun keys =>
      Interactive.World.eval (ROMSignature.world (P.blsNativeROMScheme n d) keys.2)
        (ROMSignature.worldRealize (P.blsNativeROMScheme n d) keys.1
          (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
            (hessToBlsForger P description machine c e keyC keyD n keys.1))
          (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg))
    rw [PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.bind_map] at hcl
    unfold wordEufCmaGame ROMSignature.worldGame
    convert hcl using 1
    · refine PMF.bind_congr_on_support _ _ _ fun s _ => ?_
      dsimp only [Function.comp_def]
      rw [ROMSignature.eval_world_worldRealize, P.runWith_runLogged_routeWord_blsNativeROMScheme]
      simp only [pmf_norm, OracleComp.runWith_eq_run_interpret, hessToBlsForger,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
        Function.comp_def, bankBody, hessBlsForgerBody]; rfl
    · rfl
    · simp only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat]
  have hstep2 : CloseTo (hessIdealBlsGame P d machine c e keyC keyD n) midGame
      ((4 * B + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0∞)) := by
    unfold hessIdealBlsGame
    dsimp only [midGame]
    rw [show BitString.uniformList B = (PMF.uniformOfFintype (BitString B)).map List.ofFn from rfl]
    simp only [PMF.bind_map]
    peel_binds s coins
    have hqb := hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s
      (List.ofFn coins) (hkeyLen s)
    simp_rw [hessBlsForgerBody_eq_twoPass P n d machine s coins _ _ _ _ hqb]
    have hcl := (hrep B).bind fun a _ => (hrep B).bind fun v _ =>
      (hrep (B + 1)).bind fun h₁ _ => (hrep (B + 1)).bind_left
        (hessBlsForgerBody P n d machine c e s (List.ofFn coins) a v h₁)
    simp only [PMF.bind_map, Function.comp_def] at hcl
    simp_rw [← hbodyMod s (List.ofFn coins)] at hcl
    exact hcl.mono (le_of_eq (by push_cast; ring))
  refine (hstep2.trans hstep1).mono ?_
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  exact le_of_eq (by rw [div_eq_mul_inv, div_eq_mul_inv]; push_cast; ring)

/-- Game 1 (ideal uniform key + ideal uniform signing randomness) for saved-coin `machine`. -/
private noncomputable def hessIdealGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ) : Game :=
  let B := savedCoinBudget c e keyC keyD n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (BitString.uniformList B).bind fun coins =>
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let inp := encProd encUnary encBits (n, mpkWord)
      let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
        (coins.take (c * (inp.length + 1) ^ e)) inp
      (OracleComp.runWith (hessIdealOracle P.toPairingGroupFamily d s) prog
        ⟨[], [], [], []⟩).bind fun p =>
          hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2)

/-- Game 2 (simulated signing) for a fixed compiled saved-coin machine `machine`. -/
private noncomputable def hessSimGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ) : Game :=
  let B := savedCoinBudget c e keyC keyD n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (BitString.uniformList B).bind fun coins =>
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let inp := encProd encUnary encBits (n, mpkWord)
      let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
        (coins.take (c * (inp.length + 1) ^ e)) inp
      (OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) prog
        ⟨[], [], [], []⟩).bind fun p =>
          hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2)

private abbrev hessDetRunCoins (P : PairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e B n : ℕ) (s : ZMod (P.G₀.order d)) (coins : BitString B) :
    OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool) :=
  let inp := encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d))
  machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
    ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp

/-- **Forking bound from Game 2 (`hessSimGame`) to `hessIdealBlsGame`**: presamples `(simA, simV)`
and `H₂` via `OracleComp.IsCostBounded.run_interpret_presample_when`, converts lazy `H₁` to an
eager uniform function on a finite cover via `RandomOracle.map_fst_runWith_memoize_eq_uniform_fun`,
and applies `Probability.Forking.le_add_sqrt_fork` with `evalPure_hessTwoPassH1Prog_of_fork`. -/
private theorem succProbability_hessSimGame_le_idealBlsGame (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD) :
    let B := savedCoinBudget c e keyC keyD n
    (Game.succProbability (hessSimGame P d machine c e keyC keyD n) : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
        Real.sqrt (((B + 1 : ℕ) : ℝ) *
          (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ)) := by
  intro B
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let mkProg := hessDetRunCoins P.toPairingGroupFamily d machine c e B n
  have hqb : ∀ s coins, (mkProg s coins).IsQueryBounded B := fun s coins =>
    hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s
      (List.ofFn coins) (hkeyLen s)
  let First : Type := ZMod (P.G₀.order d) × BitString B ×
    (Fin B → ZMod (P.G₀.order d)) × (Fin B → ZMod (P.G₀.order d))
  let dom : Finset (List Bool) :=
    (Finset.univ : Finset (First × (Fin (B + 1) → ZMod (P.G₀.order d)) ×
      (Fin (B + 1) → ZMod (P.G₀.order d)))).biUnion fun p =>
      OracleComp.queryFinset (hessPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1
        (mkProg p.1.1 p.1.2.1)) ∪
      OracleComp.queryFinset (hessTwoPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2
        (mkProg p.1.1 p.1.2.1))
  let liftF (fDom : dom → P.G₀.Carrier d) : List Bool → P.G₀.Carrier d :=
    fun q => if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0
  let firstPMF := PMF.uniformOfFintype (First × (dom → P.G₀.Carrier d))
  let progF (st : First × (dom → P.G₀.Carrier d)) :=
    hessH2ForkProg P d st.1.1 st.1.2.2.1 st.1.2.2.2 (liftF st.2) (mkProg st.1.1 st.1.2.1)
  let A := OracleComp.forkingAlgorithm 0 (B + 1) progF
  have hfork := Probability.Forking.le_add_sqrt_fork firstPMF A
  rw [ZMod.card] at hfork
  have hacc : hessSimGame P d machine c e keyC keyD n = Probability.Forking.accept firstPMF A := by
    unfold hessSimGame Probability.Forking.accept
    simp only [First, firstPMF, ← Probability.PMF.uniformOfFintype_prod, BitString.uniformList,
      pmf_norm, Function.comp_def]
    peel_binds s coins
    change ((OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (mkProg s coins)
      ⟨[], [], [], []⟩).bind fun p => hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
        (hessTripleDecoder.decode p.1, p.2)) = _
    have hp1 := OracleComp.IsCostBounded.run_interpret_presample_when
      (selected := fun _ => true) (hqb s coins)
      (PMF.uniformOfFintype (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))) (0, 0)
      (hessSimPairOracle P.toPairingGroupFamily d s) ⟨[], [], [], []⟩
    simp only [↓reduceIte, Probability.PMF.iid_uniformOfFintype] at hp1
    rw [OracleComp.runWith_eq_run_interpret,
      show hessSimOracle P.toPairingGroupFamily d s = fun q st =>
        (PMF.uniformOfFintype _).bind fun av =>
          hessSimPairOracle P.toPairingGroupFamily d s av q st from rfl,
      ← hp1, PMF.bind_bind]
    have hsplit : PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) =
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
          (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).map fun simV =>
            fun i => (simA i, simV i) := by
      rw [← PMF.bind_pure (PMF.uniformOfFintype _)]
      relabel_uniform (Equiv.arrowProdEquivProdArrow (Fin B) (fun _ => ZMod (P.G₀.order d))
        (fun _ => ZMod (P.G₀.order d))) with av
    rw [hsplit]
    simp only [pmf_norm, Function.comp_def]
    peel_binds simA simV
    rw [show OracleComp.withSampleListWhen (fun _ => true) (0, 0)
        (hessSimPairOracle P.toPairingGroupFamily d s) =
        OracleComp.withSampleList (0, 0) (hessSimPairOracle P.toPairingGroupFamily d s) by
      funext _ _; simp [OracleComp.withSampleListWhen]]
    have hsimH2 := run_hessH1H2From_eq_simPresampled P d s simA simV (mkProg s coins)
      (hqb s coins) [] ⟨[], [], [], 0, 0⟩ [] (by simp)
      ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [List.drop_zero] at hsimH2
    rw [← hsimH2]
    let h2Onl : ZMod (P.G₀.order d) → (q : List Bool ⊕ List Bool) →
        StateT (List (List Bool × P.G₀.Carrier d)) PMF (H1H2Spec P.toPairingGroupFamily d q) :=
      fun v q => match q with
        | .inl id => ROMSignature.oracle (P.G₀.Carrier d) id
        | .inr _ => fun cache => PMF.pure (v, cache)
    have hcostEq : Sum.elim (fun _ : List Bool => 0) (fun _ : List Bool => 1) =
        (fun q => (Sum.elim (fun _ : List Bool => false) (fun _ : List Bool => true) q).toNat) :=
      funext fun q => by cases q <;> rfl
    have hp2 := OracleComp.IsCostBounded.run_interpret_presample_when
      (selected := Sum.elim (fun _ => false) (fun _ => true))
      (hcostEq ▸ hessH1H2From_h2Cost P d s simA simV (hqb s coins) ⟨[], [], [], 0, 0⟩)
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))) 0 h2Onl []
    have honl : (fun q h1c =>
          if Sum.elim (fun _ => false) (fun _ => true) q = true then
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v => h2Onl v q h1c
          else h2Onl 0 q h1c) =
        (fun (q : List Bool ⊕ List Bool) h1c => match q with
          | .inl id => ROMSignature.oracle (P.G₀.Carrier d) id h1c
          | .inr _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (·, h1c)) := by
      funext q h1c; cases q <;> simp [h2Onl, ← PMF.bind_pure_comp]; rfl
    rw [← honl, ← hp2, Probability.PMF.iid_uniformOfFintype, PMF.map_bind, PMF.bind_map]
    dsimp only [Function.comp_def]
    trans (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
      (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
        PMF.pure (A ((s, coins, simA, simV), fDom) h2).1.isSome
    · peel_binds h2
      have hrw := congrArg (PMF.map fun r : HessPassResult × List (List Bool) =>
          decide (r.1.tag ≠ 0))
        (runWith_evalH2Tape_eq_presample
          (hessH1H2From P d s simA simV (mkProg s coins) ⟨[], [], [], 0, 0⟩) [] (List.ofFn h2))
      have hdom1 : (hessPassH1Prog P d s simA simV h2 (mkProg s coins)).QueriesSatisfy
          (· ∈ dom) :=
        (OracleComp.queriesSatisfy_queryFinset _).mono fun q hq =>
          Finset.mem_biUnion.mpr ⟨((s, coins, simA, simV), h2, h2), Finset.mem_univ _,
            Finset.mem_union_left _ hq⟩
      have hm := map_fst_runWith_romOracle_eq_uniform_fun dom
        (hessPassH1Prog P d s simA simV h2 (mkProg s coins)) hdom1 (0 : P.G₀.Carrier d)
      simp only [PMF.map_comp, Function.comp_def] at hrw ⊢
      rw [← hrw, show evalH2Tape (hessH1H2From P d s simA simV (mkProg s coins)
        ⟨[], [], [], 0, 0⟩) (List.ofFn h2) = hessPassH1Prog P d s simA simV h2 (mkProg s coins)
        from rfl]
      change PMF.map ((fun r : HessPassResult × List (List Bool) => decide (r.1.tag ≠ 0)) ∘
        Prod.fst) _ = _
      rw [← PMF.map_comp, hm, PMF.map_comp, ← PMF.bind_pure_comp]
      peel_binds fDom
      refine congrArg PMF.pure ?_
      dsimp only [Function.comp_def, A, OracleComp.forkingAlgorithm, progF, liftF]
      rw [hessPassH1Prog, evalPure_evalH2Tape]
      have ⟨hspec, hlen⟩ := hessH2ForkProg_tag_bounds P d s simA simV
        (liftF fDom) (mkProg s coins) (hqb s coins) h2
      simp only [hessH2ForkProg, OracleComp.runWithAnswers_map]
      cases htag : (OracleComp.runWithAnswers 0 (evalH1Pure (liftF fDom)
          (hessH1H2From P d s simA simV (mkProg s coins) ⟨[], [], [], 0, 0⟩))
          (List.ofFn h2)).1.1.tag with
      | zero => simp [OracleComp.validIndex, OracleComp.forkNamedPosition]
      | succ t =>
          have hlt2 := lt_of_lt_of_le (Nat.lt_succ_self t) (htag ▸ hspec)
          have hlt1 : t < B + 1 := lt_of_lt_of_le hlt2 hlen
          dsimp only [liftF] at hlt2
          simp only [OracleComp.validIndex, OracleComp.forkNamedPosition, Nat.succ_ne_zero,
            ↓reduceIte, Nat.add_sub_cancel, Option.bind_some, hlt1, hlt2, and_self, ↓reduceDIte,
            Option.isSome_some, ne_eq, not_false_eq_true, decide_true]
    · pmf_swap
  have hblsEq : hessIdealBlsGame P d machine c e keyC keyD n =
      firstPMF.bind fun st =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
            PMF.pure (OracleComp.evalPure (liftF st.2)
              (hessTwoPassH1Prog P d st.1.1 st.1.2.2.1 st.1.2.2.2 h2₁ h2₂
                (mkProg st.1.1 st.1.2.1))) := by
    unfold hessIdealBlsGame
    simp only [First, firstPMF, ← Probability.PMF.uniformOfFintype_prod, pmf_norm,
      Function.comp_def]
    peel_binds s coins simA simV
    trans (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
      (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
        (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
          PMF.pure (OracleComp.evalPure (liftF fDom)
            (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins)))
    · peel_binds h2₁ h2₂
      have hdom2 : (hessTwoPassH1Prog P d s simA simV h2₁ h2₂
          (mkProg s coins)).QueriesSatisfy (· ∈ dom) :=
        (OracleComp.queriesSatisfy_queryFinset _).mono fun q hq =>
          Finset.mem_biUnion.mpr ⟨((s, coins, simA, simV), h2₁, h2₂), Finset.mem_univ _,
            Finset.mem_union_right _ hq⟩
      rw [map_fst_runWith_romOracle_eq_uniform_fun dom _ hdom2 0, ← PMF.bind_pure_comp]; rfl
    · pmf_swap
  have hfrkLe : ((Probability.Forking.fork firstPMF A).map Option.isSome true).toReal ≤
      (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ) := by
    rw [Game.coe_succProbability]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [hblsEq]; unfold Probability.Forking.fork
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun st _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun h2₁ _ =>
        Probability.PMF.bind_apply_mono_on_support _ _ fun h2₂ _ => ?_
    cases hf : (Probability.Forking.onTapes A st h2₁ h2₂).isSome with
    | false => simp [PMF.pure_apply]
    | true =>
        rw [evalPure_hessTwoPassH1Prog_of_fork P d st.1.1 st.1.2.2.1 st.1.2.2.2
          (liftF st.2) (mkProg st.1.1 st.1.2.1) (hqb st.1.1 st.1.2.1) h2₁ h2₂ hf]
  rw [Game.coe_succProbability, hacc]
  exact hfork.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hfrkLe (Nat.cast_nonneg _))))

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
    CloseTo (hessIBSEufIdCmaGame P n d A) (hessIdealGame P d machine c e keyC keyD n)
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
      (hessIdealGame P d machine c e keyC keyD n) (B * (1 / 2 ^ n : ℝ≥0∞)) := by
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
      exact congrArg (hessGameFinish P d mpkWord)
        (Prod.ext (hessTripleDecoder.decode_enc out.1).symm rfl)
    rw [hdecA, hreplayEq mpkWord (hkeyLen s), PMF.bind_bind]
    refine CloseTo.bind_right (BitString.uniformList B) fun coins _ => ?_
    have hqb : ProbOracleComp.IsQueryBounded
        (machine.runCoins
          (fun op w => ProbOracleComp.query
            (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
          (coins.take (c * ((encProd encUnary encBits (n, mpkWord)).length + 1) ^ e))
          (encProd encUnary encBits (n, mpkWord))) B := by
      rw [runCoins_probQuery_eq_liftRight, OracleComp.liftRight, OracleComp.substitute_eq_interpret]
      exact (hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s coins
        (hkeyLen s)).probOracleComp
    have hcl := (ProbOracleComp.closeTo_runWith_of_isQueryBounded
      (closeTo_hessGameOracle_ideal_step P.toPairingGroupFamily n d s)
      hqb ⟨[], [], [], []⟩).bind_left
      (fun p => hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2))
    simpa only [runCoins_probQuery_eq_liftRight, ProbOracleComp.runWith_liftRight] using hcl
  refine (hstep0.trans hstep1).mono ?_
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, div_eq_mul_inv, div_eq_mul_inv]
  push_cast; exact le_of_eq (by ring)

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
  have h12 : CloseTo (hessIdealGame P d machine c e keyC keyD n)
      (hessSimGame P d machine c e keyC keyD n)
      ((((B * B : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have hqne : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
    rw [ENNReal.coe_div hqne, ENNReal.coe_natCast]
    unfold hessIdealGame hessSimGame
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
  have hdescPoly : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr ⟨c₂, k₂, fun n => by
      simpa only [encUnary_apply, List.length_replicate] using hlen₂ n⟩
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ by fun_prop)
  have hkeyLen : ∀ n (s : ZMod (P.G₀.order (description n))),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD := fun n s => by
    have h2 : (P.G₀.encDesc (description n)).length ≤ c₂ * (n + 1) ^ k₂ := by
      simpa only [encUnary_apply, List.length_replicate] using hlen₂ n
    exact (hlen₁ _ _).trans ((Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left
      (Nat.succ_le_succ h2) k₁)).trans (hkeyBound n))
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
