/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS.Scheme
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle.Simulation
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive EUF-ID-CMA game and zero-knowledge signing hops for Hess IBS

This module defines the adaptive EUF-ID-CMA security experiment (`hessIBSEufIdCmaGame`,
`HessIBSEufIdCma`) for the identity-bound asymmetric word-level Hess IBS scheme
(`CslibFrontier.Crypto.Protocols.HessIBS.Scheme`) together with the Game 0 → Game 1 → Game 2
intermediate oracle transitions used by `CslibFrontier.Crypto.Protocols.HessIBS.Security`:

1. **Game 0 → Game 1 (`closeTo_hessGameOracle_ideal_step`)**: replaces `sampleExp` signing nonces
   by ideal uniform `ZMod q` draws at statistical distance `1 / 2 ^ n` per query.
2. **Game 1 → Game 2 (`closeTo_runWith_hessIdeal_sim`)**: replaces real signing using `msk` by
   zero-knowledge simulation drawing `(a, v) ← ZMod q × ZMod q` and programming
   `H₂(id, msg, r) := v` at statistical distance `B ^ 2 / q` across `B` queries.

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
* `Cslib.Crypto.Protocols.HessIBS.hessOracleWithSign`,
  `Cslib.Crypto.Protocols.HessIBS.hessIdealOracle`,
  `Cslib.Crypto.Protocols.HessIBS.hessSimPairOracle`,
  `Cslib.Crypto.Protocols.HessIBS.hessSimOracle`: intermediate ideal and ZK-simulated oracle
  handlers.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.closeTo_hessGameOracle_ideal_step`: one-step statistical
  closeness from real `sampleExp` signing to ideal uniform nonces.
* `Cslib.Crypto.Protocols.HessIBS.closeTo_runWith_hessIdeal_sim`: `B ^ 2 / q` statistical
  closeness from ideal signing to zero-knowledge simulated signing across `B` queries.
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Oracle interface and adaptive EUF-ID-CMA game -/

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
      left_inv := by
        rintro ⟨a, b⟩
        cases a <;> cases b <;> rfl
      right_inv := by
        intro op
        cases op <;> rfl }

/-- Fixed two-bit injective encoding of `HessOracleOp`. -/
@[expose] def encHessOracleOp : HessOracleOp ↪ List Bool where
  toFun
    | .hashId => [false, false]
    | .hashMsg => [false, true]
    | .extract => [true, false]
    | .sign => [true, true]
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all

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

/-! ### Ideal and zero-knowledge-simulated intermediate games (Game 0 → 1 → 2) -/

section Games

variable (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]

/-- Shared `H₁`, `H₂`, and `Extract` channels of the ideal and simulated intermediate games,
parameterized by the `.sign` oracle handler. -/
@[expose] noncomputable def hessOracleWithSign (s : ZMod (P.G₀.order d))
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
@[expose] noncomputable def hessIdealOracle (s : ZMod (P.G₀.order d)) :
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
@[expose] noncomputable def hessSimPairOracle (s : ZMod (P.G₀.order d))
    (av : ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool) :=
  hessOracleWithSign P d s fun req st => do
    let (id, msg) := hessPairDecoder.decode req
    let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id st.h1Cache
    let u := av.1 • P.G₀.generator d
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let rWord := hessRecoverCommitWord P d mpkWord (P.G₀.encode d qid)
      (P.G₀.encode d u) (P.G₀.encScalar d av.2)
    return (encWordPair (P.G₀.encode d u, P.G₀.encScalar d av.2),
      ⟨h1', (encodeHashPoint id msg rWord, av.2) :: st.h2Cache, st.extracted,
        (id, msg) :: st.signed⟩)

/-- Game 2 oracle: draws uniform `(a, v)` on each step and delegates to `hessSimPairOracle`. -/
@[expose] noncomputable def hessSimOracle (s : ZMod (P.G₀.order d))
    (q : HessOracleOp × List Bool) (st : HessGameState P d) :
    PMF (List Bool × HessGameState P d) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))).bind fun av =>
    hessSimPairOracle P d s av q st

/-- **One-step ideal-nonce hop**: replacing `sampleExp` signing nonces in `hessGameOracle` by ideal
uniform `ZMod q` draws in `hessIdealOracle` incurs statistical distance at most `1 / 2 ^ n`. -/
theorem closeTo_hessGameOracle_ideal_step (n : ℕ) (s : ZMod (P.G₀.order d))
    (q : HessOracleOp × List Bool) (st : HessGameState P d) :
    CloseTo (hessGameOracle P n d (P.G₀.encScalar d s) q st) (hessIdealOracle P d s q st)
      (1 / 2 ^ n : ℝ≥0∞) := by
  rcases q with ⟨op, req⟩
  cases op with
  | hashId | hashMsg | extract =>
      simp only [hessGameOracle, hessIdealOracle, hessOracleWithSign, hessExtractWord_encode]
      exact (CloseTo.refl _).mono zero_le
  | sign =>
      dsimp only [hessGameOracle, hessIdealOracle, hessOracleWithSign]
      peel_binds qh
      set dm := hessPairDecoder.decode req
      let body (k : ZMod (P.G₀.order d)) : PMF (List Bool × HessGameState P d) := do
        let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
          (encodeHashPoint dm.1 dm.2 (P.GT.encode d (k • P.GT.generator d))) st.h2Cache
        return (encWordPair (P.G₀.encode d (v • (s • qh.1) + k • P.G₀.generator d),
            P.G₀.encScalar d v),
          { st with h1Cache := qh.2, h2Cache := h2', signed := (dm.1, dm.2) :: st.signed })
      convert ((P.G₀.closeTo_uniform_sampleExp n d).symm).bind_left body using 1
      · simp only [pmf_norm, Function.comp_def, body, dm, hessExtractWord_encode,
          hessCommitWord_eq, toParams_commit, hessSignCoreWord_encode, encodeSig]
      · simp

omit [Fintype (P.G₀.Carrier d)] in
private theorem hessSimSign_relabel (s : ZMod (P.G₀.order d)) (id msg : List Bool)
    (qid : P.G₀.Carrier d) (h1' : List (List Bool × P.G₀.Carrier d)) (st : HessGameState P d) :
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
  peel_binds v
  relabel_uniform ← (Equiv.addRight (v * (s * qLog))) with k
  have hu : (k + v * (s * qLog)) • P.G₀.generator d = v • (s • qid) + k • P.G₀.generator d := by
    rw [← hqid, smul_smul, smul_smul, ← add_smul, add_comm, mul_assoc]
  rw [Equiv.coe_addRight, hu, hessRecoverCommitWord_sign]

/-- **One-step zero-knowledge signing simulation**: on any channel `q` when `h2Cache.length ≤ B`,
replacing `hessIdealOracle` with `hessSimOracle` incurs statistical distance at most `B / q`. -/
private theorem closeTo_hessIdeal_sim_step (s : ZMod (P.G₀.order d)) (B : ℕ)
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
      simp only [hessIdealOracle, hessSimOracle, hessSimPairOracle, hessOracleWithSign, pmf_norm]
      peel_binds qh
      rw [hessSimSign_relabel P d s dm.1 dm.2 qh.1 qh.2 st]
      let ptOf (k : ZMod (P.G₀.order d)) : List Bool :=
        encodeHashPoint dm.1 dm.2 (P.GT.encode d (k • P.GT.generator d))
      have hptInj : Function.Injective ptOf := fun _ _ h =>
        (P.GT.toFamily.smul_generator_bijective d).injective
          (P.GT.encode_injective d (encodeHashPoint_eq_iff.mp h).2.2)
      have hpt (y : List Bool) : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).toOuterMeasure
          {k | ptOf k = y} ≤ (P.G₀.order d : ℝ≥0∞)⁻¹ := by
        rcases Set.eq_empty_or_nonempty {k | ptOf k = y} with h | ⟨k₀, rfl⟩
        · simp [h]
        · rw [show {k | ptOf k = ptOf k₀} = {k₀} from Set.ext fun _ => hptInj.eq_iff,
            PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
      have hbad : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).toOuterMeasure
          {k | (@List.lookup _ _ instBEqOfDecidableEq (ptOf k) st.h2Cache).isSome} ≤
            (B : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞) := by
        have hle := @Probability.PMF.toOuterMeasure_lookup_isSome_le _ _ _
          instBEqOfDecidableEq inferInstance (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
          ptOf _ hpt st.h2Cache
        rw [← div_eq_mul_inv] at hle
        exact hle.trans (ENNReal.div_le_div_right (Nat.cast_le.mpr hlen) _)
      refine (Interactive.CloseTo.bind_of_eq_on (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _ _
        _ fun k _ hk => ?_).mono hbad
      change ((ROMSignature.oracle (ZMod (P.G₀.order d)) (ptOf k)).run st.h2Cache).bind _ = _
      rw [ROMSignature.run_oracle_of_lookup_eq_none (Digest := ZMod (P.G₀.order d))
        (Option.not_isSome_iff_eq_none.mp hk)]
      simp only [pmf_norm]
      rfl

/-- **Game 1 → Game 2 (ZK signing simulation across `B` queries)**: on any `B`-query-bounded
program starting from empty `h2Cache`, replacing `hessIdealOracle` with `hessSimOracle` changes
the joint output and state by at most `B ^ 2 / q`. -/
theorem closeTo_runWith_hessIdeal_sim (s : ZMod (P.G₀.order d)) {α : Type}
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
    simp only [hessIdealOracle, hessOracleWithSign] at hmem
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
      simpa only [Nat.cast_one, one_mul, pmf_norm, Prod.mk.eta] using
        closeTo_hessIdeal_sim_step P d s B q st (by omega))
    prog hB ⟨[], [], [], []⟩ (by simp)
  simpa only [OracleComp.runWith_eq_run_interpret, pmf_norm, Prod.mk.eta, Nat.cast_mul,
    mul_div_assoc] using h

end Games

end Cslib.Crypto.Protocols.HessIBS
